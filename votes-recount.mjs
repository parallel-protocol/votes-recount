import { readFile, stat } from "node:fs/promises";
import { AbiDecodingDataSizeTooSmallError, BaseError, ContractFunctionRevertedError, ContractFunctionZeroDataError, concat, createPublicClient, domainSeparator, encodeAbiParameters, erc20Abi, formatUnits, hashMessage, hashTypedData, http, isAddress, isAddressEqual, isErc6492Signature, isErc8010Signature, isHash, isHex, keccak256, parseAbi, parseAbiItem, recoverAddress, sha256, stringToHex, toHex, verifyMessage } from "viem";
import { arbitrum, arbitrumSepolia, base, fantom, mainnet, optimism, polygon, sepolia, sonic } from "viem/chains";
import { normalize } from "viem/ens";
import { z } from "zod";
import { createHash } from "node:crypto";
import { parseArgs } from "node:util";

//#region src/config/votes.config.ts
const DAY = 86400;
/**
* The limits of the Snapshot space `parallel-protocol.eth`, kept so that its authors and voters
* meet the same rules after the move. Times are Unix seconds, lengths are characters (code points,
* as Snapshot's schema counts them), sizes are UTF-8 bytes of the message's JSON.
*/
const VOTES_CONFIG = {
	proposalThreshold: 1e5,
	exemptAuthors: ["0xBabB038737A7Ae0DcA02075E79ed5B7704C29827"],
	/** The series a new proposal may use. The imported history keeps its own (MIP, MGP…). */
	series: [
		"PIP",
		"PGP",
		"PIR"
	],
	/**
	* Our dedicated Filebase gateway: ipfs.io and dweb.link answer 403 to an image another site
	* embeds, and Filebase's public gateway is meant for light use (200 requests a minute).
	*/
	ipfsGatewayUrl: "https://parallel-votes.myfilebase.com/ipfs",
	/** The forum where proposals are discussed before a vote. */
	forumUrl: "https://gov.parallel.best",
	limits: {
		titleLength: 256,
		bodyLength: 5e4,
		discussionLength: 256,
		choiceLength: 256,
		reasonLength: 5e3,
		messageBytes: 1e5,
		proposalsPerDay: 100,
		proposalsPerMonth: 500,
		activeProposalsPerAuthor: 20
	},
	/** Six days in the past gives the owners of a Safe time to co-sign one message. */
	signedTimestampWindow: {
		pastSeconds: 6 * DAY,
		futureSeconds: 300
	}
};

//#endregion
//#region src/recount/archive-values.ts
const toUnixSeconds = (date) => Math.floor(date.getTime() / 1e3);
/** What a ballot of ours can sign as its choice: a choice number, or weights by choice number. */
const ballotChoiceSchema = z.union([z.number(), z.record(z.string(), z.number())]);
/** JSON with its object keys sorted: the database and the signer may order keys differently. */
function canonical(value) {
	if (Array.isArray(value)) return value.map(canonical);
	if (typeof value !== "object" || value === null) return value;
	return Object.fromEntries(Object.entries(value).sort(([a], [b]) => a.localeCompare(b)).map(([key, entry]) => [key, canonical(entry)]));
}
/** Whether two JSON values are equal whatever the order of their object keys. */
const sameJson = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
/**
* Whether two counts are the same number for Snapshot parity: Snapshot stores some numbers rounded
* to 16 significant digits, one unit in the last place away from the double its own sum gives.
*/
const isSameNumber = (a, b) => Math.abs(a - b) <= Math.abs(b) * 1e-15;

//#endregion
//#region src/tally/tally-proposal.ts
function isSingleChoice(choice, choicesCount) {
	return typeof choice === "number" && Number.isInteger(choice) && choice >= 1 && choice <= choicesCount;
}
function isWeights(choice, choicesCount) {
	if (typeof choice !== "object" || choice === null || Array.isArray(choice)) return false;
	const entries = Object.entries(choice);
	return entries.every(([key, weight]) => isSingleChoice(Number(key), choicesCount) && typeof weight === "number" && weight >= 0) && entries.some(([, weight]) => weight > 0);
}
/**
* Whether `choice` is a valid vote for a proposal with `choicesCount` choices, under Snapshot's
* rules: a 1-based choice number for single choice and basic, a map of choice number to a
* non-negative weight (at least one above zero) for weighted.
*/
function validateChoice(system, choice, choicesCount) {
	return system === "weighted" ? isWeights(choice, choicesCount) : isSingleChoice(choice, choicesCount);
}
/**
* Whether `candidate` replaces `kept` as a voter's ballot: the later signed timestamp wins, and in
* the same second the greater id, as Snapshot's sequencer decides.
*/
function isLaterBallot(candidate, kept) {
	return candidate.signedTimestamp > kept.signedTimestamp || candidate.signedTimestamp === kept.signedTimestamp && candidate.id.localeCompare(kept.id) > 0;
}
/**
* The ballot each voter cast last, by `isLaterBallot`. Voters are matched whatever the case of their
* address; the result keeps the order of each voter's first ballot, and the ballots themselves.
*/
function latestBallotPerVoter(ballots) {
	const latest = /* @__PURE__ */ new Map();
	for (const ballot of ballots) {
		const voter = ballot.voter.toLowerCase();
		const kept = latest.get(voter);
		if (!kept || isLaterBallot(ballot, kept)) latest.set(voter, ballot);
	}
	return [...latest.values()];
}
/** Snapshot's `percentageOfTotal`, kept operation for operation so the floats match its scores. */
function percentageOfTotal(value, total) {
	const percent = value / total * 100;
	return Number.isNaN(percent) ? 0 : percent;
}
const sum = (values) => values.reduce((a, b) => a + b, 0);
/** Each score adds its ballots from 0 in ballot order, as Snapshot's filter then reduce does. */
function singleChoiceScores(ballots, choicesCount) {
	const scores = new Array(choicesCount).fill(0);
	for (const { choice, votingPower } of ballots) scores[choice - 1] = (scores[choice - 1] ?? 0) + votingPower;
	return scores;
}
function weightedScores(ballots, choicesCount) {
	const weightTotals = ballots.map(({ choice }) => sum(Object.values(choice)));
	const powers = Array.from({ length: choicesCount }, (_, index) => sum(ballots.map(({ choice, votingPower }, ballotIndex) => {
		return percentageOfTotal(choice[index + 1] ?? NaN, weightTotals[ballotIndex] ?? NaN) / 100 * votingPower;
	})));
	const powersTotal = sum(powers);
	const validTotal = sum(ballots.map(({ votingPower }) => votingPower));
	return powers.map((power) => validTotal / 100 * percentageOfTotal(power, powersTotal));
}
function scoresOf(system, ballots, choicesCount) {
	if (system === "weighted") return weightedScores(ballots.flatMap(({ choice, votingPower }) => isWeights(choice, choicesCount) ? [{
		choice,
		votingPower
	}] : []), choicesCount);
	return singleChoiceScores(ballots.flatMap(({ choice, votingPower }) => isSingleChoice(choice, choicesCount) ? [{
		choice,
		votingPower
	}] : []), choicesCount);
}
/**
* The 1-based choices that hold the top score: several for a tie, none when nothing scored.
*/
function leadingChoices(scores) {
	const best = Math.max(0, ...scores);
	if (best === 0) return [];
	return scores.flatMap((score, index) => score === best ? [index + 1] : []);
}
/** Whether a vote's total reaches its quorum: at or above it, and always with no quorum (0). */
function reachesQuorum(scoresTotal, quorum) {
	return scoresTotal >= quorum;
}
/**
* Counts a proposal the way Snapshot does: only each voter's latest ballot counts, a ballot whose
* choice is invalid adds to the total but to no choice, and weighted scores are scaled back to the
* voting power of the valid ballots.
*
* `leadingChoices` lists every choice with the top score (several for a tie, none when nothing
* scored). `hasQuorum` compares the total with `quorum`, 0 by default.
*/
function tallyProposal({ system, choicesCount, ballots, quorum = 0 }) {
	const counted = latestBallotPerVoter(ballots);
	const scores = scoresOf(system, counted, choicesCount);
	const scoresTotal = sum(counted.map((ballot) => ballot.votingPower));
	return {
		scores,
		scoresTotal,
		votersCount: counted.length,
		leadingChoices: leadingChoices(scores),
		hasQuorum: reachesQuorum(scoresTotal, quorum)
	};
}
/**
* Whether `time`, in Unix seconds, falls in a proposal's voting period: from `start` to `end`, both
* included. Snapshot's sequencer accepts a ballot signed and received in that range, and its hub
* calls the proposal closed only once the time is past `end`.
*/
function isInVotingPeriod(time, { start, end }) {
	return start <= time && time <= end;
}

//#endregion
//#region src/acceptance/message-limits.ts
const { signedTimestampWindow, limits } = VOTES_CONFIG;
const encoder = new TextEncoder();
/** Code points, as Snapshot's JSON schema counts them: an emoji is one character. */
const isLongerThan = (text, limit) => [...text].length > limit;
/** The size the votes hold a signed message to: the UTF-8 bytes of its JSON. */
const messageByteSize = (message) => encoder.encode(JSON.stringify(message)).length;
const isTooLarge = (message) => messageByteSize(message) > limits.messageBytes;
const isOutsideSignedWindow = (timestamp, receivedAt) => timestamp < receivedAt - signedTimestampWindow.pastSeconds || timestamp > receivedAt + signedTimestampWindow.futureSeconds;
function firstBrokenRule(rules, input) {
	return rules.find(([, isBroken]) => isBroken(input))?.[0];
}

//#endregion
//#region src/acceptance/check-ballot-acceptance.ts
const isNotAfterLatest = ({ id, ballot, latestBallot }) => latestBallot !== null && !isLaterBallot({
	id,
	signedTimestamp: ballot.timestamp
}, latestBallot);
/**
* The store keeps one ballot per voter and signed second, so a revote in the same second is refused
* even when its id is greater, the case Snapshot would let win.
*/
const isSameSecondRevote = ({ ballot, latestBallot }) => latestBallot?.signedTimestamp === ballot.timestamp;
const BALLOT_RULES = [
	["not-a-parallel-proposal", ({ proposal }) => proposal.source !== "parallel"],
	["proposal-canceled", ({ proposal }) => proposal.isCanceled],
	["timestamp-out-of-window", ({ ballot, receivedAt }) => isOutsideSignedWindow(ballot.timestamp, receivedAt)],
	["signed-outside-voting-period", ({ ballot, proposal }) => !isInVotingPeriod(ballot.timestamp, proposal)],
	["received-outside-voting-period", ({ receivedAt, proposal }) => !isInVotingPeriod(receivedAt, proposal)],
	["older-than-latest-ballot", isNotAfterLatest],
	["same-second-ballot", isSameSecondRevote],
	["invalid-choice", ({ ballot, proposal }) => !validateChoice(proposal.votingSystem, ballot.choice, proposal.choicesCount)],
	["reason-too-long", ({ ballot }) => isLongerThan(ballot.reason, VOTES_CONFIG.limits.reasonLength)],
	["message-too-large", ({ ballot }) => isTooLarge(ballot)],
	["no-voting-power", ({ votingPower }) => votingPower !== null && votingPower <= 0]
];
/**
* Whether the api accepts a ballot whose signature it has verified, under the rules of Snapshot's
* sequencer. `id` is the ballot's `voteMessageId`, `latestBallot` the voter's latest accepted ballot
* on the proposal, `votingPower` the voter's at the proposal's reference blocks, `receivedAt` the
* receipt time in Unix seconds. A `votingPower` of `null`, not read yet, skips that rule only, so
* every rule that needs no chain read can run first.
*
* `existingReceipt` is the receipt of a ballot already accepted with the same id: it is accepted
* again with that receipt, so a client that retries gets the same answer.
*/
function checkBallotAcceptance(input) {
	if (input.existingReceipt !== null) return {
		ok: true,
		existingReceipt: input.existingReceipt
	};
	const { proposal } = input;
	if (!proposal) return {
		ok: false,
		reason: "unknown-proposal"
	};
	const reason = firstBrokenRule(BALLOT_RULES, {
		...input,
		proposal
	});
	return reason ? {
		ok: false,
		reason
	} : {
		ok: true,
		existingReceipt: null
	};
}

//#endregion
//#region src/receipts/vote-receipt.ts
/**
* The text the api signs as the receipt of a message: its id (`voteMessageId`) and the time the api
* received it, in Unix seconds.
*/
function receiptText({ id, receivedAt }) {
	return `Parallel Votes receipt\nMessage: ${id}\nReceived at: ${receivedAt}`;
}
/**
* Whether `signature` is the receipt `signer` gave for `receipt`. The signer is the address the api
* publishes for its receipt key. A malformed signature is `false`, never a throw.
*/
async function verifyReceipt({ receipt, signature, signer }) {
	try {
		return await verifyMessage({
			address: signer,
			message: receiptText(receipt),
			signature
		});
	} catch {
		return false;
	}
}

//#endregion
//#region src/voting-power/block-index.ts
/** The closest known blocks on each side of where `isAfter` turns true, below the head. */
function closestKnown(known, top, isAfter) {
	let low;
	let high = top;
	for (const block of known) if (!isAfter(block)) {
		if (!low || block.number > low.number) low = block;
	} else if (block.number < high.number) high = block;
	return {
		low,
		high
	};
}
/**
* A guess by the bracket's pace that failed to halve it this many times in a row is followed by a
* halving: at most three reads per halving, whatever the chain's pace.
*/
const SLOW_GUESSES_BEFORE_HALVING = 2;
/** A guess by the bracket's pace, or its middle after slow guesses; it stays strictly inside. */
function nextGuess({ low, high }, timestamp, slowGuesses) {
	const span = high.timestamp - low.timestamp;
	const guess = slowGuesses < SLOW_GUESSES_BEFORE_HALVING && span > 0n ? low.number + (timestamp - low.timestamp) * (high.number - low.number) / span : (low.number + high.number) / 2n;
	if (guess <= low.number) return low.number + 1n;
	if (guess >= high.number) return high.number - 1n;
	return guess;
}
/** Reads blocks inside the bracket until `low` and `high` are neighbors. */
async function narrow(bracket, isAfter, timestamp, read) {
	let { low, high } = bracket;
	let slowGuesses = 0;
	while (high.number - low.number > 1n) {
		const size = high.number - low.number;
		const middle = await read(nextGuess({
			low,
			high
		}, timestamp, slowGuesses));
		if (isAfter(middle)) high = middle;
		else low = middle;
		slowGuesses = 2n * (high.number - low.number) > size ? slowGuesses + 1 : 0;
	}
	return {
		low,
		high
	};
}
async function readBlock(client, blockNumber) {
	const block = await client.getBlock(blockNumber === void 0 ? void 0 : { blockNumber });
	return {
		number: block.number,
		timestamp: block.timestamp
	};
}
const outOfChain = (only, timestamp) => /* @__PURE__ */ new Error(only.number === 0n ? `Time ${timestamp} is before the first block` : `Time ${timestamp} is not past yet on this chain`);
/**
* Finds a chain's blocks by time, remembering every block it reads: a search starts between the
* closest known blocks, not from the genesis, and guesses by the chain's pace, halving when the
* guesses stop halving the range, which stays bounded when the pace changes. A recount over many proposals reads few
* blocks.
*/
function createBlockIndex(client) {
	const known = /* @__PURE__ */ new Map();
	let head;
	const remember = (block) => {
		known.set(block.number, block);
	};
	const read = async (blockNumber) => {
		const cached = blockNumber === void 0 ? null : known.get(blockNumber);
		if (cached) return cached;
		const block = await readBlock(client, blockNumber);
		remember(block);
		return block;
	};
	const headBlock = () => {
		head ??= read();
		return head;
	};
	/** The genesis is read only when no known block is before the time. */
	async function bracket(isAfter) {
		const top = await headBlock();
		if (!isAfter(top)) return { only: top };
		const { low, high } = closestKnown(known.values(), top, isAfter);
		const floor = low ?? await read(0n);
		if (isAfter(floor)) return { only: floor };
		return {
			low: floor,
			high
		};
	}
	/** The first block for which `isAfter` holds, and the last one before it. */
	async function search(isAfter, timestamp) {
		const found = await bracket(isAfter);
		if ("only" in found) return found;
		return narrow(found, isAfter, timestamp, read);
	}
	return {
		remember,
		blockAt: (blockNumber) => read(blockNumber),
		lastAtOrBefore: async (timestamp) => {
			const found = await search((block) => block.timestamp > timestamp, timestamp);
			if ("only" in found) throw outOfChain(found.only, timestamp);
			return found.low;
		},
		firstAtOrAfter: async (timestamp) => {
			const found = await search((block) => block.timestamp >= timestamp, timestamp);
			return "only" in found ? found.only : found.high;
		}
	};
}

//#endregion
//#region src/recount/delegate-registry.ts
/**
* Snapshot's DelegateRegistry: the delegations the Mimo era's `delegation` strategy reads. Same
* address on Ethereum, Polygon and Fantom; nothing is logged before its deployment block.
*/
const DELEGATE_REGISTRY = "0x469788fE6E9E9681C6ebF3bF78e7Fd26Fc015446";
const DELEGATE_REGISTRY_DEPLOYED_AT = {
	1: 11225329n,
	137: 19170003n,
	250: 30509689n
};
const SET_DELEGATE = parseAbiItem("event SetDelegate(address indexed delegator, bytes32 indexed id, address indexed delegate)");
const CLEAR_DELEGATE = parseAbiItem("event ClearDelegate(address indexed delegator, bytes32 indexed id, address indexed delegate)");
/** Up to this many delegates in one log query's topic filter. */
const DELEGATES_PER_QUERY = 100;
/** A node that refuses a range is asked again with half of it, down to this many blocks. */
const SMALLEST_LOG_RANGE = 1000n;
/**
* The DelegateRegistry ids Snapshot's delegation reads for a space, as bytes32: the global id, the
* space and, for an ENS name, the name without `.eth`.
*/
function spaceIdsOf(space) {
	const spaces = ["", space];
	if (space.includes(".eth")) spaces.push(space.replace(".eth", ""));
	return spaces.map((name) => toHex(name, { size: 32 }));
}
/**
* The delegations in force at `block`, as Snapshot's delegation subgraph serves them: the latest
* `SetDelegate` of each delegator per id, unless a `ClearDelegate` followed it.
*/
function delegationsAt(events, block, spaceIds) {
	const ids = new Set(spaceIds.map((id) => id.toLowerCase()));
	const ordered = events.filter((event) => event.blockNumber <= block && ids.has(event.space.toLowerCase())).sort((a, b) => a.blockNumber === b.blockNumber ? a.logIndex - b.logIndex : a.blockNumber < b.blockNumber ? -1 : 1);
	const current = /* @__PURE__ */ new Map();
	for (const event of ordered) {
		const delegation = {
			delegator: event.delegator.toLowerCase(),
			space: event.space.toLowerCase(),
			delegate: event.delegate.toLowerCase()
		};
		const key = `${delegation.delegator}-${delegation.space}`;
		if (event.kind === "set") current.set(key, delegation);
		else current.delete(key);
	}
	return [...current.values()];
}
/**
* The addresses whose balance Snapshot's `delegation` strategy adds to `voter`. Snapshot reads one
* voter at a time, so a delegation to the voter counts in every id of the space, even when the
* delegator chose someone else for the space itself.
*/
function delegatorsOf(voter, delegations) {
	const address = voter.toLowerCase();
	return [...new Set(delegations.filter(({ delegate, delegator }) => delegate === address && delegator !== address).map(({ delegator }) => delegator))];
}
/**
* Reads logs from `from` to `to` in ranges a node accepts: the whole span the first time, half of a
* range after a refusal, twice as much after an answer while that stays below the smallest range
* refused. `ranges` keeps what the node taught, so the next read starts from the range it answers
* instead of being refused again.
*
* @throws when even the smallest range is refused.
*/
async function logsInRanges(read, from, to, ranges) {
	const logs = [];
	let size = ranges.largest > 0n ? ranges.largest : to - from + 1n;
	let start = from;
	while (start <= to) {
		const end = start + size - 1n < to ? start + size - 1n : to;
		try {
			logs.push(...await read(start, end));
		} catch (error) {
			if (size <= SMALLEST_LOG_RANGE) throw error;
			size = afterRefusal(ranges, size);
			continue;
		}
		if (end - start + 1n === size) learnAnswered(ranges, size);
		start = end + 1n;
		if (ranges.refused === void 0 || size * 2n < ranges.refused) size *= 2n;
	}
	return logs;
}
function learnAnswered(ranges, size) {
	if (size > ranges.largest) ranges.largest = size;
}
/** Returns the range to ask next: half of the one refused. */
function afterRefusal(ranges, size) {
	if (ranges.refused === void 0 || size < ranges.refused) ranges.refused = size;
	const half = size / 2n;
	if (ranges.largest >= ranges.refused) ranges.largest = half;
	return half;
}
const asEvent = (kind) => (log) => ({
	kind,
	delegator: log.args.delegator.toLowerCase(),
	space: log.args.id.toLowerCase(),
	delegate: log.args.delegate.toLowerCase(),
	blockNumber: log.blockNumber,
	logIndex: log.logIndex
});
/**
* Reads Snapshot's DelegateRegistry on one chain, each log once: the events of a space's ids up to
* the head, and the global events naming a voter as delegate, a hundred voters per query. Events of
* the global id are not read for everyone: the registry serves every Snapshot space.
*
* Filtering the global id on the delegate still sees a delegator move away from a voter: the
* registry logs a `ClearDelegate` naming the previous delegate before each new `SetDelegate`.
*/
function delegateRegistryReader(client, chainId) {
	const deployedAt = DELEGATE_REGISTRY_DEPLOYED_AT[chainId] ?? 0n;
	const ranges = { largest: 0n };
	let head;
	const bySpace = /* @__PURE__ */ new Map();
	const byDelegate = /* @__PURE__ */ new Map();
	const expected = /* @__PURE__ */ new Set();
	const headBlock = () => {
		head ??= client.getBlockNumber();
		return head;
	};
	async function eventsOf(args) {
		const to = await headBlock();
		const read = (event) => logsInRanges((fromBlock, toBlock) => client.getLogs({
			address: DELEGATE_REGISTRY,
			event,
			args,
			fromBlock,
			toBlock,
			strict: true
		}), deployedAt, to, ranges);
		const [set, cleared] = await Promise.all([read(SET_DELEGATE), read(CLEAR_DELEGATE)]);
		return [...set.map(asEvent("set")), ...cleared.map(asEvent("clear"))];
	}
	function spaceEvents(space) {
		const [, ...ids] = spaceIdsOf(space);
		const pending = bySpace.get(space) ?? eventsOf({ id: ids });
		bySpace.set(space, pending);
		return pending;
	}
	function globalEvents(voters) {
		const [global] = spaceIdsOf("");
		const unread = [...new Set([...voters, ...expected].map((voter) => voter.toLowerCase()))].filter((voter) => !byDelegate.has(voter));
		expected.clear();
		for (let index = 0; index < unread.length; index += DELEGATES_PER_QUERY) {
			const batch = unread.slice(index, index + DELEGATES_PER_QUERY);
			const pending = eventsOf({
				id: global,
				delegate: batch
			});
			for (const voter of batch) byDelegate.set(voter, pending);
		}
		return Promise.all(voters.map((voter) => byDelegate.get(voter.toLowerCase()) ?? []));
	}
	return {
		expectVoters: (voters) => {
			for (const voter of voters) expected.add(voter.toLowerCase());
		},
		delegationsAt: async ({ space, voters, block }) => {
			const [ofSpace, global] = await Promise.all([spaceEvents(space), globalEvents(voters)]);
			return delegationsAt([.../* @__PURE__ */ new Set([...ofSpace, ...global.flat()])], block, spaceIdsOf(space));
		}
	};
}

//#endregion
//#region src/recount/recount-cache.ts
function createRecountCache() {
	const indexes = /* @__PURE__ */ new Map();
	const registries = /* @__PURE__ */ new Map();
	const expected = /* @__PURE__ */ new Set();
	return {
		blockIndexOf: (chainId, client) => {
			const index = indexes.get(chainId) ?? createBlockIndex(client);
			indexes.set(chainId, index);
			return index;
		},
		registryOf: (chainId, client) => {
			const known = registries.get(chainId);
			if (known) return known;
			const reader = delegateRegistryReader(client, chainId);
			reader.expectVoters([...expected]);
			registries.set(chainId, reader);
			return reader;
		},
		expectVoters: (voters) => {
			for (const voter of voters) expected.add(voter);
			for (const reader of registries.values()) reader.expectVoters(voters);
		}
	};
}

//#endregion
//#region src/signatures/envelope-state.ts
/**
* Whether a message's signed envelope can be checked: `stored`, `pending` while it is still to
* fetch, or `lost` when no copy of it is left. A stored status whose message or signature is gone
* counts as lost; a caller that does not hold them is judged on the status alone.
*/
function envelopeStateOf({ envelopeStatus, signedMessage, signature }) {
	if (envelopeStatus === "pending") return "pending";
	if (envelopeStatus === "missing" || signedMessage === null || signature === null) return "lost";
	return "stored";
}

//#endregion
//#region src/messages/redacted-message-id.ts
/** What EIP-712 signs for a string: the keccak256 of its UTF-8 bytes. */
function textHash(text) {
	return keccak256(toHex(text));
}
/**
* A field as EIP-712 encodes it: a string is its hash and an array of strings the hash of their
* hashes, so a redaction gives the same bytes as the text it stands for.
*/
function encodedField({ type }, value, redacted) {
	if (type === "string") return {
		type: "bytes32",
		value: typeof redacted === "string" ? redacted : textHash(String(value))
	};
	if (type === "string[]") {
		const hashes = Array.isArray(redacted) ? redacted : value.map(textHash);
		return {
			type: "bytes32",
			value: keccak256(concat([...hashes]))
		};
	}
	return {
		type,
		value
	};
}
/**
* The id of a proposal or a ballot, its EIP-712 digest, rebuilt with the hash of each text a
* moderator removed in place of the text: the same id as before the removal, so the signature still
* verifies and every field left binds as it did. Without redactions it is `voteMessageId`.
* Proposals and ballots have no nested struct, which this encoder relies on.
*/
function redactedMessageId(typedData, redactions) {
	const fields = typedData.primaryType === "Proposal" ? typedData.types.Proposal : typedData.types.Ballot;
	const message = typedData.message;
	const removed = redactions ?? {};
	const typeHash = textHash(`${typedData.primaryType}(${fields.map(({ name, type }) => `${type} ${name}`).join(",")})`);
	const encoded = fields.map((field) => encodedField(field, message[field.name], removed[field.name]));
	const structHash = keccak256(encodeAbiParameters([{ type: "bytes32" }, ...encoded.map(({ type }) => ({ type }))], [typeHash, ...encoded.map(({ value }) => value)]));
	return keccak256(concat([
		"0x1901",
		domainSeparator({ domain: typedData.domain }),
		structHash
	]));
}

//#endregion
//#region src/messages/vote-messages.types.ts
const VOTE_ENVIRONMENTS = [
	"production",
	"preview",
	"development"
];
/** Timestamps fit in uint48, which viem types as a number rather than a bigint. */
const PROPOSAL_TYPES = { Proposal: [
	{
		name: "author",
		type: "address"
	},
	{
		name: "timestamp",
		type: "uint48"
	},
	{
		name: "title",
		type: "string"
	},
	{
		name: "body",
		type: "string"
	},
	{
		name: "discussion",
		type: "string"
	},
	{
		name: "votingSystem",
		type: "string"
	},
	{
		name: "choices",
		type: "string[]"
	},
	{
		name: "start",
		type: "uint48"
	},
	{
		name: "end",
		type: "uint48"
	}
] };
/**
* One type for every voting system: the choice is signed as text, a number or a JSON map of weights.
*/
const BALLOT_TYPES = { Ballot: [
	{
		name: "proposal",
		type: "bytes32"
	},
	{
		name: "choice",
		type: "string"
	},
	{
		name: "reason",
		type: "string"
	},
	{
		name: "timestamp",
		type: "uint48"
	},
	{
		name: "voter",
		type: "address"
	}
] };

//#endregion
//#region src/messages/vote-messages.ts
const VOTE_DOMAIN_NAME = "Parallel Votes";
/**
* The EIP-712 domain of the votes in `environment`. A message signed for a preview or a local api
* has another digest and fails verification in production. The domain has no chain id, so a wallet
* never asks to switch network to sign.
*/
function voteDomain(environment) {
	return {
		name: environment === "production" ? VOTE_DOMAIN_NAME : `${VOTE_DOMAIN_NAME} (${environment})`,
		version: "1"
	};
}
/**
* The typed data a proposal author signs, rebuilt from the proposal's fields: anything else the
* client sent is dropped, so what is verified is always this format.
*/
function buildProposalTypedData(domain, proposal) {
	return {
		/** Copied field by field: a domain read from the api's JSON may carry more. */
		domain: {
			name: domain.name,
			version: domain.version
		},
		types: PROPOSAL_TYPES,
		primaryType: "Proposal",
		message: {
			author: proposal.author,
			timestamp: proposal.timestamp,
			title: proposal.title,
			body: proposal.body,
			discussion: proposal.discussion,
			votingSystem: proposal.votingSystem,
			choices: proposal.choices,
			start: proposal.start,
			end: proposal.end
		}
	};
}
/** JSON.stringify writes integer keys in ascending order, so one set of weights has one text. */
const choiceText = (choice) => typeof choice === "number" ? String(choice) : JSON.stringify(choice);
/**
* The typed data a voter signs, rebuilt from the ballot's fields. The choice is signed as text: the
* choice number, or the weights as JSON in choice order.
*/
function buildBallotTypedData(domain, ballot) {
	return {
		domain: {
			name: domain.name,
			version: domain.version
		},
		types: BALLOT_TYPES,
		primaryType: "Ballot",
		message: {
			proposal: ballot.proposal,
			choice: choiceText(ballot.choice),
			reason: ballot.reason,
			timestamp: ballot.timestamp,
			voter: ballot.voter
		}
	};
}

//#endregion
//#region src/recount/parallel-envelopes.ts
const KNOWN_DOMAINS = VOTE_ENVIRONMENTS.map(voteDomain);
const envelopeSchema = z.object({
	domain: z.object({
		name: z.string(),
		version: z.string()
	}),
	message: z.object({ timestamp: z.number() }).optional()
});
function readEnvelope(signedMessage) {
	const envelope = envelopeSchema.safeParse(signedMessage);
	if (!envelope.success) return null;
	const domain = KNOWN_DOMAINS.find((known) => sameJson(known, envelope.data.domain));
	return domain ? {
		domain,
		timestamp: envelope.data.message?.timestamp
	} : null;
}
const UNREADABLE = {
	content: { problem: "unknown-format" },
	domain: null
};
/**
* The id is the digest of the fields: rebuilt from the archive, a field changed after signing
* gives another id.
*/
const ofId = (id, digest) => digest.toLowerCase() === id.toLowerCase() ? { hash: digest } : { problem: "id-mismatch" };
/**
* What the author of a proposal of ours signed, rebuilt from the archived fields with
* `buildProposalTypedData` under the domain of its envelope, and the hashes of the texts a moderator
* removed in their place; only the signing time comes from the envelope, since the archive does not
* carry it otherwise. `domain` is that domain, which its ballots must share.
*/
function parallelProposalContent(proposal) {
	const envelope = readEnvelope(proposal.signedMessage);
	if (!envelope || envelope.timestamp === void 0) return UNREADABLE;
	/**
	* The choices' hashes stand for the signed choices: the tally counts the archived ones, so both
	* must be as many.
	*/
	const { redactions } = proposal;
	if (redactions && redactions.choices.length !== proposal.choices.length) return {
		content: { problem: "content-mismatch" },
		domain: envelope.domain
	};
	const typedData = buildProposalTypedData(envelope.domain, {
		author: proposal.author,
		timestamp: envelope.timestamp,
		title: proposal.title,
		body: proposal.body,
		discussion: proposal.discussion ?? "",
		votingSystem: proposal.votingSystem,
		choices: proposal.choices,
		start: toUnixSeconds(proposal.start),
		end: toUnixSeconds(proposal.end)
	});
	return {
		content: ofId(proposal.id, redactedMessageId(typedData, proposal.redactions)),
		domain: envelope.domain
	};
}
/**
* What the voter of a ballot of ours signed, rebuilt from the archived fields with
* `buildBallotTypedData`, and the hash of its reason when a moderator removed it. Its envelope must
* carry `domain`, the proposal's, when it is known.
*/
function parallelBallotContent(ballot, proposalId, domain) {
	const envelope = readEnvelope(ballot.signedMessage);
	if (!envelope) return { problem: "unknown-format" };
	const choice = ballotChoiceSchema.safeParse(ballot.choice);
	if (domain && !sameJson(envelope.domain, domain) || !isHash(proposalId) || !choice.success) return { problem: "content-mismatch" };
	const typedData = buildBallotTypedData(envelope.domain, {
		proposal: proposalId,
		choice: choice.data,
		reason: ballot.reason,
		timestamp: toUnixSeconds(ballot.signedTimestamp),
		voter: ballot.voter
	});
	return ofId(ballot.id, redactedMessageId(typedData, ballot.redactions));
}

//#endregion
//#region src/voting-power/compute-voting-power.ts
/** The 80PRL/20WETH pool is counted as if it were all PRL, as the Snapshot strategy does. */
const PRL_POOL_EXTRAPOLATION = 1.25;
/**
* Turns raw on-chain readings into each voter's voting power, total and per source.
*
* The arithmetic mirrors the Snapshot strategies operation for operation, in floating point, so a
* result can be compared with Snapshot's own scores to the last digit.
*
* @throws when `inputs` has no reading for a source, a reading of another strategy, or fewer
* values than voters.
*/
function computeVotingPower(sources, inputs) {
	const perSource = sources.map((source) => votingPowerOfSource(source, inputs));
	return inputs.voters.map((voter, index) => {
		const bySource = sources.map((source, sourceIndex) => ({
			sourceId: source.id,
			votingPower: perSource[sourceIndex]?.[index] ?? 0
		}));
		return {
			voter,
			total: bySource.reduce((sum, share) => sum + share.votingPower, 0),
			bySource
		};
	});
}
function votingPowerOfSource(source, inputs) {
	const values = convertReading(source, inputs.bySource[source.id]);
	if (values.length !== inputs.voters.length) throw new Error(`Source ${source.id} has ${values.length} readings for ${inputs.voters.length} voters`);
	return values;
}
function convertReading(source, reading) {
	if (source.strategy === "erc20-votes" && reading?.strategy === "erc20-votes") return reading.votes.map((votes) => toNumber(votes, source.token.decimals));
	if (source.strategy === "prl-in-sprl2-balance" && reading?.strategy === "prl-in-sprl2-balance") return prlInSprl2VotingPower(source, reading);
	throw new Error(`No ${source.strategy} reading for source ${source.id}`);
}
function prlInSprl2VotingPower(source, { bptVotes, prlPerBpt }) {
	const prlForOneBpt = toNumber(prlPerBpt, source.prl.decimals) * PRL_POOL_EXTRAPOLATION;
	return bptVotes.map((votes) => prlForOneBpt * toNumber(votes, source.sPRL2.decimals) * source.multiplier);
}
function toNumber(value, decimals) {
	return Number.parseFloat(formatUnits(value, decimals));
}

//#endregion
//#region src/voting-power/find-block-at-timestamp.ts
/**
* Finds the last block mined at or before `timestamp`: the block whose state a vote reads.
*
* Snapshot reads the other chains of a space at the block of the same second, and Ethereum and Base
* both mine on odd seconds, so on those two chains this is the block mined at exactly that second.
*
* @throws when `timestamp` is before the first block, or not strictly before the head: votes read at
* the head can still change within its second.
*/
function findBlockAtTimestamp(client, timestamp) {
	return createBlockIndex(client).lastAtOrBefore(timestamp);
}

//#endregion
//#region src/voting-power/multicall-batch.ts
/**
* viem splits a multicall into requests of 1,024 bytes of calldata by default: 28 `balanceOf`, 15
* `getPastVotes`. A recount reads hundreds of holders at once; 32 KiB keeps each request near a
* thousand reads, a few million gas, well under the `eth_call` caps of public nodes.
*/
const MULTICALL_BATCH_BYTES = 32768;

//#endregion
//#region src/voting-power/read-voting-power-inputs.ts
const VOTES_ABI = parseAbi(["function getPastVotes(address account, uint256 timepoint) view returns (uint256)"]);
/**
* A Balancer v3 Vault (Balancer's own, or FrontierFi's) keeps answering a pool's balances and BPT
* supply once the pool is paused, when the router's queries revert with `PoolPaused(address)`.
*/
const BALANCER_VAULT_ABI = parseAbi(["function getPoolTokenInfo(address pool) view returns (address[] tokens, (uint8 tokenType, address rateProvider, bool paysYieldFees)[] tokenInfo, uint256[] balancesRaw, uint256[] lastBalancesLiveScaled18)", "function totalSupply(address token) view returns (uint256)"]);
/** Some voting power sources could not be read: their ids, in the order they were asked. */
var UnreadableVotingPowerSourcesError = class extends Error {
	sourceIds;
	constructor(failures) {
		super(`Voting power sources unreadable: ${failures.map(({ sourceId, cause }) => `${sourceId} (${messageOf(cause)})`).join(", ")}`);
		this.name = "UnreadableVotingPowerSourcesError";
		this.sourceIds = failures.map(({ sourceId }) => sourceId);
	}
};
const messageOf = (cause) => cause instanceof Error ? cause.message : String(cause);
/** Each chain's block at `timestamp` is searched once, whatever the number of its sources. */
function blockFinder(params) {
	const blocks = /* @__PURE__ */ new Map();
	const blockOf = (client, chainId) => {
		const known = params.blocks?.[chainId];
		const pending = blocks.get(chainId) ?? (known ? Promise.resolve(known) : findBlockAtTimestamp(client, params.timestamp));
		blocks.set(chainId, pending);
		return pending;
	};
	const settledBlocks = async () => Object.fromEntries((await Promise.allSettled([...blocks].map(async ([chainId, block]) => [chainId, await block]))).flatMap((outcome) => outcome.status === "fulfilled" ? [outcome.value] : []));
	return {
		blockOf,
		settledBlocks
	};
}
function splitBySource(sources, outcomes) {
	const bySource = {};
	const failures = [];
	sources.forEach((source, index) => {
		const outcome = outcomes[index];
		if (outcome?.status === "fulfilled") bySource[source.id] = outcome.value;
		else failures.push({
			sourceId: source.id,
			cause: outcome?.reason
		});
	});
	return {
		bySource,
		failures
	};
}
/**
* Reads each source on its own, so one that cannot be read leaves the others readable: the
* readings of those that answered, the reference block of each chain that answered, and the
* failures.
*/
async function readEachSource(params) {
	const { blockOf, settledBlocks } = blockFinder(params);
	const outcomes = await Promise.allSettled(params.sources.map(async (source) => {
		const client = clientOf$1(params, source.chainId);
		return readSource(client, source, await blockOf(client, source.chainId), params);
	}));
	return {
		voters: [...params.voters],
		referenceBlocks: await settledBlocks(),
		...splitBySource(params.sources, outcomes)
	};
}
/**
* Reads, for each source, what the voters' voting power is made of at `timestamp`.
*
* Each chain is read at its last block at or before `timestamp`. Votes come from `getPastVotes` at
* that block's time, which every sPRL contract answers from its checkpoints at the head, so no
* archive node is needed for them. The Balancer query for PRL in sPRL2 runs at that block and does
* need a client that serves historical state.
*
* A chain in `blocks` is read at that block instead: a proposal's reference blocks are frozen, so
* they are not searched again for every voter. Likewise `prlPerBptCache`, when given, answers the
* PRL for one BPT of each pool at its block, and runs the Vault read only when it does not hold it.
*
* @throws {UnreadableVotingPowerSourcesError} naming every source that could not be read: its chain
* has no client, its pool does not hold PRL, a voter's votes do not read, or `timestamp` is not past
* yet on its chain (see {@link findBlockAtTimestamp}). A voting power is never counted partially.
*/
async function readVotingPowerInputs(params) {
	const { failures, ...inputs } = await readEachSource(params);
	if (failures.length > 0) throw new UnreadableVotingPowerSourcesError(failures);
	return inputs;
}
function clientOf$1(params, chainId) {
	const client = params.clients[chainId];
	if (!client) throw new Error(`No client for chain ${chainId}`);
	return client;
}
/** Without a cache, the PRL for one BPT is read from the Vault every time. */
const readThrough = (_source, _block, read) => read();
async function readSource(client, source, block, { voters, prlPerBptCache = readThrough }) {
	if (source.strategy === "erc20-votes") return {
		strategy: "erc20-votes",
		votes: await pastVotes(client, source.token.address, voters, block)
	};
	const [bptVotes, prlPerBpt] = await Promise.all([pastVotes(client, source.sPRL2.address, voters, block), prlPerBptCache(source, block, () => prlForOneBpt(client, source, block))]);
	return {
		strategy: "prl-in-sprl2-balance",
		bptVotes,
		prlPerBpt
	};
}
async function pastVotes(client, token, voters, block) {
	return client.multicall({
		contracts: voters.map((voter) => ({
			address: token,
			abi: VOTES_ABI,
			functionName: "getPastVotes",
			args: [voter, block.timestamp]
		})),
		allowFailure: false,
		batchSize: MULTICALL_BATCH_BYTES
	});
}
/**
* The PRL one BPT of the pool gives back, read from the Vault its source names: the pool's raw PRL
* balance times one BPT over the BPT supply, rounded down. It is Balancer's proportional exit, as
* `queryRemoveLiquidityProportional` answers it, only for a pool with no hook and standard tokens
* without a rate provider, which the sPRL2V2 and sPRL2V3 pools are; a pool with an exit hook or a
* rate-provider token would need the router again.
*/
async function prlForOneBpt(client, source, block) {
	const pool = {
		address: source.balancerVault,
		abi: BALANCER_VAULT_ABI,
		args: [source.balancerPool],
		blockNumber: block.number
	};
	const [[tokens, , balances], bptSupply] = await Promise.all([client.readContract({
		...pool,
		functionName: "getPoolTokenInfo"
	}), client.readContract({
		...pool,
		functionName: "totalSupply"
	})]);
	const prlIndex = tokens.findIndex((token) => isAddressEqual(token, source.prl.address));
	if (prlIndex === -1) throw new Error(`Pool ${source.balancerPool} does not hold PRL ${source.prl.address}`);
	const prlBalance = balances[prlIndex];
	if (prlBalance === void 0) throw new Error(`Vault ${source.balancerVault} returned no PRL balance at block ${block.number} for pool ${source.balancerPool}`);
	if (bptSupply === 0n) throw new Error(`Pool ${source.balancerPool} has no BPT at block ${block.number}`);
	return prlBalance * 10n ** BigInt(source.sPRL2.decimals) / bptSupply;
}

//#endregion
//#region src/recount/recount-balance-power.ts
/** Multicall3 is used from the block it was deployed at; balances before it are read one by one. */
const CHAINS = Object.fromEntries([
	mainnet,
	polygon,
	fantom,
	base,
	sonic
].map((chain) => [chain.id, chain]));
const SINGLE_READS_AT_ONCE = 5;
const multicallSince = (chainId) => BigInt(CHAINS[chainId]?.contracts?.multicall3?.blockCreated ?? Number.MAX_SAFE_INTEGER);
async function inBatches(items, size, run) {
	const results = [];
	for (let index = 0; index < items.length; index += size) results.push(...await Promise.all(items.slice(index, index + size).map(run)));
	return results;
}
/** The token balances of `holders` at `block`, as Snapshot's `erc20-balance-of` reads them. */
async function balancesAt(client, chainId, token, holders, block) {
	if (holders.length === 0) return /* @__PURE__ */ new Map();
	const calls = holders.map((holder) => ({
		address: token.address,
		abi: erc20Abi,
		functionName: "balanceOf",
		args: [holder]
	}));
	const values = block >= multicallSince(chainId) ? await client.multicall({
		contracts: calls,
		blockNumber: block,
		allowFailure: false,
		batchSize: MULTICALL_BATCH_BYTES
	}) : await inBatches(calls, SINGLE_READS_AT_ONCE, (call) => client.readContract({
		...call,
		blockNumber: block
	}));
	return new Map(holders.map((holder, index) => [holder.toLowerCase(), Number(formatUnits(values[index] ?? 0n, token.decimals))]));
}
async function strategyPower(strategy, voters, block, client, cache) {
	if (strategy.kind === "balance-of") {
		const read = await balancesAt(client, strategy.chainId, strategy.token, voters, block);
		return voters.map((voter) => read.get(voter) ?? 0);
	}
	const delegations = await cache.registryOf(strategy.chainId, client).delegationsAt({
		space: strategy.delegationSpace,
		voters,
		block
	});
	const delegatorsByVoter = voters.map((voter) => delegatorsOf(voter, delegations));
	const holders = [...new Set(delegatorsByVoter.flat())];
	const byToken = await Promise.all(strategy.tokens.map((token) => balancesAt(client, strategy.chainId, token, holders, block)));
	return delegatorsByVoter.map((delegators) => byToken.reduce((sum, read) => sum + delegators.reduce((total, delegator) => total + (read.get(delegator) ?? 0), 0), 0));
}
/**
* Each voter's voting power under the Mimo era's strategies, read from the chains the way Snapshot
* read them: `erc20-balance-of` sums the voter's balance, `delegation` the balances of the addresses
* delegating to the voter in Snapshot's DelegateRegistry. Each chain is read at its block in
* `blocks`. Voters are keyed by their lowercased address.
*
* @throws when a chain cannot be read, or has no client.
*/
async function readBalancePower(params) {
	const voters = [...new Set(params.voters.map((voter) => voter.toLowerCase()))];
	const perStrategy = await Promise.all(params.strategies.map((strategy) => {
		const client = params.clients[strategy.chainId];
		const block = params.blocks[strategy.chainId];
		if (!client || block === void 0) throw new Error(`No client or block for chain ${strategy.chainId}`);
		return strategyPower(strategy, voters, block, client, params.cache);
	}));
	return new Map(voters.map((voter, index) => [voter, perStrategy.reduce((sum, values) => sum + (values[index] ?? 0), 0)]));
}

//#endregion
//#region ../core/src/config/addresses/create-address-map.ts
function createAddressMap(map) {
	return map;
}

//#endregion
//#region ../core/src/config/addresses/parallel-tokens.ts
/**
* The Parallel tokens, apart from the other addresses: the public vote recount bundles this module
* and must carry nothing else.
*/
const PRL_ADDRESS = createAddressMap({
	[mainnet.id]: "0x6c0aeceeDc55c9d55d8B99216a670D85330941c3",
	[base.id]: "0xfD28f108e95f4D41daAE9dbfFf707D677985998E",
	[optimism.id]: "0xfD28f108e95f4D41daAE9dbfFf707D677985998E",
	[arbitrum.id]: "0xfD28f108e95f4D41daAE9dbfFf707D677985998E",
	[sonic.id]: "0xfD28f108e95f4D41daAE9dbfFf707D677985998E",
	[polygon.id]: "0x7790dd69aa10eD3f1271E41CD7222D2a7d2D5948",
	[sepolia.id]: "0xfaD382eE9B8229fb9B05DF9F9391baC5DD81f346",
	[arbitrumSepolia.id]: "0x0F4DE51EF1E7611aD0A9181F2d62B9c8408EFfa2"
});
const SPRL1_ADDRESS = createAddressMap({
	[mainnet.id]: "0xeAd729472f82E5eC2FF4e691d67633077C1B5901",
	[polygon.id]: "0xDB7Be3a50bdf5641757EBEa38e8014E1F0AA9475",
	[base.id]: "0x01fA35fDE0E813e2D6687660a74A313d8D922E48",
	[sonic.id]: "0x7Df74BBB6F82eC1BCB1562a30ef5Bf5c326e2811",
	[sepolia.id]: "0x6c0aeceeDc55c9d55d8B99216a670D85330941c3"
});
const SPRL2V2_ADDRESS = createAddressMap({
	[mainnet.id]: "0xa13BFA24b189271Ac00b148BE565D609AC847A4B",
	[base.id]: "0xB22f5eDbc62adCC093307025B8fdf75a0aa00e24"
});
const SPRL2_ADDRESS = createAddressMap({ [mainnet.id]: "0xe8a2d848fe656e34a6caa35f375b42979e322135" });
const BPT_ADDRESS = createAddressMap({
	[mainnet.id]: "0x1846c6cbe0d433e152fa358e5ff27968e18bce7c",
	[base.id]: "0x19e3e19945e7fd2a7856824c595981c7fe450bb5"
});
const BALANCER_V3_ROUTER_ADDRESS = createAddressMap({
	[mainnet.id]: "0x5C6fb490BDFD3246EB0bB062c168DeCAF4bD9FDd",
	[base.id]: "0x3f170631ed9821Ca51A59D996aB095162438DC10"
});
/** sPRL2V3: sPRL2V2's vault on FrontierFi's 80PRL/20WETH pool, where sPRL2V2 positions migrate. */
const SPRL2V3_ADDRESS = createAddressMap({
	[mainnet.id]: "0x01a39e8cacE754F9609Ce823526f2670cbA53534",
	[base.id]: "0xcbda8d83a5BC4fBf2bf939CaB3Cdb11dB8D31c52"
});
/** The FrontierFi 80PRL/20WETH pool sPRL2V3 stakes into; its BPT is 1:1 with sPRL2V3 shares. */
const SPRL2V3_BPT_ADDRESS = createAddressMap({
	[mainnet.id]: "0xbF596e932c2476165264b211eF8D6f4574a9a1A6",
	[base.id]: "0x4D81A370dDFc086274f7F73738dBf0CAfAa6ee4c"
});
/** Balancer v3's Vault, which holds the sPRL2V2 pools, at one address on every chain. */
const BALANCER_V3_VAULT_ADDRESS = "0xbA1333333333a1BA1108E8412f11850A5C319bA9";
/** FrontierFi's Vault, a Balancer v3 Vault that holds the sPRL2V3 pools, at one address on every chain. */
const FRONTIER_VAULT_ADDRESS = "0xFF00009C1A83Ec25434522ef355b99e9a70000FF";
/** FrontierFi's Router, which sPRL2V3 joins and exits its pool through. */
const FRONTIER_ROUTER_ADDRESS = createAddressMap({
	[mainnet.id]: "0xB3C45499aa0ad2fF5d586E7d473C75d5781c557B",
	[base.id]: "0xB3C45499aa0ad2fF5d586E7d473C75d5781c557B"
});

//#endregion
//#region src/voting-power/parallel-voting-power-sources.ts
const SPRL2_MULTIPLIER = 2.5;
/** An sPRL2 vault and the Balancer v3 pool, router and Vault its shares are 1:1 with. */
const SPRL2_VAULTS = {
	sPRL2V2: {
		sPRL2: SPRL2V2_ADDRESS,
		pool: BPT_ADDRESS,
		router: BALANCER_V3_ROUTER_ADDRESS,
		balancerVault: BALANCER_V3_VAULT_ADDRESS
	},
	sPRL2V3: {
		sPRL2: SPRL2V3_ADDRESS,
		pool: SPRL2V3_BPT_ADDRESS,
		router: FRONTIER_ROUTER_ADDRESS,
		balancerVault: FRONTIER_VAULT_ADDRESS
	}
};
function prlInSprl2(id, chainId, vault) {
	const contracts = SPRL2_VAULTS[vault];
	return {
		id,
		strategy: "prl-in-sprl2-balance",
		chainId,
		prl: {
			address: PRL_ADDRESS[chainId],
			decimals: 18
		},
		sPRL2: {
			address: contracts.sPRL2[chainId],
			decimals: 18
		},
		balancerPool: contracts.pool[chainId],
		balancerRouter: contracts.router[chainId],
		balancerVault: contracts.balancerVault,
		multiplier: SPRL2_MULTIPLIER
	};
}
/**
* The voting power sources of the Snapshot space `parallel-protocol.eth`, in its order: sPRL votes
* on Ethereum and Base, then PRL held through sPRL2V2, boosted, on Ethereum and Base. Proposals
* imported from Snapshot froze these.
*/
const SNAPSHOT_SPACE_SOURCES = [
	{
		id: "sprl-ethereum",
		strategy: "erc20-votes",
		chainId: mainnet.id,
		token: {
			address: SPRL1_ADDRESS[mainnet.id],
			decimals: 18
		}
	},
	{
		id: "sprl-base",
		strategy: "erc20-votes",
		chainId: base.id,
		token: {
			address: SPRL1_ADDRESS[base.id],
			decimals: 18
		}
	},
	prlInSprl2("prl-in-sprl2-ethereum", mainnet.id, "sPRL2V2"),
	prlInSprl2("prl-in-sprl2-base", base.id, "sPRL2V2")
];
/**
* The voting power sources of Parallel governance: the Snapshot space's, then PRL held through
* sPRL2V3, boosted the same way. Both sPRL2 vaults count while holders move from sPRL2V2 to
* sPRL2V3.
*/
const PARALLEL_VOTING_POWER_SOURCES = [
	...SNAPSHOT_SPACE_SOURCES,
	prlInSprl2("prl-in-sprl2v3-ethereum", mainnet.id, "sPRL2V3"),
	prlInSprl2("prl-in-sprl2v3-base", base.id, "sPRL2V3")
];

//#endregion
//#region src/voting-power/voting-power-source-registry.ts
/**
* A source taken out of PARALLEL_VOTING_POWER_SOURCES moves here unchanged (same id, contracts and
* multiplier) and stays forever: proposals that froze it are matched on those values, and keep
* being read and recounted with it.
*/
const RETIRED_VOTING_POWER_SOURCES = [];
/**
* Every voting power source a proposal may have frozen: the default ones a new proposal gets, then
* the retired ones, which older proposals still use.
*/
const VOTING_POWER_SOURCE_REGISTRY = [...PARALLEL_VOTING_POWER_SOURCES, ...RETIRED_VOTING_POWER_SOURCES];

//#endregion
//#region src/voting-power/proposal-sources.ts
/**
* What decides a source's voting power, as one string: the strategy, the chain, then its contracts
* and multiplier. An sPRL2 source stored without a Vault (Snapshot's strategies among them) reads
* its pool through Balancer's.
*/
const fingerprint = (...parts) => parts.join("|").toLowerCase();
const address$1 = z.object({ address: z.string() });
/** An imported proposal stores Snapshot strategies; one of ours stores the sources themselves. */
const storedSourceSchema = z.union([
	z.object({
		name: z.literal("erc20-votes"),
		network: z.string(),
		params: address$1
	}).transform(({ name, network, params }) => fingerprint(name, Number(network), params.address)),
	z.object({
		name: z.literal("prl-in-sprl2-balance"),
		network: z.string(),
		params: z.object({
			PRL: address$1,
			sPRL2: address$1,
			balancerV3: z.object({
				bpt: z.string(),
				router: z.string()
			}),
			multiplier: z.number()
		})
	}).transform(({ name, network, params }) => fingerprint(name, Number(network), params.PRL.address, params.sPRL2.address, params.balancerV3.bpt, params.balancerV3.router, BALANCER_V3_VAULT_ADDRESS, params.multiplier)),
	z.object({
		strategy: z.literal("erc20-votes"),
		chainId: z.number(),
		token: address$1
	}).transform(({ strategy, chainId, token }) => fingerprint(strategy, chainId, token.address)),
	z.object({
		strategy: z.literal("prl-in-sprl2-balance"),
		chainId: z.number(),
		prl: address$1,
		sPRL2: address$1,
		balancerPool: z.string(),
		balancerRouter: z.string(),
		balancerVault: z.string().default(BALANCER_V3_VAULT_ADDRESS),
		multiplier: z.number()
	}).transform((source) => fingerprint(source.strategy, source.chainId, source.prl.address, source.sPRL2.address, source.balancerPool, source.balancerRouter, source.balancerVault, source.multiplier))
]);
const storedSourcesSchema = z.array(storedSourceSchema);
const SOURCE_OF_FINGERPRINT = new Map(VOTING_POWER_SOURCE_REGISTRY.map((source) => [storedSourceSchema.parse(source), source]));
/**
* The voting power sources a proposal froze, in its order, written as Snapshot strategies (an
* imported proposal) or as the sources themselves (one of ours). Any combination of the sources of
* {@link VOTING_POWER_SOURCE_REGISTRY} is read, retired ones included, so changing the default set
* never freezes a proposal opened before. `null` for an empty set, a source listed twice or one the
* registry does not know, which `getVotingPower` cannot read.
*/
function proposalSources(strategies) {
	const stored = storedSourcesSchema.safeParse(strategies);
	if (!stored.success || stored.data.length === 0) return null;
	if (new Set(stored.data).size !== stored.data.length) return null;
	const sources = stored.data.map((entry) => SOURCE_OF_FINGERPRINT.get(entry));
	return sources.every((source) => source !== void 0) ? sources : null;
}

//#endregion
//#region src/recount/voting-power-plan.ts
/** Snapshot's own default: a delegation strategy reads the delegations of the proposal's space. */
const SPACE = "parallel-protocol.eth";
/**
* Strategies whose numbers came from a service Snapshot called, not from the chains, and which no
* longer answers: Gnosis Guild's delegation backend (`delegate-api.gnosisguild.org`).
*/
const SERVICE_STRATEGIES = /* @__PURE__ */ new Set(["split-delegation"]);
const token = z.object({
	address: z.string().transform((value) => value),
	decimals: z.coerce.number().int().min(0)
});
const network = z.string().transform(Number);
const sprlSourceSchema = z.union([z.object({
	name: z.literal("erc20-votes"),
	network,
	params: token
}).transform(({ name, network, params }) => ({
	id: `${name}@${network}`,
	strategy: name,
	chainId: network,
	token: params
})), z.object({
	name: z.literal("prl-in-sprl2-balance"),
	network,
	params: z.object({
		PRL: token,
		sPRL2: token,
		balancerV3: z.object({
			bpt: z.string().transform((value) => value),
			router: z.string().transform((value) => value)
		}),
		multiplier: z.number()
	})
}).transform(({ name, network, params }) => ({
	id: `${name}@${network}`,
	strategy: name,
	chainId: network,
	prl: params.PRL,
	sPRL2: params.sPRL2,
	balancerPool: params.balancerV3.bpt,
	balancerRouter: params.balancerV3.router,
	balancerVault: BALANCER_V3_VAULT_ADDRESS,
	multiplier: params.multiplier
}))]);
const balanceStrategySchema = z.union([z.object({
	name: z.literal("erc20-balance-of"),
	network,
	params: token
}).transform(({ network, params }) => ({
	kind: "balance-of",
	chainId: network,
	token: params
})), z.object({
	name: z.literal("delegation"),
	network,
	params: z.object({
		strategies: z.array(z.object({
			name: z.literal("erc20-balance-of"),
			params: token
		})).min(1),
		delegationSpace: z.string().min(1).optional()
	})
}).transform(({ network, params }) => ({
	kind: "delegation",
	chainId: network,
	tokens: params.strategies.map(({ params }) => params),
	delegationSpace: params.delegationSpace ?? SPACE
}))]);
/** Ours store the sources themselves, imported ones Snapshot strategies, which carry a name. */
const named = z.array(z.object({ name: z.string().optional() }).loose()).min(1);
/**
* How a proposal's voting power can be read again from the chains, from the strategies it froze:
* the Parallel sources, or the same two sPRL strategies over earlier contracts; the Mimo era's token
* balances and Snapshot delegations; a strategy whose numbers came from a service that no longer
* answers; or none it knows.
*/
function votingPowerPlanOf(strategies) {
	const parallel = proposalSources(strategies);
	if (parallel) return {
		kind: "sources",
		sources: parallel
	};
	const listed = named.safeParse(strategies);
	if (!listed.success) return { kind: "unsupported" };
	const services = listed.data.flatMap(({ name }) => name && SERVICE_STRATEGIES.has(name) ? [name] : []);
	if (services.length > 0) return {
		kind: "needs-service",
		strategies: [...new Set(services)]
	};
	const sprl = z.array(sprlSourceSchema).safeParse(strategies);
	if (sprl.success) return {
		kind: "sources",
		sources: sprl.data
	};
	const balances = z.array(balanceStrategySchema).safeParse(strategies);
	if (balances.success) return {
		kind: "balances",
		strategies: balances.data
	};
	return { kind: "unsupported" };
}

//#endregion
//#region src/recount/recount-voting-power.ts
const clientsById = (clients) => Object.fromEntries([
	[mainnet.id, clients.ethereum],
	[base.id, clients.base],
	[polygon.id, clients.polygon],
	[sonic.id, clients.sonic],
	[fantom.id, clients.fantom]
].flatMap(([chainId, client]) => client ? [[chainId, client]] : []));
const notRecomputed = (recount) => ({
	recount,
	byVoter: /* @__PURE__ */ new Map()
});
const votersOf = ({ ballots }) => [...new Set(ballots.map(({ voter }) => voter.toLowerCase()))];
/** The frozen blocks of a proposal, read through each chain's block index, which remembers them. */
async function frozenBlocks(proposal, { clients, cache }) {
	const entries = await Promise.all(Object.entries(proposal.referenceBlocks).flatMap(([id, blockNumber]) => {
		const chainId = Number(id);
		const client = clients[chainId];
		if (!client) return [];
		return [cache.blockIndexOf(chainId, client).blockAt(BigInt(blockNumber)).then((block) => [chainId, block])];
	}));
	return Object.fromEntries(entries);
}
/**
* The blocks of the chains that froze none, each found once per chain and time by its block index.
*/
async function withBlocksOf(chainIds, known, { clients, cache }, find) {
	const blocks = { ...known };
	for (const chainId of chainIds) {
		const client = clients[chainId];
		if (blocks[chainId] || !client) continue;
		blocks[chainId] = await find(cache.blockIndexOf(chainId, client));
	}
	return blocks;
}
const blockNumbers = (blocks) => Object.fromEntries(Object.entries(blocks).map(([chainId, block]) => [chainId, block.number]));
/**
* Parallel sources and the earlier sPRL ones: each chain without a frozen block is read at its last
* block at or before the reference time.
*/
async function recountSources(archive, sources, reading) {
	const { proposal } = archive;
	const frozen = await frozenBlocks(proposal, reading);
	const timestamp = proposal.referenceTimestamp ? BigInt(toUnixSeconds(proposal.referenceTimestamp)) : frozen[mainnet.id]?.timestamp;
	if (timestamp === void 0) return notRecomputed({
		status: "not-recomputed",
		reason: "no-reference-block"
	});
	const blocks = await withBlocksOf(sources.map(({ chainId }) => chainId), frozen, reading, (index) => index.lastAtOrBefore(timestamp));
	const inputs = await readVotingPowerInputs({
		clients: reading.clients,
		sources,
		timestamp,
		voters: votersOf(archive),
		blocks
	});
	const powers = computeVotingPower(sources, inputs);
	return {
		recount: {
			status: "recomputed",
			referenceBlocks: blockNumbers(inputs.referenceBlocks)
		},
		byVoter: new Map(powers.map(({ voter, total }) => [voter, total]))
	};
}
/**
* The Mimo era: Ethereum at the proposal's Snapshot block, every other chain at its first block at
* or after that block's time, as Snapshot's blockfinder picks it.
*/
async function recountBalances(archive, strategies, reading) {
	const main = (await frozenBlocks(archive.proposal, reading))[mainnet.id];
	if (!main) return notRecomputed({
		status: "not-recomputed",
		reason: "no-reference-block"
	});
	const blocks = await withBlocksOf(strategies.map(({ chainId }) => chainId), { [mainnet.id]: main }, reading, (index) => index.firstAtOrAfter(main.timestamp));
	const numbers = blockNumbers(blocks);
	return {
		recount: {
			status: "recomputed",
			referenceBlocks: numbers
		},
		byVoter: await readBalancePower({
			strategies,
			voters: votersOf(archive),
			blocks: numbers,
			clients: reading.clients,
			cache: reading.cache
		})
	};
}
const missingChains = (chainIds, clients) => [...new Set(chainIds)].filter((chainId) => !clients[chainId]).sort((a, b) => a - b);
/**
* Every voter's voting power on an archived proposal, read again from the chains with the
* strategies it froze: the Parallel sources and the earlier sPRL contracts at the proposal's
* reference time (a chain without a frozen block at its last block at or before it), and the Mimo
* era's balances and Snapshot delegations at the blocks Snapshot read.
*
* Voters are keyed by their lowercased address. Not recomputed, so the archived numbers count: a
* proposal whose strategies are unknown, that froze no block, that needs a chain no client was given
* for, or whose numbers came from a service no longer online (`split-delegation`).
*
* @throws when a chain cannot be read.
*/
async function recountVotingPower(archive, clients, cache) {
	const plan = votingPowerPlanOf(archive.proposal.rules.strategies);
	if (plan.kind === "unsupported") return notRecomputed({
		status: "not-recomputed",
		reason: "unsupported-sources"
	});
	if (plan.kind === "needs-service") return notRecomputed({
		status: "not-recomputed",
		reason: "service-offline",
		strategies: plan.strategies
	});
	const reading = {
		clients: clientsById(clients),
		cache
	};
	const chainIds = plan.kind === "sources" ? plan.sources.map(({ chainId }) => chainId) : plan.strategies.map(({ chainId }) => chainId);
	const missing = missingChains(chainIds, reading.clients);
	if (missing.length > 0) return notRecomputed({
		status: "not-recomputed",
		reason: "missing-node",
		chainIds: missing
	});
	return plan.kind === "sources" ? recountSources(archive, plan.sources, reading) : recountBalances(archive, plan.strategies, reading);
}

//#endregion
//#region src/recount/snapshot-envelopes.ts
/** The Snapshot space of Parallel governance, under its name before and after the rename. */
const SNAPSHOT_SPACES = ["parallel-protocol.eth", "mimo.eth"];
const SNAPSHOT_DOMAIN = {
	name: "snapshot",
	version: "0.1.4"
};
/**
* Snapshot's sequencer only accepts types whose sha256 is in `hashedTypes.json` of snapshot.js
* (`sha256(JSON.stringify(types))`): these are its vote and proposal entries.
*/
const VOTE_TYPE_HASHES = /* @__PURE__ */ new Set([
	"50084aae0fe117c83ddf855557dde35ae2872e9045443a15f72aa6c68ea3943b",
	"1dfe3863f6333a85581fb150d4ee77c95a6d026c518ca1b11c08ae1d98acd598",
	"1814c3dd303c5919ce488b924f92b9a42a0834972f514e55b1879fda48e67736",
	"258ddbad661d7530f23c4b945e847df99764b9e5e3bc6e127e41d07e4d0cc8b2",
	"4e064f8ce7a1aa3e95666117eaab5afbd515be5e94ea25ea037c9c803819ae69",
	"dc18975713da65e4874577c67f56aa674c9ecf61d3f75eadbde061e8924e423a",
	"43ad7ff95a9851492a09f8b3afdfa3ad2c28a10a371586d56fcc100f3ae8766c",
	"e96749dcafbe24c60e422fc27dc3eb47578d1981ec1dc5356995414656490892",
	"4ce05af3e66945ce30c03f1dd9d148a845d6491b0c9f8368acc211b321da7063",
	"c77a39b4525f80edda58f3653424fb334c34eb733cbd14fbeaeac7df883b12a1",
	"df8bea6fea4f124ef988d71c79c6aef5828f42a1456113324896414424ed6c58",
	"1f85be40d703b7136fc0cfdad361572514299b79cbb286e875165d38d1e4f084",
	"9f5632e3d8846ae2cde2366b77e4690dec595ec3b932b7713c905187d4fd181c",
	"f2ad79a1a9ff7bedacf8380f1e1e764d3f6094ad16eae974d1ef20df22e764bf",
	"e731b9f36a18d4ba17b453e27db4210d02a1433ae08c21f6b5ba57df6d4efcfe",
	"0982321a37996bab9519d2cbbed8625187ac39e6153bf5341dd66edfd25d28d4",
	"e557d7869559924326c5ab88fc19eca604694be2ff5df2e6b6443e1974b54525",
	"ed24a65f4e1c377d7d0176e51c4000506f04df0d07df7a229f9ed9e69aa0a2e0",
	"bfeb52fefb3cf93d06e6c146dd4a16e88f5ab1e9777bd95b0b6160cd2aba565a",
	"b7a980854cf2772e2c4b418df0ffee5add68c8f46926af9c92c9c01c79049324",
	"fdee6a1cfaa9aa1219c9d6117e5850b5ad2fecd91580ef60947ebaeda9da0fe6",
	"7b564612c125cd62c00c066ef4721fae1179a27238cd398b16f9813239fb248a",
	"078d9c91ec3321dd1f0de0c152676e8d37b585b7b7b2f37d49b28cb8db08f61c",
	"112ba2ecb692f822eeacb1f2961fddec432925abf1b14b6732937c1029a26516",
	"c2e77cabf40490a8419d35b47bee2dc9f7759f004d51404ba617e7c4b14eb4ec",
	"09635280c0ac5c801b997b20db5ef0bc71c1b27e01220d52e0d55e9f2612671d",
	"59b60a06b729bf429bb984f2ce93dd9be08e013fdc59bfb39493114ad31a79d3",
	"bc8c6814ddd5b9b6ef6415c656c9e7b9e05e029cc19b954b7160dc2928a12caf",
	"9cf05f3cc08b78654652fb2494d9b2beab8803b723cf1c36e1abaab7427f3823",
	"40bc49afc0f4084a08af0d768ff67816dde5c61550ff65008c835982a62c351e",
	"fb8fa9816cd42974e7f1af671aa548c8c458553364ed809e45042f141de8c0d5",
	"5f95ed849bafb034c37e340dc06ad6fa6985d674714cb602a6bf11119ffba2a1",
	"afc5911fd9722b3dc5e8b16a552997510644a52d2b229c3868fb1910b112416e",
	"e4b768874f191321f9a6460e15f87e98800c78c1e3104f9d4e443f2ed9b1c45e",
	"86c81555a3dda45aa7b151c574dc27f7402c23d9b1432156f1daa6c2e15f9891",
	"c0f418890817b3e6deb58fa3182bf8ed7619242666a9087eab28f27a6876e1da"
]);
const PROPOSAL_TYPE_HASHES = /* @__PURE__ */ new Set([
	"a7bf2991bf4ff9053f1b19085ddc6febaa711e7a95cf90a797605dadc40b4079",
	"6fee59b7db10fabbb0c6420c0a18c9d2c36306e342042826a355bfc7fe733870",
	"18ad1db546f164fbf3584d2c145ebc0c73d1f60409a3257714790a6a24c63714",
	"d1b38fb01c3b9d1eadb755a28b6a8c8325f6d26d451b18e4c793a8afa5be7d77",
	"9fecffaa3ddb7666a390be8db0aa6b8732e7679ffeebba069e4372597c0eb6c8",
	"d56782e3b50ac86c25ae292923da8c367e3c9e8e7ea9d8baa435051fe2f430fa",
	"beda1f464a6112f9ed6335c4614e32a97f0e18ef4ac10b4b1c8239c475f2d8e8",
	"e037b37311c75c995f732b57cd456bdc685e5eac29668698be34388cafb14097"
]);
const typeFieldSchema = z.object({
	name: z.string(),
	type: z.string()
});
const eip712EnvelopeSchema = z.object({
	domain: z.object({
		name: z.string(),
		version: z.string()
	}),
	types: z.record(z.string(), z.array(typeFieldSchema)),
	message: z.record(z.string(), z.unknown())
});
const v1EnvelopeSchema = z.object({
	msg: z.string(),
	version: z.string()
});
const unixTime = z.union([z.number(), z.string()]).transform(Number);
const voteMessageSchema = z.object({
	from: z.string(),
	space: z.string(),
	timestamp: z.number(),
	proposal: z.string(),
	choice: z.unknown()
});
const proposalMessageSchema = z.object({
	from: z.string(),
	space: z.string(),
	title: z.string(),
	body: z.string(),
	choices: z.array(z.string()),
	start: z.number(),
	end: z.number(),
	snapshot: z.number()
});
const v1VoteSchema = z.object({
	type: z.literal("vote"),
	space: z.string(),
	timestamp: unixTime,
	payload: z.object({
		proposal: z.string(),
		choice: z.unknown()
	})
});
const v1ProposalSchema = z.object({
	type: z.literal("proposal"),
	space: z.string(),
	payload: z.object({
		name: z.string(),
		body: z.string(),
		choices: z.array(z.string()),
		start: z.number(),
		end: z.number(),
		snapshot: unixTime
	})
});
const UNKNOWN_FORMAT = { problem: "unknown-format" };
/** Snapshot hashes the types as the client sent them, field by field as `{ name, type }`. */
const typesHash = (types) => sha256(stringToHex(JSON.stringify(Object.fromEntries(Object.entries(types).map(([primary, fields]) => [primary, fields.map(({ name, type }) => ({
	name,
	type
}))]))))).slice(2);
function digestOf(envelope, primaryType) {
	try {
		/** The types are known only at runtime; viem checks the message against them while hashing. */
		return hashTypedData({
			...envelope,
			primaryType
		});
	} catch {
		return null;
	}
}
function readEip712(signedMessage, id, primaryType, typeHashes, messageSchema) {
	const envelope = eip712EnvelopeSchema.safeParse(signedMessage);
	if (!envelope.success || !sameJson(envelope.data.domain, SNAPSHOT_DOMAIN)) return UNKNOWN_FORMAT;
	const message = messageSchema.safeParse(envelope.data.message);
	const digest = digestOf(envelope.data, primaryType);
	if (!typeHashes.has(typesHash(envelope.data.types)) || !message.success || !digest) return UNKNOWN_FORMAT;
	if (digest.toLowerCase() !== id.toLowerCase()) return { problem: "id-mismatch" };
	return {
		envelope: envelope.data,
		message: message.data,
		digest
	};
}
const sameAddress = (a, b) => {
	try {
		return isAddressEqual(a, b);
	} catch {
		return false;
	}
};
const sameId = (a, b) => a.toLowerCase() === b.toLowerCase();
const bound = (isBound, hash) => isBound ? { hash } : { problem: "content-mismatch" };
/** A choice typed `string` carries its JSON: the weights of a weighted vote. */
function signedChoice(envelope, choice) {
	if ((envelope.types.Vote?.find(({ name }) => name === "choice"))?.type !== "string" || typeof choice !== "string") return choice;
	try {
		return JSON.parse(choice);
	} catch {
		return choice;
	}
}
const isVoteOf = (content, ballot, proposalId) => sameAddress(content.from, ballot.voter) && SNAPSHOT_SPACES.includes(content.space) && content.timestamp === toUnixSeconds(ballot.signedTimestamp) && sameId(content.proposal, proposalId) && sameJson(content.choice, ballot.choice);
function parsedJson(text) {
	try {
		return JSON.parse(text);
	} catch {
		return null;
	}
}
function v1BallotContent(ballot, proposalId, msg) {
	const vote = v1VoteSchema.safeParse(parsedJson(msg));
	if (!vote.success) return UNKNOWN_FORMAT;
	const { space, timestamp, payload } = vote.data;
	return bound(isVoteOf({
		from: ballot.voter,
		space,
		timestamp,
		...payload
	}, ballot, proposalId), hashMessage(msg));
}
/**
* What the voter of an imported Snapshot ballot signed, checked against the archived ballot: the
* EIP-712 digest under Snapshot's own domain and types, or the `personal_sign` hash of a v1
* message. A v1 ballot's id is its CID, so only its content binds it to the archive.
*/
function snapshotBallotContent(ballot, proposalId) {
	const v1 = v1EnvelopeSchema.safeParse(ballot.signedMessage);
	if (v1.success) return v1BallotContent(ballot, proposalId, v1.data.msg);
	const read = readEip712(ballot.signedMessage, ballot.id, "Vote", VOTE_TYPE_HASHES, voteMessageSchema);
	if ("problem" in read) return read;
	const { envelope, message, digest } = read;
	return bound(isVoteOf({
		...message,
		choice: signedChoice(envelope, message.choice)
	}, ballot, proposalId), digest);
}
/**
* The voting system is not compared: a space that sets one forces it on every proposal, whatever
* type the author signed (two proposals of the space were signed single choice and counted basic).
*/
const isProposalOf = (content, proposal) => SNAPSHOT_SPACES.includes(content.space) && content.title === proposal.title && content.body === proposal.body && sameJson(content.choices, proposal.choices) && content.start === toUnixSeconds(proposal.start) && content.end === toUnixSeconds(proposal.end) && content.snapshot === proposal.referenceBlocks[mainnet.id];
function v1ProposalContent(proposal, msg) {
	const read = v1ProposalSchema.safeParse(parsedJson(msg));
	if (!read.success) return UNKNOWN_FORMAT;
	const { space, payload } = read.data;
	return bound(isProposalOf({
		...payload,
		space,
		title: payload.name
	}, proposal), hashMessage(msg));
}
/**
* What the author of an imported Snapshot proposal signed, checked against the archived proposal:
* title, body, choices, times and reference block. Same formats as
* {@link snapshotBallotContent}.
*/
function snapshotProposalContent(proposal) {
	const v1 = v1EnvelopeSchema.safeParse(proposal.signedMessage);
	if (v1.success) return v1ProposalContent(proposal, v1.data.msg);
	const read = readEip712(proposal.signedMessage, proposal.id, "Proposal", PROPOSAL_TYPE_HASHES, proposalMessageSchema);
	if ("problem" in read) return read;
	const { message, digest } = read;
	return bound(sameAddress(message.from, proposal.author) && isProposalOf(message, proposal), digest);
}

//#endregion
//#region src/signatures/check-signed-hash.ts
/**
* A wallet's own answer to whether it signed a hash: EIP-1271 `isValidSignature(bytes32, bytes)`,
* then the draft `isValidSignature(bytes, bytes)` that Safes before 1.3 answer and Snapshot still
* tries after the final one.
*/
const EIP1271_METHOD = {
	abi: parseAbi(["function isValidSignature(bytes32 _hash, bytes _signature) view returns (bytes4)"]),
	magicValue: "0x1626ba7e"
};
const LEGACY_METHOD = {
	abi: parseAbi(["function isValidSignature(bytes _data, bytes _signature) view returns (bytes4)"]),
	magicValue: "0x20c13b0b"
};
async function recoversTo({ address, hash, signature }) {
	try {
		return isAddressEqual(await recoverAddress({
			hash,
			signature
		}), address);
	} catch {
		return false;
	}
}
/**
* What a node answers when the contract's own code fails, which every node answers alike at a given
* block: a revert, an invalid opcode, running out of gas, a jump to an invalid destination, a stack
* underflow or overflow (Geth's and Erigon's wording).
*/
const CONTRACT_FAILURE = /execution reverted|invalid opcode|out of gas|invalid jump|stack underflow|stack overflow|stack limit reached/i;
const hasRevertData = (cause) => cause instanceof ContractFunctionRevertedError && cause.raw !== void 0 && cause.raw !== "0x";
const saysContractFailed = (cause) => cause instanceof ContractFunctionRevertedError && CONTRACT_FAILURE.test(cause.reason ?? "") || cause instanceof BaseError && CONTRACT_FAILURE.test(cause.details ?? "");
/**
* Whether a failed contract read is the contract's refusal rather than the chain's failure: a
* revert with revert data, a node message for a failure of the contract's code
* (`CONTRACT_FAILURE`), no code (no answer), or an answer of 1 to 31 bytes, which no ABI type
* decodes from. Anything else is an outage: a network error, a timeout, a rate limit, a node
* without the block's state, an internal error (`-32603`) that carries no revert data and does not
* say it reverted. viem's `getContractError` turns any internal error into
* `ContractFunctionRevertedError`, so that class alone does not tell.
*/
const isContractRefusal = (error) => error instanceof BaseError && error.walk((cause) => cause instanceof ContractFunctionZeroDataError || cause instanceof AbiDecodingDataSizeTooSmallError || hasRevertData(cause) || saysContractFailed(cause)) !== null;
async function answersMagicValue(signed, at, method) {
	try {
		return await at.client.readContract({
			address: signed.address,
			abi: method.abi,
			functionName: "isValidSignature",
			args: [signed.hash, signed.signature],
			blockNumber: at.blockNumber
		}) === method.magicValue;
	} catch (error) {
		if (isContractRefusal(error)) return false;
		throw error;
	}
}
/**
* A signature wrapped for ERC-6492 or ERC-8010 goes to viem's `verifyHash`, which runs the matching
* validator: Snapshot takes the ERC-6492 validator's answer as final. viem reads a failed call of
* either validator (a network error, a timeout, a node's error) as not valid, so for these
* signatures an outage still reads as a refusal.
*
* Any other signature is asked of the wallet itself, EIP-1271 first, then the legacy method. Only a
* refusal (`isContractRefusal`) moves on to the next method; any other failed call is an outage that
* throws. Asking the wallet directly, as Snapshot does, differs from asking it through the ERC-6492
* validator in two ways, both Snapshot's: the magic value is read from the first four bytes of the
* answer whatever the padding after them, where the validator refuses a dirty padding, and the
* caller is the zero address rather than the validator. The first can only accept more; a wallet
* that answers by its caller answers as it does to Snapshot.
*
* Where we differ from Snapshot, on purpose: when the bytes32 method reverts with data, Snapshot
* refuses and tries the legacy method only on "missing revert data"; we try the legacy method on
* any refusal. A pass there is still the wallet validating the signature itself, so nothing
* unsigned gets in, and the intake and the recount share this function, so they never disagree on
* a ballot.
*/
async function isContractValid(signed, at) {
	if (isErc6492Signature(signed.signature) || isErc8010Signature(signed.signature)) return at.client.verifyHash({
		...signed,
		blockNumber: at.blockNumber
	});
	return await answersMagicValue(signed, at, EIP1271_METHOD) || answersMagicValue(signed, at, LEGACY_METHOD);
}
/**
* Whether `address` signed `hash`, in Snapshot's order: recovered offline first (EOAs and EIP-7702
* accounts), then, at each chain and block `contractChecks` yields in turn, the ERC-6492 or ERC-8010
* validator for a signature wrapped for one, or else EIP-1271 then the legacy
* `isValidSignature(bytes, bytes)` of older wallets. `contractChecks` is only iterated when the signature does not recover, so an
* EOA's signature costs no chain read, and it stops at the first check that holds.
*
* `verifiedOn` is the chain and block of that check, `null` when the signature recovered.
*
* @throws when a chain cannot be read: an outage, never a verdict. Except for a signature wrapped for
* ERC-6492 or ERC-8010: viem reads a failed call of their validator as not valid.
*/
async function checkSignedHash(signed, contractChecks) {
	if (await recoversTo(signed)) return {
		ok: true,
		verifiedOn: null
	};
	for await (const at of contractChecks) if (await isContractValid(signed, at)) return {
		ok: true,
		verifiedOn: {
			chainId: at.chainId,
			blockNumber: at.blockNumber
		}
	};
	return { ok: false };
}

//#endregion
//#region src/recount/verify-signed-hash.ts
async function* lazily(contractChecks) {
	yield* await contractChecks();
}
/**
* Whether `address` signed `hash`, by `checkSignedHash`, at each chain and block `contractChecks`
* names in turn. `contractChecks` is only called when the signature does not recover, so an EOA's
* ballot costs no chain read.
*
* A signature of `0x` is a Safe's on-chain approval: when no check finds it, the verdict is
* unverifiable rather than invalid, since the approval may live in a state the clients do not
* serve.
*
* @throws when a chain cannot be read: an outage, never a verdict.
*/
async function verifySignedHash(signed, contractChecks) {
	const check = await checkSignedHash(signed, lazily(contractChecks));
	if (check.ok) return {
		status: "valid",
		checkedOn: check.verifiedOn
	};
	return signed.signature === "0x" ? {
		status: "unverifiable",
		reason: "onchain-approval-not-found"
	} : {
		status: "invalid",
		problem: "bad-signature"
	};
}

//#endregion
//#region src/recount/recount-signatures.ts
/**
* Where the contract signatures of an archive are checked. Snapshot checked them on Ethereum at
* its head when the message arrived: the block at the time of receipt holds the owners a wallet
* had then. A Safe's on-chain approval may be mined after the message's time, so today's head,
* where an approval stays forever, is asked next. Each block is found once per recount, through
* Ethereum's block index, from the proposal's reference block rather than from the genesis.
*/
function signatureContext(clients, cache, referenceBlocks) {
	const index = cache.blockIndexOf(mainnet.id, clients.ethereum);
	const referenceBlock = referenceBlocks[String(mainnet.id)];
	let known;
	let head;
	const blocksAt = /* @__PURE__ */ new Map();
	const at = (blockNumber) => ({
		client: clients.ethereum,
		chainId: mainnet.id,
		blockNumber
	});
	return {
		clients,
		snapshotChecks: async (receivedAt) => {
			const seconds = toUnixSeconds(receivedAt);
			const block = blocksAt.get(seconds) ?? (async () => {
				known ??= referenceBlock === void 0 ? Promise.resolve() : index.blockAt(BigInt(referenceBlock));
				await known;
				return (await index.lastAtOrBefore(BigInt(seconds))).number;
			})();
			blocksAt.set(seconds, block);
			head ??= clients.ethereum.getBlockNumber();
			const [then, now] = await Promise.all([block, head]);
			return then === now ? [at(then)] : [at(then), at(now)];
		}
	};
}
function lostEnvelope(envelope) {
	const state = envelopeStateOf(envelope);
	if (state === "pending") return {
		status: "unverifiable",
		reason: "envelope-pending"
	};
	if (state === "lost") return {
		status: "unverifiable",
		reason: "envelope-missing"
	};
	return null;
}
/**
* Ours records the chain and block of a contract check; a signature that recovered records none.
*/
function recordedCheck(envelope, clients) {
	const { verifiedChainId: chainId, verifiedAtBlock: blockNumber } = envelope;
	if (chainId === null || blockNumber === null) return null;
	const client = clientsById(clients)[chainId];
	return client ? {
		client,
		chainId,
		blockNumber
	} : "no-client";
}
async function verdictOf$1(address, envelope, content, isImported, context) {
	if ("problem" in content) return {
		status: "invalid",
		problem: content.problem
	};
	const recorded = isImported ? null : recordedCheck(envelope, context.clients);
	if (recorded === "no-client") return {
		status: "unverifiable",
		reason: "no-client-for-chain"
	};
	return verifySignedHash({
		address,
		hash: content.hash,
		signature: envelope.signature ?? "0x"
	}, isImported ? () => context.snapshotChecks(envelope.receivedAt) : async () => recorded ? [recorded] : []);
}
/**
* The verdict on a proposal's own signature, and the domain of its envelope when it is one of ours,
* which its ballots must share.
*/
async function recountProposalSignature(proposal, context) {
	const lost = lostEnvelope(proposal);
	if (lost) return {
		signature: lost,
		domain: null
	};
	const isImported = proposal.source === "snapshot";
	const { content, domain } = isImported ? {
		content: snapshotProposalContent(proposal),
		domain: null
	} : parallelProposalContent(proposal);
	return {
		signature: await verdictOf$1(proposal.author, proposal, content, isImported, context),
		domain
	};
}
/** The verdict on a ballot's signature, against what the archive says it is. */
async function recountBallotSignature(ballot, proposal, domain, context) {
	const lost = lostEnvelope(ballot);
	if (lost) return lost;
	const isImported = ballot.source === "snapshot";
	const content = isImported ? snapshotBallotContent(ballot, proposal.id) : parallelBallotContent(ballot, proposal.id, domain);
	return verdictOf$1(ballot.voter, ballot, content, isImported, context);
}

//#endregion
//#region src/recount/recount-proposal.ts
/**
* The intake rules of ours, replayed in the order the api received the ballots. Imported ballots
* passed Snapshot's sequencer, whose state at the time is not in the archive.
*/
function replayIntake(proposal, checked) {
	const forBallot = {
		source: proposal.source,
		isCanceled: false,
		start: toUnixSeconds(proposal.start),
		end: toUnixSeconds(proposal.end),
		votingSystem: proposal.votingSystem,
		choicesCount: proposal.choices.length
	};
	const latest = /* @__PURE__ */ new Map();
	const ordered = [...checked].sort((a, b) => a.ballot.receivedAt.getTime() - b.ballot.receivedAt.getTime() || a.ballot.id.localeCompare(b.ballot.id));
	const refusals = /* @__PURE__ */ new Map();
	for (const entry of ordered) {
		if (entry.signature.status === "invalid") continue;
		const { ballot } = entry;
		const choice = ballotChoiceSchema.safeParse(ballot.choice);
		const voter = ballot.voter.toLowerCase();
		const signedTimestamp = toUnixSeconds(ballot.signedTimestamp);
		const acceptance = choice.success ? checkBallotAcceptance({
			id: ballot.id,
			ballot: {
				proposal: proposal.id,
				choice: choice.data,
				reason: ballot.reason,
				timestamp: signedTimestamp,
				voter: ballot.voter
			},
			proposal: forBallot,
			existingReceipt: null,
			latestBallot: latest.get(voter) ?? null,
			votingPower: entry.votingPower,
			receivedAt: toUnixSeconds(ballot.receivedAt)
		}) : {
			ok: false,
			reason: "invalid-choice"
		};
		if (acceptance.ok) latest.set(voter, {
			id: ballot.id,
			signedTimestamp
		});
		else refusals.set(ballot.id, acceptance.reason);
	}
	return refusals;
}
const publishedOf = ({ results }) => results?.isFinal ? {
	scores: results.scores,
	scoresTotal: results.scoresTotal,
	votersCount: results.votersCount
} : null;
const isSameResult = (published, recounted) => published.votersCount === recounted.votersCount && isSameNumber(recounted.scoresTotal, published.scoresTotal) && published.scores.length === recounted.scores.length && published.scores.every((score, index) => isSameNumber(recounted.scores[index] ?? NaN, score));
function verdictOf(proposalSignature, ballots, areResultsEqual) {
	if (areResultsEqual === null) return "not-final";
	const signatures = [proposalSignature, ...ballots.map((b) => b.signature)];
	if (!areResultsEqual || signatures.some(({ status }) => status === "invalid") || ballots.some((ballot) => ballot.refusal !== null || ballot.isVotingPowerEqual === false || ballot.receipt === false)) return "mismatch";
	return signatures.some(({ status }) => status === "unverifiable") ? "confirmed-with-unverifiable" : "confirmed";
}
async function receiptOf(ballot, signer) {
	if (!signer || ballot.receipt === null) return null;
	return verifyReceipt({
		receipt: {
			id: ballot.id,
			receivedAt: toUnixSeconds(ballot.receivedAt)
		},
		signature: ballot.receipt,
		signer
	});
}
/**
* Recounts an archived proposal without the api: re-verifies the proposal's and every ballot's
* signature (EIP-712 ballots of ours, rebuilt from the archived fields; Snapshot's EIP-712 and v1
* envelopes for imported ones; contract signatures on chain), reads every voter's voting power
* again at the frozen reference blocks, replays the intake rules on ballots of ours, re-runs
* `tallyProposal` and compares it with the published final scores.
*
* A ballot whose signature is invalid, or that the intake rules refuse, is left out of the tally.
* A lost envelope, or a Safe approval no check finds, is unverifiable: the ballot stays counted
* and the verdict says so. With `receiptSigner`, the address of the api's receipt key, every
* receipt is checked too.
*
* @throws when a chain cannot be read.
*/
async function recountProposal({ archive, clients, receiptSigner, cache = createRecountCache() }) {
	const { proposal } = archive;
	const context = signatureContext(clients, cache, proposal.referenceBlocks);
	const [{ signature, domain }, votingPower] = await Promise.all([recountProposalSignature(proposal, context), recountVotingPower(archive, clients, cache)]);
	const checked = await Promise.all(archive.ballots.map(async (ballot) => {
		const recounted = votingPower.byVoter.get(ballot.voter.toLowerCase()) ?? null;
		const [signature, receipt] = await Promise.all([recountBallotSignature(ballot, proposal, domain, context), receiptOf(ballot, receiptSigner)]);
		return {
			ballot,
			signature,
			receipt,
			votingPower: recounted ?? ballot.votingPower,
			recountedVotingPower: recounted
		};
	}));
	const refusals = proposal.source === "parallel" ? replayIntake(proposal, checked) : /* @__PURE__ */ new Map();
	const eligible = checked.flatMap(({ ballot, signature, votingPower }) => signature.status === "invalid" || refusals.has(ballot.id) ? [] : [{
		id: ballot.id,
		voter: ballot.voter,
		signedTimestamp: toUnixSeconds(ballot.signedTimestamp),
		choice: ballot.choice,
		votingPower
	}]);
	const counted = new Set(latestBallotPerVoter(eligible).map(({ id }) => id));
	const recounted = tallyProposal({
		system: proposal.votingSystem,
		choicesCount: proposal.choices.length,
		ballots: eligible.filter(({ id }) => counted.has(id)),
		quorum: proposal.rules.quorum
	});
	const ballots = checked.map(({ ballot, signature, receipt, recountedVotingPower }) => ({
		id: ballot.id,
		voter: ballot.voter,
		signature,
		refusal: refusals.get(ballot.id) ?? null,
		receipt,
		archivedVotingPower: ballot.votingPower,
		recountedVotingPower,
		isVotingPowerEqual: recountedVotingPower === null ? null : isSameNumber(recountedVotingPower, ballot.votingPower),
		isCounted: counted.has(ballot.id)
	}));
	const published = publishedOf(proposal);
	const areResultsEqual = published ? isSameResult(published, recounted) : null;
	return {
		proposalId: proposal.id,
		source: proposal.source,
		signature,
		votingPower: votingPower.recount,
		published,
		recounted,
		areResultsEqual,
		ballots,
		verdict: verdictOf(signature, ballots, areResultsEqual)
	};
}

//#endregion
//#region ../api-contract/src/wire.ts
/**
* Codecs between JSON (the api's requests and answers, and the documents it pins to IPFS) and the
* values the code works with. The api, its client and the recount decode the JSON strings into
* values; encoding writes a bigint as its decimal digits (`BigInt#toString`), a date in full ISO
* form (`Date#toISOString`) and a `Map` as a plain object.
*/
const bigint = z.codec(z.string().regex(/^-?\d+$/), z.bigint(), {
	decode: (value) => BigInt(value),
	encode: (value) => value.toString()
});
const date = z.codec(z.iso.datetime(), z.date(), {
	decode: (value) => new Date(value),
	encode: (value) => value.toISOString()
});
/**
* Query and path parameters accept whatever `new Date()` reads, `2026-09-01` included; bodies and
* responses use the full ISO form.
*/
const dateParam = z.codec(z.string().refine((value) => !Number.isNaN(new Date(value).getTime()), { error: "Invalid date" }), z.date(), {
	decode: (value) => new Date(value),
	encode: (value) => value.toISOString()
});
/**
* `z.custom` has no JSON Schema of its own; the `.meta()` gives the OpenAPI documents the wire
* type.
*/
const address = z.custom((value) => isAddress(value), { error: "Invalid address" }).meta({
	type: "string",
	pattern: "^0x[0-9a-fA-F]{40}$"
});
/**
* Path parameters are lowercased on the way in so a checksummed and a lowercase address hit the
* same row; a transform is fine here because params are only ever decoded.
*/
const addressParam = address.transform((value) => value.toLowerCase());
const HEX_JSON = {
	type: "string",
	pattern: "^0x[0-9a-fA-F]*$"
};
const hex = z.custom(isHex, { error: "Invalid hex string" }).meta(HEX_JSON);
const signature = z.custom(isHex, { error: "Invalid signature" }).meta(HEX_JSON);

//#endregion
//#region ../api-contract/src/votes-receipt.ts
/**
* The api's answer to an accepted proposal or ballot, apart from the intake's other shapes: the
* public vote recount bundles this module, and must carry nothing else of the api.
*/
const BYTES32 = /^0x[0-9a-fA-F]{64}$/;
const bytes32 = z.custom((value) => typeof value === "string" && BYTES32.test(value), { error: "Invalid 32-byte id" }).meta({
	type: "string",
	pattern: BYTES32.source
});
const voteMessageResponseSchema = z.object({
	id: bytes32,
	kind: z.enum(["proposal", "ballot"]),
	receivedAt: date,
	receipt: signature
});

//#endregion
//#region ../api-contract/src/votes-archive.ts
/**
* The documents a vote leaves on IPFS and the shapes they hold, apart from the routes' other I/O:
* the public vote recount bundles this module, and must carry nothing else of the api.
*/
const voteSourceSchema = z.enum(["snapshot", "parallel"]);
const votingSystemSchema = z.enum([
	"singleChoice",
	"weighted",
	"basic"
]);
/**
* `missing` is final: the message has no signed envelope and never will, because every fetch of an
* imported one failed, or because it is an unsigned copy of a Snapshot proposal made for testing,
* never in production.
*/
const voteEnvelopeStatusSchema = z.enum([
	"pending",
	"stored",
	"missing"
]);
const VOTE_PROPOSAL_STATES = [
	"pending",
	"active",
	"closed",
	"canceled"
];
const voteProposalStateSchema = z.enum(VOTE_PROPOSAL_STATES);
const voteProposalSummarySchema = z.object({
	id: z.string(),
	source: voteSourceSchema,
	author: address,
	title: z.string(),
	series: z.string().nullable(),
	number: z.string().nullable(),
	votingSystem: votingSystemSchema,
	state: voteProposalStateSchema,
	choices: z.array(z.string()),
	start: date,
	end: date,
	votesCount: z.number().int(),
	isHidden: z.boolean(),
	isCanceled: z.boolean()
});
const voteResultsSchema = z.object({
	scores: z.array(z.number()),
	scoresTotal: z.number(),
	votersCount: z.number().int(),
	leadingChoices: z.array(z.number().int()),
	hasQuorum: z.boolean(),
	isFinal: z.boolean()
});
const voteReferenceBlocksSchema = z.record(z.string(), z.number().int());
/**
* The keccak256 of each text a moderator removed from a proposal, what EIP-712 signs in place of a
* string: a recount rebuilds the signed message from them without the text. Absent from a message
* nothing was removed from, so its documents read as before.
*/
const voteProposalRedactionsSchema = z.object({
	title: bytes32,
	body: bytes32,
	discussion: bytes32,
	choices: z.array(bytes32)
});
/** The keccak256 of a ballot's reason a moderator removed, as `voteProposalRedactionsSchema`. */
const voteBallotRedactionsSchema = z.object({ reason: bytes32 });
const voteProposalRulesSchema = z.object({
	strategies: z.array(z.json()),
	threshold: z.number().nullable(),
	quorum: z.number()
});
const voteProposalResponseSchema = voteProposalSummarySchema.extend({
	body: z.string(),
	discussion: z.string().nullable(),
	receivedAt: date,
	closedAt: date.nullable(),
	referenceTimestamp: date.nullable(),
	referenceBlocks: voteReferenceBlocksSchema,
	rules: voteProposalRulesSchema,
	cid: z.string().nullable(),
	envelopeStatus: voteEnvelopeStatusSchema,
	archiveCid: z.string().nullable(),
	results: voteResultsSchema.nullable(),
	redactions: voteProposalRedactionsSchema.optional()
});
const votingPowerPartSchema = z.object({
	strategy: z.string(),
	chainId: z.number().int(),
	votingPower: z.number()
});
const voteBallotSchema = z.object({
	id: z.string(),
	source: voteSourceSchema,
	voter: address,
	choice: z.json(),
	reason: z.string(),
	votingPower: z.number(),
	votingPowerBySource: z.array(votingPowerPartSchema),
	signedTimestamp: date,
	receivedAt: date,
	cid: z.string().nullable(),
	envelopeStatus: voteEnvelopeStatusSchema,
	receipt: z.string().nullable(),
	redactions: voteBallotRedactionsSchema.optional()
});
const voteEnvelopeShape = {
	signedMessage: z.json().nullable(),
	signature: signature.nullable(),
	verifiedChainId: z.number().int().nullable(),
	verifiedAtBlock: bigint.nullable()
};
/** The actions on a proposal's state; a removal of content is recorded beside them. */
const VOTE_MODERATION_KINDS = [
	"hide",
	"unhide",
	"cancel"
];
z.enum(VOTE_MODERATION_KINDS);
const voteModerationRecordKindSchema = z.enum([...VOTE_MODERATION_KINDS, "remove"]);
/** What a moderator may remove: a proposal's text, a ballot's reason, an image of a proposal. */
const VOTE_REMOVAL_TARGETS = [
	"proposal",
	"ballot",
	"image"
];
/**
* Why content was removed, from a closed list: a reason in free text could repeat the content it
* removes, in a record that stays public.
*/
const VOTE_REMOVAL_REASONS = [
	"illegal-content",
	"personal-data",
	"copyright",
	"legal-order"
];
const voteRemovalReasonSchema = z.enum(VOTE_REMOVAL_REASONS);
/**
* A removal: the message id or image CID it targets, its reason, and the CIDs taken off our pinning
* providers. Never the content.
*/
const voteRemovalSchema = z.object({
	target: z.enum(VOTE_REMOVAL_TARGETS),
	id: z.string(),
	reason: voteRemovalReasonSchema,
	cids: z.array(z.string())
});
const voteModerationActionSchema = z.object({
	id: z.string(),
	proposalId: z.string(),
	kind: voteModerationRecordKindSchema,
	admin: address,
	createdAt: date,
	cid: z.string().nullable(),
	pinStatus: z.enum([
		"pending",
		"pinned",
		"failed"
	]),
	removal: voteRemovalSchema.optional()
});
/**
* The signed record of a moderation action, pinned alone and listed in the archive: the admin's
* EIP-191 message and signature recover the admin, without the api.
*/
const voteModerationRecordSchema = voteModerationActionSchema.pick({
	id: true,
	proposalId: true,
	kind: true,
	admin: true,
	createdAt: true,
	removal: true
}).extend({
	message: z.string(),
	signature
});
const voteArchivedModerationSchema = voteModerationRecordSchema.extend(voteModerationActionSchema.pick({
	cid: true,
	pinStatus: true
}).shape);
/** Version of the documents pinned to IPFS (archive, envelopes, moderation records). */
const VOTE_DOCUMENT_VERSION = 1;
/**
* Version of an archive that carries redactions: a recount that predates them refuses it, rather
* than calling the signatures of the removed messages invalid.
*/
const VOTE_REDACTED_ARCHIVE_VERSION = 2;
/**
* Archives made before the moderation and version fields existed decode with no moderation
* actions and version 1.
*/
const voteArchiveResponseSchema = z.object({
	version: z.union([z.literal(1), z.literal(2)]).default(1),
	proposal: voteProposalResponseSchema.extend(voteEnvelopeShape),
	ballots: z.array(voteBallotSchema.extend(voteEnvelopeShape)),
	moderation: z.array(voteArchivedModerationSchema).default([])
});

//#endregion
//#region ../api-contract/src/votes-index.ts
/**
* The documents of the votes index, as published and as the public recount reads them: this module
* is bundled into that recount, so it carries nothing else.
*/
/** Version of the votes index document. */
const VOTES_INDEX_VERSION = 1;
/** Where a document lives: its IPFS CID. */
const voteDocumentPointerSchema = z.object({ cid: z.string() });
/**
* A closed vote in the index: where its archive is, how it ended, and the signed moderation records
* that hid or canceled it. Pointers only: no title nor text, so the index never carries a hidden
* proposal's content. A removal of content is listed by the vote's archive, not here: a recount
* that predates removals would refuse the whole index for one of them.
*/
const votesIndexEntrySchema = z.object({
	proposalId: z.string(),
	state: z.enum(["closed", "canceled"]),
	isHidden: z.boolean(),
	closedAt: date,
	archive: voteDocumentPointerSchema,
	moderation: z.array(voteModerationActionSchema.pick({ id: true }).extend({
		kind: z.enum(VOTE_MODERATION_KINDS),
		cid: z.string()
	}))
});
/**
* The index of every closed vote, pinned to IPFS after each change and linked to the index before
* it, so no earlier version disappears without a trace. The ENS record of `parallel-protocol.eth`
* points to the latest one.
*/
const votesIndexSchema = z.object({
	version: z.literal(1),
	kind: z.literal("parallel-votes-index"),
	createdAt: date,
	previous: voteDocumentPointerSchema.nullable(),
	votes: z.array(votesIndexEntrySchema)
});

//#endregion
//#region src/index-record/votes-index-record.ts
/**
* The ENS name whose text record points to the latest index of closed votes: from it alone, anyone
* finds every vote's archive, then recounts it, without our website or api.
*/
const VOTES_INDEX_ENS_NAME = "parallel-protocol.eth";
/** A preview has its own key, so a dev index never stands for the production one. */
const RECORD_KEYS = {
	production: "parallel.votes.index",
	preview: "parallel.votes.index.preview",
	development: "parallel.votes.index.preview"
};
/** The text record key that holds the votes index of `environment`. */
function votesIndexRecordKey(environment) {
	return RECORD_KEYS[environment];
}
/** The index a record's value points to, or null when it names no IPFS CID. */
function parseVotesIndexRecord(value) {
	const cid = value.trim().split(/\s+/).find((part) => part.startsWith("ipfs://"))?.slice(7);
	return cid ? { cid } : null;
}

//#endregion
//#region cli/content-cid.ts
const BASE32 = "abcdefghijklmnopqrstuvwxyz234567";
/** The bytes of a multibase base32 string (`b…`, RFC 4648 lowercase, no padding). */
function base32Bytes(text) {
	const bytes = [];
	let buffer = 0;
	let bits = 0;
	for (const char of text) {
		const value = BASE32.indexOf(char);
		if (value < 0) throw new Error(`${text} is not base32`);
		buffer = buffer << 5 | value;
		bits += 5;
		if (bits >= 8) {
			bits -= 8;
			bytes.push(buffer >> bits & 255);
		}
	}
	return new Uint8Array(bytes);
}
/** CIDv1, codec raw (0x55), multihash sha2-256 (0x12) of 32 bytes: the digest follows. */
const RAW_SHA256_PREFIX = [
	1,
	85,
	18,
	32
];
/**
* Checks that `bytes` are the content of `cid` when it is a single raw block (`bafkrei…`, the form
* the votes api gives every document up to 256 KiB): its CID is the sha-256 of the bytes, so a
* gateway cannot serve anything else. Answers `unverifiable` for any other CID, a larger file split
* in blocks or a CIDv0, whose check needs an IPFS node; throws when the bytes do not match.
*/
function checkContentCid(cid, bytes) {
	if (!cid.startsWith("b")) return "unverifiable";
	const decoded = base32Bytes(cid.slice(1));
	if (!(decoded.length === RAW_SHA256_PREFIX.length + 32 && RAW_SHA256_PREFIX.every((byte, index) => decoded[index] === byte))) return "unverifiable";
	if (!createHash("sha256").update(bytes).digest().equals(decoded.subarray(RAW_SHA256_PREFIX.length))) throw new Error(`The bytes received are not the content of ${cid}.`);
	return "verified";
}

//#endregion
//#region cli/load-archive.ts
/** CIDv0 (`Qm…`, base58) and CIDv1 in base32 (`b…`), the two forms gateways serve. */
const CID = /^(Qm[1-9A-HJ-NP-Za-km-z]{44}|b[a-z2-7]{50,})$/;
const PROPOSAL_ID = /^0x[0-9a-fA-F]{64}$/;
/**
* The text of the document `cid` read at `url`, its bytes checked against the CID when it is a
* single raw block: a gateway can then serve nothing else.
*/
async function fetchDocument(io, url, cid) {
	const response = await io.fetch(url).catch((error) => {
		const reason = error instanceof Error ? error.message : String(error);
		throw new Error(`${url} could not be read: ${reason}`);
	});
	if (!response.ok) throw new Error(`${url} answered ${response.status}`);
	const bytes = new Uint8Array(await response.arrayBuffer());
	checkContentCid(cid, bytes);
	return new TextDecoder().decode(bytes);
}
function decodeIndex(label, text) {
	try {
		return votesIndexSchema.parse(JSON.parse(text));
	} catch (error) {
		const reason = error instanceof Error ? error.message.slice(0, 300) : "";
		throw new Error(`${label} is not a votes index: ${reason}`);
	}
}
/**
* The archive of a proposal found from the ENS name alone: its text record names the latest index
* of the closed votes, which names each vote's archive. Neither our website nor our api is asked.
*/
async function sourceFromEns(args, io) {
	const record = await io.ensText(args.ensName, args.ensKey);
	const pointer = parseVotesIndexRecord(record ?? "");
	if (!pointer) throw new Error(`${args.ensName} has no votes index under ${args.ensKey}.`);
	const indexUrl = `${args.gateway}/${pointer.cid}`;
	const index = decodeIndex(indexUrl, await fetchDocument(io, indexUrl, pointer.cid));
	const vote = index.votes.find(({ proposalId }) => proposalId.toLowerCase() === args.target.toLowerCase());
	if (!vote) {
		const count = index.votes.length;
		throw new Error(`${args.target} is not in the votes index ${indexUrl}, which lists ${count} closed ${count === 1 ? "vote" : "votes"}.`);
	}
	const url = `${args.gateway}/${vote.archive.cid}`;
	return {
		label: `${url} (from ${args.ensName})`,
		read: () => fetchDocument(io, url, vote.archive.cid)
	};
}
async function sourceOf(args, io) {
	if (await io.isFile(args.target)) return {
		label: args.target,
		read: () => io.readFile(args.target)
	};
	if (CID.test(args.target)) {
		const url = `${args.gateway}/${args.target}`;
		return {
			label: url,
			read: () => fetchDocument(io, url, args.target)
		};
	}
	if (PROPOSAL_ID.test(args.target)) return sourceFromEns(args, io);
	throw new Error(`${args.target} is neither an archive file, a CID nor a proposal id.`);
}
function decode(label, text) {
	try {
		return voteArchiveResponseSchema.parse(JSON.parse(text));
	} catch (error) {
		const reason = error instanceof Error ? error.message.slice(0, 300) : "";
		throw new Error(`${label} is not an archive of the votes api: ${reason}`);
	}
}
/**
* The archive to recount: from a file, from IPFS through the gateway when the target is a CID, or
* found from the ENS name when it is a proposal id.
*/
async function loadArchive(args, io) {
	const source = await sourceOf(args, io);
	const archive = decode(source.label, await source.read());
	/**
	* The index only points: the archive must be the proposal asked for, whose id the recount
	* rebuilds from its signed message.
	*/
	if (PROPOSAL_ID.test(args.target) && archive.proposal.id.toLowerCase() !== args.target.toLowerCase()) throw new Error(`${source.label} is the archive of ${archive.proposal.id}, not of ${args.target}.`);
	return archive;
}

//#endregion
//#region cli/recount-args.ts
const USAGE = `Usage: votes-recount <archive> --eth-rpc <url> --base-rpc <url> [options]

  <archive>                 an archive file, the CID of an archive (read through --gateway),
                            or a proposal id (0x…): its archive is found from the ENS name,
                            through the index of the closed votes its text record points to
  --eth-rpc <url>           an Ethereum node that serves historical state
  --base-rpc <url>          a Base node that serves historical state
  --polygon-rpc <url>       a Polygon node, for proposals before August 2026
  --sonic-rpc <url>         a Sonic node, for proposals from June 2025 to July 2026
  --fantom-rpc <url>        a Fantom node, for proposals before June 2025
                            Without one, those proposals keep their archived voting power.
  --gateway <url>           IPFS gateway (default ${VOTES_CONFIG.ipfsGatewayUrl})
  With a proposal id:
  --ens-name <name>         the ENS name of the index (default ${VOTES_INDEX_ENS_NAME})
  --ens-key <key>           the text record that holds the index
                            (default ${votesIndexRecordKey("production")})
  --receipt-signer <addr>   the address of the api's receipt key: checks every receipt
  --receipt <file>          the receipt you saved after voting or publishing a proposal:
                            finds it in the archive; needs --receipt-signer
  --json                    print the report as JSON
  -h, --help                show this usage`;
const fail = (message) => {
	throw new Error(`${message}\n\n${USAGE}`);
};
const withoutTrailingSlash = (url) => url.replace(/\/+$/, "");
const stringOf = (values, name) => {
	const value = values[name];
	return typeof value === "string" ? value : void 0;
};
function requiredArgs(values, positionals) {
	const [target, ...others] = positionals;
	const ethRpc = stringOf(values, "eth-rpc");
	const baseRpc = stringOf(values, "base-rpc");
	const receiptSigner = stringOf(values, "receipt-signer");
	if (others.length > 0) return fail("Give one archive at a time.");
	if (!target) return fail("Missing <archive>.");
	if (!ethRpc || !baseRpc) return fail("Both --eth-rpc and --base-rpc are required.");
	if (receiptSigner !== void 0 && !isAddress(receiptSigner)) return fail("--receipt-signer must be an address.");
	if (values.receipt && !receiptSigner) return fail("--receipt needs --receipt-signer, the address that signs receipts.");
	return {
		target,
		ethRpc,
		baseRpc,
		...receiptSigner && { receiptSigner }
	};
}
/** Whether the command line asks for the usage rather than a recount. */
const isHelpRequest = (argv) => argv.includes("--help") || argv.includes("-h");
function parseOptions(argv) {
	try {
		return parseArgs({
			args: [...argv],
			allowPositionals: true,
			options: {
				"eth-rpc": { type: "string" },
				"base-rpc": { type: "string" },
				"polygon-rpc": { type: "string" },
				"sonic-rpc": { type: "string" },
				"fantom-rpc": { type: "string" },
				gateway: { type: "string" },
				"ens-name": { type: "string" },
				"ens-key": { type: "string" },
				receipt: { type: "string" },
				"receipt-signer": { type: "string" },
				json: { type: "boolean" }
			}
		});
	} catch (error) {
		return fail(error instanceof Error ? error.message : String(error));
	}
}
/** The options of the recount command line; throws with the usage on a missing or wrong one. */
function parseRecountArgs(argv) {
	const { values, positionals } = parseOptions(argv);
	const required = requiredArgs(values, positionals);
	const polygonRpc = stringOf(values, "polygon-rpc");
	const sonicRpc = stringOf(values, "sonic-rpc");
	const fantomRpc = stringOf(values, "fantom-rpc");
	return {
		...required,
		...polygonRpc && { polygonRpc },
		...sonicRpc && { sonicRpc },
		...fantomRpc && { fantomRpc },
		gateway: withoutTrailingSlash(stringOf(values, "gateway") ?? VOTES_CONFIG.ipfsGatewayUrl),
		ensName: stringOf(values, "ens-name") ?? "parallel-protocol.eth",
		ensKey: stringOf(values, "ens-key") ?? votesIndexRecordKey("production"),
		...values.receipt && { receipt: values.receipt },
		isJson: values.json ?? false
	};
}

//#endregion
//#region cli/recount-clients.ts
/**
* A public Fantom node takes about 25 s to answer the DelegateRegistry's logs since its
* deployment. viem's 10 s default would time out, retry it six times, then narrow the range.
*/
const REQUEST_TIMEOUT_MS = 6e4;
/**
* Typed as a plain client, as the api does: each chain's own formatters change only what the
* recount never reads.
*/
const clientOf = (chain, url, retryCount) => createPublicClient({
	chain,
	transport: http(url, {
		timeout: REQUEST_TIMEOUT_MS,
		...retryCount !== void 0 && { retryCount }
	})
});
/** The clients of a recount, over the nodes it was given: Ethereum and Base, then any older chain. */
function recountClients(nodes, retryCount) {
	return {
		ethereum: clientOf(mainnet, nodes.ethRpc, retryCount),
		base: clientOf(base, nodes.baseRpc, retryCount),
		...nodes.polygonRpc && { polygon: clientOf(polygon, nodes.polygonRpc, retryCount) },
		...nodes.sonicRpc && { sonic: clientOf(sonic, nodes.sonicRpc, retryCount) },
		...nodes.fantomRpc && { fantom: clientOf(fantom, nodes.fantomRpc, retryCount) }
	};
}

//#endregion
//#region cli/format-recount.ts
const CHAIN_NAMES = Object.fromEntries([
	mainnet,
	base,
	polygon,
	sonic,
	fantom
].map(({ id, name }) => [id, name]));
const chainName = (chainId) => CHAIN_NAMES[Number(chainId)] ?? `chain ${chainId}`;
function signatureText(verdict) {
	if (verdict.status === "invalid") return `invalid (${verdict.problem})`;
	if (verdict.status === "unverifiable") return `unverifiable (${verdict.reason})`;
	return verdict.checkedOn ? `valid (contract on ${chainName(verdict.checkedOn.chainId)} at block ${verdict.checkedOn.blockNumber})` : "valid (recovered offline)";
}
const NOT_RECOMPUTED = "the archived voting power is counted";
function votingPowerText(report) {
	const { votingPower } = report;
	if (votingPower.status === "not-recomputed") {
		if (votingPower.reason === "missing-node") return `not recomputed (no node for ${votingPower.chainIds.map(chainName).join(", ")}; give one to read it): ${NOT_RECOMPUTED}`;
		if (votingPower.reason === "service-offline") return `not recomputed (${votingPower.strategies.join(", ")} read a service that is no longer online): ${NOT_RECOMPUTED}`;
		return `not recomputed (${votingPower.reason}): ${NOT_RECOMPUTED}`;
	}
	return `recomputed at ${Object.entries(votingPower.referenceBlocks).map(([chainId, block]) => `${chainName(chainId)} block ${block}`).join(", ")}`;
}
const scoresText = (scores) => `[${scores.join(", ")}]`;
function ballotProblems(ballot) {
	const problems = [];
	if (ballot.signature.status !== "valid") problems.push(`signature ${signatureText(ballot.signature)}`);
	if (ballot.refusal) problems.push(`refused by the intake rules (${ballot.refusal})`);
	if (ballot.isVotingPowerEqual === false) problems.push(`voting power ${ballot.archivedVotingPower} archived, ${ballot.recountedVotingPower} recounted`);
	if (ballot.receipt === false) problems.push("receipt not signed by the receipt key");
	return problems.map((problem) => `    ${ballot.id} (${ballot.voter}): ${problem}`);
}
const count = (ballots, test) => ballots.filter(test).length;
/** The recount of one proposal, as the command line prints it. */
function formatRecount(report) {
	const { ballots } = report;
	const lines = [
		`Proposal ${report.proposalId} (${report.source}): ${report.verdict.toUpperCase()}`,
		`  Proposal signature: ${signatureText(report.signature)}`,
		`  Voting power: ${votingPowerText(report)}`,
		`  Ballots: ${ballots.length}, ${count(ballots, (b) => b.signature.status === "valid")} valid, ${count(ballots, (b) => b.signature.status === "invalid")} invalid, ${count(ballots, (b) => b.signature.status === "unverifiable")} unverifiable, ${count(ballots, (b) => b.isCounted)} counted`,
		report.published ? `  Published scores: ${scoresText(report.published.scores)} (total ${report.published.scoresTotal}, ${report.published.votersCount} voters)` : "  Published scores: none (the proposal is not closed, or was canceled)",
		`  Recounted scores: ${scoresText(report.recounted.scores)} (total ${report.recounted.scoresTotal}, ${report.recounted.votersCount} voters)`
	];
	if (report.areResultsEqual !== null) lines.push(`  Results: ${report.areResultsEqual ? "equal" : "DIFFERENT"}`);
	const problems = ballots.flatMap(ballotProblems);
	if (problems.length > 0) lines.push("  Ballots to look at:", ...problems);
	return lines.join("\n");
}
/** JSON of a report, block numbers as strings. */
const reportJson = (value) => JSON.stringify(value, (_key, entry) => typeof entry === "bigint" ? entry.toString() : entry, 2);

//#endregion
//#region src/recount/archive-receipt.ts
/**
* Whether a voter's receipt was signed by the api's receipt key (`signer`), and whether the archive
* holds the message it names, received at the same time. A receipt signed by the api but missing
* from the archive proves the api accepted a message it did not publish.
*/
async function checkReceiptInArchive({ archive, receipt, signature, signer }) {
	const id = receipt.id.toLowerCase();
	const isInArchive = [archive.proposal, ...archive.ballots].some((message) => message.id.toLowerCase() === id && toUnixSeconds(message.receivedAt) === receipt.receivedAt);
	return {
		isSignedByApi: await verifyReceipt({
			receipt,
			signature,
			signer
		}),
		isInArchive
	};
}

//#endregion
//#region cli/voter-receipt.ts
/**
* A voter's or an author's receipt, the api's JSON answer to their ballot or proposal, checked
* against the receipt key and looked up in the archive. A ballot's is also looked up in the
* recount; a proposal is not counted, so its `isCounted` is null.
*/
async function checkVoterReceipt({ text, archive, report, signer }) {
	const answer = voteMessageResponseSchema.parse(JSON.parse(text));
	const found = await checkReceiptInArchive({
		archive,
		receipt: {
			id: answer.id,
			receivedAt: toUnixSeconds(answer.receivedAt)
		},
		signature: answer.receipt,
		signer
	});
	if (answer.kind === "proposal") return {
		id: answer.id,
		kind: answer.kind,
		...found,
		isCounted: null
	};
	const ballot = report.ballots.find(({ id }) => id === answer.id);
	return {
		id: answer.id,
		kind: answer.kind,
		...found,
		isCounted: ballot?.isCounted ?? false
	};
}
const isReceiptBroken = (receipt) => !receipt.isSignedByApi || !receipt.isInArchive;
const countedText = (isCounted) => {
	if (isCounted === null) return "(the proposal)";
	return isCounted ? "and counted" : "and not counted";
};
const voterReceiptText = (receipt) => [
	`  Your receipt ${receipt.id}:`,
	receipt.isSignedByApi ? "signed by the receipt key," : "NOT signed by the receipt key,",
	receipt.isInArchive ? "in the archive" : "MISSING from the archive",
	countedText(receipt.isCounted)
].join(" ");

//#endregion
//#region cli/recount-output.ts
const EXIT_CODES = {
	confirmed: 0,
	mismatch: 1,
	error: 2
};
/**
* What the command line prints and the code it exits with: a mismatch, or a voter's receipt that
* the api did not sign or the archive does not hold, exits with 1.
*/
function recountOutput({ report, receipt, isJson }) {
	return {
		text: isJson ? reportJson({
			...report,
			receipt
		}) : [formatRecount(report), ...receipt ? [voterReceiptText(receipt)] : []].join("\n"),
		exitCode: report.verdict === "mismatch" || receipt !== null && isReceiptBroken(receipt) ? EXIT_CODES.mismatch : EXIT_CODES.confirmed
	};
}

//#endregion
//#region cli/votes-recount.ts
/**
* The ENS record is read on the Ethereum node the recount was given, through the universal
* resolver, as any ENS reader does.
*/
const nodeIo = (ethRpc) => ({
	readFile: (path) => readFile(path, "utf8"),
	isFile: (path) => stat(path).then((stats) => stats.isFile(), () => false),
	fetch: (url) => fetch(url),
	ensText: (name, key) => createPublicClient({
		chain: mainnet,
		transport: http(ethRpc)
	}).getEnsText({
		name: normalize(name),
		key
	})
});
async function main(argv) {
	if (isHelpRequest(argv)) {
		console.log(USAGE);
		return 0;
	}
	const args = parseRecountArgs(argv);
	const archive = await loadArchive(args, nodeIo(args.ethRpc));
	const report = await recountProposal({
		archive,
		clients: recountClients(args),
		...args.receiptSigner && { receiptSigner: args.receiptSigner }
	});
	const receipt = args.receipt && args.receiptSigner ? await checkVoterReceipt({
		text: await readFile(args.receipt, "utf8"),
		archive,
		report,
		signer: args.receiptSigner
	}) : null;
	const { text, exitCode } = recountOutput({
		report,
		receipt,
		isJson: args.isJson
	});
	console.log(text);
	return exitCode;
}
main(process.argv.slice(2)).then((code) => process.exit(code), (error) => {
	console.error(error instanceof Error ? error.message : error);
	process.exit(EXIT_CODES.error);
});

//#endregion
export {  };