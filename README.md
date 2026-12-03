# votes-recount

Recount a Parallel governance vote yourself, from its archive on IPFS and your own Ethereum and Base
nodes, without the Parallel website or its api.

Parallel governance votes on [app.parallel.best/votes](https://app.parallel.best/votes). Proposals
and ballots are messages signed in the voter's wallet, checked and stored by Parallel's api, then
pinned to IPFS. The votes of the Snapshot space `parallel-protocol.eth`, since April 2021, were
imported with the signed messages Snapshot still served. Once a vote is final, its archive holds
everything needed to redo the result: the proposal and every ballot with their signatures, the
reference blocks of the voting power, the published scores, and the signed moderation actions. This
tool redoes the result and tells you whether it matches.

## Run it

You need Node 22 or later, with npm.

```bash
git clone https://github.com/parallel-protocol/votes-recount.git
cd votes-recount
npm ci --ignore-scripts
node votes-recount.mjs <archive> --eth-rpc <url> --base-rpc <url>
```

`npm ci` installs the two libraries the recount uses, `viem` and `zod`, and the packages they need,
all at the exact versions `package.json` pins, the ones Parallel tested the recount with, and checks
each against the hash `package-lock.json` holds. To keep using the exact code you read,
`git checkout` its commit before `npm ci`.

`<archive>` is the archive's CID or a file holding it. Both are on the proposal's page, in **Recount
This Vote**: the link to the archive on IPFS, and a download of Parallel's copy for when no gateway
answers.

### From the ENS name alone

`<archive>` can also be the proposal's id (`0x…`). The recount then needs nothing from Parallel's
website or api:

1. it reads the text record `parallel.votes.index` of `parallel-protocol.eth` on your Ethereum node
   (`--eth-rpc`): `ipfs://<cid>`, the CID of the latest index of the closed votes;
2. it reads that index, which lists each vote's archive by its CID and links the index before it;
3. it reads the proposal's archive and recounts it.

```bash
node votes-recount.mjs 0x<proposal id> --eth-rpc <url> --base-rpc <url>
```

The recount checks that the archive is the one of the proposal you asked for, and that the bytes of
the index and of the archive are the content of their CID, whatever gateway serves them: Parallel's
documents up to 256 KiB are a single block whose CID is the sha-256 of its bytes. A larger archive
is split in blocks, which only an IPFS node checks: pass your own as `--gateway` (for example
`http://127.0.0.1:8080/ipfs`) not to trust the gateway with it.

## Nodes

Every node must serve historical state: balances are read at the proposal's reference blocks, and a
contract signature (a Safe) at the block it was made in. Ethereum and Base are required. Older
proposals also read other chains:

| Option | Chain | Needed for |
| -- | -- | -- |
| `--eth-rpc` | Ethereum | every proposal |
| `--base-rpc` | Base | every proposal |
| `--polygon-rpc` | Polygon | proposals before August 2026 |
| `--sonic-rpc` | Sonic | proposals from June 2025 to July 2026 |
| `--fantom-rpc` | Fantom | proposals before June 2025 |

Without a node for a chain the proposal needs, its voting power is not recomputed: the archived
voting power is counted, and the report says so.

Public endpoints, all rate-limited. On 1 December 2026, a recent vote was recounted in full with
`https://eth-mainnet.public.blastapi.io` or `https://rpc.mevblocker.io` for Ethereum, and
`https://mainnet.base.org` for Base. On Ethereum, `https://eth.drpc.org` hit its rate limit before
the end, the `publicnode` endpoints do not serve historical state, and `https://1rpc.io/eth` is
closed. For the older chains, these serve historical state: `https://polygon.drpc.org`,
`https://rpc.soniclabs.com`, `https://rpcapi.fantom.network`.

Proposals before June 2025 that counted delegations rebuild them from the logs of Snapshot's
DelegateRegistry since its deployment, on Ethereum, Polygon and Fantom. A node that answers wide
`eth_getLogs` ranges reads them in one query (for example `https://mainnet.gateway.tenderly.co` and
`https://polygon.gateway.tenderly.co`); on a node that refuses them, the range is narrowed until it
answers, which takes longer.

## What it checks

1. **Signatures.** The proposal's and every ballot's, against the address that signed them.
   - Ballots cast on Parallel: the signed message is rebuilt from the archived fields, so a field
     changed after signing does not match its signature. A contract signature (a Safe) is checked
     on chain at the block the api recorded, since a Safe's owners change over time.
   - Content a moderator removed because the law requires it: the archive keeps the keccak256 of
     each removed text, which is what EIP-712 signs for a string, and the message is rebuilt with
     it in place of the text. Its signature, choice and every other field are checked
     as before; only the text is gone. Such an archive is version 2, and lists the signed removal
     with its reason. An older release of this recount refuses it.
   - Ballots imported from Snapshot: under Snapshot's own EIP-712 domain and the message types its
     sequencer accepted, or the `personal_sign` message of a 2021-2022 vote. The signed content must
     be the archived ballot (voter, proposal, choice, time, space). A contract signature is checked
     on Ethereum at the block of its time of receipt, then at the latest block.
2. **Voting power.** Each voter's, read again from the chains with the strategies the proposal
   froze, as Snapshot read them:
   - since June 2025, the Parallel voting power sources (sPRL, and PRL in sPRL2: sPRL2V2 in its
     Balancer pool, and since December 2026 sPRL2V3 in its FrontierFi pool), including the
     earlier sPRL contracts on Polygon and Sonic. The reference time is the archive's
     `referenceTimestamp`, or, for a proposal imported from Snapshot, the time of its Ethereum
     block. A chain listed in the archive's `referenceBlocks` is read at that block, any other
     chain at its last block at or before the reference time. The sPRL contracts count votes by
     timestamp, so they are asked for the votes at that block's time; the PRL in each pool is
     read from the Vault that holds it (Balancer's, or FrontierFi's) at that block;
   - before June 2025 (the Mimo era): MIMO and vMIMO balances on Ethereum, Polygon and Fantom, and
     delegations rebuilt from the events of Snapshot's DelegateRegistry
     (`0x469788fE6E9E9681C6ebF3bF78e7Fd26Fc015446`). As Snapshot did, Ethereum is read at the
     proposal's block, and the other chains at their first block at or after that block's time.
3. **Intake rules.** For ballots cast on Parallel, the rules the api applied, replayed in the order
   the ballots arrived: signing window, signed and received within the voting period, newer than
   the voter's latest ballot, no revote in the same second, valid choice, reason length, message
   size, voting power above zero. A canceled vote has no final result, so it is `not-final`.
4. **Tally.** Each voter's latest ballot, counted with the proposal's voting system, compared with
   the published final scores.
5. **Receipts**, with `--receipt-signer`: every receipt in the archive against the api's receipt
   key, whose address is `0x065d95F6F5Dd6328a9B6a3F25558CCfafB2225A2`. Add `--receipt` with the
   file you saved after voting or publishing a proposal (**Save Receipt**) to check your own:
   signed by that key, held by the archive with the same time of receipt, and, for a ballot,
   whether it counts (a later ballot of yours replaces it).

## What it cannot check

Some of the imported history can no longer be verified, and is counted as it was:

- **Lost signatures.** 87 signed messages imported from Snapshot (6 proposals and 81 ballots,
  almost all from 2022) are no longer on IPFS. Their signature cannot be checked again, and the
  recount reports them as unverifiable. None of them changes a result.
- **Safe approvals.** 17 ballots from 2022 were approved on chain by a Safe, with an empty
  signature (`0x`), and no node can still find that approval. The recount reports them as
  unverifiable.
- **Split delegations.** PGP-27 and PIP-49 (May 2025, 21 ballots) used `split-delegation`, whose
  numbers came from a delegation service that is no longer online. Their voting power is not
  recomputed: the archived voting power is counted.

## Verdicts

| Verdict | Meaning | Exit code |
| -- | -- | -- |
| `confirmed` | Every check passes and the scores match. | 0 |
| `confirmed-with-unverifiable` | Every check passes and the scores match, but some signatures could not be checked. | 0 |
| `not-final` | The vote is not closed, or was canceled. | 0 |
| `mismatch` | A signature, a voting power, an intake rule, a receipt or a score does not match. | 1 |

A voting power that is not recomputed (no node for a chain, a service no longer online) is named in
the report and leaves the verdict as it is. A receipt you pass with `--receipt` that the api did not
sign, or that the archive does not hold, exits with 1. An error (a missing or unknown option, a
node that cannot be read, an archive or a receipt file that does not decode) exits with 2.

## Options

The main ones; `node votes-recount.mjs --help` prints them all.

```
node votes-recount.mjs <archive> --eth-rpc <url> --base-rpc <url> [options]

  --polygon-rpc <url>       a Polygon node, for proposals before August 2026
  --sonic-rpc <url>         a Sonic node, for proposals from June 2025 to July 2026
  --fantom-rpc <url>        a Fantom node, for proposals before June 2025
  --gateway <url>           the IPFS gateway a CID is read through
                            (default https://parallel-votes.myfilebase.com/ipfs)
  With a proposal id:
  --ens-name <name>         the ENS name of the index (default parallel-protocol.eth)
  --ens-key <key>           the text record that holds the index (default parallel.votes.index)
  --receipt-signer <addr>   the address of the api's receipt key: checks every receipt
                            (0x065d95F6F5Dd6328a9B6a3F25558CCfafB2225A2)
  --receipt <file>          the receipt you saved after voting or publishing a proposal:
                            finds it in the archive; needs --receipt-signer
  --json                    print the report as JSON
  -h, --help                show this usage
```

## The code

`votes-recount.mjs` is built from Parallel's governance code at each release and pushed here as is.
That source is not public: this file is what you can read and check. It holds the recount alone,
about 2,800 lines, not minified; what it imports besides Node itself comes from `viem` and
`zod`, public libraries installed from npm. Each commit names the Parallel release it was built
from.

This repository holds only what a release publishes: `votes-recount.mjs`, `package.json`,
`package-lock.json`, this README and the licence. Changes are made in Parallel's source and
published with the next release, so pull requests are not merged here. To report a recount that does
not match, or anything else, open an issue.

## License

[MIT](./LICENSE). `viem`, `zod` and the packages npm installs with them come under their own
licences.
