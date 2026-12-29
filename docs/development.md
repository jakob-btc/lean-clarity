# Development

## Checks

The proofs need Docker and Python 3. The first run downloads Lean (about 660 MB), and the three sBTC contracts that the hBTC proofs
use, and checks their SHA-256.

```bash
scripts/check.sh
```

This builds the library, the examples and the hBTC proofs. `scripts/lean.sh lake build` leaves out hBTC.

The comparison with the official VM also needs the Clarinet SDK, which `harness/package-lock.json` pins; 4.3.0 supports epoch 4.1,
which mainnet runs now. It fails on any difference, and if the calls miss a branch of an example or an outcome of a supported
built-in that [`harness/unreached.json`](../harness/unreached.json) doesn't explain.

```bash
npm ci --ignore-scripts --prefix harness
scripts/compare.sh
```

With the traces of `compare.sh` recorded, this plants bugs in copies of the examples, the model, the parser and the loader's checks, and checks
that each is caught:

```bash
scripts/mutants.py
```

It plants bugs in the three experimental commands, too. It also takes the number of parallel jobs, and parts of the names of the bugs to plant.

CI runs `check.sh` and the comparisons on every pull request, for the library and for hBTC. It doesn't run the planted bugs.

Random contracts, for a first seed, a number of seeds and the programs for each. It fails on any difference, and a seed always makes
the same contracts. More than about 40 programs for one seed can hang the simulator.

```bash
scripts/fuzz.sh 1 8 25
```

Real contracts from mainnet, listed in `harness/corpus.json`. This downloads them, then compares how they are read with the official
parser, loads them, and counts what goes wrong. After that it deploys each with everything it uses, makes random calls on the VM and in
the model, and fails if any result differs. A number after the command chooses other calls. `JOBS=12` makes it faster on a large machine.
At the end, it compares what `clarity check` says of the contracts with what those calls did.
[What it found](model.md#real-contracts).

```bash
node harness/corpus.mjs fetch
scripts/corpus.sh
```

This compares the answers of `clarity explore` with every recorded call: exactly one of its outcomes must apply, with the VM's result and
storage, unless something decides that it names as not followed. `compare.sh` and `fuzz.sh` run it for their own recordings.

```bash
scripts/explore.sh
```

This holds what `clarity post-conditions` suggests against every recorded call that succeeded, by the chain's own rule. It fails if the chain
would have refused one. `compare.sh` and `fuzz.sh` run it, too.

```bash
scripts/post-conditions.sh
```

This checks `clarity prove` on properties whose answers are known. Many are false in ways that are easy to miss. None of these may be called
proved, no true one may be called broken, and what is called broken must be so on the VM. Lean must confirm most of the proved ones, and refuse a proof once its contract is changed.
`compare.sh` runs it, too.

```bash
scripts/prove.sh
```

## Release

Set the new version in `lakefile.toml` and in `cli/Main.lean`, merge, and push the tag `v` and the version. The release workflow builds `clarity` for
Mac and Linux, tries each on a machine without Lean, and publishes the release with the files. A pull request that changes the workflow or the Lean version
does the same, without publishing. The GitHub Action in `action.yml` downloads the file
of the version in `lakefile.toml`, so it has to be used at the tag of a release. The Mac files are for macOS 15 and later. For a new Lean, change the hashes in
`scripts/Dockerfile` and in the workflow.

## Layout

| Path | Contents |
| --- | --- |
| `Clarity/` | The library: syntax, parser, interpreter, contract loader and tactics |
| `cli/` | The command `clarity` |
| `Examples/` | Small contracts and their proofs |
| `hbtc/` | The hBTC proofs, as a project that uses the library |
| `Tests.lean` | What the loader and the source checks must refuse, and what the command `clarity` must say |
| `harness/` | Recording calls on the official VM, and replaying them in Lean |
| `scripts/` | The commands above, and the pinned Lean image |
