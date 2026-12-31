# Reproducing HPGen in Lean 4

[中文](REPRODUCE.zh.md) · [Assembled theorem](lean/GlnAssembly.lean) · [Manuscript theorem](lean/independent/Release.lean) · [Fresh type and axiom checks](reproduction/records/release-check/Check.log) · [Original kernel replay](reproduction/records/reviewed-kernel.log)

## What was checked

The original root is `HPGen.Gln.assembled : HPGen.Conclusion`. It applies the proved theorem `GaussianFoundations.Join.weilBound ℚ` to `HPGen.Gln.actualComplete`. The original replay covers **647 modules** from this root. The [statement](lean/HPGenComplete.lean) contains the real kernel, the counted self-adjoint operator, its compact inverse and a regularized diagonal product.

The paper also uses `HPRelease.integerSource`. This downstream theorem imports [Arithmetic](lean/independent/Arithmetic.lean) and [Probe](lean/independent/Probe.lean), combines the statements using uniqueness of the inverse and records finite-dimensional eigenspaces. It has no remaining premise. The input is an integer counting function, Laplace integration, Gamma factors and real-axis operations. The proof identifying the kernel and proving positivity uses the previous development. These files lie outside the original 647-module replay. A separate Lean check covers them.

## Start with a source-only check

Run from the directory containing this document. Use Python 3.9 or newer. The driver uses only the standard library. Commands below use `python` for the chosen interpreter. The driver never fetches dependencies.

```sh
python reproduction/reproduce.py verify
python reproduction/reproduce.py prepare --work ../hp-work
python -B reproduction/test_reproduce.py
```

The first command verifies all 586 original Git blob IDs, applies the 72 compatibility changes in memory with strict context checks, verifies the SHA-256 digests of all 647 effective sources and checks that their import graph is precisely the closure of `GlnAssembly`. The second writes these sources beneath `../hp-work/src`. Use a short, private, empty or new work directory and keep it outside the release tree. The script accepts a previous work directory with its own marker. The tests use a stand-in compiler for the dependency scheduler, exercise resumption and reject a modified patch context and corrupted output. They do not check Lean proofs.

[Upstream provenance](reproduction/upstream/README.md) lists the original [gln revision](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) under Apache 2.0. The release includes 586 original files in [gln-586.zip](reproduction/upstream/gln-586.zip), the [license](reproduction/upstream/LICENSE), a [separate patch](reproduction/upstream/gln-4.36.patch), [commit and import inventory](reproduction/upstream/closure.json) and [individual change digests](reproduction/upstream/gln-4.36.json). To verify against your own raw upstream tree, add `--gln PATH_TO_CHECKOUT` to any command. Disable Git line-ending conversion and check out commit `9924a353b78b2920c20fdf585ae0e302d6206451`. The driver reads the tree without modifying it. Preserve bytes on extraction. Line-ending changes break verification.

## Prepare the base environment

- Use the native Lean 4.36.0 executable at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Pass the path to the actual executable to `--lean`.
- Supply a trusted prebuilt Lake packages directory to `--packages`. Its direct children must be the nine Git checkouts in [base-lock.json](reproduction/base-lock.json), including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each built library is read from `PACKAGE/.lake/build/lib/lean`. The checkout of `Cli` is pinned but a built `Cli` directory was absent in the reference setup and is optional. Git is required for the revision checks.
- A [Lake project](reproduction/base/lakefile.toml) and [manifest](reproduction/base/lake-manifest.json) are provided for the **base only**. To prepare the base separately, copy that folder to a writable location, provision the exact pinned checkouts from local mirrors under its `.lake/packages`, and run `lake build Mathlib` there using the pinned toolchain and your normal offline or domestic-mirror configuration. Do not refresh the manifest. Use the resulting `.lake/packages` as the argument below. A trusted prebuilt checkout can instead be reused directly. The release contains no Lean executable or Mathlib cache.
- The wrapper compares the Lean version and Git HEADs and checks the presence of the built libraries. Integrity of the base source worktrees and compiled libraries is part of the trust boundary. For an independent check, use clean checkouts and rebuild that base.

## Build the project and run the checks

The following shell example uses paths supplied by the reviewer. Replace the two example paths before running it.

```sh
LEAN=/opt/lean-4.36.0/bin/lean
PKGS=/work/hpgen_base/.lake/packages
run_hp() {
  python reproduction/reproduce.py "$@" --lean "$LEAN" --packages "$PKGS" --work ../hp-work
}
run_hp base
run_hp build
run_hp check
run_hp audit
run_hp replay
```

In PowerShell use an array of arguments. A single `all` invocation runs the build, extended audit including the paper theorem, and original-root replay.

```powershell
$hpOptions = @('--lean','C:/lean/bin/lean.exe','--packages','C:/hpbase/.lake/packages','--work','C:/hpwork')
python reproduction/reproduce.py base @hpOptions
python reproduction/reproduce.py all @hpOptions
```

| Action | Evidence produced |
|---|---|
| `base` | Check Lean, the nine package revisions and base paths. |
| `build` | Compile 647 modules in dependency order. The default is one module at a time with two Lean threads. Use `--jobs N` and `--threads M` where memory permits. |
| `check` | Recompile Arithmetic, Probe and Release, then run [Check.lean](reproduction/Check.lean) to print the four declarations and their axioms. |
| `audit` | Include `check`, compile Early, PortChecks and Resolvent and run the two proof-term walks [Trace](lean/independent/Trace.lean) and [TraceArithmetic](lean/independent/TraceArithmetic.lean). |
| `replay` | Compile [AuxContracts](reproduction/AuxContracts.lean), then run [ReplayReviewed](reproduction/ReplayReviewed.lean) on GlnAssembly and HPGen.Gln.assembled over the supplied Mathlib base. |
| `all` | Run `build`, `audit` and `replay`. |

The build uses `-DmaxHeartbeats=600000` for the upstream port and `-DautoImplicit=false -DwarningAsError=true` for HPGen. A failed command exits nonzero. Inspect `WORK/logs/`. Successful modules have receipts recording the source, base lock, dependency digests and output hash. Rerun the build after interruption. Use a fresh work path if your base artifacts change. Objects produced on a new system can have different bytes. Subsequent checks on a fresh build use its own `WORK/built.json`.

## Distinguish verification runs

**Release check.** With an existing byte-identical snapshot, add `--lib PATH_TO_REFERENCE_LIB` to `check`, `audit` or `replay` in a separate work directory. This verifies all 647 object hashes against [objects.json](reproduction/records/objects.json). This optional route uses the original objects read-only. The release ships no precompiled proof library. For this edition we used the snapshot path for `check` and reran the three downstream compilations and final import. The [release log](reproduction/records/release-check/Check.log) records `HPGen.Gln.assembled`, `HPIndependent.sourceModel`, `HPIndependent.projection` and `HPRelease.integerSource`. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

**Original replay.** The [recorded build](reproduction/records/status.json) and [kernel log](reproduction/records/reviewed-kernel.log) cover the 647-module root. The replay examined 28,618 distinct declarations and skipped 26 unsafe or partial auxiliary entries under Lean's replay rules. The recorded dependency review did not find these entries in the root proof. It checked two flagged auxiliary propositions against separately written contracts and replayed two versions of one same-typed equality proof. The final walk reached 117,028 declarations. The expected acceptance line is `Kernel replay accepted HPGen.Gln.assembled`. The release check did not repeat the full build and replay.

**What the evidence means.** [Trace.log](reproduction/records/Trace.log) and [TraceArithmetic.log](reproduction/records/TraceArithmetic.log) distinguish the definitions from their identification proofs. [reviewed.json](reproduction/records/reviewed.json) records the flagged dependencies. Reference counts refer to this toolchain. The audit follows actual named constants. It cannot classify all mathematical equivalents of RH. In particular, `HPIndependent.early` already derives RH from the upstream arithmetic input via translation density. This rules out claiming an independent proof based solely on the final operator. The [compatibility table](reproduction/records/patches.tsv) documents the port. The replay applies to the specified Lean 4.36.0 sources. It does not certify equality of every elaborated implicit argument against a second build on the original toolchain.

