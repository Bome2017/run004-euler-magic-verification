# Tensor verification supplement

Sanjit Singh Mehat · Independent Researcher

The formal sources come from the author’s [v1.0.0 release](https://github.com/Bome2017/run004-euler-magic-verification/releases/tag/v1.0.0). Revision v1.1.1 also updates the verification code and the bounded-ratio replay. See the [manuscript and reproduction guide](README.md) and [scope of verification](CLAIM_MAP.md).

## What is here

```
src/            45 Lean 4 modules (44 copied verbatim, AxiomTrace.lean written for this artifact)
checker/        an independent Python 3 checker + its expected output
data/           witness and verification data from the original development
scripts/        original verification scripts + repository integrity/build tools
lean-toolchain  pinned Lean version
lakefile.toml   library targets
lake-manifest.json  pinned Mathlib revision
CLAIM_MAP.md    every claim in the paper -> what establishes it
VERIFICATION-PROVENANCE.md  where these files came from, and the original development and public release
MANIFEST.sha256 SHA-256 of the verification files
```

## The reproducibility gates

### 1. Kernel-check the formal development

```
lake exe cache get                 # optional but strongly recommended: prebuilt Mathlib
scripts/build_lean_bounded.sh 2    # complete build, at most two pending Lean roots
lake env lean src/AxiomTrace.lean 2>&1 | tee axioms.txt
python3 scripts/verify_axiom_trace.py axioms.txt
```

Do not replace the bounded build command with a cold `lake build AxiomTrace` on
a memory-constrained machine. Lake 5.0.0 has no job-count command-line option;
from a cold tree it schedules all 27 independent order-243 row certificates at
once. The supplied script builds shared dependencies first and presents at most
two unfinished row targets to Lake at a time. Pass `1` instead of `2` for the
most conservative build.

`AxiomTrace` prints `#print axioms` for all 39 Lean declarations named by
`CLAIM_MAP.md`. Individual declarations can use fewer axioms, but the union must
be exactly

```
propext, Classical.choice, Quot.sound
```

and every requested declaration must produce exactly one report. Anything else
— in particular `sorryAx`, an extra axiom, or a missing report — fails the
verification script.

Requirements: Lean `v4.28.0` as pinned in `lean-toolchain`, and roughly 8 GB of
RAM. The order-243 certificate is large; `lakefile.toml` already sets
`--tstack=4000000` for it, and building that module alone can take on the order
of an hour on a laptop. Orders 9, 27 and 81 build in minutes.

To check one of the smaller orders after fetching the cache:

```
lake build +EulerOrder9      # or +EulerOrder27, +EulerOrder81
```

### 2. Re-verify the numbers independently

```
python3 checker/verify_paper_claims.py
```

Pure Python 3, standard library only, no third-party packages. It implements
Definition 1.1 from the paper, rebuilds every witness from the printed factors,
and re-derives every constant, sharing no code with either the search that found
the witnesses or the Lean development. It ends with

```
ALL CHECKS PASSED; all fault-injection controls fired.
```

and exits non-zero otherwise. `checker/expected_output.txt` is a full reference
run. Add `--fast` to skip the order-2187 distinct-product check (4 782 969
products, the only slow step); the full run takes about a minute.

To verify deterministic output as CI does, capture a second full run and compare
both runs to one another and to `checker/expected_output.txt`.

The **controls** matter as much as the checks. Each is a deliberate fault that
*must* fail — for instance the plain unreindexed Kronecker product must **not**
be Euler magic, and `L₉ ⊕ L₉ ⊕ I₂` must **not** satisfy the support condition
(★). A run in which a control fails to fire is reported as an error, because it
would mean the checks have no teeth.

For the auxiliary separation calculation, run `python3 -B scripts/seed_separation.py` from the repository root and compare the output with `data/seed_separation.out`. It uses the recovered quaternion generator and orders the ratios exactly as rational numbers. The table displays the maximizing ratio to four decimal places. See [verification provenance](VERIFICATION-PROVENANCE.md) for the original archive identification.

### 3. Check the archive

From this directory, run `shasum -a 256 -c MANIFEST.sha256`. In a standalone Git checkout of this release, `python3 scripts/verify_manifest.py` also checks that the tracked verification files are listed. The [public workflow run](https://github.com/Bome2017/run004-euler-magic-verification/actions/runs/31995909696) records the passing build, including order 243, and all 39 axiom reports. The SHA-256 manifest for this edition covers the documentation revisions.

The original [license](LICENSE) and [NOTICE](NOTICE) remain in force. The Lean toolchain and Mathlib retain their own licenses.

The package-level [SHA256SUMS](SHA256SUMS) also covers the manuscript, citation metadata, documentation and verification manifest. To check all release files after extraction, run `shasum -a 256 -c SHA256SUMS` from the repository root.
