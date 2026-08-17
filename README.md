# Formal development and verification artifact

Accompanies

> **Tensor constructions for Euler magic matrices and proper examples of
> orders 9, 27, 81 and 243**
> Sanjit Singh Mehat

This repository contains everything needed to check the paper's formal and
computational claims, and nothing else. It is not the research repository.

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
PROVENANCE.md   where these files came from, and the one file that was edited
MANIFEST.sha256 SHA-256 of every file here
```

## The reproducibility gates

### 1. Kernel-check the formal development

```
lake exe cache get                 # optional but strongly recommended: prebuilt Mathlib
scripts/build_lean_bounded.sh 2    # complete build, at most two pending Lean roots
lake env lean src/AxiomTrace.lean 2>&1 | tee /tmp/run004-axioms.txt
python3 scripts/verify_axiom_trace.py /tmp/run004-axioms.txt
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

Pure Python 3, standard library only, no third-party packages. It reads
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

### 3. Verify repository integrity

```
python3 scripts/verify_manifest.py
```

This checks both parts of the manifest contract: its path set is exactly the
standalone repository's tracked files other than `MANIFEST.sha256`, and every
SHA-256 matches. `--write` exists only for an intentional packaging change;
never use it to make unexplained source drift disappear.

## Reading the Lean sources

Two things will look odd to a reader coming from the paper, and neither is a
defect.

**The header comments refer to an internal run-numbering scheme.** Phrases such
as "Run 004" and "Run 005" in the module docstrings belong to the research
process that produced the development and correspond to nothing in the paper.
In particular, the order-6 result mentioned in some headers is separate,
contemporaneous work that this paper does not use. The docstrings are not
load-bearing; the mathematics is in the declarations, and `CLAIM_MAP.md` gives
the correspondence to the paper. These files are shipped unedited so that they
can be checked against the archived artifact hash recorded in `PROVENANCE.md`.

**Numbering in the docstrings does not track the paper's.** The paper's theorem
numbers changed during revision; `CLAIM_MAP.md` is authoritative.

## Scope

The development formalises the four existence results and the two instances of
the construction used to obtain them. It does **not** formalise Theorem 3.4 in
its general form (arbitrary `k` and `L`), Theorem 3.5, or Proposition 3.7; those
are paper proofs, checked computationally by `checker/`. `CLAIM_MAP.md` marks
each case explicitly, and §8 of the paper says the same.

One limitation is recorded in the paper and repeated here: the order-243
certificate is kernel-verified in the archived development, but was **not**
rebuilt while preparing the paper, because that environment had no Mathlib
build. Its witness *was* reproduced there by exact integer arithmetic. Building
`EulerOrder243` from this artifact is what closes that gap, and is the single
most useful thing a referee can run.

## Licence

Apache License 2.0 — see `LICENSE` (the unmodified Apache text) and `NOTICE`
(copyright and scope). It covers the material authored for this repository: the
Lean sources under `src/`, the checker, the data and scripts, the build
configuration and this documentation.

It relicenses nothing else. Mathlib and the Lean toolchain are **external
pinned dependencies**, fetched at build time and not vendored here; each carries
its own terms. `NOTICE` says so explicitly.

## Continuous integration

`.github/workflows/verify.yml` performs the whole check from the pinned inputs
alone, and fails closed at every step. The `integrity` job checks the exact
manifest and two deterministic full checker runs; the `lean` job uses the same
two-root bounded build and exact axiom-trace verifier documented above. Both are
described in `PROVENANCE.md`.
