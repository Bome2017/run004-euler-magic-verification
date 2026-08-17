# Provenance

Where every file here came from, and what was changed. The short version: the
Lean sources are byte-for-byte copies of the archived development, with one
named exception, and three build files were adjusted for packaging.

## The archived development

```
form        gzip tar archive of the research output
SHA-256     8ee83fd290ec920a3fe16c5563159b76f04841fde1fdc2a22d1acde9333f40a8
bytes       1874496
files       173
Lean        48 modules under work/lean/
            (51 .lean files in the archive overall; see the note below)
```

This is the artefact cited in §8 of the paper. **It is not this repository.**
This repository is a purpose-built subset: 44 of those 48 modules, plus data,
scripts and a checker. Its own hash therefore differs, and nothing here should
be compared against `8ee83fd2…` as a whole — compare the individual files,
whose SHA-256 values are in `MANIFEST.sha256`.

> **Note on the module count.** The archive contains **51** files with a `.lean`
> extension, but only **48** of them are under `work/lean/`. The other three are
> `RequestProject/Main.lean`, `bundle/aristotle_run_004/formal/Main.lean` (both
> build scaffolding) and `bundle/aristotle_run_004/formal/EulerMagic6.lean` (the
> order-6 development, separate work).
>
> Earlier drafts of this file, and §8 of the manuscript as sent for review, say
> "51 modules under `work/lean/`". That is wrong: 51 is the archive-wide count of
> `.lean` files, 48 is the count under `work/lean/`. The error originated in an
> internal recovery note and was propagated. It is corrected here; the manuscript
> is frozen and was **not** edited, so this discrepancy stands until the
> post-review revision. Nothing else depends on the number — the import closure
> was computed from the `import` graph, not from a count.

## `src/` — copied verbatim, except one file

44 of the 45 modules are **byte-identical** to their counterparts in the archive;
this has been checked file by file. They are the transitive import closure of

```
EulerOrder9  EulerOrder9Instance  EulerOrder27  EulerOrder81
EulerOrder243  EulerThreePow
```

computed from the `import` graph rather than selected by hand.

**`src/AxiomTrace.lean` is the one exception.** It was written for this
artifact. The archive's own `AxiomTrace.lean` additionally traces order-6
declarations belonging to separate contemporaneous work that this paper does
not use, and importing it would drag `EulerKroneckerWitness` and
`EulerSpectrumWitness` into the build for no reason. The replacement traces
exactly the declarations the paper cites. It contains no mathematics — only
`import` and `#print axioms` lines — so it cannot affect what is proved.

### Excluded from the archive's 48 `work/lean/` modules

| Module | Why |
|---|---|
| `AxiomTrace` | replaced, see above |
| `EulerSpectrumOrder6`, `EulerSpectrumWitness`, `EulerKroneckerWitness` | order-6 material; separate work, not used by this paper, and not in the import closure |

Nothing else was left out. In particular every module reachable from the four
existence theorems is present, including all 27 `EulerOrder243Rows*` files and
the two large certificates.

## Build files — adjusted, and how

| File | Change |
|---|---|
| `lean-toolchain` | copied unmodified (`leanprover/lean4:v4.28.0`) |
| `lake-manifest.json` | parsed and reserialised, with **one semantic field changed**: the root package `name`, `RequestProject` → `EulerMagicArtifact`. The `packages` array and all other values are unchanged, so the Mathlib pin `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and every transitive dependency revision are exactly as in the archive. |
| `lakefile.toml` | **regenerated.** The archive's lakefile declares libraries for all 48 `work/lean/` modules plus Aristotle scaffolding (`RequestProject`). This one declares exactly the 45 modules shipped here, with `srcDir = "src"`. The `moreLeanArgs` stack settings were carried over programmatically rather than retyped: `--tstack=200000` for `EulerOrder81`, `EulerOrder81Cert`, `EulerOrder243`, and `--tstack=4000000` for `EulerOrder243Cert`. |

## Interrupted build and bounded recovery

The initial finalisation attempt used an unbounded cold `lake build`. Lake 5.0.0
has no job-count CLI option, so it launched the 27 independent
`EulerOrder243Rows*` certificates together. Before Lean produced a verdict, the
host suffered a macOS userspace-watchdog panic: WindowServer had not checked in
for approximately 120 seconds and `watchdogd` was the panicked task. The
attempt is therefore an **infrastructure failure with an indeterminate build
result**, not a Lean, theorem, or certificate failure. No mathematical
conclusion was drawn from it.

The successor clean-clone reproduction uses
`scripts/build_lean_bounded.sh 2`. It builds shared dependencies singly and
presents at most two unfinished order-243 row modules to Lake at once. The
eventual result, wall time, host-neutral command receipt, and exact tested commit
are recorded in the annotated local Git tag `reproduced-local-2026-08-16` and
the finalisation report, rather than changing this self-hashed source tree after
the decisive build.

## Repository packaging

These files belong to this repository and have no counterpart in the archive.

| File | Notes |
|---|---|
| `LICENSE` | The Apache License 2.0, reproduced **verbatim** from `apache.org` and not customised, so it can be checked by hash: SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`. |
| `NOTICE` | Copyright, and the scope of the licence. States explicitly that Mathlib and the Lean toolchain are external pinned dependencies, not vendored and not relicensed. |
| `.gitignore` | Excludes `.lake/` and build outputs, so the build is always reproduced from the pinned inputs rather than from committed artefacts. |
| `.github/workflows/verify.yml` | The reproducibility check, described below. |
| `scripts/build_lean_bounded.sh` | Complete topological Lean build with one or two pending root targets, avoiding unbounded 27-way row-certificate fan-out. |
| `scripts/verify_manifest.py` | Cross-platform exact tracked-path and SHA-256 verification for `MANIFEST.sha256`. |
| `scripts/verify_axiom_trace.py` | Requires one axiom report for every declaration in `AxiomTrace.lean` and the exact expected axiom union. |

### The CI workflow

Two jobs, both failing closed.

`integrity` is cheap and needs no Lean. It checks that `MANIFEST.sha256` lists
**exactly** the tracked files (so a file cannot be added or removed unnoticed),
that every hash matches, that `LICENSE` is the unmodified Apache text, and that
two full independent-checker runs pass, match one another, and are
byte-identical to `checker/expected_output.txt`.

`lean` is the real reproducibility build: install `elan`, take the toolchain
from `lean-toolchain`, `lake exe cache get`, assert that the Mathlib checkout is
at the pinned revision *and* that `lake-manifest.json` is unchanged, run the
complete two-root bounded build, assert the manifest is still unchanged
afterwards, then elaborate `src/AxiomTrace.lean` and require that

* all 39 requested axiom reports were produced exactly once;
* `sorryAx` appears nowhere;
* the union of all axioms mentioned is **exactly**
  `{propext, Classical.choice, Quot.sound}`.

A final `git diff --exit-code` over `src/`, `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` fails the run if the build modified
any input. Nothing in the workflow weakens `--tstack`, edits a source, or moves
the pin.

## `checker/`

`verify_paper_claims.py` was written alongside the paper, not extracted from the
archive. It shares no code with the Lean development and none with the search
that produced the witnesses; it reads Definition 1.1 as transcribed in the paper
and recomputes everything from the printed matrices.

`expected_output.txt` is a complete reference run made on the machine that
assembled this artifact, including the order-2187 check.

## `data/` and `scripts/`

The eight files in `data/` and the six original `verify_*.py` /
`seed_separation.py` scripts are copied unmodified from `work/data/` and
`work/scripts/` in the archive. These are the original development's **own**
verification outputs and scripts. They are useful as provenance and as a second
opinion, but they are *not* independent of the search that produced the
witnesses — `checker/` is the independent one. The three additional scripts
named under *Repository packaging* are repository tools with no archived
counterpart.

Selected rather than copied wholesale: the archive's `work/data/` also holds
search logs, sweeps and negative results that support no claim in the paper.

## What was deliberately not published

- The research repository, its history, and the run-management material around
  it.
- Search logs and exploratory outputs not backing a claim in the paper.
- Prior-art audit notes and correspondence.
- The order-6 development, which belongs to separate work.

## Packaging repairs

Changes made while finalising this repository. All are documentation or
packaging; **no mathematical source byte was altered**, and the 44 archived
modules remain byte-identical to their archived counterparts.

1. **Module count corrected**, 51 → 48 under `work/lean/`, in four places in
   this file. See the note in *The archived development* above. The manuscript
   is frozen and was not edited.
2. **Shorthand expanded in `CLAIM_MAP.md`.** Two entries used brace notation
   (`Euler{Order9,Order27}General.lean`) and slash notation
   (`Order9.pairing_main/anti`) that do not name real files or declarations.
   Both are now written out, so every token in that file resolves to something
   that exists.
3. **Licence added**, with `NOTICE` fixing its scope.
4. **`.gitignore` and CI workflow added.**
5. **Bounded build added.** The first unbounded attempt ended in the host
   infrastructure failure recorded above; the replacement exposes only one or
   two pending root targets to Lake.
6. **Axiom trace completed.** The original artifact-only trace covered 22
   headline declarations. It now covers all 39 Lean declarations named by
   `CLAIM_MAP.md`; the file still contains imports, comments, and `#print axioms`
   commands only, with no mathematics.
7. **Manifest and axiom verifiers added.** CI and local instructions now use the
   same fail-closed, cross-platform checks.

## Reproducing this artifact

The archive hash above pins the 44 mathematical sources, eight selected data
files, and six original verification scripts. The computed import closure of
the six root modules and recovered stack flags determines the mathematical
portion of `lakefile.toml`; `MANIFEST.sha256` fixes every tracked byte in this
standalone repository other than the manifest itself.
