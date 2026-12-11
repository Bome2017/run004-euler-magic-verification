# Tensor constructions for Euler magic matrices and proper examples of orders 9, 27, 81 and 243

Verification revision v1.1.1, prepared 11 December 2026 · [Previous public release v1.1.0](https://github.com/Bome2017/run004-euler-magic-verification/releases/tag/v1.1.0) · [File checksums](SHA256SUMS)

Sanjit Singh Mehat · Independent Researcher

[Editorial revision, 11 December 2026](manuscript/paper.pdf) · [LaTeX source](manuscript/paper.tex) · [Published arXiv v1](https://arxiv.org/abs/2609.05530v1)

This edition contains the revised manuscript and its verification materials. The arXiv link identifies the original preprint.

With TeX Live, pdfLaTeX and latexmk installed, build the article in a working copy.

```sh
(cd manuscript && latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex)
```

See [provenance](PROVENANCE.md), [rights and attribution](RIGHTS.md), [AI use](AI_USE.md) and [citation metadata](CITATION.cff).

## Reproduce the author’s verification artifact

The Lean sources, checker and data use the same root paths as the [original verification release](https://github.com/Bome2017/run004-euler-magic-verification/releases/tag/v1.0.0). Run the following from the repository root in a working copy. [The verification guide](VERIFICATION.md) describes the source layout.

```sh
shasum -a 256 -c MANIFEST.sha256
python3 -B checker/verify_paper_claims.py > actual.txt
diff -u checker/expected_output.txt actual.txt
```

The primary checker uses the Python 3 standard library. It verifies the orders through 2187, including 4,782,969 products at the largest order. Its finite tests of the support criterion supplement the written proof.

To reproduce the bounded quaternion comparison, run the following from the same directory. The numerical table records the number of usable representatives, the maximum minimum ratio (rounded to four places) and a maximizing witness for each of six boxes.

```sh
python3 -B scripts/seed_separation.py > separation.txt
diff -u data/seed_separation.out separation.txt
```

For Lean, use Git, elan and Bash with network access for the pinned dependencies. Start at the repository root with the supplied lockfile. Building one root at a time reduces peak memory.

```sh
lake exe cache get
bash scripts/build_lean_bounded.sh 1
lake env lean src/AxiomTrace.lean > axioms.txt 2>&1
python3 scripts/verify_axiom_trace.py axioms.txt
```

Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` are pinned. Expect 39 declaration reports and a combined axiom set of `propext`, `Classical.choice` and `Quot.sound`. The order-243 check is resource intensive.

## Scope of the original artifact

The four proper existence results at orders 9, 27, 81 and 243 are in the author’s Lean sources. Theorem 5.3 gives Euler magic matrices for every power covered by the theorem without asserting properness at every exponent. The general support criterion and converse have written proofs. The original artifact verifies orders 729 and 2187 computationally.

The full equivalence in Proposition 6.1 follows by reindexing. The cited declarations in this artifact prove sufficiency. A [later independent Lean project](https://github.com/google-deepmind/formal-papers-2026/tree/18792c65c1a00793f457747d168fb4eef3dd5513/arxiv/2609.05530) proves the equivalence, the general support criterion and other results listed in [provenance](PROVENANCE.md). The [v1.0.0 public build](https://github.com/Bome2017/run004-euler-magic-verification/actions/runs/31995909696) passed 39 axiom reports, including order 243.

Sanjit Singh Mehat’s companion note gives distinct-product factors for every exponent at least two and a Lean proof of proper existence in those orders. Its first public release is dated 11 December 2026. [Uniform proper Euler magic matrices at powers of three, v1.0.0](https://github.com/Bome2017/euler-magic-powers-of-three-uniform/releases/tag/v1.0.0).
