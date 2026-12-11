# Claim map

Every numbered claim in the paper, and what establishes it. Numbering is that of
arXiv:2609.05530v1. Lean declarations live in namespace
`EulerSpectrum`; the file column gives the module in `src/`.

Status values:

- **Lean** — kernel-verified; the declaration is traced in `src/AxiomTrace.lean`.
- **paper** — proved in the article and outside the listed original Lean results.
- **checker** — re-derived by `checker/verify_paper_claims.py`.

---

## Definitions

| Paper | Status | Lean declaration | File |
|---|---|---|---|
| Def. 1.1, Euler magic | Lean | `IsEulerMagic` | `EulerSpectrum.lean` |
| Def. 1.1, proper | Lean | `IsProper` | `EulerKronecker.lean` |
| Def. 3.1, `M_L` at `k=2` | Lean | `Order9.kron9` | `EulerOrder9General.lean` |
| Def. 3.1, `M_L` at `k=3` | Lean | `Order27.kron27` | `EulerOrder27General.lean` |
| Def. 3.1, `L = I` (plain) | Lean | `kronLex`, `kronLex_apply` | `EulerKroneckerProduct.lean` |

## Section 2

| Paper | Status | Establishes it | File |
|---|---|---|---|
| Lemma 2.2, semi-magic entry squares | Lean | `Order9.row_sq_sums`, `Order9.col_sq_sums`, `Order9.orth_transpose` | `EulerOrder9General.lean` |
| Ex. 2.3, `A`, `B` are orthogonality factors | Lean | `Order9.a3_orth`, `Order9.b3_orth` | `EulerOrder9Instance.lean` |
| Ex. 2.3, **neither factor is Euler magic** | Lean | `Order9.a3_not_diagonal`, `Order9.b3_not_diagonal` | `EulerOrder9Instance.lean` |
| Lemma 2.4, `RR^T = N²I` | paper + checker | exhaustive for `|w|,|x|,|y|,|z| ≤ 4` | — |
| Lemma 2.4, `γ` is a square | paper | case `n=3` of Müller, Lemma 2.1 | — |

## Section 3

| Paper | Status | Establishes it | File |
|---|---|---|---|
| Lemma 3.2, orthogonality inherited | paper for general k, Lean for k=2,3 | `Order9.kron9_orth`, `Order27.kron27_orth` | `EulerOrder9General.lean`, `EulerOrder27General.lean` |
| **Ex. 3.3, plain Kronecker fails the diagonals** | checker | control, must fire | — |
| **Thm 3.4, general `k` and `L`** | **paper** | — | — |
| Thm 3.4 at `k=2`, `L=L₉` | **Lean** | `Order9.kron9_isEulerMagic` | `EulerOrder9General.lean` |
| Thm 3.4 at `k=3`, `L=L₂₇` | **Lean** | `Order27.kron27_isEulerMagic` | `EulerOrder27General.lean` |
| — its pairing identities | Lean | `Order9.pairing_main`, `Order9.pairing_anti`, `Order27.pairing3_main`, `Order27.pairing3_anti` | `EulerOrder9General.lean`, `EulerOrder27General.lean` |
| **Thm 3.5, the converse** | **paper** | verified `p=3` (`k=2,3`), `p=5` (`k=2`) | — |
| Rem. 3.6, enumeration | checker | `48 + 11 232` maps, at most `5^k` basis tuples per map | — |
| **Prop. 3.7, `(★)` iff `p ≤ 3`** | **paper** | verified `p ≤ 13` | — |
| Cor. 3.8, universal two-factor | paper | Prop. 3.7 + Thm 3.5; verified at `p=5` | — |
| Rem. 3.10, MOLS coincidence | checker | all 48 maps of `GL₂(𝔽₃)` | — |
| Cor. 3.11, `L₉` and `L₂₇` satisfy `(★)` | paper and finite check for the support condition, Lean for the two Euler-magic consequences | `kron9_isEulerMagic`, `kron27_isEulerMagic` | as above |
| **Lemma 3.12, direct sums** | paper | checker: identity + `(★)`, with control | — |
| Lemma 3.13, Kronecker preservation (Kominers) | Lean | `kronLex_isEulerMagic_of_eulerMagic` | `EulerKroneckerProduct.lean` |

## Sections 4–5: the witnesses

| Paper | Status | Lean declaration | File |
|---|---|---|---|
| Thm 4.1, proper order 9 | Lean | `Order9.exists_proper_eulerMagic_nine` | `EulerOrder9.lean` |
| — printed matrix is `M_{L₉}(A,B)` | Lean | `Order9.m9_eq_kron9` | `EulerOrder9Instance.lean` |
| — its two halves | Lean | `Order9.m9_isEulerMagic`, `Order9.m9_isProper` | `EulerOrder9.lean` |
| Thm 5.1, order 27 | Lean | `Order27.exists_proper_eulerMagic_twentyseven` | `EulerOrder27.lean` |
| Thm 5.1, order 81 | Lean | `Order81.exists_proper_eulerMagic_eightyone` | `EulerOrder81.lean` |
| Thm 5.1, **order 243** | **Lean** | `Order243.exists_proper_eulerMagic_243` | `EulerOrder243.lean` |
| — same, as `3^5` | Lean | `Order243.exists_proper_eulerMagic_three_pow_five` | `EulerOrder243.lean` |
| Table 1, constants are squares | Lean | `gamma_twentyseven_is_square`, `gamma_eightyone_is_square` | resp. files |
| Thm 5.3, general `3^k` | Lean | `exists_eulerMagic_three_pow_prod` | `EulerThreePow.lean` |
| — with identity seeds | Lean | `exists_eulerMagic_three_pow` | `EulerThreePow.lean` |
| — order composition | Lean | `hasEulerMagic_mul` | `EulerThreePow.lean` |

## Sections 6–9

| Paper | Status | Establishes it | File |
|---|---|---|---|
| Prop. 6.1, properness ⟺ distinct products | paper for the equivalence, Lean for sufficiency | `isProper_kronLex_of_injective`, `isProper_kron9_of_injective`, `isProper_kron27_of_injective`, `isProper_submatrix` | `EulerThreePow.lean` |
| §6 separation bound | `scripts/seed_separation.py` with `scripts/quaternion_seeds.py` | bounded: quaternions with component magnitudes through 28 | `data/seed_separation.out` |
| **Prop. 7.1, orders 729 and 2187** | **checker** | all `9⁶` and `9⁷` products; also `scripts/verify_3k_condition.py` | `data/verify_3k_condition.out` |
| §7 direct-sum identification | checker | `M_{L₉⊕L₉⊕L₉}` at 729, `M_{L₂₇⊕L₉⊕L₉}` at 2187 | — |
| §9 open problems | — | nothing claimed | — |

---

## Scope of this verification release

The original artifact contains Lean proofs for the two specified reindexings. The general support criterion and converse, the two-factor prime classification and the direct-sum argument are written in the paper. For orders 729 and 2187 the original artifact supplies exact integer verification. For every exponent at least two the general theorem in this artifact proves ordinary existence. Its properness conclusion requires distinct products.

The [later independent formalization](https://github.com/google-deepmind/formal-papers-2026/tree/18792c65c1a00793f457747d168fb4eef3dd5513/arxiv/2609.05530) proves the general support criterion and converse, the two-factor prime classification, the distinct-product equivalence and existence of proper examples through 2187. It is a separate project. The [original verification release](https://github.com/Bome2017/run004-euler-magic-verification/releases/tag/v1.0.0) remains independently identified.

## Independent verification of the witnesses

`checker/verify_paper_claims.py` does not read the Lean sources. It rebuilds
each witness from the factors printed in the paper and checks Definition 1.1
using the row Gram matrix, both diagonal sums, all squared entries and the
nonzero scalar condition for the matrices of orders 9, 27, 81 and 243.
The four `scripts/verify_order*.py` programs also check the column Gram
matrix directly. The auxiliary `scripts/verify_3k_condition.py` checks
additional tuples by exact arithmetic. Its order-27 and order-81 tuples
have different Gram scalars from the Table 1 witnesses certified in Lean.

The companion note proves proper existence in every order 3^k for k ≥ 2.
[Mehat, *Uniform proper Euler magic matrices at powers of three*, v1.0.0](https://github.com/Bome2017/euler-magic-powers-of-three-uniform/releases/tag/v1.0.0).
