/-
# The construction at order 27, in general form

`EulerOrder9General.lean` proves that one fixed reindexing of the Kronecker
product of *any* two `3 × 3` orthogonal-type integer matrices is an Euler magic
matrix of order 9.  This file shows the mechanism is not confined to two
factors: the same phenomenon happens for three factors, at order 27.

Let `A, B, C` be `3 × 3` integer matrices with `A Aᵀ = γ_A I`, `B Bᵀ = γ_B I`,
`C Cᵀ = γ_C I`.  Write the row and column indices of the triple Kronecker
product in base 3, `x ↔ (x₀, x₁, x₂) ∈ (ℤ/3)³`, and reindex the rows by the
**linear** map

    σ(r₀, r₁, r₂) = (r₂, r₀ + r₁, r₀ + 2r₁)      over `ℤ/3`,

leaving the columns in lexicographic order.  Then the result `kron27 A B C`
satisfies all three conditions of Definition 1.1 with constant `γ_A γ_B γ_C`,
for every choice of the three factors.

Why this works (the computation that produced `σ`; the Lean proof below is the
elementary elimination form of it).  The array of entry squares of an
orthogonal-type matrix has all row sums and all column sums equal to `γ`
(`Order9.row_sq_sums`, `Order9.col_sq_sums`).  Expanding each such array in
characters of `ℤ/3`, its transform `â(j,k)` vanishes unless `j = k = 0` or both
`j ≠ 0` and `k ≠ 0`.  For a reindexing `σ(r) = N r + b` the main-diagonal sum is
`3^{-k} Σ_j (∏ᵢ âᵢ(jᵢ, (−Nᵀj)ᵢ)) ω^{-j·b}` and the antidiagonal sum is the same
with `+Nᵀj`; so both collapse to the single term `j = 0`, of value
`γ_A γ_B γ_C`, exactly when

    supp (Nᵀ j) ≠ supp j    for every `j ≠ 0`.

For `k = 1` this is impossible (any nonzero scalar preserves supports) — which
matches the fact that order 3 admits no proper Euler magic matrix.  For `k = 2`
and `k = 3` such `N` exist; a computer search (`work/scripts/order27_search.py`)
finds 12960 affine reindexings at order 27, and the one used here is
`N = ((0,0,1),(1,1,0),(1,2,0))`, `b = 0`.
-/
import EulerOrder9General

namespace EulerSpectrum.Order27

open Matrix Kronecker

/-! ## The trilinear pairing identities -/

/-- **Main-diagonal pairing at order 27.**  For `3 × 3` arrays all of whose row
and column sums equal `gA`, `gB`, `gC` respectively, the pairing read off the
main diagonal of the reindexed triple Kronecker product is identically
`gA * gB * gC`. -/
theorem pairing3_main (a b c : Fin 3 → Fin 3 → ℤ) (gA gB gC : ℤ)
    (ra0 : a 0 0 + a 0 1 + a 0 2 = gA) (ra1 : a 1 0 + a 1 1 + a 1 2 = gA)
    (ca0 : a 0 0 + a 1 0 + a 2 0 = gA) (ca1 : a 0 1 + a 1 1 + a 2 1 = gA)
    (ca2 : a 0 2 + a 1 2 + a 2 2 = gA)
    (rb0 : b 0 0 + b 0 1 + b 0 2 = gB) (rb1 : b 1 0 + b 1 1 + b 1 2 = gB)
    (cb0 : b 0 0 + b 1 0 + b 2 0 = gB) (cb1 : b 0 1 + b 1 1 + b 2 1 = gB)
    (cb2 : b 0 2 + b 1 2 + b 2 2 = gB)
    (rc0 : c 0 0 + c 0 1 + c 0 2 = gC) (rc1 : c 1 0 + c 1 1 + c 1 2 = gC)
    (cc0 : c 0 0 + c 1 0 + c 2 0 = gC) (cc1 : c 0 1 + c 1 1 + c 2 1 = gC)
    (cc2 : c 0 2 + c 1 2 + c 2 2 = gC) :
    a 0 0 * b 0 0 * c 0 0 + a 1 0 * b 0 0 * c 0 1 + a 2 0 * b 0 0 * c 0 2
      + a 0 0 * b 1 1 * c 2 0 + a 1 0 * b 1 1 * c 2 1 + a 2 0 * b 1 1 * c 2 2
      + a 0 0 * b 2 2 * c 1 0 + a 1 0 * b 2 2 * c 1 1 + a 2 0 * b 2 2 * c 1 2
      + a 0 1 * b 1 0 * c 1 0 + a 1 1 * b 1 0 * c 1 1 + a 2 1 * b 1 0 * c 1 2
      + a 0 1 * b 2 1 * c 0 0 + a 1 1 * b 2 1 * c 0 1 + a 2 1 * b 2 1 * c 0 2
      + a 0 1 * b 0 2 * c 2 0 + a 1 1 * b 0 2 * c 2 1 + a 2 1 * b 0 2 * c 2 2
      + a 0 2 * b 2 0 * c 2 0 + a 1 2 * b 2 0 * c 2 1 + a 2 2 * b 2 0 * c 2 2
      + a 0 2 * b 0 1 * c 1 0 + a 1 2 * b 0 1 * c 1 1 + a 2 2 * b 0 1 * c 1 2
      + a 0 2 * b 1 2 * c 0 0 + a 1 2 * b 1 2 * c 0 1 + a 2 2 * b 1 2 * c 0 2
      = gA * gB * gC := by
  have ha02 : a 0 2 = gA - a 0 0 - a 0 1 := by linarith
  have ha12 : a 1 2 = gA - a 1 0 - a 1 1 := by linarith
  have ha20 : a 2 0 = gA - a 0 0 - a 1 0 := by linarith
  have ha21 : a 2 1 = gA - a 0 1 - a 1 1 := by linarith
  have ha22 : a 2 2 = a 0 0 + a 0 1 + a 1 0 + a 1 1 - gA := by
    rw [ha02, ha12] at ca2; linarith
  have hb02 : b 0 2 = gB - b 0 0 - b 0 1 := by linarith
  have hb12 : b 1 2 = gB - b 1 0 - b 1 1 := by linarith
  have hb20 : b 2 0 = gB - b 0 0 - b 1 0 := by linarith
  have hb21 : b 2 1 = gB - b 0 1 - b 1 1 := by linarith
  have hb22 : b 2 2 = b 0 0 + b 0 1 + b 1 0 + b 1 1 - gB := by
    rw [hb02, hb12] at cb2; linarith
  have hc02 : c 0 2 = gC - c 0 0 - c 0 1 := by linarith
  have hc12 : c 1 2 = gC - c 1 0 - c 1 1 := by linarith
  have hc20 : c 2 0 = gC - c 0 0 - c 1 0 := by linarith
  have hc21 : c 2 1 = gC - c 0 1 - c 1 1 := by linarith
  have hc22 : c 2 2 = c 0 0 + c 0 1 + c 1 0 + c 1 1 - gC := by
    rw [hc02, hc12] at cc2; linarith
  rw [ha02, ha12, ha20, ha21, ha22, hb02, hb12, hb20, hb21, hb22,
    hc02, hc12, hc20, hc21, hc22]
  ring

/-- **Antidiagonal pairing at order 27.**  Same hypotheses, same value. -/
theorem pairing3_anti (a b c : Fin 3 → Fin 3 → ℤ) (gA gB gC : ℤ)
    (ra0 : a 0 0 + a 0 1 + a 0 2 = gA) (ra1 : a 1 0 + a 1 1 + a 1 2 = gA)
    (ca0 : a 0 0 + a 1 0 + a 2 0 = gA) (ca1 : a 0 1 + a 1 1 + a 2 1 = gA)
    (ca2 : a 0 2 + a 1 2 + a 2 2 = gA)
    (rb0 : b 0 0 + b 0 1 + b 0 2 = gB) (rb1 : b 1 0 + b 1 1 + b 1 2 = gB)
    (cb0 : b 0 0 + b 1 0 + b 2 0 = gB) (cb1 : b 0 1 + b 1 1 + b 2 1 = gB)
    (cb2 : b 0 2 + b 1 2 + b 2 2 = gB)
    (rc0 : c 0 0 + c 0 1 + c 0 2 = gC) (rc1 : c 1 0 + c 1 1 + c 1 2 = gC)
    (cc0 : c 0 0 + c 1 0 + c 2 0 = gC) (cc1 : c 0 1 + c 1 1 + c 2 1 = gC)
    (cc2 : c 0 2 + c 1 2 + c 2 2 = gC) :
    a 0 2 * b 0 2 * c 0 2 + a 1 2 * b 0 2 * c 0 1 + a 2 2 * b 0 2 * c 0 0
      + a 0 2 * b 1 1 * c 2 2 + a 1 2 * b 1 1 * c 2 1 + a 2 2 * b 1 1 * c 2 0
      + a 0 2 * b 2 0 * c 1 2 + a 1 2 * b 2 0 * c 1 1 + a 2 2 * b 2 0 * c 1 0
      + a 0 1 * b 1 2 * c 1 2 + a 1 1 * b 1 2 * c 1 1 + a 2 1 * b 1 2 * c 1 0
      + a 0 1 * b 2 1 * c 0 2 + a 1 1 * b 2 1 * c 0 1 + a 2 1 * b 2 1 * c 0 0
      + a 0 1 * b 0 0 * c 2 2 + a 1 1 * b 0 0 * c 2 1 + a 2 1 * b 0 0 * c 2 0
      + a 0 0 * b 2 2 * c 2 2 + a 1 0 * b 2 2 * c 2 1 + a 2 0 * b 2 2 * c 2 0
      + a 0 0 * b 0 1 * c 1 2 + a 1 0 * b 0 1 * c 1 1 + a 2 0 * b 0 1 * c 1 0
      + a 0 0 * b 1 0 * c 0 2 + a 1 0 * b 1 0 * c 0 1 + a 2 0 * b 1 0 * c 0 0
      = gA * gB * gC := by
  have ha02 : a 0 2 = gA - a 0 0 - a 0 1 := by linarith
  have ha12 : a 1 2 = gA - a 1 0 - a 1 1 := by linarith
  have ha20 : a 2 0 = gA - a 0 0 - a 1 0 := by linarith
  have ha21 : a 2 1 = gA - a 0 1 - a 1 1 := by linarith
  have ha22 : a 2 2 = a 0 0 + a 0 1 + a 1 0 + a 1 1 - gA := by
    rw [ha02, ha12] at ca2; linarith
  have hb02 : b 0 2 = gB - b 0 0 - b 0 1 := by linarith
  have hb12 : b 1 2 = gB - b 1 0 - b 1 1 := by linarith
  have hb20 : b 2 0 = gB - b 0 0 - b 1 0 := by linarith
  have hb21 : b 2 1 = gB - b 0 1 - b 1 1 := by linarith
  have hb22 : b 2 2 = b 0 0 + b 0 1 + b 1 0 + b 1 1 - gB := by
    rw [hb02, hb12] at cb2; linarith
  have hc02 : c 0 2 = gC - c 0 0 - c 0 1 := by linarith
  have hc12 : c 1 2 = gC - c 1 0 - c 1 1 := by linarith
  have hc20 : c 2 0 = gC - c 0 0 - c 1 0 := by linarith
  have hc21 : c 2 1 = gC - c 0 1 - c 1 1 := by linarith
  have hc22 : c 2 2 = c 0 0 + c 0 1 + c 1 0 + c 1 1 - gC := by
    rw [hc02, hc12] at cc2; linarith
  rw [ha02, ha12, ha20, ha21, ha22, hb02, hb12, hb20, hb21, hb22,
    hc02, hc12, hc20, hc21, hc22]
  ring

/-! ## The reindexed triple Kronecker product -/

/-- Row reindexing: base-3 digits composed with `σ(r₀,r₁,r₂) = (r₂, r₀+r₁, r₀+2r₁)`. -/
def rowIdx : Fin 27 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 2), (1, 1, 2), (2, 1, 2), (0, 2, 1),
    (1, 2, 1), (2, 2, 1), (0, 1, 1), (1, 1, 1), (2, 1, 1), (0, 2, 0), (1, 2, 0),
    (2, 2, 0), (0, 0, 2), (1, 0, 2), (2, 0, 2), (0, 2, 2), (1, 2, 2), (2, 2, 2),
    (0, 0, 1), (1, 0, 1), (2, 0, 1), (0, 1, 0), (1, 1, 0), (2, 1, 0)]

/-- Column reindexing: plain base-3 digits. -/
def colIdx : Fin 27 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0),
    (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1),
    (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2),
    (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)]

def rowIdxInv : Fin 3 × Fin 3 × Fin 3 → Fin 27 := fun p =>
  ![![![0, 21, 15], ![24, 9, 3], ![12, 6, 18]],
    ![![1, 22, 16], ![25, 10, 4], ![13, 7, 19]],
    ![![2, 23, 17], ![26, 11, 5], ![14, 8, 20]]] p.1 p.2.1 p.2.2

def colIdxInv : Fin 3 × Fin 3 × Fin 3 → Fin 27 := fun p =>
  ![![![0, 1, 2], ![3, 4, 5], ![6, 7, 8]],
    ![![9, 10, 11], ![12, 13, 14], ![15, 16, 17]],
    ![![18, 19, 20], ![21, 22, 23], ![24, 25, 26]]] p.1 p.2.1 p.2.2

def rowEquiv : Fin 27 ≃ Fin 3 × Fin 3 × Fin 3 := ⟨rowIdx, rowIdxInv, by decide, by decide⟩

def colEquiv : Fin 27 ≃ Fin 3 × Fin 3 × Fin 3 := ⟨colIdx, colIdxInv, by decide, by decide⟩

/-- The order-27 matrix built from three `3 × 3` matrices. -/
def kron27 (A B C : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 27) (Fin 27) ℤ :=
  (A ⊗ₖ (B ⊗ₖ C)).submatrix rowEquiv colEquiv

theorem kron27_apply (A B C : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 27) :
    kron27 A B C i j = A (rowIdx i).1 (colIdx j).1 * (B (rowIdx i).2.1 (colIdx j).2.1
      * C (rowIdx i).2.2 (colIdx j).2.2) := rfl

/-- Condition (1) of Definition 1.1 for `kron27`. -/
theorem kron27_orth {A B C : Matrix (Fin 3) (Fin 3) ℤ} {γA γB γC : ℤ}
    (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1) (hC : C * Cᵀ = γC • 1) :
    kron27 A B C * (kron27 A B C)ᵀ = (γA * (γB * γC)) • 1 := by
  have hBC := kronecker_orth B C γB γC hB hC
  have hK := kronecker_orth A (B ⊗ₖ C) γA (γB * γC) hA hBC
  show ((A ⊗ₖ (B ⊗ₖ C)).submatrix rowEquiv colEquiv) *
      ((A ⊗ₖ (B ⊗ₖ C)).submatrix rowEquiv colEquiv)ᵀ = _
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ colEquiv _, hK]
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.submatrix_apply, Matrix.smul_apply, h, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, (Equiv.injective rowEquiv).eq_iff]

theorem kron27_diag_sum (A B C : Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ i, kron27 A B C i i ^ 2) =
      A 0 0 ^ 2 * B 0 0 ^ 2 * C 0 0 ^ 2 + A 1 0 ^ 2 * B 0 0 ^ 2 * C 0 1 ^ 2
      + A 2 0 ^ 2 * B 0 0 ^ 2 * C 0 2 ^ 2 + A 0 0 ^ 2 * B 1 1 ^ 2 * C 2 0 ^ 2
      + A 1 0 ^ 2 * B 1 1 ^ 2 * C 2 1 ^ 2 + A 2 0 ^ 2 * B 1 1 ^ 2 * C 2 2 ^ 2
      + A 0 0 ^ 2 * B 2 2 ^ 2 * C 1 0 ^ 2 + A 1 0 ^ 2 * B 2 2 ^ 2 * C 1 1 ^ 2
      + A 2 0 ^ 2 * B 2 2 ^ 2 * C 1 2 ^ 2 + A 0 1 ^ 2 * B 1 0 ^ 2 * C 1 0 ^ 2
      + A 1 1 ^ 2 * B 1 0 ^ 2 * C 1 1 ^ 2 + A 2 1 ^ 2 * B 1 0 ^ 2 * C 1 2 ^ 2
      + A 0 1 ^ 2 * B 2 1 ^ 2 * C 0 0 ^ 2 + A 1 1 ^ 2 * B 2 1 ^ 2 * C 0 1 ^ 2
      + A 2 1 ^ 2 * B 2 1 ^ 2 * C 0 2 ^ 2 + A 0 1 ^ 2 * B 0 2 ^ 2 * C 2 0 ^ 2
      + A 1 1 ^ 2 * B 0 2 ^ 2 * C 2 1 ^ 2 + A 2 1 ^ 2 * B 0 2 ^ 2 * C 2 2 ^ 2
      + A 0 2 ^ 2 * B 2 0 ^ 2 * C 2 0 ^ 2 + A 1 2 ^ 2 * B 2 0 ^ 2 * C 2 1 ^ 2
      + A 2 2 ^ 2 * B 2 0 ^ 2 * C 2 2 ^ 2 + A 0 2 ^ 2 * B 0 1 ^ 2 * C 1 0 ^ 2
      + A 1 2 ^ 2 * B 0 1 ^ 2 * C 1 1 ^ 2 + A 2 2 ^ 2 * B 0 1 ^ 2 * C 1 2 ^ 2
      + A 0 2 ^ 2 * B 1 2 ^ 2 * C 0 0 ^ 2 + A 1 2 ^ 2 * B 1 2 ^ 2 * C 0 1 ^ 2
      + A 2 2 ^ 2 * B 1 2 ^ 2 * C 0 2 ^ 2 := by
  simp [Fin.sum_univ_succ, kron27, rowEquiv, colEquiv, rowIdx, colIdx,
    Matrix.submatrix_apply, mul_pow]
  ring

theorem kron27_antidiag_sum (A B C : Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ i, kron27 A B C i i.rev ^ 2) =
      A 0 2 ^ 2 * B 0 2 ^ 2 * C 0 2 ^ 2 + A 1 2 ^ 2 * B 0 2 ^ 2 * C 0 1 ^ 2
      + A 2 2 ^ 2 * B 0 2 ^ 2 * C 0 0 ^ 2 + A 0 2 ^ 2 * B 1 1 ^ 2 * C 2 2 ^ 2
      + A 1 2 ^ 2 * B 1 1 ^ 2 * C 2 1 ^ 2 + A 2 2 ^ 2 * B 1 1 ^ 2 * C 2 0 ^ 2
      + A 0 2 ^ 2 * B 2 0 ^ 2 * C 1 2 ^ 2 + A 1 2 ^ 2 * B 2 0 ^ 2 * C 1 1 ^ 2
      + A 2 2 ^ 2 * B 2 0 ^ 2 * C 1 0 ^ 2 + A 0 1 ^ 2 * B 1 2 ^ 2 * C 1 2 ^ 2
      + A 1 1 ^ 2 * B 1 2 ^ 2 * C 1 1 ^ 2 + A 2 1 ^ 2 * B 1 2 ^ 2 * C 1 0 ^ 2
      + A 0 1 ^ 2 * B 2 1 ^ 2 * C 0 2 ^ 2 + A 1 1 ^ 2 * B 2 1 ^ 2 * C 0 1 ^ 2
      + A 2 1 ^ 2 * B 2 1 ^ 2 * C 0 0 ^ 2 + A 0 1 ^ 2 * B 0 0 ^ 2 * C 2 2 ^ 2
      + A 1 1 ^ 2 * B 0 0 ^ 2 * C 2 1 ^ 2 + A 2 1 ^ 2 * B 0 0 ^ 2 * C 2 0 ^ 2
      + A 0 0 ^ 2 * B 2 2 ^ 2 * C 2 2 ^ 2 + A 1 0 ^ 2 * B 2 2 ^ 2 * C 2 1 ^ 2
      + A 2 0 ^ 2 * B 2 2 ^ 2 * C 2 0 ^ 2 + A 0 0 ^ 2 * B 0 1 ^ 2 * C 1 2 ^ 2
      + A 1 0 ^ 2 * B 0 1 ^ 2 * C 1 1 ^ 2 + A 2 0 ^ 2 * B 0 1 ^ 2 * C 1 0 ^ 2
      + A 0 0 ^ 2 * B 1 0 ^ 2 * C 0 2 ^ 2 + A 1 0 ^ 2 * B 1 0 ^ 2 * C 0 1 ^ 2
      + A 2 0 ^ 2 * B 1 0 ^ 2 * C 0 0 ^ 2 := by
  simp [Fin.sum_univ_succ, kron27, rowEquiv, colEquiv, rowIdx, colIdx,
    Matrix.submatrix_apply, mul_pow, Fin.rev]
  ring

/-- **The general order-27 construction.**  For *any three* `3 × 3` integer
matrices with `A Aᵀ = γ_A I`, `B Bᵀ = γ_B I`, `C Cᵀ = γ_C I` and
`γ_A γ_B γ_C ≠ 0`, the reindexed triple Kronecker product `kron27 A B C` is an
Euler magic matrix of order 27 with constant `γ_A γ_B γ_C`. -/
theorem kron27_isEulerMagic {A B C : Matrix (Fin 3) (Fin 3) ℤ} {γA γB γC : ℤ}
    (hγ : γA * (γB * γC) ≠ 0) (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1)
    (hC : C * Cᵀ = γC • 1) :
    IsEulerMagic (kron27 A B C) (γA * (γB * γC)) := by
  have hγA : γA ≠ 0 := fun h => hγ (by rw [h, zero_mul])
  have hγB : γB ≠ 0 := fun h => hγ (by rw [h, zero_mul, mul_zero])
  have hγC : γC ≠ 0 := fun h => hγ (by rw [h, mul_zero, mul_zero])
  refine ⟨hγ, kron27_orth hA hB hC, ?_, ?_⟩
  · rw [kron27_diag_sum]
    have := pairing3_main (fun r u => A r u ^ 2) (fun r u => B r u ^ 2)
      (fun r u => C r u ^ 2) γA γB γC
      (Order9.row_sq_sums hA 0) (Order9.row_sq_sums hA 1) (Order9.col_sq_sums hγA hA 0)
      (Order9.col_sq_sums hγA hA 1) (Order9.col_sq_sums hγA hA 2)
      (Order9.row_sq_sums hB 0) (Order9.row_sq_sums hB 1) (Order9.col_sq_sums hγB hB 0)
      (Order9.col_sq_sums hγB hB 1) (Order9.col_sq_sums hγB hB 2)
      (Order9.row_sq_sums hC 0) (Order9.row_sq_sums hC 1) (Order9.col_sq_sums hγC hC 0)
      (Order9.col_sq_sums hγC hC 1) (Order9.col_sq_sums hγC hC 2)
    simpa [mul_assoc] using this
  · rw [kron27_antidiag_sum]
    have := pairing3_anti (fun r u => A r u ^ 2) (fun r u => B r u ^ 2)
      (fun r u => C r u ^ 2) γA γB γC
      (Order9.row_sq_sums hA 0) (Order9.row_sq_sums hA 1) (Order9.col_sq_sums hγA hA 0)
      (Order9.col_sq_sums hγA hA 1) (Order9.col_sq_sums hγA hA 2)
      (Order9.row_sq_sums hB 0) (Order9.row_sq_sums hB 1) (Order9.col_sq_sums hγB hB 0)
      (Order9.col_sq_sums hγB hB 1) (Order9.col_sq_sums hγB hB 2)
      (Order9.row_sq_sums hC 0) (Order9.row_sq_sums hC 1) (Order9.col_sq_sums hγC hC 0)
      (Order9.col_sq_sums hγC hC 1) (Order9.col_sq_sums hγC hC 2)
    simpa [mul_assoc] using this

end EulerSpectrum.Order27
