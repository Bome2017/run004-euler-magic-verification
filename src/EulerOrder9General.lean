/-
# The order-9 construction, in general form

`EulerOrder9.lean` exhibits one proper Euler magic matrix of order 9.  This file
proves the general statement behind it, which is what the search actually
uncovered: the *same* row permutation works for **every** pair of `3 × 3`
orthogonal-type integer matrices.

Let `A, B` be `3 × 3` integer matrices with `A Aᵀ = γ_A I` and `B Bᵀ = γ_B I`.
Reindex the Kronecker product `A ⊗ₖ B` by

* rows    `rowIdx = [(0,0),(1,1),(2,2),(1,2),(2,0),(0,1),(2,1),(0,2),(1,0)]`
* columns `colIdx = [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]`

(the column map is the lexicographic identification `Fin 9 ≃ Fin 3 × Fin 3`, the
row map is that identification composed with the permutation
`[0,4,8,5,6,1,7,2,3]` found by search).  The resulting matrix `kron9 A B`
satisfies **all three** conditions of Definition 1.1 with constant `γ_A γ_B`,
with no further hypothesis on `A` and `B` beyond `γ_A γ_B ≠ 0`.

Why: the entrywise squares `a r u = A r u ^ 2` of an orthogonal-type matrix have
all *row* sums equal to `γ_A` (that is `A Aᵀ = γ_A I` read on the diagonal) and,
because `Aᵀ A = γ_A I` as well (`orth_transpose`), all *column* sums equal to
`γ_A` too.  Each of the two diagonal conditions for the reindexed Kronecker
product is a bilinear pairing of the arrays `a` and `b`, and both pairings are
*identically* `γ_A γ_B` on arrays with constant row and column sums
(`pairing_main`, `pairing_anti`).

Properness is then the only remaining condition and is a finite check on the 81
products; `EulerOrder9.lean` records a pair for which it holds.  So order 9
carries a two-parameter supply of Euler magic matrices, and the distinct-squares
condition is the only obstruction left in this family.

The universality is special to `3`: writing the pairing in Fourier coordinates
on `ℤ/n`, the analogous affine reindexing annihilates all doubly-null arrays
only for `n ≤ 3`.
-/
import EulerKronecker

namespace EulerSpectrum.Order9

open Matrix Kronecker

/-! ## Column orthogonality -/

/-- If `A Aᵀ = γ I` with `γ ≠ 0`, then also `Aᵀ A = γ I`: the columns are
orthogonal with squared norm `γ` as well.  (Proved over `ℚ`, where `A` is
invertible, and transported back to `ℤ`.) -/
theorem orth_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) (hγ : γ ≠ 0)
    (hA : A * Aᵀ = γ • 1) : Aᵀ * A = γ • 1 := by
  have hγ' : (γ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hγ
  have hcast : ∀ c : ℤ, ((c • (1 : Matrix (Fin n) (Fin n) ℤ))).map (Int.castRingHom ℚ)
      = (c : ℚ) • 1 := by
    intro c; ext i j
    by_cases h : i = j <;>
      simp [Matrix.map_apply, Matrix.smul_apply, h, Matrix.smul_one_eq_diagonal,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
  set A' : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ) with hA'def
  have htr : Aᵀ.map (Int.castRingHom ℚ) = A'ᵀ := by rw [hA'def, Matrix.transpose_map]
  have hmul : A' * A'ᵀ = (γ : ℚ) • 1 := by
    rw [hA'def, ← Matrix.transpose_map, ← Matrix.map_mul, hA, hcast]
  have hone : A' * ((γ : ℚ)⁻¹ • A'ᵀ) = 1 := by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hγ', one_smul]
  have h2 : A'ᵀ * A' = (γ : ℚ) • 1 := by
    have h3 := congrArg (fun M => (γ : ℚ) • M) (mul_eq_one_comm.1 hone)
    simpa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ'] using h3
  have h4 : (Aᵀ * A).map (Int.castRingHom ℚ)
      = ((γ • (1 : Matrix (Fin n) (Fin n) ℤ))).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_mul, htr, hcast, ← hA'def, h2]
  ext i j
  have h5 := congrFun (congrFun h4 i) j
  simp only [Matrix.map_apply, eq_intCast] at h5
  exact_mod_cast h5

/-! ## The two bilinear pairing identities -/

/-- **Main-diagonal pairing.**  For `3 × 3` arrays all of whose row and column
sums equal `gA` (resp. `gB`), the pairing read off the main diagonal of the
reindexed Kronecker product is identically `gA * gB`. -/
theorem pairing_main (a b : Fin 3 → Fin 3 → ℤ) (gA gB : ℤ)
    (ra0 : a 0 0 + a 0 1 + a 0 2 = gA) (ra1 : a 1 0 + a 1 1 + a 1 2 = gA)
    (ca0 : a 0 0 + a 1 0 + a 2 0 = gA) (ca1 : a 0 1 + a 1 1 + a 2 1 = gA)
    (ca2 : a 0 2 + a 1 2 + a 2 2 = gA)
    (rb0 : b 0 0 + b 0 1 + b 0 2 = gB) (rb1 : b 1 0 + b 1 1 + b 1 2 = gB)
    (cb0 : b 0 0 + b 1 0 + b 2 0 = gB) (cb1 : b 0 1 + b 1 1 + b 2 1 = gB)
    (cb2 : b 0 2 + b 1 2 + b 2 2 = gB) :
    a 0 0 * b 0 0 + a 0 1 * b 1 2 + a 0 2 * b 2 1 + a 1 0 * b 1 1 + a 1 1 * b 2 0
      + a 1 2 * b 0 2 + a 2 0 * b 2 2 + a 2 1 * b 0 1 + a 2 2 * b 1 0 = gA * gB := by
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
  rw [ha02, ha12, ha20, ha21, ha22, hb02, hb12, hb20, hb21, hb22]
  ring

/-- **Antidiagonal pairing.**  Same hypotheses, same value. -/
theorem pairing_anti (a b : Fin 3 → Fin 3 → ℤ) (gA gB : ℤ)
    (ra0 : a 0 0 + a 0 1 + a 0 2 = gA) (ra1 : a 1 0 + a 1 1 + a 1 2 = gA)
    (ca0 : a 0 0 + a 1 0 + a 2 0 = gA) (ca1 : a 0 1 + a 1 1 + a 2 1 = gA)
    (ca2 : a 0 2 + a 1 2 + a 2 2 = gA)
    (rb0 : b 0 0 + b 0 1 + b 0 2 = gB) (rb1 : b 1 0 + b 1 1 + b 1 2 = gB)
    (cb0 : b 0 0 + b 1 0 + b 2 0 = gB) (cb1 : b 0 1 + b 1 1 + b 2 1 = gB)
    (cb2 : b 0 2 + b 1 2 + b 2 2 = gB) :
    a 0 2 * b 0 2 + a 1 2 * b 1 1 + a 2 2 * b 2 0 + a 1 1 * b 2 2 + a 2 1 * b 0 1
      + a 0 1 * b 1 0 + a 2 0 * b 1 2 + a 0 0 * b 2 1 + a 1 0 * b 0 0 = gA * gB := by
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
  rw [ha02, ha12, ha20, ha21, ha22, hb02, hb12, hb20, hb21, hb22]
  ring

/-! ## The reindexed Kronecker product -/

/-- Row reindexing: the lexicographic identification composed with the
permutation `[0,4,8,5,6,1,7,2,3]`. -/
def rowIdx : Fin 9 → Fin 3 × Fin 3 :=
  ![(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1), (2, 1), (0, 2), (1, 0)]

/-- Column reindexing: the lexicographic identification `Fin 9 ≃ Fin 3 × Fin 3`. -/
def colIdx : Fin 9 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

def rowIdxInv : Fin 3 × Fin 3 → Fin 9 := fun p =>
  ![![0, 5, 7], ![8, 1, 3], ![4, 6, 2]] p.1 p.2

def colIdxInv : Fin 3 × Fin 3 → Fin 9 := fun p =>
  ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8]] p.1 p.2

def rowEquiv : Fin 9 ≃ Fin 3 × Fin 3 := ⟨rowIdx, rowIdxInv, by decide, by decide⟩

def colEquiv : Fin 9 ≃ Fin 3 × Fin 3 := ⟨colIdx, colIdxInv, by decide, by decide⟩

/-- The order-9 matrix built from two `3 × 3` matrices. -/
def kron9 (A B : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  (A ⊗ₖ B).submatrix rowEquiv colEquiv

theorem kron9_apply (A B : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 9) :
    kron9 A B i j = A (rowIdx i).1 (colIdx j).1 * B (rowIdx i).2 (colIdx j).2 := rfl

/-- Condition (1) of Definition 1.1 for `kron9`. -/
theorem kron9_orth {A B : Matrix (Fin 3) (Fin 3) ℤ} {γA γB : ℤ}
    (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1) :
    kron9 A B * (kron9 A B)ᵀ = (γA * γB) • 1 := by
  have hK := kronecker_orth A B γA γB hA hB
  show ((A ⊗ₖ B).submatrix rowEquiv colEquiv) *
      ((A ⊗ₖ B).submatrix rowEquiv colEquiv)ᵀ = _
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ colEquiv _, hK]
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.submatrix_apply, Matrix.smul_apply, h, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, (Equiv.injective rowEquiv).eq_iff]

/-- Row sums of the array of entry squares. -/
theorem row_sq_sums {A : Matrix (Fin 3) (Fin 3) ℤ} {γ : ℤ} (hA : A * Aᵀ = γ • 1)
    (r : Fin 3) : A r 0 ^ 2 + A r 1 ^ 2 + A r 2 ^ 2 = γ := by
  have h := congrFun (congrFun hA r) r
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h
  linarith [h]

/-- Column sums of the array of entry squares. -/
theorem col_sq_sums {A : Matrix (Fin 3) (Fin 3) ℤ} {γ : ℤ} (hγ : γ ≠ 0)
    (hA : A * Aᵀ = γ • 1) (u : Fin 3) : A 0 u ^ 2 + A 1 u ^ 2 + A 2 u ^ 2 = γ := by
  have h := congrFun (congrFun (orth_transpose A γ hγ hA) u) u
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h
  linarith [h]

theorem kron9_diag_sum (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ i, kron9 A B i i ^ 2) =
      A 0 0 ^ 2 * B 0 0 ^ 2 + A 0 1 ^ 2 * B 1 2 ^ 2 + A 0 2 ^ 2 * B 2 1 ^ 2
        + A 1 0 ^ 2 * B 1 1 ^ 2 + A 1 1 ^ 2 * B 2 0 ^ 2 + A 1 2 ^ 2 * B 0 2 ^ 2
        + A 2 0 ^ 2 * B 2 2 ^ 2 + A 2 1 ^ 2 * B 0 1 ^ 2 + A 2 2 ^ 2 * B 1 0 ^ 2 := by
  simp [Fin.sum_univ_succ, kron9, rowEquiv, colEquiv, rowIdx, colIdx,
    Matrix.submatrix_apply, mul_pow]
  ring

theorem kron9_antidiag_sum (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ i, kron9 A B i i.rev ^ 2) =
      A 0 2 ^ 2 * B 0 2 ^ 2 + A 1 2 ^ 2 * B 1 1 ^ 2 + A 2 2 ^ 2 * B 2 0 ^ 2
        + A 1 1 ^ 2 * B 2 2 ^ 2 + A 2 1 ^ 2 * B 0 1 ^ 2 + A 0 1 ^ 2 * B 1 0 ^ 2
        + A 2 0 ^ 2 * B 1 2 ^ 2 + A 0 0 ^ 2 * B 2 1 ^ 2 + A 1 0 ^ 2 * B 0 0 ^ 2 := by
  simp [Fin.sum_univ_succ, kron9, rowEquiv, colEquiv, rowIdx, colIdx,
    Matrix.submatrix_apply, mul_pow, Fin.rev]
  ring

/-- **The general order-9 construction.**  For *any* two `3 × 3` integer matrices
with `A Aᵀ = γ_A I`, `B Bᵀ = γ_B I` and `γ_A γ_B ≠ 0`, the reindexed Kronecker
product `kron9 A B` is an Euler magic matrix of order 9 with constant
`γ_A γ_B`. -/
theorem kron9_isEulerMagic {A B : Matrix (Fin 3) (Fin 3) ℤ} {γA γB : ℤ}
    (hγ : γA * γB ≠ 0) (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1) :
    IsEulerMagic (kron9 A B) (γA * γB) := by
  have hγA : γA ≠ 0 := fun h => hγ (by rw [h, zero_mul])
  have hγB : γB ≠ 0 := fun h => hγ (by rw [h, mul_zero])
  refine ⟨hγ, kron9_orth hA hB, ?_, ?_⟩
  · rw [kron9_diag_sum]
    exact pairing_main (fun r u => A r u ^ 2) (fun k v => B k v ^ 2) γA γB
      (row_sq_sums hA 0) (row_sq_sums hA 1) (col_sq_sums hγA hA 0) (col_sq_sums hγA hA 1)
      (col_sq_sums hγA hA 2) (row_sq_sums hB 0) (row_sq_sums hB 1) (col_sq_sums hγB hB 0)
      (col_sq_sums hγB hB 1) (col_sq_sums hγB hB 2)
  · rw [kron9_antidiag_sum]
    exact pairing_anti (fun r u => A r u ^ 2) (fun k v => B k v ^ 2) γA γB
      (row_sq_sums hA 0) (row_sq_sums hA 1) (col_sq_sums hγA hA 0) (col_sq_sums hγA hA 1)
      (col_sq_sums hγA hA 2) (row_sq_sums hB 0) (row_sq_sums hB 1) (col_sq_sums hγB hB 0)
      (col_sq_sums hγB hB 1) (col_sq_sums hγB hB 2)

/-- **Proper order-9 examples.**  If in addition the 81 products of entry squares
are pairwise distinct, the construction produces a *proper* Euler magic matrix of
order 9. -/
theorem kron9_isEulerMagic_and_proper {A B : Matrix (Fin 3) (Fin 3) ℤ} {γA γB : ℤ}
    (hγ : γA * γB ≠ 0) (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1)
    (hdist : IsProper (kron9 A B)) :
    IsEulerMagic (kron9 A B) (γA * γB) ∧ IsProper (kron9 A B) :=
  ⟨kron9_isEulerMagic hγ hA hB, hdist⟩

end EulerSpectrum.Order9
