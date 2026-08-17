/-
# The general Kronecker product construction for Euler magic matrices

`EulerOrder9General.lean` proves a phenomenon special to order `3 × 3`.  This
file proves the general statement, valid in all orders, of what the Kronecker
product does to the three conditions of Definition 1.1.

Let `A` be `a × a` and `B` be `b × b` integer matrices with `A Aᵀ = γ_A I` and
`B Bᵀ = γ_B I`, and let `kronLex A B` be `A ⊗ₖ B` reindexed by the lexicographic
identification `Fin (a*b) ≃ Fin a × Fin b`.  Then

* the orthogonality condition is inherited with constant `γ_A γ_B`;
* the main-diagonal sum of squares **factorises**: it is the product of the two
  factors' main-diagonal sums of squares;
* the antidiagonal sum of squares factorises in the same way, because the
  reversal of `Fin (a*b)` corresponds to reversing both coordinates.

Consequently `kronLex A B` is Euler magic exactly when the two *defects*
`dA/γ_A` and `dB/γ_B` (and likewise for the antidiagonals) are reciprocal —
`d_A d_B = γ_A γ_B` — and *not* only when both factors are themselves Euler
magic.  The case `d_A = γ_A`, `d_B = γ_B` recovers the naive statement "a
Kronecker product of Euler magic matrices is Euler magic"; the order-9
construction of `EulerOrder9General.lean` is an instance of the reciprocal case,
after absorbing a row permutation into the factors.

Properness is never inherited automatically: it is the distinctness of the
`(ab)²` products of entry squares.  By `EulerSpectrum.not_isProper_kronecker_two`
it always fails when one factor has order 2.
-/
import EulerKronecker

namespace EulerSpectrum

open Matrix Kronecker

/-- Reversal of `Fin (a*b)` under the lexicographic identification reverses both
coordinates. -/
theorem finProdFinEquiv_rev {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).rev = finProdFinEquiv (i.rev, j.rev) := by
  have h1 : (i : ℕ) + 1 ≤ m := i.isLt
  have h2 : (j : ℕ) + 1 ≤ n := j.isLt
  have h3 : (j : ℕ) + n * i + 1 ≤ m * n := by
    calc (j : ℕ) + n * i + 1 ≤ (n - 1) + n * (m - 1) + 1 := by
          have hi : (i : ℕ) ≤ m - 1 := by omega
          have hj : (j : ℕ) ≤ n - 1 := by omega
          gcongr
      _ ≤ m * n := by cases m <;> cases n <;> simp_all; nlinarith [h1, h2]
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.rev, Fin.val_mk]
  zify [h1, h2, h3]
  ring

/-- The Kronecker product reindexed by the lexicographic identification
`Fin (a*b) ≃ Fin a × Fin b`. -/
def kronLex {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ) (B : Matrix (Fin b) (Fin b) ℤ) :
    Matrix (Fin (a * b)) (Fin (a * b)) ℤ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kronLex_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ) (B : Matrix (Fin b) (Fin b) ℤ)
    (i j : Fin (a * b)) :
    kronLex A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Condition (1) is inherited, with constant `γ_A γ_B`. -/
theorem kronLex_orth {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ} {B : Matrix (Fin b) (Fin b) ℤ}
    {γA γB : ℤ} (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1) :
    kronLex A B * (kronLex A B)ᵀ = (γA * γB) • 1 := by
  have hK := kronecker_orth A B γA γB hA hB
  show ((A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *
      ((A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)ᵀ = _
  rw [Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _, hK,
    show (((γA * γB) • (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ)).submatrix
        (⇑(finProdFinEquiv (m := a) (n := b)).symm) (⇑(finProdFinEquiv (m := a) (n := b)).symm))
        = (γA * γB) • ((1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ).submatrix
        (⇑(finProdFinEquiv (m := a) (n := b)).symm)
        (⇑(finProdFinEquiv (m := a) (n := b)).symm)) from rfl,
    Matrix.submatrix_one_equiv]

/-- **The main-diagonal sum of squares factorises.** -/
theorem kronLex_diag_sum {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ) (B : Matrix (Fin b) (Fin b) ℤ) :
    (∑ k, kronLex A B k k ^ 2) = (∑ i, A i i ^ 2) * (∑ j, B j j ^ 2) := by
  rw [Finset.sum_mul_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := b))
    (fun k => kronLex A B k k ^ 2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kronLex_apply]
  simp [Equiv.symm_apply_apply, mul_pow]

/-- **The antidiagonal sum of squares factorises**, because reversal of
`Fin (a*b)` reverses both coordinates. -/
theorem kronLex_antidiag_sum {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ)
    (B : Matrix (Fin b) (Fin b) ℤ) :
    (∑ k, kronLex A B k k.rev ^ 2) = (∑ i, A i i.rev ^ 2) * (∑ j, B j j.rev ^ 2) := by
  rw [Finset.sum_mul_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := b))
    (fun k => kronLex A B k k.rev ^ 2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (finProdFinEquiv (i, j)).rev = finProdFinEquiv (i.rev, j.rev) from
    finProdFinEquiv_rev i j, kronLex_apply]
  simp [Equiv.symm_apply_apply, mul_pow]

/-- **The reciprocal-defect Kronecker construction.**  If the two main-diagonal
sums of squares multiply to `γ_A γ_B`, and likewise the two antidiagonal sums,
then the reindexed Kronecker product is an Euler magic matrix of order `a·b`
with constant `γ_A γ_B`.  Neither factor need be Euler magic. -/
theorem kronLex_isEulerMagic {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} {γA γB : ℤ} (hγ : γA * γB ≠ 0)
    (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1)
    (hdiag : (∑ i, A i i ^ 2) * (∑ j, B j j ^ 2) = γA * γB)
    (hanti : (∑ i, A i i.rev ^ 2) * (∑ j, B j j.rev ^ 2) = γA * γB) :
    IsEulerMagic (kronLex A B) (γA * γB) :=
  ⟨hγ, kronLex_orth hA hB, by rw [kronLex_diag_sum]; exact hdiag,
    by rw [kronLex_antidiag_sum]; exact hanti⟩

/-- **Products of Euler magic matrices.**  The special case `d_A = γ_A`,
`d_B = γ_B`: a Kronecker product of Euler magic matrices is Euler magic. -/
theorem kronLex_isEulerMagic_of_eulerMagic {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} {γA γB : ℤ}
    (hA : IsEulerMagic A γA) (hB : IsEulerMagic B γB) :
    IsEulerMagic (kronLex A B) (γA * γB) :=
  kronLex_isEulerMagic (mul_ne_zero hA.1 hB.1) hA.2.1 hB.2.1
    (by rw [hA.2.2.1, hB.2.2.1]) (by rw [hA.2.2.2, hB.2.2.2])

end EulerSpectrum
