/-
# A proper Euler magic matrix of order 9

The frozen Run-004 result is the existence of a *proper* Euler magic matrix of
order 6.  The status table inherited with the bundle records orders
`1, 2, 3, 4, 5, 6, 8` as settled, and the literature audit quotes Kominers:
"Beyond order 5, existence of proper Euler magic matrices in odd orders remains
open."  Order 9 is such an order.

This file exhibits and verifies a proper Euler magic matrix of order 9 with

    γ = 29322225 = 5415².

## Where it comes from

The prior-art audit in the bundle dismissed Kronecker products for order 6 on
the grounds that `6 = 2·3` and neither order 2 nor order 3 admits a proper
*Euler magic* matrix.  The observation exploited here is that the factors need
not be Euler magic at all:

* only the *orthogonality* condition `A Aᵀ = γ I` is inherited multiplicatively
  by `A ⊗ₖ B` (`EulerSpectrum.kronecker_orth`);
* *properness* of `A ⊗ₖ B` is a finite condition on the two factors, and
  requires each factor to have pairwise distinct entry squares
  (`EulerSpectrum.isProper_left_of_kronecker`,
  `EulerSpectrum.isProper_right_of_kronecker`) — but nothing about diagonals;
* the two diagonal conditions of Definition 1.1 are *not* invariant under
  reindexing, so one is free to permute the rows of `A ⊗ₖ B` afterwards, which
  preserves both the orthogonality condition and properness.

Order 3 admits no proper Euler magic matrix (Müller), but it does admit `3 × 3`
integer matrices `A` with `A Aᵀ = γ I` and nine pairwise distinct entry squares;
the smallest found has `γ = 3249 = 57²`.  Taking two such matrices, `A` with
`γ = 3249` and `B` with `γ = 9025 = 95²`, the Kronecker product has 81 pairwise
distinct entry squares, and a row permutation makes both diagonal conditions
hold.  The resulting matrix is `M9` below; the factors and the permutation are
recorded in `work/data/order9_hits.json`, and re-checked independently by
`work/scripts/verify_order9.py`.

Note that this matrix is *not* a Kronecker product of Euler magic matrices —
neither factor is Euler magic — so it is not an instance of the (correctly
dismissed) naive product construction.
-/
import EulerKronecker

namespace EulerSpectrum.Order9

open Matrix

/-- A proper Euler magic matrix of order 9, `γ = 29322225 = 5415²`, primitive
(the gcd of the entries is 1). -/
def M9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2100, 1512, 616, 3525, 2538, 1034, 1200, 864, 352;
     2200, -3432, 924, -1600, 2496, -672, 850, -1326, 357;
     690, -115, -2070, 120, -20, -360, -1560, 260, 4680;
     1320, -220, -3960, -960, 160, 2880, 510, -85, -1530;
     1725, 1242, 506, 300, 216, 88, -3900, -2808, -1144;
     1400, -2184, 588, 2350, -3666, 987, 800, -1248, 336;
     1150, -1794, 483, 200, -312, 84, -2600, 4056, -1092;
     840, -140, -2520, 1410, -235, -4230, 480, -80, -1440;
     3300, 2376, 968, -2400, -1728, -704, 1275, 918, 374]

theorem m9_isEulerMagic : IsEulerMagic M9 29322225 := by
  refine ⟨by norm_num, ?_, by simp [M9, Fin.sum_univ_succ], by simp [M9, Fin.sum_univ_succ]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M9, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxRecDepth 40000 in
theorem m9_isProper : IsProper M9 := by
  have h : ∀ p q : Fin 9 × Fin 9, M9 p.1 p.2 ^ 2 = M9 q.1 q.2 ^ 2 → p = q := by decide
  exact fun p q hpq => h p q hpq

/-- **A proper Euler magic matrix of order 9 exists.** -/
theorem exists_proper_eulerMagic_nine :
    ∃ (M : Matrix (Fin 9) (Fin 9) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨M9, 29322225, m9_isEulerMagic, m9_isProper⟩

/-- The constant is the square forced by the odd order. -/
theorem gamma_nine_is_square : (29322225 : ℤ) = 5415 ^ 2 := by norm_num

end EulerSpectrum.Order9
