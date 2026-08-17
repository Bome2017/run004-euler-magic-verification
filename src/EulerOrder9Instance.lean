/-
# The order-9 witness as an instance of the general construction

`EulerOrder9.lean` verifies the explicit matrix `M9` against Definition 1.1
directly.  Here it is identified with `kron9 A3 B3` for the two `3 × 3`
orthogonal-type factors found by the search, so that its Euler magic property
also follows from the general theorem `kron9_isEulerMagic`.  This is a
cross-check on both: the direct verification and the structural one must agree.

Neither factor is an Euler magic matrix — order 3 admits none that is proper,
and these two do not even satisfy the diagonal conditions — which is exactly the
point of the construction.
-/
import EulerOrder9
import EulerOrder9General

namespace EulerSpectrum.Order9

open Matrix Kronecker

/-- First factor, `γ = 3249 = 57²`, nine pairwise distinct entry squares. -/
def A3 : Matrix (Fin 3) (Fin 3) ℤ := !![28, 47, 16; 44, -32, 17; 23, 4, -52]

/-- Second factor, `γ = 9025 = 95²`, nine pairwise distinct entry squares. -/
def B3 : Matrix (Fin 3) (Fin 3) ℤ := !![75, 54, 22; 50, -78, 21; 30, -5, -90]

theorem a3_orth : A3 * A3ᵀ = (3249 : ℤ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, Matrix.mul_apply, Fin.sum_univ_three]

theorem b3_orth : B3 * B3ᵀ = (9025 : ℤ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Neither factor satisfies the main-diagonal condition, so neither is an Euler
magic matrix: the construction genuinely uses non-Euler-magic factors. -/
theorem a3_not_diagonal : (∑ i, A3 i i ^ 2) ≠ 3249 := by
  simp [A3, Fin.sum_univ_three]

theorem b3_not_diagonal : (∑ i, B3 i i ^ 2) ≠ 9025 := by
  simp [B3, Fin.sum_univ_three]

theorem m9_eq_kron9 : M9 = kron9 A3 B3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M9, kron9, A3, B3, rowEquiv, colEquiv, rowIdx, colIdx, Matrix.submatrix_apply]

/-- The Euler magic property of the witness, obtained from the general
construction rather than by direct computation. -/
theorem m9_isEulerMagic' : IsEulerMagic M9 (3249 * 9025) := by
  rw [m9_eq_kron9]
  exact kron9_isEulerMagic (by norm_num) a3_orth b3_orth

/-- The two derivations agree. -/
theorem m9_constants_agree : (3249 : ℤ) * 9025 = 29322225 := by norm_num

end EulerSpectrum.Order9
