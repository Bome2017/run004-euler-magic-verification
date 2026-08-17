/-
# A proper Euler magic matrix of order 243

`243 = 27 · 9 = 3^5`.  By the two universal constructions
(`Order27.kron27_isEulerMagic` for any three `3 × 3` orthogonality-type seeds,
`Order9.kron9_isEulerMagic` for any two) and closure of Euler magic matrices
under the lexicographic Kronecker product
(`kronLex_isEulerMagic_of_eulerMagic`),

    M243 = kronLex (kron27 A B C) (kron9 D E)

is Euler magic of order 243 with constant `γ_A γ_B γ_C γ_D γ_E` for *every*
quintuple of seeds; properness is the only remaining condition, and by
`isProper_kronLex_of_injective` it says exactly that the `9^5 = 59049` products
of entry squares of the five seeds are pairwise distinct.

The quintuple used here was found by the depth-first search
`work/scripts/order3k_search.py` over the deduplicated pool of magnitude-proper
`3 × 3` seeds in the quaternion box `|·| ≤ 16`.  (An earlier random sampling of
quintuples had found none, and the absence was recorded in
`work/data/order3k_distinct.out` as "no tuple found"; that was an artefact of
random sampling, not an obstruction — see `work/notes/04_recovery_and_order243.md`.)

    γ_A = 3249,  γ_B = 9025,  γ_C = 21609,  γ_D = 53361,  γ_E = 199809,
    γ   = 6755703761825804241225 = 82193088285²

The witness is checked independently, from Definition 1.1 and with
fault-injection controls, by `work/scripts/verify_order243.py`
(`work/data/verify_order243.out`).
-/
import EulerProperCertFuel
import EulerOrder243Cert
import EulerOrder27General
import EulerThreePow

namespace EulerSpectrum.Order243

open Matrix

set_option maxRecDepth 40000

def A243 : Matrix (Fin 3) (Fin 3) ℤ := !![28, 47, 16; 44, -32, 17; 23, 4, -52]
def B243 : Matrix (Fin 3) (Fin 3) ℤ := !![75, 54, 22; 50, -78, 21; 30, -5, -90]
def C243 : Matrix (Fin 3) (Fin 3) ℤ := !![79, 122, 22; 118, -82, 31; 38, 1, -142]
def D243 : Matrix (Fin 3) (Fin 3) ℤ := !![163, 146, 74; 134, -179, 58; 94, 2, -211]
def E243 : Matrix (Fin 3) (Fin 3) ℤ := !![-53, 382, 226; 346, -107, 262; 278, 206, -283]

theorem a243_orth : A243 * A243ᵀ = (3249 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A243, Matrix.mul_apply, Fin.sum_univ_succ]

theorem b243_orth : B243 * B243ᵀ = (9025 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B243, Matrix.mul_apply, Fin.sum_univ_succ]

theorem c243_orth : C243 * C243ᵀ = (21609 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C243, Matrix.mul_apply, Fin.sum_univ_succ]

theorem d243_orth : D243 * D243ᵀ = (53361 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D243, Matrix.mul_apply, Fin.sum_univ_succ]

theorem e243_orth : E243 * E243ᵀ = (199809 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E243, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The order-243 witness. -/
def M243 : Matrix (Fin 243) (Fin 243) ℤ :=
  kronLex (Order27.kron27 A243 B243 C243) (Order9.kron9 D243 E243)

theorem m243_isEulerMagic : IsEulerMagic M243 6755703761825804241225 := by
  have h27 : IsEulerMagic (Order27.kron27 A243 B243 C243) (3249 * (9025 * 21609)) :=
    Order27.kron27_isEulerMagic (by norm_num) a243_orth b243_orth c243_orth
  have h9 : IsEulerMagic (Order9.kron9 D243 E243) (53361 * 199809) :=
    Order9.kron9_isEulerMagic (by norm_num) d243_orth e243_orth
  have h := kronLex_isEulerMagic_of_eulerMagic h27 h9
  norm_num at h
  exact h

end EulerSpectrum.Order243
