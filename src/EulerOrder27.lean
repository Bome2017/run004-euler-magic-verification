/-
# A proper Euler magic matrix of order 27

`EulerOrder27General.lean` proves that one fixed reindexing of the triple
Kronecker product of *any* three `3 × 3` orthogonal-type integer matrices is an
Euler magic matrix of order 27.  Properness — the 729 entry squares pairwise
distinct — is then the only remaining condition, and it is a finite condition on
the three factors.

This file records a triple for which it holds:

    A, γ_A = 5041  = 71²
    B, γ_B = 9801  = 99²
    C, γ_C = 11025 = 105²
    γ = γ_A γ_B γ_C = 544710422025 = 738045²

(the constant is a perfect square, as it must be in odd order).  The witness is
`M27 = kron27 A3 B3 C3`; it is primitive and its 729 entry squares are pairwise
distinct, so it is a **proper Euler magic matrix of order 27**.

The same matrix is checked independently, straight from Definition 1.1 and with
fault-injection controls, by `work/scripts/verify_order27.py`; the search that
produced the reindexing and the triple is `work/scripts/order27_search.py` and
`work/scripts/order27_build.py`.
-/
import EulerOrder27General

namespace EulerSpectrum.Order27

open Matrix

/-- First factor, `A Aᵀ = 5041 I`, nine distinct entry squares. -/
def A3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![51, 46, 18; 42, -54, 19; 26, -3, -66]

/-- Second factor, `B Bᵀ = 9801 I`. -/
def B3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![31, 86, 38; 74, -47, 46; 58, 14, -79]

/-- Third factor, `C Cᵀ = 11025 I`. -/
def C3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 100, 32; 80, -20, 65; 68, 25, -76]

theorem a3_orth : A3 * A3ᵀ = (5041 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A3, Matrix.mul_apply, Fin.sum_univ_succ]

theorem b3_orth : B3 * B3ᵀ = (9801 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B3, Matrix.mul_apply, Fin.sum_univ_succ]

theorem c3_orth : C3 * C3ᵀ = (11025 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [C3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The order-27 witness. -/
def M27 : Matrix (Fin 27) (Fin 27) ℤ := kron27 A3 B3 C3

/-- Condition (1) and the two diagonal conditions, from the general theorem. -/
theorem m27_isEulerMagic : IsEulerMagic M27 544710422025 := by
  have h := kron27_isEulerMagic (A := A3) (B := B3) (C := C3)
    (γA := 5041) (γB := 9801) (γC := 11025) (by norm_num) a3_orth b3_orth c3_orth
  norm_num at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The 729 entry squares are pairwise distinct. -/
theorem m27_isProper : IsProper M27 := by
  have h : (Finset.univ.image (fun p : Fin 27 × Fin 27 => M27 p.1 p.2 ^ 2)).card
      = (Finset.univ : Finset (Fin 27 × Fin 27)).card := by decide
  have hinj := Finset.injOn_of_card_image_eq h
  intro p q hpq
  exact hinj (Finset.mem_coe.2 (Finset.mem_univ p)) (Finset.mem_coe.2 (Finset.mem_univ q)) hpq

/-- **A proper Euler magic matrix of order 27 exists.** -/
theorem exists_proper_eulerMagic_twentyseven :
    ∃ (M : Matrix (Fin 27) (Fin 27) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨M27, 544710422025, m27_isEulerMagic, m27_isProper⟩

/-- The constant is the square forced by the odd order. -/
theorem gamma_twentyseven_is_square : (544710422025 : ℤ) = 738045 ^ 2 := by norm_num

end EulerSpectrum.Order27
