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
import EulerOrder243Def
import EulerOrder243Rows
import EulerThreePow

namespace EulerSpectrum.Order243

open Matrix

/-- The 59049 entry squares are pairwise distinct.  Certified by the lookup tree
`T243` (pure data, trusted nowhere) via the 243 row lemmas of
`EulerOrder243Rows`. -/
theorem m243_isProper : IsProper M243 :=
  isProper_of_lookup_rows M243 (T243.findFuel 40) all_rows

/-- **A proper Euler magic matrix of order 243 exists.** -/
theorem exists_proper_eulerMagic_243 :
    ∃ (M : Matrix (Fin 243) (Fin 243) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨M243, 6755703761825804241225, m243_isEulerMagic, m243_isProper⟩

/-- The same, phrased in the `3^k` tower. -/
theorem exists_proper_eulerMagic_three_pow_five :
    ∃ (M : Matrix (Fin (3 ^ 5)) (Fin (3 ^ 5)) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  exists_proper_eulerMagic_243

theorem gamma_243_is_square : (6755703761825804241225 : ℤ) = 82193088285 ^ 2 := by norm_num

end EulerSpectrum.Order243
