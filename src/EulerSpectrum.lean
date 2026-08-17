/-
# The orthogonality constant of an Euler magic matrix of order `n ≡ 2 (mod 4)`

Run 005, building on the verified order-6 witnesses of Run 001.

An *Euler magic matrix* (Müller, Def. 1.1) of order `n` is `M ∈ ℤ^{n×n}` with
`M Mᵀ = γ I`, `∑ᵢ mᵢᵢ² = γ`, `∑ᵢ mᵢ,ₙ₊₁₋ᵢ² = γ`, `γ ≠ 0`.

The seed formalisation records the obstruction `γ ≢ 3 (mod 4)` for order 6.
This file proves a strictly stronger arithmetic obstruction which depends only
on the orthogonality condition `M Mᵀ = γ I`:

  **if `n ≡ 2 (mod 4)` then `γ` is a sum of two integer squares**,

equivalently `v_p(γ)` is even for every prime `p ≡ 3 (mod 4)`.  For `n = 6`
this is sharp: every sum of two squares occurs (`exists_orth_six`).

The proof is elementary.  Write `M = P · diag(d) · F` with `P`, `F` unimodular
(Smith normal form).  Then

    dᵢ dⱼ Gᵢⱼ = γ Wᵢⱼ,   G = F Fᵀ,   W = P⁻¹ (P⁻¹)ᵀ,

both `G` and `W` integral.  If `v_p(γ) = a = 2k+1` is odd, split the indices as
`S = {i : v_p(dᵢ) > k}` and `T = {i : v_p(dᵢ) ≤ k}`.  On `S × S` the identity
forces `p ∣ Wᵢⱼ`, on `T × T` it forces `p ∣ Gᵢⱼ`.  So the rows of `P⁻¹` indexed
by `S` and the rows of `F` indexed by `T` span totally isotropic subspaces of
`𝔽ₚ^n` for the standard bilinear form, of dimensions `|S|` and `|T|` with
`|S| + |T| = n = 2m`.  For `p ≡ 3 (mod 4)` and `m` odd there is no totally
isotropic subspace of dimension `m` (its existence forces `-1` to be a square),
so `|S| ≤ m-1` and `|T| ≤ m-1`, contradicting `|S| + |T| = 2m`.
-/
import Mathlib

namespace EulerSpectrum

open Matrix Finset

/-! ## Part 1.  A totally isotropic half-dimensional block forces `-1` to be a square

If `R` is nonsingular of size `2m` and the Gram matrix `R Rᵀ` vanishes on an
`m × m` block of indices, then `-1` is a square in the field.  (For `m` odd this
is the classical fact that the standard form of rank `2m` is not hyperbolic
unless `-1` is a square.) -/

theorem isSquare_neg_one_of_isotropic {F : Type*} [Field F] {m : ℕ} (hm : Odd m)
    (R : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (hR : R.det ≠ 0)
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (hiso : ∀ i j, (R * Rᵀ) (e (Sum.inl i)) (e (Sum.inl j)) = 0) :
    IsSquare (-1 : F) := by
  rcases eq_or_ne (2 : F) 0 with h2 | h2
  · exact ⟨1, by rw [show (-1 : F) = 1 by linear_combination -h2]; ring⟩
  set H : Matrix (Fin (2 * m)) (Fin (2 * m)) F := R * Rᵀ with hH
  set H' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := H.submatrix e e with hH'
  have hdet : H'.det = R.det ^ 2 := by
    rw [hH', det_submatrix_equiv_self, hH, det_mul, det_transpose, sq]
  have hsymm : H'ᵀ = H' := by
    ext i j
    simp [hH', hH, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  set Z := H'.toBlocks₁₂ with hZdef
  set Y := H'.toBlocks₂₂ with hYdef
  have hYsymm : Yᵀ = Y := by
    ext i j
    have := congrFun (congrFun hsymm (Sum.inr j)) (Sum.inr i)
    simpa [hYdef, Matrix.toBlocks₂₂] using this.symm
  have hblocks : H' = fromBlocks 0 Z Zᵀ Y := by
    rw [hZdef, hYdef]
    conv_lhs => rw [← fromBlocks_toBlocks H']
    congr 1
    · ext i j; exact hiso i j
    · ext i j
      have := congrFun (congrFun hsymm (Sum.inr i)) (Sum.inl j)
      simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this.symm
  have hZdet : Z.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hkey : (Sum.elim u 0 : Fin m ⊕ Fin m → F) ᵥ* H' = 0 := by
      rw [hblocks]
      ext j
      rcases j with j | j
      · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
      · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          fromBlocks_apply₁₂, fromBlocks_apply₂₂, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
        have := congrFun hu j
        simpa [Matrix.vecMul, dotProduct] using this
    have hne : (Sum.elim u 0 : Fin m ⊕ Fin m → F) ≠ 0 := by
      intro h
      exact hu0 (funext fun i => by simpa using congrFun h (Sum.inl i))
    have hdet0 : H'.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hne, hkey⟩
    rw [hdet] at hdet0
    exact hR (pow_eq_zero_iff (by norm_num) |>.mp hdet0)
  set C : Matrix (Fin m) (Fin m) F := ((2 : F)⁻¹ • (1 - Y)) * Z⁻¹ with hC
  have hCZ : C * Z = (2 : F)⁻¹ • (1 - Y) := by
    rw [hC, Matrix.mul_assoc, Matrix.nonsing_inv_mul Z (isUnit_iff_ne_zero.mpr hZdet),
      Matrix.mul_one]
  set L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := fromBlocks 1 0 C 1 with hL
  have hLdet : L.det = 1 := by rw [hL, det_fromBlocks_zero₁₂]; simp
  have hconj : L * H' * Lᵀ = fromBlocks 0 Z Zᵀ 1 := by
    rw [hblocks, hL, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    congr 1 <;> simp [hCZ]
    · rw [← Matrix.transpose_mul, hCZ, transpose_smul, transpose_sub, transpose_one, hYsymm,
        ← add_assoc,
        show ((2 : F)⁻¹ • (1 - Y) + (2 : F)⁻¹ • (1 - Y) : Matrix (Fin m) (Fin m) F) = 1 - Y by
          rw [← two_smul F ((2 : F)⁻¹ • (1 - Y)), smul_smul, mul_inv_cancel₀ h2, one_smul]]
      abel
  have h1 : (fromBlocks 0 Z Zᵀ (1 : Matrix (Fin m) (Fin m) F)).det = (-1) ^ m * (Z.det) ^ 2 := by
    haveI : Invertible (1 : Matrix (Fin m) (Fin m) F) := invertibleOne
    rw [det_fromBlocks₂₂]
    simp [Matrix.det_neg, sq]
  have h2' : H'.det = (-1) ^ m * (Z.det) ^ 2 := by
    have := congrArg Matrix.det hconj
    rw [det_mul, det_mul, hLdet, det_transpose, hLdet, one_mul, mul_one, h1] at this
    exact this
  rw [hdet, hm.neg_one_pow, neg_one_mul] at h2'
  refine ⟨R.det / Z.det, ?_⟩
  rw [div_mul_div_comm, ← sq, ← sq, h2']
  field_simp

/-! ## Part 2.  Smith normal form of a nonsingular integer matrix -/

/-- Every nonsingular integer square matrix factors as `P · diag d · F` with `P`
and `F` unimodular.  (Smith normal form; the divisibility chain is not needed.) -/
theorem exists_snf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    ∃ (P F : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsUnit P.det ∧ IsUnit F.det ∧ M = P * diagonal d * F := by
  classical
  have hli : LinearIndependent ℤ (fun i => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    refine hM (Matrix.exists_vecMul_eq_zero_iff.mp ⟨g, fun h => hgi (by rw [h]; rfl), ?_⟩)
    ext k
    have := congrFun hg k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  set N := Submodule.span ℤ (Set.range (fun i => M i)) with hN
  let bM : Module.Basis (Fin n) ℤ N := Module.Basis.span hli
  have hbM : ∀ i, (bM i : Fin n → ℤ) = M i := fun i => Module.Basis.span_apply hli i
  have hrank : Module.finrank ℤ N = Module.finrank ℤ (Fin n → ℤ) := by
    rw [Module.finrank_eq_card_basis bM]; simp
  obtain ⟨b', a, ab', hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (N := N) (Pi.basisFun ℤ (Fin n)) hrank
  refine ⟨Matrix.of fun i j => ab'.repr (bM i) j, Matrix.of fun i j => (b' i : Fin n → ℤ) j,
    a, ?_, ?_, ?_⟩
  · have : (Matrix.of fun i j => ab'.repr (bM i) j) = (ab'.toMatrix (fun i => bM i))ᵀ := by
      ext i j; simp [Module.Basis.toMatrix]
    rw [this, det_transpose]
    exact Module.Basis.isUnit_det ab' bM
  · have : (Matrix.of fun i j => (b' i : Fin n → ℤ) j)
        = ((Pi.basisFun ℤ (Fin n)).toMatrix (fun i => b' i))ᵀ := by
      ext i j; simp [Module.Basis.toMatrix]
    rw [this, det_transpose]
    exact Module.Basis.isUnit_det _ b'
  · ext i k
    have h2 : (bM i : Fin n → ℤ) = ∑ j, (ab'.repr (bM i) j) • ((ab' j : Fin n → ℤ)) := by
      have := congrArg N.subtype (ab'.sum_repr (bM i))
      rw [map_sum] at this
      simp only [map_smul, Submodule.subtype_apply] at this
      exact this.symm
    rw [hbM] at h2
    have h3 : M i k = ∑ j, (ab'.repr (bM i) j) * (a j * (b' j : Fin n → ℤ) k) := by
      have := congrFun h2 k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => by rw [hsnf j]; simp
    rw [h3]
    simp [Matrix.mul_apply, diagonal, Finset.sum_ite_eq', mul_assoc]

/-! ## Part 3.  Two bridging lemmas -/

/-- Any set of at least `m` indices in `Fin (2*m)` can be taken as the image of
the left summand of an equivalence `Fin m ⊕ Fin m ≃ Fin (2*m)`. -/
lemma exists_equiv_mem {m : ℕ} (S : Finset (Fin (2 * m))) (hS : m ≤ S.card) :
    ∃ e : Fin m ⊕ Fin m ≃ Fin (2 * m), ∀ i, e (Sum.inl i) ∈ S := by
  classical
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hS
  have hcompl : S'ᶜ.card = m := by
    have h := Finset.card_add_card_compl S'
    simp only [Fintype.card_fin, hS'card] at h
    omega
  let e1 : Fin m ≃ {x // x ∈ S'} := (S'.orderIsoOfFin hS'card).toEquiv
  let e2 : Fin m ≃ {x // x ∉ S'} :=
    ((S'ᶜ).orderIsoOfFin hcompl).toEquiv.trans (Equiv.subtypeEquivRight (by simp))
  refine ⟨(Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S')), fun i => ?_⟩
  simpa using hS'sub (e1 i).2

/-- Integral form of `isSquare_neg_one_of_isotropic`: if a unimodular integer
matrix `A` of size `2m` has `A Aᵀ ≡ 0 (mod p)` on an `S × S` block with
`|S| ≥ m` and `m` odd, then `-1` is a square mod `p`. -/
lemma isSquare_neg_one_of_isotropic_int {m : ℕ} (hm : Odd m) (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) (hA : IsUnit A.det)
    (S : Finset (Fin (2 * m))) (hS : m ≤ S.card)
    (hiso : ∀ i ∈ S, ∀ j ∈ S, (p : ℤ) ∣ (A * Aᵀ) i j) :
    IsSquare (-1 : ZMod p) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_mem S hS
  set B : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod p) := A.map (Int.cast) with hB
  have hdetB : B.det = ((A.det : ℤ) : ZMod p) := by
    have := RingHom.map_det (Int.castRingHom (ZMod p)) A
    simpa [hB, RingHom.mapMatrix] using this.symm
  have hBne : B.det ≠ 0 := by
    rw [hdetB]
    rcases Int.isUnit_iff.mp hA with h | h <;> simp [h]
  refine isSquare_neg_one_of_isotropic hm B hBne e ?_
  intro i j
  have hmul : B * Bᵀ = (A * Aᵀ).map (Int.cast) := by
    ext s t
    simp [hB, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  rw [hmul]
  have h := hiso _ (he i) _ (he j)
  simp only [Matrix.map_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast h)

/-! ## Part 4.  The obstruction -/

/-- **Main theorem.**  If `n = 2m` with `m` odd and `M Mᵀ = γ • 1` with `γ ≠ 0`,
then no prime `p ≡ 3 (mod 4)` divides `γ` to an odd power. -/
theorem even_of_orth {m : ℕ} (hm : Odd m)
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) (γ : ℤ) (hγ : γ ≠ 0)
    (horth : M * Mᵀ = γ • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ))
    (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (a : ℕ) (u : ℤ) (hu : ¬ ((p : ℤ) ∣ u)) (hγa : γ = (p : ℤ) ^ a * u) :
    Even a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_contra hodd
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := by
    rcases Nat.even_or_odd a with h | h
    · exact absurd h hodd
    · obtain ⟨k, hk⟩ := h; exact ⟨k, hk⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hdetM : M.det ≠ 0 := by
    intro h0
    have hdd := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one] at hdd
    exact hγ (pow_eq_zero_iff (by omega) |>.mp hdd.symm)
  obtain ⟨P, F, d, hP, hF, hMfac⟩ := exists_snf M hdetM
  have hd : ∀ i, d i ≠ 0 := by
    intro i hi
    apply hdetM
    rw [hMfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) hi]
    ring
  set G : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := F * Fᵀ with hG
  set W : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := P⁻¹ * (P⁻¹)ᵀ with hW
  have h1 : P * (diagonal d * G * diagonal d) * Pᵀ
      = γ • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) := by
    rw [← horth, hMfac, hG, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    noncomm_ring
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPT : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPinv, Matrix.transpose_one]
  have key : diagonal d * G * diagonal d = γ • W := by
    calc diagonal d * G * diagonal d
        = (P⁻¹ * P) * (diagonal d * G * diagonal d) * (Pᵀ * (P⁻¹)ᵀ) := by
          rw [hPinv, hPT]; noncomm_ring
      _ = P⁻¹ * (P * (diagonal d * G * diagonal d) * Pᵀ) * (P⁻¹)ᵀ := by noncomm_ring
      _ = γ • W := by rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
  have keye : ∀ i j, d i * G i j * d j = γ * W i j := by
    intro i j
    have := congrFun (congrFun key i) j
    simpa [Matrix.mul_apply, Matrix.diagonal, Finset.sum_ite_eq', mul_comm, mul_assoc,
      mul_left_comm] using this
  have aux : ∀ i, ∃ (ei : ℕ) (ci : ℤ), d i = (p : ℤ) ^ ei * ci ∧ ¬ ((p : ℤ) ∣ ci) := by
    intro i
    have hfin : FiniteMultiplicity (p : ℤ) (d i) :=
      Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.one_lt.ne', hd i⟩
    obtain ⟨cc, hcc, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    exact ⟨_, cc, hcc, hnd⟩
  choose e c he hc using aux
  set S : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => k < e i) with hSdef
  -- On `S × S` the identity forces `p ∣ W i j`.
  have hSS : ∀ i ∈ S, ∀ j ∈ S, (p : ℤ) ∣ W i j := by
    intro i hi j hj
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdi : (p : ℤ) ^ (k + 1) ∣ d i := by
      rw [he i]; exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    have hdj : (p : ℤ) ^ (k + 1) ∣ d j := by
      rw [he j]; exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    obtain ⟨z, hz⟩ : (p : ℤ) ^ (2 * k + 2) ∣ d i * d j := by
      have h := mul_dvd_mul hdi hdj
      rwa [← pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by ring] at h
    have heq := keye i j
    rw [hγa, hk] at heq
    have h2 : (p : ℤ) ^ (2 * k + 1) * ((p : ℤ) * z * G i j)
        = (p : ℤ) ^ (2 * k + 1) * (u * W i j) := by
      linear_combination heq - G i j * hz
    have h3 := mul_left_cancel₀ (pow_ne_zero (2 * k + 1) hp0) h2
    have hdvd : (p : ℤ) ∣ u * W i j := ⟨z * G i j, by linear_combination -h3⟩
    exact (hpZ.dvd_mul.mp hdvd).resolve_left hu
  -- On `Sᶜ × Sᶜ` it forces `p ∣ G i j`.
  have hSc : ∀ i ∉ S, ∀ j ∉ S, (p : ℤ) ∣ G i j := by
    intro i hi j hj
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
    have hs1 : 1 ≤ 2 * k + 1 - (e i + e j) := by omega
    have hpow : (p : ℤ) ^ (2 * k + 1)
        = (p : ℤ) ^ (e i + e j) * (p : ℤ) ^ (2 * k + 1 - (e i + e j)) := by
      rw [← pow_add]; congr 1; omega
    have heq := keye i j
    rw [hγa, hk, he i, he j, hpow, pow_add] at heq
    have h2 : ((p : ℤ) ^ (e i) * (p : ℤ) ^ (e j)) * (c i * c j * G i j)
        = ((p : ℤ) ^ (e i) * (p : ℤ) ^ (e j))
            * ((p : ℤ) ^ (2 * k + 1 - (e i + e j)) * u * W i j) := by
      linear_combination heq
    have h3 := mul_left_cancel₀
      (by positivity : ((p : ℤ) ^ (e i) * (p : ℤ) ^ (e j)) ≠ 0) h2
    have hdvd : (p : ℤ) ∣ c i * c j * G i j := by
      rw [h3]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) u) _
    rcases hpZ.dvd_mul.mp hdvd with h | h
    · rcases hpZ.dvd_mul.mp h with h' | h'
      · exact absurd h' (hc i)
      · exact absurd h' (hc j)
    · exact h
  have hcard : S.card + Sᶜ.card = 2 * m := by
    rw [Finset.card_add_card_compl]; simp
  have hsq : IsSquare (-1 : ZMod p) := by
    rcases Nat.lt_or_ge S.card m with h | h
    · refine isSquare_neg_one_of_isotropic_int hm p F hF Sᶜ (by omega) ?_
      intro i hi j hj
      exact hSc i (by simpa using hi) j (by simpa using hj)
    · refine isSquare_neg_one_of_isotropic_int hm p P⁻¹ ?_ S h ?_
      · rw [Matrix.det_nonsing_inv]
        rcases Int.isUnit_iff.mp hP with h' | h' <;> simp [h']
      · intro i hi j hj; exact hSS i hi j hj
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4

/-! ## Part 5.  Consequences: the complete `γ`-spectrum

For each `n ≥ 1` let

  `Spec n = {γ ∈ ℤ, γ ≠ 0 : ∃ M ∈ ℤ^{n×n}, M Mᵀ = γ I}`.

The results below determine `Spec n` completely:

* `n` odd  : `Spec n = ` nonzero perfect squares (`orth_odd_iff`);
* `n ≡ 2 (mod 4)` : `Spec n = ` positive sums of two squares
  (`gamma_sq_add_sq` and `exists_orth_two_mul`);
* `n ≡ 0 (mod 4)` : `Spec n = ` all positive integers (`exists_orth_four_mul`).

Note `γ > 0` always (`gamma_pos_of_orth`). -/

/-- The orthogonality constant is positive. -/
theorem gamma_pos_of_orth {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) (hγ : γ ≠ 0)
    (horth : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ)) : 0 < γ := by
  have h := congrFun (congrFun horth ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  rcases hγ.lt_or_gt with hlt | hgt
  · exfalso
    have : (0 : ℤ) ≤ ∑ k, M ⟨0, hn⟩ k * M ⟨0, hn⟩ k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    omega
  · exact hgt

/-- **Two-square theorem for `n ≡ 2 (mod 4)`.**  If `M Mᵀ = γ I` for an integer
matrix of size `2m` with `m` odd and `γ ≠ 0`, then `γ` is a sum of two integer
squares.  This strictly strengthens the seed obstruction `γ ≢ 3 (mod 4)`. -/
theorem gamma_sq_add_sq {m : ℕ} (hm : Odd m)
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) (γ : ℤ) (hγ : γ ≠ 0)
    (horth : M * Mᵀ = γ • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)) :
    ∃ x y : ℤ, γ = x ^ 2 + y ^ 2 := by
  have hm0 : 0 < m := hm.pos
  have hpos : 0 < γ := gamma_pos_of_orth (by omega) M γ hγ horth
  obtain ⟨N, hN⟩ : ∃ N : ℕ, γ = (N : ℤ) := ⟨γ.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN; omega
  have hcond : ∀ q ∈ N.primeFactors, q % 4 = 3 → Even (padicValNat q N) := by
    intro q hq hq4
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hsplit : q ^ (N.factorization q) * (N / q ^ (N.factorization q)) = N :=
      Nat.ordProj_mul_ordCompl_eq_self N q
    have hnd : ¬ q ∣ (N / q ^ (N.factorization q)) := Nat.not_dvd_ordCompl hqp hN0
    have hfd : N.factorization q = padicValNat q N := Nat.factorization_def N hqp
    have hcast : γ = (q : ℤ) ^ (N.factorization q)
        * ((N / q ^ (N.factorization q) : ℕ) : ℤ) := by
      rw [hN]; exact_mod_cast congrArg (fun t : ℕ => (t : ℤ)) hsplit.symm
    exact hfd ▸ even_of_orth hm M γ hγ horth q hqp hq4 (N.factorization q)
      ((N / q ^ (N.factorization q) : ℕ) : ℤ) (by exact_mod_cast hnd) hcast
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hcond
  exact ⟨x, y, by rw [hN, hxy]; push_cast; ring⟩

/-- For odd order the constant is a perfect square (the classical determinant
argument, recorded here in the general form used by the classification). -/
theorem isSquare_gamma_of_odd {n : ℕ} (hn : Odd n) (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ)
    (horth : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ)) : IsSquare γ := by
  obtain ⟨t, rfl⟩ := hn
  have hdd : M.det * M.det = γ ^ (2 * t + 1) := by
    have := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one] at this
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by ring⟩
  have hD : (γ ^ t) ^ 2 ∣ M.det ^ 2 := ⟨γ, by rw [← pow_mul, sq, hdd]; ring⟩
  obtain ⟨e, he⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hD
  refine ⟨e, ?_⟩
  rw [he] at hdd
  exact (mul_left_cancel₀ (pow_ne_zero (2 * t) hγ)
    (show γ ^ (2 * t) * (e * e) = γ ^ (2 * t) * γ by linear_combination hdd)).symm

/-- Block-diagonal composition: a `k × k` solution for `γ` yields a `km × km`
solution for the same `γ`. -/
theorem exists_orth_blocks {k : ℕ} (m : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (γ : ℤ)
    (hB : B * Bᵀ = γ • 1) :
    ∃ M : Matrix (Fin (k * m)) (Fin (k * m)) ℤ, M * Mᵀ = γ • 1 := by
  classical
  set A : Matrix (Fin k × Fin m) (Fin k × Fin m) ℤ := blockDiagonal (fun _ => B) with hA
  have hAA : A * Aᵀ = γ • 1 := by
    rw [hA, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
    simp only [hB]
    rw [show (fun _ : Fin m => γ • (1 : Matrix (Fin k) (Fin k) ℤ))
        = γ • (fun _ : Fin m => (1 : Matrix (Fin k) (Fin k) ℤ)) from rfl,
      Matrix.blockDiagonal_smul]
    congr 1
    exact Matrix.blockDiagonal_one
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  refine ⟨(Matrix.reindex e e A), ?_⟩
  show A.submatrix e.symm e.symm * (A.submatrix e.symm e.symm)ᵀ = γ • 1
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv A Aᵀ _ e.symm _, hAA,
    show ((γ • (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℤ)).submatrix
        (⇑e.symm) (⇑e.symm)) = γ • ((1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℤ).submatrix
        (⇑e.symm) (⇑e.symm)) from rfl,
    Matrix.submatrix_one_equiv]

/-- **Sharpness in even order `2m`.**  Every sum of two squares is realised, by
`m` copies of the `2 × 2` block `!![x, y; -y, x]`. -/
theorem exists_orth_two_mul (m : ℕ) (γ x y : ℤ) (h : γ = x ^ 2 + y ^ 2) :
    ∃ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ, M * Mᵀ = γ • 1 := by
  refine exists_orth_blocks m !![x, y; -y, x] γ ?_
  subst h; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Order divisible by 4 is unobstructed.**  Every `γ ≥ 0` is realised in order
`4m`, by `m` copies of the quaternionic block and Lagrange's four-square
theorem. -/
theorem exists_orth_four_mul (m : ℕ) (γ : ℤ) (hγ : 0 ≤ γ) :
    ∃ M : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, M * Mᵀ = γ • 1 := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, γ = (N : ℤ) := ⟨γ.toNat, (Int.toNat_of_nonneg hγ).symm⟩
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares N
  refine exists_orth_blocks m
    !![(a : ℤ), b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a] _ ?_
  have hN : ((N : ℤ)) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
    rw [← habcd]; push_cast; ring
  rw [hN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Odd order: the achievable constants are exactly the perfect squares. -/
theorem orth_odd_iff {n : ℕ} (hn : Odd n) (γ : ℤ) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M * Mᵀ = γ • 1) ↔ IsSquare γ := by
  constructor
  · rintro ⟨M, hM⟩; exact isSquare_gamma_of_odd hn M γ hM
  · rintro ⟨x, hx⟩
    refine ⟨Matrix.diagonal (fun _ => x), ?_⟩
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h, hx]

/-- **Order 6: the complete spectrum.**  A nonzero `γ` is the orthogonality
constant of some integer `6 × 6` matrix iff `γ` is a sum of two squares. -/
theorem orth_six_iff (γ : ℤ) (hγ : γ ≠ 0) :
    (∃ M : Matrix (Fin 6) (Fin 6) ℤ, M * Mᵀ = γ • 1) ↔ ∃ x y : ℤ, γ = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨M, hM⟩
    exact gamma_sq_add_sq (m := 3) (by decide) M γ hγ hM
  · rintro ⟨x, y, h⟩
    exact exists_orth_two_mul 3 γ x y h

/-! ### Specialisation to Euler magic matrices

Definition 1.1 (Müller): `M ∈ ℤ^{n×n}` is *Euler magic* with constant `γ ≠ 0`
when `M Mᵀ = γ I`, `∑ᵢ mᵢᵢ² = γ` and `∑ᵢ mᵢ,ₙ₊₁₋ᵢ² = γ`.  Only the first
condition is used below, so the obstruction applies to the whole class. -/

/-- Definition 1.1, restated for order `n` (`Fin n` indices, so the anti-diagonal
is `i ↦ (i, rev i)`). -/
def IsEulerMagic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) : Prop :=
  γ ≠ 0 ∧ M * Mᵀ = γ • 1 ∧ (∑ i, M i i ^ 2) = γ ∧ (∑ i, M i i.rev ^ 2) = γ

/-- **The constant of an order-6 Euler magic matrix is a sum of two squares.**
In particular no order-6 Euler magic matrix has `γ` divisible by an odd power of
a prime `≡ 3 (mod 4)`; e.g. `γ ∈ {3, 6, 7, 11, 12, 14, 15, ...}` is impossible.
The verified Run-004 witnesses have `γ = 18500 = 2² + 136²` and
`γ = 43290 = 21² + 207²`. -/
theorem eulerMagic6_gamma_sq_add_sq (M : Matrix (Fin 6) (Fin 6) ℤ) (γ : ℤ)
    (h : IsEulerMagic M γ) : ∃ x y : ℤ, γ = x ^ 2 + y ^ 2 :=
  gamma_sq_add_sq (m := 3) (by decide) M γ h.1 h.2.1

/-! ## Part 6.  A constructive family: the integer Cayley transform

The classification above is existential; for exploration one wants an explicit
generator.  For any skew-symmetric integer `S`, the Cayley transform
`(1 - S)(1 + S)⁻¹` is rational orthogonal, and clearing denominators with the
adjugate gives an *integer* matrix

    `M = (1 - S) · adj(1 + S)`,   `M Mᵀ = det(1 + S)² · I`.

Dividing `M` by the gcd of its entries gives a primitive example.  For odd `n`
this reaches exactly the arithmetically allowed constants (perfect squares,
`orth_odd_iff`), and it is the generator used by the order-7 experiments in
`work/scripts/order7_search.py`. -/

/-- For a skew-symmetric matrix over `ℚ`, `1 + S` is nonsingular. -/
theorem det_one_add_skew_ne_zero_rat {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (hS : Sᵀ = -S) :
    (1 + S).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have h1 : ∀ j, v j + (v ᵥ* S) j = 0 := by
    intro j
    have := congrFun hv j
    simpa [Matrix.vecMul_add, Matrix.vecMul_one] using this
  have hskew : ∀ i j, S i j = - S j i := by
    intro i j
    have := congrFun (congrFun hS j) i
    simpa [Matrix.transpose_apply] using this
  set x : ℚ := ∑ i, ∑ j, v i * S i j * v j with hx
  have hxneg : x = -x := by
    conv_lhs => rw [hx, Finset.sum_comm]
    rw [hx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hskew j i]; ring
  have hx0 : x = 0 := by linarith
  have hsum : ∑ j, (v j * v j + (v ᵥ* S) j * v j) = 0 :=
    Finset.sum_eq_zero fun j _ => by linear_combination v j * h1 j
  rw [Finset.sum_add_distrib] at hsum
  have hxx : ∑ j, (v ᵥ* S) j * v j = x := by
    rw [hx, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      simp [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [hxx, hx0, add_zero] at hsum
  apply hv0
  funext i
  have hnn : ∀ j ∈ Finset.univ, (0 : ℚ) ≤ v j * v j := fun j _ => mul_self_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
  simpa using mul_self_eq_zero.mp this

/-- For a skew-symmetric matrix over `ℤ`, `1 + S` is nonsingular. -/
theorem det_one_add_skew_ne_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hS : Sᵀ = -S) :
    (1 + S).det ≠ 0 := by
  intro h
  have hmap : ((1 + S).map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) = 1 + S.map (Int.cast) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  refine det_one_add_skew_ne_zero_rat (S.map (Int.cast)) ?_ ?_
  · ext i j
    have := congrFun (congrFun hS i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at *
    exact_mod_cast congrArg (fun t : ℤ => (t : ℚ)) this
  · rw [← hmap]
    have := RingHom.map_det (Int.castRingHom ℚ) (1 + S)
    rw [h] at this
    simpa [RingHom.mapMatrix] using this.symm

/-- **Integer Cayley construction.**  For every skew-symmetric integer matrix
`S`, the integer matrix `M = (1 - S) · adj(1 + S)` satisfies
`M Mᵀ = det(1 + S)² · I`. -/
theorem cayley_orth {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hS : Sᵀ = -S) :
    (((1 : Matrix (Fin n) (Fin n) ℤ) - S) * (1 + S).adjugate) *
        (((1 : Matrix (Fin n) (Fin n) ℤ) - S) * (1 + S).adjugate)ᵀ
      = ((1 + S).det ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hdet : (1 + S).det ≠ 0 := det_one_add_skew_ne_zero S hS
  set P : Matrix (Fin n) (Fin n) ℤ := 1 + S with hP
  set Q : Matrix (Fin n) (Fin n) ℤ := 1 - S with hQ
  have hPT : Pᵀ = Q := by rw [hP, hQ, Matrix.transpose_add, Matrix.transpose_one, hS]; abel
  have hQT : Qᵀ = P := by rw [hQ, hP, Matrix.transpose_sub, Matrix.transpose_one, hS]; abel
  have hcomm : P * Q = Q * P := by rw [hP, hQ]; noncomm_ring
  have hdetQ : Q.det = P.det := by rw [← hPT, Matrix.det_transpose]
  have hMT : (Q * P.adjugate)ᵀ = Q.adjugate * P := by
    rw [Matrix.transpose_mul, Matrix.adjugate_transpose, hPT, hQT]
  have key : P * ((Q * P.adjugate) * (Q.adjugate * P))
      = P * ((P.det ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    have e1 : P * ((Q * P.adjugate) * (Q.adjugate * P))
        = (P * Q) * (P.adjugate * Q.adjugate) * P := by noncomm_ring
    rw [e1, hcomm, ← Matrix.adjugate_mul_distrib, Matrix.mul_adjugate, Matrix.det_mul, hdetQ]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sq]
  have hcancel : (Q * P.adjugate) * (Q.adjugate * P)
      = (P.det ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have h0 : P * (((Q * P.adjugate) * (Q.adjugate * P))
        - (P.det ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)) = 0 := by
      rw [Matrix.mul_sub, key]; abel
    have h1 := congrArg (fun X => P.adjugate * X) h0
    simp only [Matrix.mul_zero] at h1
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hdet)
  rw [hMT, hcancel]

end EulerSpectrum
