/-
# Euler magic matrices in every order `3^k`, `k ≥ 2`

The order-9 and order-27 constructions are *universal*: for any two (resp. any
three) `3 × 3` integer matrices satisfying condition (1) of Definition 1.1, one
fixed reindexing of their Kronecker product is Euler magic
(`Order9.kron9_isEulerMagic`, `Order27.kron27_isEulerMagic`).  Euler magic
matrices are closed under the lexicographic Kronecker product
(`kronLex_isEulerMagic_of_eulerMagic`).  Since every `k ≥ 2` is a sum of `2`s
and `3`s, those three facts already give the whole tower.

This file proves that, and it separates the two halves of the problem cleanly.

* `exists_eulerMagic_three_pow_prod`: **Euler magic preservation.**  For every
  `k ≥ 2` and every sequence of `3 × 3` seeds `A 0, …, A (k-1)` with
  `A i * (A i)ᵀ = γ i • 1` and `∏_{i<k} γ i ≠ 0`, there is an Euler magic matrix
  of order `3^k` with constant `∏_{i<k} γ i`.  No hypothesis of properness, and
  none of the seeds needs to be Euler magic itself (order 3 admits no proper
  Euler magic matrix).

* `isProper_kronLex_of_injective`, `isProper_kron9_of_injective`,
  `isProper_kron27_of_injective`: **properness is a condition on products of
  entry squares only.**  Each reindexed Kronecker product is proper as soon as
  the products of one entry square from each factor are pairwise distinct.

So the only obstruction to a proper Euler magic matrix of order `3^k` in this
family is the *distinct-product condition* on the `9^k` products of entry
squares of the `k` seeds.  That condition is **not** proved here for general
`k`; it is a finite check for each fixed tuple of seeds, verified for `k ≤ 6`
by `work/scripts/order3k_search.py`.
-/
import EulerOrder27General
import EulerKroneckerProduct

namespace EulerSpectrum

open Matrix

/-! ## Properness of a reindexed Kronecker product -/

/-- Reindexing by bijections does not affect properness. -/
theorem isProper_submatrix {m n m' n' : Type*} (M : Matrix m n ℤ)
    (e : m' → m) (f : n' → n) (he : Function.Injective e) (hf : Function.Injective f)
    (h : IsProper M) : IsProper (M.submatrix e f) := by
  intro p q hpq
  have : (M (e p.1) (f p.2)) ^ 2 = (M (e q.1) (f q.2)) ^ 2 := hpq
  have h2 := h (a₁ := (e p.1, f p.2)) (a₂ := (e q.1, f q.2)) this
  exact Prod.ext (he (congrArg Prod.fst h2)) (hf (congrArg Prod.snd h2))

/-- **Properness of the lexicographic Kronecker product** is exactly the
distinct-product condition: if the products of one entry square from each factor
are pairwise distinct, the product matrix is proper. -/
theorem isProper_kronLex_of_injective {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ)
    (B : Matrix (Fin b) (Fin b) ℤ)
    (h : Function.Injective fun p : (Fin a × Fin a) × (Fin b × Fin b) =>
      (A p.1.1 p.1.2 * B p.2.1 p.2.2) ^ 2) :
    IsProper (kronLex A B) := by
  intro p q hpq
  have hp : (A (finProdFinEquiv.symm p.1).1 (finProdFinEquiv.symm p.2).1 *
      B (finProdFinEquiv.symm p.1).2 (finProdFinEquiv.symm p.2).2) ^ 2 =
      (A (finProdFinEquiv.symm q.1).1 (finProdFinEquiv.symm q.2).1 *
      B (finProdFinEquiv.symm q.1).2 (finProdFinEquiv.symm q.2).2) ^ 2 := hpq
  have h2 := h (a₁ := (((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1),
      ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)))
    (a₂ := (((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1),
      ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2))) hp
  have e1 : finProdFinEquiv.symm p.1 = finProdFinEquiv.symm q.1 :=
    Prod.ext (congrArg (fun z => z.1.1) h2) (congrArg (fun z => z.2.1) h2)
  have e2 : finProdFinEquiv.symm p.2 = finProdFinEquiv.symm q.2 :=
    Prod.ext (congrArg (fun z => z.1.2) h2) (congrArg (fun z => z.2.2) h2)
  exact Prod.ext (finProdFinEquiv.symm.injective e1) (finProdFinEquiv.symm.injective e2)

/-- Properness of the order-9 construction is the distinct-product condition on
the 81 products of entry squares of the two seeds. -/
theorem isProper_kron9_of_injective (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (h : Function.Injective fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
      (A p.1.1 p.1.2 * B p.2.1 p.2.2) ^ 2) :
    IsProper (Order9.kron9 A B) := by
  intro p q hpq
  have hp : (A (Order9.rowIdx p.1).1 (Order9.colIdx p.2).1 *
      B (Order9.rowIdx p.1).2 (Order9.colIdx p.2).2) ^ 2 =
      (A (Order9.rowIdx q.1).1 (Order9.colIdx q.2).1 *
      B (Order9.rowIdx q.1).2 (Order9.colIdx q.2).2) ^ 2 := hpq
  have h2 := h (a₁ := (((Order9.rowIdx p.1).1, (Order9.colIdx p.2).1),
      ((Order9.rowIdx p.1).2, (Order9.colIdx p.2).2)))
    (a₂ := (((Order9.rowIdx q.1).1, (Order9.colIdx q.2).1),
      ((Order9.rowIdx q.1).2, (Order9.colIdx q.2).2))) hp
  have e1 : Order9.rowIdx p.1 = Order9.rowIdx q.1 :=
    Prod.ext (congrArg (fun z => z.1.1) h2) (congrArg (fun z => z.2.1) h2)
  have e2 : Order9.colIdx p.2 = Order9.colIdx q.2 :=
    Prod.ext (congrArg (fun z => z.1.2) h2) (congrArg (fun z => z.2.2) h2)
  exact Prod.ext (Order9.rowEquiv.injective e1) (Order9.colEquiv.injective e2)

/-- Properness of the order-27 construction is the distinct-product condition on
the 729 products of entry squares of the three seeds. -/
theorem isProper_kron27_of_injective (A B C : Matrix (Fin 3) (Fin 3) ℤ)
    (h : Function.Injective fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
      (A p.1.1 p.1.2 * (B p.2.1.1 p.2.1.2 * C p.2.2.1 p.2.2.2)) ^ 2) :
    IsProper (Order27.kron27 A B C) := by
  intro p q hpq
  have hp : (A (Order27.rowIdx p.1).1 (Order27.colIdx p.2).1 *
      (B (Order27.rowIdx p.1).2.1 (Order27.colIdx p.2).2.1 *
        C (Order27.rowIdx p.1).2.2 (Order27.colIdx p.2).2.2)) ^ 2 =
      (A (Order27.rowIdx q.1).1 (Order27.colIdx q.2).1 *
      (B (Order27.rowIdx q.1).2.1 (Order27.colIdx q.2).2.1 *
        C (Order27.rowIdx q.1).2.2 (Order27.colIdx q.2).2.2)) ^ 2 := hpq
  have h2 := h
    (a₁ := (((Order27.rowIdx p.1).1, (Order27.colIdx p.2).1),
      ((Order27.rowIdx p.1).2.1, (Order27.colIdx p.2).2.1),
      ((Order27.rowIdx p.1).2.2, (Order27.colIdx p.2).2.2)))
    (a₂ := (((Order27.rowIdx q.1).1, (Order27.colIdx q.2).1),
      ((Order27.rowIdx q.1).2.1, (Order27.colIdx q.2).2.1),
      ((Order27.rowIdx q.1).2.2, (Order27.colIdx q.2).2.2))) hp
  have e1 : Order27.rowIdx p.1 = Order27.rowIdx q.1 :=
    Prod.ext (congrArg (fun z => z.1.1) h2)
      (Prod.ext (congrArg (fun z => z.2.1.1) h2) (congrArg (fun z => z.2.2.1) h2))
  have e2 : Order27.colIdx p.2 = Order27.colIdx q.2 :=
    Prod.ext (congrArg (fun z => z.1.2) h2)
      (Prod.ext (congrArg (fun z => z.2.1.2) h2) (congrArg (fun z => z.2.2.2) h2))
  exact Prod.ext (Order27.rowEquiv.injective e1) (Order27.colEquiv.injective e2)

/-! ## The tower of orders `3^k` -/

/-- Existence of an Euler magic matrix of a given order and constant. -/
def HasEulerMagic (n : ℕ) (γ : ℤ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℤ, IsEulerMagic M γ

theorem hasEulerMagic_congr {a b : ℕ} (h : a = b) {γ : ℤ} :
    HasEulerMagic a γ → HasEulerMagic b γ := by
  subst h; exact id

/-- Closure under products of orders: the lexicographic Kronecker product. -/
theorem hasEulerMagic_mul {a b : ℕ} {γA γB : ℤ}
    (hA : HasEulerMagic a γA) (hB : HasEulerMagic b γB) :
    HasEulerMagic (a * b) (γA * γB) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  exact ⟨kronLex A B, kronLex_isEulerMagic_of_eulerMagic hA hB⟩

/-- Order 9 from any two seeds. -/
theorem hasEulerMagic_nine {A B : Matrix (Fin 3) (Fin 3) ℤ} {γA γB : ℤ}
    (hγ : γA * γB ≠ 0) (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1) :
    HasEulerMagic 9 (γA * γB) :=
  ⟨Order9.kron9 A B, Order9.kron9_isEulerMagic hγ hA hB⟩

/-- Order 27 from any three seeds. -/
theorem hasEulerMagic_twentyseven {A B C : Matrix (Fin 3) (Fin 3) ℤ} {γA γB γC : ℤ}
    (hγ : γA * (γB * γC) ≠ 0) (hA : A * Aᵀ = γA • 1) (hB : B * Bᵀ = γB • 1)
    (hC : C * Cᵀ = γC • 1) :
    HasEulerMagic 27 (γA * (γB * γC)) :=
  ⟨Order27.kron27 A B C, Order27.kron27_isEulerMagic hγ hA hB hC⟩

/-- **Euler magic matrices exist in every order `3^k`, `k ≥ 2`, with constant the
product of the constants of any `k` prescribed `3 × 3` seeds.**

None of the seeds needs to be Euler magic — and none can be proper *and* Euler
magic, since order 3 admits no proper Euler magic matrix.  Only condition (1) of
Definition 1.1 is imposed on them. -/
theorem exists_eulerMagic_three_pow_prod
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℤ) (γ : ℕ → ℤ)
    (hA : ∀ i, A i * (A i)ᵀ = γ i • 1) :
    ∀ k, 2 ≤ k → (∏ i ∈ Finset.range k, γ i) ≠ 0 →
      HasEulerMagic (3 ^ k) (∏ i ∈ Finset.range k, γ i) := by
  have hne : ∀ k, (∏ i ∈ Finset.range k, γ i) ≠ 0 → ∀ i < k, γ i ≠ 0 := by
    intro k hk i hi hzero
    exact hk (Finset.prod_eq_zero (Finset.mem_range.mpr hi) hzero)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => intro hk; omega
    | 1 => intro hk; omega
    | 2 =>
      intro _ hprod
      have h0 : γ 0 ≠ 0 := hne 2 hprod 0 (by omega)
      have h1 : γ 1 ≠ 0 := hne 2 hprod 1 (by omega)
      have hp : (∏ i ∈ Finset.range 2, γ i) = γ 0 * γ 1 := by
        simp [Finset.prod_range_succ]
      refine hasEulerMagic_congr (a := 9) (by norm_num) ?_
      rw [hp]
      exact hasEulerMagic_nine (mul_ne_zero h0 h1) (hA 0) (hA 1)
    | 3 =>
      intro _ hprod
      have h0 : γ 0 ≠ 0 := hne 3 hprod 0 (by omega)
      have h1 : γ 1 ≠ 0 := hne 3 hprod 1 (by omega)
      have h2 : γ 2 ≠ 0 := hne 3 hprod 2 (by omega)
      have hp : (∏ i ∈ Finset.range 3, γ i) = γ 0 * (γ 1 * γ 2) := by
        simp [Finset.prod_range_succ]; ring
      refine hasEulerMagic_congr (a := 27) (by norm_num) ?_
      rw [hp]
      exact hasEulerMagic_twentyseven (mul_ne_zero h0 (mul_ne_zero h1 h2)) (hA 0) (hA 1) (hA 2)
    | (n + 4) =>
      intro _ hprod
      have hsplit : (∏ i ∈ Finset.range (n + 4), γ i)
          = (∏ i ∈ Finset.range (n + 2), γ i) * (γ (n + 2) * γ (n + 3)) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ]; ring
      have h2 : γ (n + 2) ≠ 0 := hne (n + 4) hprod (n + 2) (by omega)
      have h3 : γ (n + 3) ≠ 0 := hne (n + 4) hprod (n + 3) (by omega)
      have hrest : (∏ i ∈ Finset.range (n + 2), γ i) ≠ 0 := by
        intro h0
        apply hprod
        rw [hsplit, h0, zero_mul]
      have hsmall : HasEulerMagic (3 ^ (n + 2)) (∏ i ∈ Finset.range (n + 2), γ i) :=
        ih (n + 2) (by omega) (by omega) hrest
      have hnine : HasEulerMagic 9 (γ (n + 2) * γ (n + 3)) :=
        hasEulerMagic_nine (mul_ne_zero h2 h3) (hA (n + 2)) (hA (n + 3))
      have := hasEulerMagic_mul hsmall hnine
      rw [← hsplit] at this
      exact hasEulerMagic_congr (by ring) this

/-- The tower is nonempty in every order `3^k`, `k ≥ 2` (identity seeds). -/
theorem exists_eulerMagic_three_pow (k : ℕ) (hk : 2 ≤ k) :
    ∃ (M : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ) (γ : ℤ), IsEulerMagic M γ := by
  have h := exists_eulerMagic_three_pow_prod (fun _ => 1) (fun _ => 1)
    (fun _ => by simp) k hk (by simp)
  obtain ⟨M, hM⟩ := h
  exact ⟨M, _, hM⟩

end EulerSpectrum
