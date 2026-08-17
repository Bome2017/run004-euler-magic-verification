/-
# Two-by-two magnitudes, properness, and Kronecker products

Run-005 continuation (all new material lives under `work/`; the Run-004 bundle
is immutable input).

The `γ`-spectrum classification of `EulerSpectrum.lean` is *sharp*: in order
`2m` every sum of two squares is realised, by `m` copies of the `2 × 2` block
`!![x, y; -y, x]` (`EulerSpectrum.exists_orth_two_mul`).  This file records
*why* none of those sharpness witnesses — and more generally no matrix built as
a Kronecker product with a `2 × 2` orthogonal factor — can ever be **proper** in
the sense of Definition 1.1 of the seed.

The mechanism is a rigidity statement about `2 × 2` integer matrices `B` with
`B Bᵀ = c I`: the two off-diagonal entries have equal squares, and so do the two
diagonal entries (`two_by_two_magnitudes`).  No hypothesis on `c` is needed:
over `ℤ` the degenerate case `c = 0` forces `B = 0`.
-/
import EulerSpectrum

namespace EulerSpectrum

open Matrix Kronecker

/-! ## Properness -/

/-- **Properness (Definition 1.1 of the seed).**  The squares of the entries of
`M` are pairwise distinct, i.e. the map sending a position to the square of the
entry at that position is injective. -/
def IsProper {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  Function.Injective fun p : m × n => (M p.1 p.2) ^ 2

theorem isProper_iff {m n : Type*} (M : Matrix m n ℤ) :
    IsProper M ↔ ∀ i j k l, M i j ^ 2 = M k l ^ 2 → i = k ∧ j = l := by
  constructor
  · intro h i j k l hijkl
    have := h (a₁ := (i, j)) (a₂ := (k, l)) hijkl
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro h ⟨i, j⟩ ⟨k, l⟩ hijkl
    obtain ⟨h1, h2⟩ := h i j k l hijkl
    simp [h1, h2]

/-! ## The `2 × 2` magnitude rigidity -/

/-- **`two_by_two_magnitudes`.**  If a `2 × 2` integer matrix `B` satisfies
`B Bᵀ = c • I` then its two off-diagonal entries have the same square, and so do
its two diagonal entries:

    `B 1 0 ^ 2 = B 0 1 ^ 2`   and   `B 1 1 ^ 2 = B 0 0 ^ 2`.

Equivalently, the multiset of absolute values of the entries of `B` is
`{|B 0 0|, |B 0 1|, |B 0 1|, |B 0 0|}`: a `2 × 2` orthogonal-type integer matrix
takes at most two distinct entry magnitudes, each of them exactly twice.

No hypothesis on `c` is required: if `c = 0` then all four entries vanish, since
`ℤ` is formally real. -/
theorem two_by_two_magnitudes (B : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ)
    (hB : B * Bᵀ = c • 1) :
    B 1 0 ^ 2 = B 0 1 ^ 2 ∧ B 1 1 ^ 2 = B 0 0 ^ 2 := by
  -- the three scalar equations: `a² + b² = c`, `a c₁ + b d = 0`, `c₁² + d² = c`
  have h00 := congrFun (congrFun hB 0) 0
  have h01 := congrFun (congrFun hB 0) 1
  have h11 := congrFun (congrFun hB 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  -- exact factorisations, obtained by eliminating the cross term
  have hfac1 : (B 1 0 ^ 2 - B 0 1 ^ 2) * (B 0 0 ^ 2 + B 0 1 ^ 2) = 0 := by
    linear_combination (B 0 0 * B 1 0 - B 0 1 * B 1 1) * h01 + B 0 1 ^ 2 * h11
      - B 0 1 ^ 2 * h00
  have hfac2 : (B 1 1 ^ 2 - B 0 0 ^ 2) * (B 0 0 ^ 2 + B 0 1 ^ 2) = 0 := by
    linear_combination (B 0 1 * B 1 1 - B 0 0 * B 1 0) * h01 + B 0 0 ^ 2 * h11
      - B 0 0 ^ 2 * h00
  rcases eq_or_ne (B 0 0 ^ 2 + B 0 1 ^ 2) 0 with hz | hz
  · -- degenerate case: the first row vanishes, hence `c = 0`, hence so does the second
    have ha : B 0 0 = 0 := by
      have : B 0 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (B 0 1)]) (sq_nonneg _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hb : B 0 1 = 0 := by
      have : B 0 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (B 0 0)]) (sq_nonneg _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hc0 : c = 0 := by rw [ha, hb] at h00; linarith
    subst hc0
    have hc1 : B 1 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (B 1 1)]) (sq_nonneg _)
    have hd1 : B 1 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (B 1 0)]) (sq_nonneg _)
    constructor
    · rw [hc1, hb]; norm_num
    · rw [hd1, ha]; norm_num
  · exact ⟨by
      have := mul_eq_zero.1 hfac1
      rcases this with h | h
      · linarith
      · exact absurd h hz, by
      have := mul_eq_zero.1 hfac2
      rcases this with h | h
      · linarith
      · exact absurd h hz⟩

/-- A `2 × 2` integer matrix with `B Bᵀ = c • I` is never proper: its two
off-diagonal entries already have equal squares. -/
theorem not_isProper_two (B : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) (hB : B * Bᵀ = c • 1) :
    ¬ IsProper B := by
  intro hp
  have h := (two_by_two_magnitudes B c hB).1
  exact absurd (((isProper_iff B).1 hp 1 0 0 1 h).1) (by decide)

/-- **There is no proper Euler magic matrix of order 2** (for any constant). -/
theorem no_proper_eulerMagic_two (M : Matrix (Fin 2) (Fin 2) ℤ) (γ : ℤ)
    (h : IsEulerMagic M γ) : ¬ IsProper M :=
  not_isProper_two M γ h.2.1

/-! ## Zeros obstruct properness -/

/-- A proper matrix has at most one zero entry: two distinct positions carrying
zero entries already violate the distinct-squares condition. -/
theorem not_isProper_of_zeros {m n : Type*} (M : Matrix m n ℤ) (p q : m × n) (hpq : p ≠ q)
    (hp : M p.1 p.2 = 0) (hq : M q.1 q.2 = 0) : ¬ IsProper M := by
  intro h
  exact hpq (h (by simp [hp, hq]))

/-- **Block-diagonal matrices are never proper** (as soon as there are two
blocks and the block size is at least one): the off-diagonal blocks contribute
at least two zero entries.  In particular the block constructions realising the
sharpness of the `γ`-spectrum (`EulerSpectrum.exists_orth_blocks`,
`exists_orth_two_mul`, `exists_orth_four_mul`) never produce proper examples. -/
theorem not_isProper_blockDiagonal {m n : Type*} [DecidableEq m] (B : m → Matrix n n ℤ)
    (i : n) {a b : m} (hab : a ≠ b) : ¬ IsProper (Matrix.blockDiagonal B) := by
  refine not_isProper_of_zeros _ ((i, a), (i, b)) ((i, b), (i, a)) ?_ ?_ ?_
  · intro hcon
    exact hab (congrArg Prod.snd (congrArg Prod.fst hcon))
  · simp [Matrix.blockDiagonal_apply, hab]
  · simp [Matrix.blockDiagonal_apply, hab.symm]

/-! ## Kronecker products -/

/-- The Kronecker product of two orthogonal-type matrices is orthogonal-type,
with the product constant. -/
theorem kronecker_orth {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (γ c : ℤ)
    (hA : A * Aᵀ = γ • 1) (hB : B * Bᵀ = c • 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = (γ * c) • 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.kroneckerMap_one_one,
    smul_smul]
  all_goals simp

/-- Properness of a Kronecker product forces properness of the right factor
(as soon as the left index type is nonempty). -/
theorem isProper_right_of_kronecker {m n : Type*} [Nonempty m] (A : Matrix m m ℤ)
    (B : Matrix n n ℤ) (hp : IsProper (A ⊗ₖ B)) : IsProper B := by
  rw [isProper_iff] at hp ⊢
  intro i j k l hijkl
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have h : (A ⊗ₖ B) (i₀, i) (i₀, j) ^ 2 = (A ⊗ₖ B) (i₀, k) (i₀, l) ^ 2 := by
    simp only [Matrix.kronecker_apply, mul_pow, hijkl]
  obtain ⟨h1, h2⟩ := hp _ _ _ _ h
  exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩

/-- Properness of a Kronecker product forces properness of the left factor
(as soon as the right index type is nonempty). -/
theorem isProper_left_of_kronecker {m n : Type*} [Nonempty n] (A : Matrix m m ℤ)
    (B : Matrix n n ℤ) (hp : IsProper (A ⊗ₖ B)) : IsProper A := by
  rw [isProper_iff] at hp ⊢
  intro i j k l hijkl
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h : (A ⊗ₖ B) (i, i₀) (j, i₀) ^ 2 = (A ⊗ₖ B) (k, i₀) (l, i₀) ^ 2 := by
    simp only [Matrix.kronecker_apply, mul_pow, hijkl]
  obtain ⟨h1, h2⟩ := hp _ _ _ _ h
  exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩

/-- **No Kronecker product with a `2 × 2` orthogonal factor is proper.**
If `A` is any square integer matrix over a nonempty index type and `B` is a
`2 × 2` integer matrix with `B Bᵀ = c • I`, then `A ⊗ₖ B` is not proper.

Together with `kronecker_orth` this says: doubling the order by tensoring with a
`2 × 2` block preserves the orthogonality condition `M Mᵀ = γ I` but always
destroys the distinct-squares condition — so this route can never produce a
proper Euler magic matrix, whatever `A` is. -/
theorem not_isProper_kronecker_two {m : Type*} [Nonempty m] (A : Matrix m m ℤ)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) (hB : B * Bᵀ = c • 1) :
    ¬ IsProper (A ⊗ₖ B) := fun hp =>
  not_isProper_two B c hB (isProper_right_of_kronecker A B hp)

/-- **The order-doubling construction realises every constant but no proper
matrix.**  For any `A` of positive order with `A Aᵀ = γ I` and any `2 × 2` `B`
with `B Bᵀ = c I`, the matrix `A ⊗ₖ B` satisfies the orthogonality condition
with constant `γ c`, and is never proper. -/
theorem kronecker_two_orth_not_proper {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (γ c : ℤ)
    (hA : A * Aᵀ = γ • 1) (hB : B * Bᵀ = c • 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = (γ * c) • 1 ∧ ¬ IsProper (A ⊗ₖ B) :=
  ⟨kronecker_orth A B γ c hA hB, not_isProper_kronecker_two A B c hB⟩

end EulerSpectrum
