/-
# A fuel-driven lookup certificate for properness

`EulerProperCert.isProper_of_cert` is enough at order 27, but at order 81 the
kernel check exhausted 32 GB of memory.  The reason is not the number of
lookups (6561, one per entry) but the way `SqTree.find` recurses: structural
recursion on the tree compiles to `brecOn`, so *each* lookup forces the
construction of the `below` memoisation structure for the *whole* certificate
tree.  With 6561 nodes that is 6561 · 6561 ≈ 4.3 · 10⁷ term nodes.

Two changes fix this.

* `SqTree.findFuel` recurses on a natural-number fuel argument instead of on
  the tree, so the `below` structure has size equal to the fuel (here 32, the
  depth bound), not to the tree.
* `isProper_of_lookup` observes that the proof of `isProper_of_cert` never uses
  the definition of `find` at all: *any* function `ℤ → Option ℕ` that returns
  the position index of every entry square certifies properness.  The tree is
  pure data and is trusted nowhere.
-/
import EulerProperCert

namespace EulerSpectrum

/-- Lookup in the certificate tree, recursing on a fuel argument.  Behaves like
`SqTree.find` as long as the fuel is at least the depth of the tree; when the
fuel runs out it returns `none`, which simply makes the certificate hypothesis
unprovable.  Nothing here has to be trusted. -/
def SqTree.findFuel : ℕ → SqTree → ℤ → Option ℕ
  | 0, _, _ => none
  | _ + 1, .nil, _ => none
  | k + 1, .node v i l r, x =>
      if x < v then SqTree.findFuel k l x
      else if v < x then SqTree.findFuel k r x
      else some i

/-- **Properness from any lookup function.**  If some function `f : ℤ → Option ℕ`
sends the square of the entry of `M` at position `(p₁, p₂)` to the index
`n * p₁ + p₂`, then the entry squares of `M` are pairwise distinct: equal
squares would have equal indices. -/
theorem isProper_of_lookup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (f : ℤ → Option ℕ)
    (h : ∀ p : Fin m × Fin n, f (M p.1 p.2 ^ 2) = some (n * p.1.val + p.2.val)) :
    IsProper M := by
  intro p q hpq
  have hp := h p
  have hq := h q
  have hpq' : M p.1 p.2 ^ 2 = M q.1 q.2 ^ 2 := hpq
  rw [hpq', hq] at hp
  have hidx : n * p.1.val + p.2.val = n * q.1.val + q.2.val := (Option.some.inj hp).symm
  have hp2 : p.2.val < n := p.2.isLt
  have hq2 : q.2.val < n := q.2.isLt
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp2
  have h2 : p.2.val = q.2.val := by
    have e1 : (n * p.1.val + p.2.val) % n = p.2.val := by simp [Nat.mod_eq_of_lt hp2]
    have e2 : (n * q.1.val + q.2.val) % n = q.2.val := by simp [Nat.mod_eq_of_lt hq2]
    rw [← e1, ← e2, hidx]
  have h1 : p.1.val = q.1.val := by
    have : n * p.1.val = n * q.1.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hn this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Row-wise form of `isProper_of_lookup`: the certificate hypothesis may be
discharged one row at a time, which keeps the peak memory of the kernel check
proportional to a single row. -/
theorem isProper_of_lookup_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (f : ℤ → Option ℕ)
    (h : ∀ i : Fin m, ∀ j : Fin n, f (M i j ^ 2) = some (n * i.val + j.val)) :
    IsProper M :=
  isProper_of_lookup M f (fun p => h p.1 p.2)

end EulerSpectrum
