/-
# Axiom trace for the declarations cited in the paper

    Tensor constructions for Euler magic matrices and proper examples of
    orders 9, 27, 81 and 243

Build this target and read the `#print axioms` output.  For every declaration
below, only

    propext, Classical.choice, Quot.sound

may appear.  Anything else -- and in particular `sorryAx` -- means the
corresponding claim in the paper is not established.

    scripts/build_lean_bounded.sh 2

NOTE ON PROVENANCE.  Every other module in `src/` is copied byte-for-byte from
the archived research development (see `PROVENANCE.md`).  *This* file is the one
exception: it was written for this artifact, so that the trace covers exactly
the declarations the paper cites and nothing else.  The archived development
contains its own `AxiomTrace.lean`, which additionally traces order-6
declarations belonging to separate work that this paper does not use.
-/
import EulerOrder9
import EulerOrder9Instance
import EulerOrder27
import EulerOrder81
import EulerOrder243
import EulerThreePow

open EulerSpectrum

/-! ## Definitions named by the claim map -/

#print axioms EulerSpectrum.IsEulerMagic
#print axioms EulerSpectrum.IsProper
#print axioms EulerSpectrum.Order9.kron9
#print axioms EulerSpectrum.Order27.kron27
#print axioms EulerSpectrum.kronLex
#print axioms EulerSpectrum.kronLex_apply

/-! ## The four existence results (Theorem 5.1 and Table 1) -/

#print axioms EulerSpectrum.Order9.exists_proper_eulerMagic_nine
#print axioms EulerSpectrum.Order27.exists_proper_eulerMagic_twentyseven
#print axioms EulerSpectrum.Order81.exists_proper_eulerMagic_eightyone
#print axioms EulerSpectrum.Order243.exists_proper_eulerMagic_243
#print axioms EulerSpectrum.Order243.exists_proper_eulerMagic_three_pow_five

/-! ## The construction: Theorem 3.4 at its two formalised instances -/

#print axioms EulerSpectrum.Order9.kron9_isEulerMagic
#print axioms EulerSpectrum.Order27.kron27_isEulerMagic
#print axioms EulerSpectrum.Order9.kron9_orth
#print axioms EulerSpectrum.Order27.kron27_orth

/-! ## The pairing identities behind those two instances -/

#print axioms EulerSpectrum.Order9.pairing_main
#print axioms EulerSpectrum.Order9.pairing_anti
#print axioms EulerSpectrum.Order27.pairing3_main
#print axioms EulerSpectrum.Order27.pairing3_anti

/-! ## Lemma 2.2: the entry-square array is semi-magic -/

#print axioms EulerSpectrum.Order9.row_sq_sums
#print axioms EulerSpectrum.Order9.col_sq_sums
#print axioms EulerSpectrum.Order9.orth_transpose
#print axioms EulerSpectrum.Order9.a3_orth
#print axioms EulerSpectrum.Order9.b3_orth

/-! ## Lemma 3.13: the lexicographic Kronecker product preserves Euler magic -/

#print axioms EulerSpectrum.kronLex_isEulerMagic_of_eulerMagic

/-! ## Theorem 5.3: the general `3 ^ k` statement -/

#print axioms EulerSpectrum.exists_eulerMagic_three_pow_prod
#print axioms EulerSpectrum.exists_eulerMagic_three_pow
#print axioms EulerSpectrum.hasEulerMagic_mul

/-! ## Proposition 6.1: properness reduces to distinct products -/

#print axioms EulerSpectrum.isProper_kronLex_of_injective
#print axioms EulerSpectrum.isProper_kron9_of_injective
#print axioms EulerSpectrum.isProper_kron27_of_injective
#print axioms EulerSpectrum.isProper_submatrix

/-! ## Example 2.3: the two order-9 factors are *not* Euler magic,
and the printed witness really is the reindexed product -/

#print axioms EulerSpectrum.Order9.a3_not_diagonal
#print axioms EulerSpectrum.Order9.b3_not_diagonal
#print axioms EulerSpectrum.Order9.m9_eq_kron9
#print axioms EulerSpectrum.Order9.m9_isEulerMagic
#print axioms EulerSpectrum.Order9.m9_isProper

/-! ## Table 1 square constants -/

#print axioms EulerSpectrum.Order27.gamma_twentyseven_is_square
#print axioms EulerSpectrum.Order81.gamma_eightyone_is_square
