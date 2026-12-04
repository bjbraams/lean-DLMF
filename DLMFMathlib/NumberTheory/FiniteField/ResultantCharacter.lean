/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite-field polynomial products and resultant characters

Andrews, Askey and Roy, *Special Functions*, §§8.10–8.11, pp. 430–439.
The character coefficient vanishing is Lemma 8.11.1; its modulus is nonconstant,
and its factor multiplicities are primitive for the generating character.
-/

public noncomputable section

open scoped Classical

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- The product of all monic irreducibles whose degrees divide `m` is `X^(q^m)-X`.
Andrews–Askey–Roy, *Special Functions*, §8.10, pp. 430–432.
The positive extension degree is essential. -/
theorem exists_prod_monic_irreducibles_degree_dvd (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset F[X],
      (∀ P : F[X], P ∈ S ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ m) ∧
      ∏ P ∈ S, P = X ^ (Fintype.card F ^ m) - X := by
  set Q : F[X] := X ^ (Fintype.card F ^ m) - X
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, -, hcard⟩ := FiniteField.card F p
  have hlt : 1 < Fintype.card F ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hQ0 : Q ≠ 0 := X_pow_sub_X_ne_zero hlt
  have hsep : Q.Separable := by
    refine galois_poly_separable p _ ?_
    rw [hcard, ← pow_mul]
    exact dvd_pow_self p (by positivity)
  have hnodup := (squarefree_iff_nodup_normalizedFactors hQ0).mp hsep.squarefree
  refine ⟨(normalizedFactors Q).toFinset, fun P => ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' hQ0]
    constructor
    · rintro ⟨hirr, hnorm, hdvd⟩
      refine ⟨(normalize_eq_self_iff_monic hirr.ne_zero).mp hnorm, hirr, ?_⟩
      rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
      exact hdvd
    · rintro ⟨hmon, hirr, hdeg⟩
      refine ⟨hirr, hmon.normalize_eq_self, ?_⟩
      rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card] at hdeg
      exact hdeg
  · have hmon : (normalizedFactors Q).prod.Monic := by
      exact monic_multiset_prod_of_monic _ _ fun P hP =>
        monic_normalize (irreducible_of_factor P hP).ne_zero
    have hQmon : Q.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hlt)
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup, Multiset.map_id']
    exact eq_of_monic_of_associated hmon hQmon (prod_normalizedFactors hQ0)

/-- The resultant-character generating series has degree smaller than the degree of the
squarefree radical of its modulus. Andrews–Askey–Roy, *Special Functions*,
Lemma 8.11.1, pp. 436–437.
The coefficient is a finite sum over all monic polynomials of degree `m`.
Every irreducible multiplicity is required to be nonzero modulo `q-1`. -/
theorem sum_resultant_mulChar_eq_zero (χ : MulChar F ℂ)
    (hχ : orderOf χ = Fintype.card F - 1) (V : F[X]) (hV : V.Monic)
    (hdegree : 0 < V.natDegree)
    (hprimitive : ∀ (P : F[X]) (k : ℕ), P.Monic → Irreducible P → 0 < k →
      P ^ k ∣ V → ¬P ^ (k + 1) ∣ V → ¬(Fintype.card F - 1) ∣ k)
    (m : ℕ) (hm : (normalizedFactors V).toFinset.sum (fun P => P.natDegree) ≤ m) :
    ∑ v : Fin m → F,
      χ (V.resultant (X ^ m + ∑ i : Fin m, C (v i) * X ^ i.val)) = 0 := by
  sorry

end Polynomial
