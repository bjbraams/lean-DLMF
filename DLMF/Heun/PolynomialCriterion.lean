/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.HeunFunctions

/-!
# Exact-degree criteria for Heun polynomials

Kristensson, *Second Order Differential Equations*, Chapter 8, §8.3, p. 146.
The leading coefficient is required to be nonzero. The accessory equation is
retained as an undivided polynomial, including at the three marked accessory
values; it is not replaced by a rational equation that excludes them.
-/

public noncomputable section

open Set Polynomial Finset
open scoped BigOperators

namespace DLMF.Heun

/-- A canonical normalized Heun sequence terminates in degree exactly `N` precisely
when its top coefficient is nonzero, its next coefficient is zero, and one infinity
exponent is `-N`. Kristensson, Chapter 8, §8.3, p. 146. -/
theorem heunLocalCoeff_terminates_iff {A q α β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunLocalCoeff A q α β c d N ≠ 0 ∧
      ∀ j : ℕ, N < j → heunLocalCoeff A q α β c d j = 0) ↔
      heunLocalCoeff A q α β c d N ≠ 0 ∧
      heunLocalCoeff A q α β c d (N + 1) = 0 ∧ (N + α) * (N + β) = 0 := by
  have hR (j : ℕ) : heunRecurrenceR A c j ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hA ?_) ?_
    · exact_mod_cast Nat.succ_ne_zero j
    · exact fun h => hc j (eq_neg_of_add_eq_zero_right h)
  have hP : heunRecurrenceP α β (N + 1) = (N + α) * (N + β) := by
    simp [heunRecurrenceP, Nat.cast_add, add_sub_cancel_right]
  constructor
  · rintro ⟨htop, htail⟩
    refine ⟨htop, htail _ (by omega), ?_⟩
    have he := heunLocalCoeff_rec (a := A) (q := q) (α := α) (β := β) (γ := c)
      (δ := d) (j := N + 1) (by omega) (hR _)
    rw [htail (N + 1 + 1) (by omega), htail (N + 1) (by omega)] at he
    simp only [mul_zero, sub_self, zero_add, Nat.add_sub_cancel, hP] at he
    exact (mul_eq_zero.mp he).resolve_right htop
  · rintro ⟨htop, hnext, hp⟩
    refine ⟨htop, ?_⟩
    have hz (k : ℕ) : heunLocalCoeff A q α β c d (N + 1 + k) = 0 ∧
        heunLocalCoeff A q α β c d (N + 2 + k) = 0 := by
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        refine ⟨hnext, ?_⟩
        rw [heunLocalCoeff, hnext, hP, hp]
        simp
      | succ k ih =>
        refine ⟨by simpa only [Nat.add_succ, Nat.succ_add] using ih.2, ?_⟩
        rw [show N + 2 + (k + 1) = (N + 1 + k) + 2 by omega, heunLocalCoeff,
          show N + 1 + k + 1 = N + 2 + k by omega, ih.2, ih.1]
        simp
    intro j hj
    have hj' : N + 1 ≤ j := by omega
    simpa only [Nat.add_sub_of_le hj'] using (hz (j - (N + 1))).1

/-- The coefficient termination criterion is equivalent to a genuine normalized
polynomial solution of exact degree `N`. Kristensson, Chapter 8, §8.3, p. 146.
The arbitrary accessory parameter is `q`; no product factorization is assumed. -/
theorem exists_heunPolynomial_iff {A q α β c d : ℂ}
    (hA : A ≠ 0) (hA₁ : A ≠ 1) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (∃ P : ℂ[X], P.natDegree = N ∧ P.coeff 0 = 1 ∧
      IsHeunSolutionOn A q α β c d (heunEpsilon α β c d)
        (fun z => P.eval z) {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ A}) ↔
      heunLocalCoeff A q α β c d N ≠ 0 ∧
      heunLocalCoeff A q α β c d (N + 1) = 0 ∧ (N + α) * (N + β) = 0 := by
  sorry

/-- The next local coefficient, after clearing its nonzero recurrence denominators,
is the characteristic polynomial of the canonical finite Heun matrix.
Kristensson, Chapter 8, §8.3, p. 146; DLMF 31.5.1–31.5.2. -/
theorem charpoly_heunPolyMatrix_eval_eq {A q β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunPolyMatrix A β c d N).charpoly.eval q =
      (∏ j ∈ range (N + 1), heunRecurrenceR A c j) *
        heunLocalCoeff A q (-(N : ℂ)) β c d (N + 1) := by
  sorry

/-- The canonical finite determinant condition is exactly the vanishing of the next
series coefficient. Kristensson, Chapter 8, §8.3, p. 146. -/
theorem charpoly_heunPolyMatrix_isRoot_iff {A q β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunPolyMatrix A β c d N).charpoly.IsRoot q ↔
      heunLocalCoeff A q (-(N : ℂ)) β c d (N + 1) = 0 := by
  sorry

/-- In degree one, the book's normalized accessory equation is polynomial and stays
valid at `h=0,1,A`. Nonzero `alpha*beta` is needed for cancellation of that factor;
without it this normalized accessory parametrization cannot represent degree one.
Kristensson, Chapter 8, §8.3, p. 146. -/
theorem heunLocalCoeff_two_eq_zero_iff_accessory_quadratic
    {A α β c d e h : ℂ} (hA : A ≠ 0) (hc : c ≠ 0) (hc₁ : c ≠ -1)
    (hexponent : α = -1 ∨ β = -1) (hproduct : α * β ≠ 0)
    (hbalance : α + β + 1 = c + d + e) :
    heunLocalCoeff A (α * β * h) α β c d 2 = 0 ↔
      (A - h) * (h - 1) * c + h * (A - h) * d + h * (1 - h) * e = 0 := by
  have hab : α * β = -(c + d + e) := by
    rcases hexponent with ha | hb
    · rw [ha] at hbalance ⊢
      linear_combination -hbalance
    · rw [hb] at hbalance ⊢
      linear_combination -hbalance
  have heps : heunEpsilon α β c d = e := by
    dsimp only [heunEpsilon]
    linear_combination hbalance
  have hc1 : c + 1 ≠ 0 := by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hc₁
  have h1c : 1 + c ≠ 0 := by simpa only [add_comm] using hc1
  have hformula : heunLocalCoeff A (α * β * h) α β c d 2 =
      α * β * ((A - h) * (h - 1) * c + h * (A - h) * d + h * (1 - h) * e) /
        (2 * A ^ 2 * c * (c + 1)) := by
    simp only [heunLocalCoeff, heunRecurrenceP, heunRecurrenceQ, heunRecurrenceR,
      heps, Nat.cast_one, sub_self, zero_add, one_mul, mul_one, hab]
    field_simp [hA, hc, hc1, h1c]
    ring
  have hden : (2 : ℂ) * A ^ 2 * c * (c + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hA)) hc) hc1
  rw [hformula, div_eq_zero_iff, or_iff_left hden]
  constructor
  · intro hzero
    exact (mul_eq_zero.mp hzero).resolve_left hproduct
  · intro hzero
    rw [hzero, mul_zero]

end DLMF.Heun
