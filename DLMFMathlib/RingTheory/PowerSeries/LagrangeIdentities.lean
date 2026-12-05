/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
import DLMFMathlib.RingTheory.PowerSeries.LagrangeBurmann
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Lagrange, Lambert and four-series identities

Andrews, Askey and Roy, *Special Functions*, Appendix E, §§E.1–E.4,
pp. 629–635. All expressions are formal over a characteristic-zero field.
Mathlib's `binomialSeries` is used directly, including at exceptional exponents.
-/

public noncomputable section

open Finset

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Substitution of a series with zero constant term into `1` gives `1`. -/
theorem subst_one_of_constantCoeff_eq_zero {w : K⟦X⟧} (hw : constantCoeff w = 0) :
    (1 : K⟦X⟧).subst w = 1 := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hw), map_one]

omit [CharZero K] in
/-- Substitution commutes with inversion of a series with nonzero constant term. -/
theorem subst_inv_mul_subst {φ w : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (hw : constantCoeff w = 0) :
    (φ⁻¹).subst w * φ.subst w = 1 := by
  rw [← subst_mul (HasSubst.of_constantCoeff_zero' hw), PowerSeries.inv_mul_cancel _ hφ,
    subst_one_of_constantCoeff_eq_zero hw]

omit [CharZero K] in
/-- `w` is a right compositional inverse of `X / φ` exactly when `w = X φ(w)`. -/
theorem subst_X_mul_inv_eq_X_iff {φ w : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hw : constantCoeff w = 0) :
    (X * φ⁻¹).subst w = X ↔ w = X * φ.subst w := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  have hinv := subst_inv_mul_subst hφ hw
  rw [subst_mul ha, subst_X ha]
  constructor
  · intro h
    calc w = w * ((φ⁻¹).subst w * φ.subst w) := by rw [hinv, mul_one]
      _ = X * φ.subst w := by rw [← mul_assoc, h]
  · intro h
    calc w * (φ⁻¹).subst w = X * ((φ⁻¹).subst w * φ.subst w) := by
          nth_rewrite 1 [h]
          ring
      _ = X := by rw [hinv, mul_one]

omit [CharZero K] in
/-- A solution of `w = X φ(w)` is also a left compositional inverse of `X / φ`. -/
theorem subst_eq_X_of_eq_X_mul_subst {φ w : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (hw : constantCoeff w = 0) (heq : w = X * φ.subst w) :
    w.subst (X * φ⁻¹) = X := by
  have hP0 : constantCoeff (X * φ⁻¹ : K⟦X⟧) = 0 := by simp
  have hP1 : IsUnit (coeff 1 (X * φ⁻¹ : K⟦X⟧)) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hφ)
  exact subst_eq_X_of_subst_eq_X _ hP0 hP1 (HasSubst.of_constantCoeff_zero' hw)
    ((subst_X_mul_inv_eq_X_iff hφ hw).mpr heq)

/-- The formal derivative of `(1 + X)^a` is `a (1 + X)^(a - 1)`. -/
theorem derivative_binomialSeries (a : K) :
    derivative (binomialSeries K a) = C a * binomialSeries K (a - 1) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, binomialSeries_coeff, binomialSeries_coeff, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one]
  have h := Ring.choose_smul_choose a (n := n + 1) (k := 1) (by omega)
  rw [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul] at h
  push_cast at h
  linear_combination h

/-- Powers of the binomial series multiply the exponent. -/
theorem binomialSeries_pow (a : K) (m : ℕ) :
    binomialSeries K a ^ m = binomialSeries K (m * a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← binomialSeries_add]; push_cast; ring_nf

omit [CharZero K] in
/-- Substitution into the linear series `1 + cX`. -/
theorem subst_one_add_C_mul_X {w : K⟦X⟧} (hw : constantCoeff w = 0) (c : K) :
    (1 + C c * X : K⟦X⟧).subst w = 1 + C c * w := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  rw [← coe_substAlgHom ha, map_add, map_one, map_mul, ← algebraMap_eq (R := K),
    AlgHom.commutes, coe_substAlgHom ha, subst_X ha]

/-- The series `(1 - X)^a` multiply by adding exponents. -/
theorem rescale_neg_one_binomialSeries_mul (a b : K) :
    rescale (-1 : K) (binomialSeries K a) * rescale (-1 : K) (binomialSeries K b) =
      rescale (-1 : K) (binomialSeries K (a + b)) := by
  rw [← map_mul, ← binomialSeries_add]

/-- The formal derivative of `(1 - X)^a` is `-a (1 - X)^(a - 1)`. -/
theorem derivative_rescale_neg_one_binomialSeries (a : K) :
    derivative (rescale (-1 : K) (binomialSeries K a)) =
      -(PowerSeries.C a * rescale (-1 : K) (binomialSeries K (a - 1))) := by
  ext n
  have h := congrArg (coeff n) (derivative_binomialSeries a)
  rw [coeff_derivative, coeff_C_mul] at h
  rw [coeff_derivative, map_neg, coeff_C_mul, coeff_rescale, coeff_rescale, pow_succ]
  linear_combination -(-1 : K) ^ n * h

omit [CharZero K] in
/-- The implicit formal coordinate exists uniquely. Andrews–Askey–Roy,
*Special Functions*, §E.1, pp. 629–630. -/
theorem existsUnique_eq_X_mul_subst {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) :
    ∃! w : K⟦X⟧, constantCoeff w = 0 ∧ w = X * φ.subst w := by
  have hP0 : constantCoeff (X * φ⁻¹ : K⟦X⟧) = 0 := by simp
  have hP1 : IsUnit (coeff 1 (X * φ⁻¹ : K⟦X⟧)) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hφ)
  refine ⟨(X * φ⁻¹).substInvOfIsUnit hP1, ⟨constantCoeff_substInvOfIsUnit _ hP1, ?_⟩, ?_⟩
  · exact (subst_X_mul_inv_eq_X_iff hφ (constantCoeff_substInvOfIsUnit _ hP1)).mp
      (subst_substInvOfIsUnit_right _ hP0 hP1)
  · rintro w ⟨hw, heq⟩
    exact eq_substInvOfIsUnit_of_subst_eq_X _ hP0 hP1 (HasSubst.of_constantCoeff_zero' hw)
      ((subst_X_mul_inv_eq_X_iff hφ hw).mpr heq)

/-- Lagrange–Bürmann coefficient extraction from the implicit formal coordinate.
Andrews–Askey–Roy, *Special Functions*, §E.1, pp. 629–630.
The positive degree avoids division by zero. -/
theorem natCast_mul_coeff_subst_of_eq_X_mul_subst
    {φ w : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (hw : constantCoeff w = 0)
    (heq : w = X * φ.subst w) (F : K⟦X⟧) {n : ℕ} (hn : 0 < n) :
    (n : K) * coeff n (F.subst w) = coeff (n - 1) (derivative F * φ ^ n) := by
  rw [coeff_subst_inverse_coordinate hφ hw (subst_eq_X_of_eq_X_mul_subst hφ hw heq)
    (G := F) rfl n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcancel : φ⁻¹ * φ ^ (m + 1) = φ ^ m := by
    rw [pow_succ, mul_comm (φ ^ m), ← mul_assoc, PowerSeries.inv_mul_cancel _ hφ, one_mul]
  have hsplit : F * (1 - X * derivative φ * φ⁻¹) * φ ^ (m + 1) =
      F * φ ^ (m + 1) - X * (F * derivative φ * φ ^ m) := by
    rw [← hcancel]
    ring
  have hder := congrArg (coeff m) (derivative.leibniz F (φ ^ (m + 1)))
  rw [coeff_derivative, derivative_pow] at hder
  simp only [smul_eq_mul, map_add] at hder
  rw [hsplit, map_sub, coeff_succ_X_mul, Nat.add_sub_cancel]
  push_cast at hder ⊢
  have e1 : coeff m (F * (((m : K⟦X⟧) + 1) * φ ^ m * derivative φ)) =
      (m + 1) * coeff m (F * derivative φ * φ ^ m) := by
    rw [show F * (((m : K⟦X⟧) + 1) * φ ^ m * derivative φ) =
      ((m + 1 : ℕ) : K⟦X⟧) * (F * derivative φ * φ ^ m) by push_cast; ring, coeff_natCast_mul]
    push_cast
    ring
  rw [mul_comm (φ ^ (m + 1))] at hder
  rw [e1] at hder
  linear_combination hder

/-- The first Lambert identity with its removable factors canceled.
Andrews–Askey–Roy, *Special Functions*, §E.3, pp. 631–632.
-/
theorem coeff_lambert_binomial {w : K⟦X⟧} (hw : constantCoeff w = 0)
    (α β : K) (heq : w = X * (binomialSeries K β).subst w) (n : ℕ) :
    coeff (n + 1) ((binomialSeries K α).subst w) =
      α / (n + 1) * Ring.choose (α + β * (n + 1) - 1) n := by
  have h := natCast_mul_coeff_subst_of_eq_X_mul_subst (by simp) hw heq (binomialSeries K α)
    (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel, derivative_binomialSeries, binomialSeries_pow, mul_assoc,
    ← binomialSeries_add, coeff_C_mul, binomialSeries_coeff, smul_eq_mul, mul_one] at h
  have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast at h
  rw [show α - 1 + (n + 1) * β = α + β * (n + 1) - 1 by ring] at h
  rw [div_mul_eq_mul_div, eq_div_iff hn, ← h]
  ring

/-- Lambert's second generating-function identity.
Andrews–Askey–Roy, *Special Functions*, §E.3, pp. 631–632.
The inverse series has constant coefficient one. -/
theorem coeff_lambert_binomial_div {w : K⟦X⟧} (hw : constantCoeff w = 0)
    (α β : K) (heq : w = X * (binomialSeries K β).subst w) (n : ℕ) :
    coeff n (((binomialSeries K (α + 1)).subst w) * (1 + C (1 - β) * w)⁻¹) =
      Ring.choose (α + β * n) n := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  have hu : constantCoeff (1 + C (1 - β) * X : K⟦X⟧) ≠ 0 := by simp
  have hm1 : binomialSeries K (-1 : K) * (1 + X) = 1 := by
    have h1 : binomialSeries K (1 : K) = 1 + X := by
      simpa using binomialSeries_nat (A := K) (R := K) 1
    rw [← h1, ← binomialSeries_add, neg_add_cancel, binomialSeries_zero]
  have hGF : (binomialSeries K (α + 1) * (1 + C (1 - β) * X)⁻¹) *
      (1 - X * derivative (binomialSeries K β) * (binomialSeries K β)⁻¹) =
        binomialSeries K α := by
    have hinvβ : (binomialSeries K β)⁻¹ = binomialSeries K (-β) :=
      ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
        (by rw [← binomialSeries_add, neg_add_cancel, binomialSeries_zero])).symm
    have hα' : binomialSeries K (α + 1) * binomialSeries K (-1 : K) = binomialSeries K α := by
      rw [← binomialSeries_add, add_neg_cancel_right]
    have hβ' : binomialSeries K (β - 1) * binomialSeries K (-β) = binomialSeries K (-1 : K) := by
      rw [← binomialSeries_add]
      congr 1
      ring
    have key : 1 - X * (C β * binomialSeries K (β - 1)) * binomialSeries K (-β) =
        binomialSeries K (-1 : K) * (1 + C (1 - β) * X) := by
      rw [show X * (C β * binomialSeries K (β - 1)) * binomialSeries K (-β) =
        C β * X * (binomialSeries K (β - 1) * binomialSeries K (-β)) by ring, hβ', map_sub,
        map_one]
      linear_combination -hm1
    rw [derivative_binomialSeries, hinvβ, key]
    calc _ = (binomialSeries K (α + 1) * binomialSeries K (-1 : K)) *
          ((1 + C (1 - β) * X)⁻¹ * (1 + C (1 - β) * X)) := by ring
      _ = binomialSeries K α := by rw [hα', PowerSeries.inv_mul_cancel _ hu, mul_one]
  have hsubst : ((binomialSeries K (α + 1) * (1 + C (1 - β) * X)⁻¹)).subst w =
      (binomialSeries K (α + 1)).subst w * (1 + C (1 - β) * w)⁻¹ := by
    rw [subst_mul ha]
    congr 1
    rw [PowerSeries.eq_inv_iff_mul_eq_one, ← subst_one_add_C_mul_X hw]
    · exact subst_inv_mul_subst hu hw
    · simp [hw]
  rw [← hsubst, coeff_subst_inverse_coordinate (by simp) hw
    (subst_eq_X_of_eq_X_mul_subst (by simp) hw heq) hGF n, binomialSeries_pow,
    ← binomialSeries_add, binomialSeries_coeff, smul_eq_mul, mul_one, mul_comm β]

/-- The convolution consequence of Lambert's identities, including every removable
parameter value by polynomial cancellation. Andrews–Askey–Roy, *Special Functions*,
§E.3, p. 632. The zero-index factor is one. -/
theorem sum_lambert_binomial_convolution (α β γ : K) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      (if k = 0 then 1 else
        γ / k * Ring.choose (γ + β * k - 1) (k - 1)) *
          Ring.choose (α + β * (n - k)) (n - k) =
      Ring.choose (α + γ + β * n) n := by
  obtain ⟨w, ⟨hw, heq⟩, -⟩ := existsUnique_eq_X_mul_subst (φ := binomialSeries K β) (by simp)
  have ha := HasSubst.of_constantCoeff_zero' hw
  have hA : ∀ k, coeff k ((binomialSeries K γ).subst w) =
      if k = 0 then 1 else γ / k * Ring.choose (γ + β * k - 1) (k - 1) := by
    intro k
    rcases k with _ | m
    · rw [coeff_zero_eq_constantCoeff_apply, ite_eq_left rfl]
      exact (constantCoeff_subst_of_constantCoeff_zero hw _).trans (by simp)
    · rw [coeff_lambert_binomial hw γ β heq m]
      simp
  have hprod : (binomialSeries K γ).subst w *
      ((binomialSeries K (α + 1)).subst w * (1 + C (1 - β) * w)⁻¹) =
      (binomialSeries K (α + γ + 1)).subst w * (1 + C (1 - β) * w)⁻¹ := by
    rw [← mul_assoc, ← subst_mul ha, ← binomialSeries_add]
    congr 3
    ring
  have h := congrArg (coeff n) hprod
  rw [coeff_lambert_binomial_div hw (α + γ) β heq n, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← h]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [hA k, coeff_lambert_binomial_div hw α β heq (n - k), Nat.cast_sub hkn]

/-- The four-series coefficient identity behind Whipple's terminating transformation.
Andrews–Askey–Roy, *Special Functions*, Theorem E.4.1, p. 632.
Rescaling the binomial series gives `(1-X)^(-α)`. -/
theorem coeff_mul_eq_of_binomial_weighted_subst
    (A B C D : K⟦X⟧) (α β γ : K) (n : ℕ)
    (hn : (n : K) * (β + 1) = 1 - α - γ)
    (hB : B = rescale (-1) (binomialSeries K (-α)) *
      A.subst (X * rescale (-1) (binomialSeries K (-(β + 1)))))
    (hD : D = (1 + PowerSeries.C β * X) * rescale (-1) (binomialSeries K (-γ)) *
      C.subst (X * rescale (-1) (binomialSeries K (-(β + 1))))) :
    coeff n (B * D) = coeff n (A * C) := by
  set R : K → K⟦X⟧ := fun a => rescale (-1 : K) (binomialSeries K a)
  set Φ := R (β + 1)
  have hΦ : constantCoeff Φ ≠ 0 := by
    simp only [Φ, R, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      binomialSeries_coeff, Ring.choose_zero_right, one_smul]
    exact one_ne_zero
  have hinv : R (-(β + 1)) = Φ⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hΦ]
    simp only [Φ, R]
    rw [rescale_neg_one_binomialSeries_mul, neg_add_cancel, binomialSeries_zero, map_one]
  have hT : constantCoeff (X * Φ⁻¹) = 0 := by simp
  have ha := HasSubst.of_constantCoeff_zero' hT
  have hR1 : R 1 = 1 - X := by
    have h1 : binomialSeries K (1 : K) = 1 + X := by
      simpa using binomialSeries_nat (A := K) (R := K) 1
    simp only [R, h1, map_add, map_one, rescale_X]
    simp [sub_eq_add_neg]
  have hRm1 : R (-1) * (1 - X) = 1 := by
    rw [← hR1]
    simp only [R]
    rw [rescale_neg_one_binomialSeries_mul, neg_add_cancel, binomialSeries_zero, map_one]
  have hjac : 1 - X * derivative Φ * Φ⁻¹ = (1 + PowerSeries.C β * X) * R (-1) := by
    rw [← hinv]
    simp only [Φ, R]
    rw [derivative_rescale_neg_one_binomialSeries, add_sub_cancel_right,
      show X * -(PowerSeries.C (β + 1) * rescale (-1 : K) (binomialSeries K β)) *
        rescale (-1 : K) (binomialSeries K (-(β + 1))) =
        -(PowerSeries.C (β + 1) * X * (rescale (-1 : K) (binomialSeries K β) *
          rescale (-1 : K) (binomialSeries K (-(β + 1))))) by ring,
      rescale_neg_one_binomialSeries_mul, show β + -(β + 1) = -1 by ring, map_add, map_one]
    linear_combination -hRm1
  have hΦn : Φ ^ n = R (1 - α - γ) := by
    simp only [Φ, R]
    rw [← map_pow, binomialSeries_pow, hn]
  have hRR : rescale (-1 : K) (binomialSeries K (-1 : K)) *
      rescale (-1 : K) (binomialSeries K (1 - α - γ)) =
      rescale (-1 : K) (binomialSeries K (-α)) * rescale (-1 : K) (binomialSeries K (-γ)) := by
    rw [rescale_neg_one_binomialSeries_mul, rescale_neg_one_binomialSeries_mul]
    congr 2
    ring
  have key : B * D = ((A * C).subst (X * Φ⁻¹)) * (1 - X * derivative Φ * Φ⁻¹) * Φ ^ n := by
    rw [hjac, hΦn, subst_mul ha, ← hinv, hB, hD]
    simp only [R]
    calc _ = (1 + PowerSeries.C β * X) * (rescale (-1 : K) (binomialSeries K (-α)) *
          rescale (-1 : K) (binomialSeries K (-γ))) *
          (A.subst (X * rescale (-1 : K) (binomialSeries K (-(β + 1)))) *
            C.subst (X * rescale (-1 : K) (binomialSeries K (-(β + 1))))) := by ring
      _ = _ := by rw [← hRR]; ring
  rw [key, coeff_mul_logarithmicJacobian_subst hΦ n]

end PowerSeries
