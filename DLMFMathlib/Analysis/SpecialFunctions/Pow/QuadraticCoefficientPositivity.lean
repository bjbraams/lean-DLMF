/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.RamifiedPowerSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Positive coefficients of a product of real binomial powers

Andrews, Askey and Roy, *Special Functions*, Lemma 7.6.3,
p. 389. The two factors use the canonical
formal binomial power at positive constant coefficient one.
-/

public noncomputable section

namespace PowerSeries

/-- Every coefficient of `(1-r)^(-2*nu)*(1-2*x*r+r^2)^(-nu)` is nonnegative.
Andrews–Askey–Roy, Lemma 7.6.3. -/
theorem coeff_realPower_one_sub_mul_quadratic_nonneg {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1) 1) (n : ℕ) :
    0 ≤ coeff n (realPower (1 - X : ℝ⟦X⟧) (-2 * ν) *
      realPower (1 - C (2 * x) * X + X ^ 2 : ℝ⟦X⟧) (-ν)) := by
  set A : ℝ⟦X⟧ := 1 - X
  set B : ℝ⟦X⟧ := 1 - C (2 * x) * X + X ^ 2
  have hA0 : constantCoeff (A - 1) = 0 := by simp [A]
  have hB0 : constantCoeff (B - 1) = 0 := by simp [B]
  have hrA : ∀ s, realPower A s = binomialSubstitution (A - 1) s := fun s => by
    rw [realPower_def, show constantCoeff A = 1 by simp [A]]
    simp
  have hrB : ∀ s, realPower B s = binomialSubstitution (B - 1) s := fun s => by
    rw [realPower_def, show constantCoeff B = 1 by simp [B]]
    simp
  have haA : ∀ s, binomialSubstitution (A - 1) (s - 1) * A = binomialSubstitution (A - 1) s :=
    fun s => by
      conv_rhs => rw [show s = (s - 1) + 1 by ring]
      rw [binomialSubstitution_add hA0, binomialSubstitution_one hA0, add_sub_cancel]
  have hbB : ∀ s, binomialSubstitution (B - 1) (s - 1) * B = binomialSubstitution (B - 1) s :=
    fun s => by
      conv_rhs => rw [show s = (s - 1) + 1 by ring]
      rw [binomialSubstitution_add hB0, binomialSubstitution_one hB0, add_sub_cancel]
  have hDA : d⁄dX (A - 1) = -1 := by simp [A]
  have hDB : d⁄dX (B - 1) = -C (2 * x) + C 2 * X := by
    simp [B]
    exact (map_ofNat C 2).symm
  set F := binomialSubstitution (A - 1) (-2 * ν) * binomialSubstitution (B - 1) (-ν)
  set Q : ℝ⟦X⟧ := C (2 + 2 * x) - C (6 * x + 2) * X + C 4 * X ^ 2
  have hF' : A * B * d⁄dX F = C ν * Q * F := by
    have h1 := haA (-2 * ν)
    have h2 := hbB (-ν)
    simp only [F, Derivation.leibniz, smul_eq_mul, derivative_binomialSubstitution hA0,
      derivative_binomialSubstitution hB0, hDA, hDB]
    rw [← h1, ← h2]
    simp only [A, B, Q, map_add, map_mul, map_neg, map_ofNat]
    ring
  obtain ⟨cs, hcs0, hcs1, hcsr, hcsb⟩ : ∃ cs : ℕ → ℝ, cs 0 = 1 ∧ cs 1 = x ∧
      (∀ m, cs (m + 2) = 2 * x * cs (m + 1) - cs m) ∧ ∀ m, -1 ≤ cs m := by
    refine ⟨fun m => Real.cos (m * Real.arccos x), by simp, by simp [Real.cos_arccos hx.1 hx.2],
      fun m => ?_, fun m => Real.neg_one_le_cos _⟩
    have e1 : ((m + 2 : ℕ) : ℝ) * Real.arccos x = (m + 1 : ℕ) * Real.arccos x + Real.arccos x := by
      push_cast
      ring
    have e2 : (m : ℝ) * Real.arccos x = (m + 1 : ℕ) * Real.arccos x - Real.arccos x := by
      push_cast
      ring
    simp only
    rw [e1, e2, Real.cos_add, Real.cos_sub, Real.cos_arccos hx.1 hx.2]
    ring
  set H : ℝ⟦X⟧ := mk fun k => 2 + 2 * cs (k + 1)
  have hHnn : ∀ k, 0 ≤ coeff k H := fun k => by
    simp only [H, coeff_mk]
    linarith [hcsb (k + 1)]
  have hH : A * B * H = Q := by
    have hAB : A * B = 1 - C (2 * x + 1) * X ^ 1 + C (2 * x + 1) * X ^ 2 - X ^ 3 := by
      simp only [A, B, map_add, map_mul, map_one, map_ofNat]
      ring
    have hQ : Q = C (2 + 2 * x) * X ^ 0 - C (6 * x + 2) * X ^ 1 + C 4 * X ^ 2 := by
      simp only [Q, pow_zero, pow_one, mul_one]
    rw [hAB, hQ]
    ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
      coeff_X_pow_mul', H, coeff_mk]
    have c2 : cs 2 = 2 * x ^ 2 - 1 := by
      have := hcsr 0
      simp only [zero_add, hcs1, hcs0] at this
      linarith
    have c3 : cs 3 = 2 * x * cs 2 - x := by
      have := hcsr 1
      simpa [hcs1] using this
    rcases n with _ | _ | _ | n
    · simp [hcs1]
    · simp [coeff_X, hcs1]
      linear_combination 2 * c2
    · simp [coeff_X, hcs1]
      linear_combination 2 * c3 - 2 * c2
    · have r1 : cs (n + 1 + 1 + 1 + 1) = 2 * x * cs (n + 1 + 1 + 1) - cs (n + 1 + 1) := hcsr _
      have r0 : cs (n + 1 + 1 + 1) = 2 * x * cs (n + 1 + 1) - cs (n + 1) := hcsr _
      simp [coeff_X]
      linear_combination 2 * r1 - 2 * r0
  have hAB0 : A * B ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp [A, B] at this
  have hFH : d⁄dX F = C ν * H * F := by
    refine mul_left_cancel₀ hAB0 ?_
    rw [hF', ← hH]
    ring
  have hF0 : coeff 0 F = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← hrA, ← hrB,
      constantCoeff_realPower (by simp [A]), constantCoeff_realPower (by simp [B])]
    simp [A, B]
  have key : ∀ n, 0 ≤ coeff n F := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [hF0]
        exact zero_le_one
      · have hs : 0 ≤ coeff n (C ν * H * F) := by
          rw [mul_assoc, coeff_C_mul, coeff_mul]
          exact mul_nonneg hν.le (Finset.sum_nonneg fun p hp => mul_nonneg (hHnn _)
            (ih _ (by have := Finset.mem_antidiagonal.1 hp; omega)))
        rw [← hFH, coeff_derivative] at hs
        exact (mul_nonneg_iff_of_pos_right (by positivity)).1 hs
  rw [hrA, hrB]
  exact key n

end PowerSeries
