/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
import DLMFMathlib.RingTheory.PowerSeries.LagrangeBurmann
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Initial coefficients of quadratic reversion

If `P(S(X)) = X²`, the zero constant term of `S` and the phase coefficients through
degree six determine its coefficients through degree five. The formulas hold over any
field of characteristic zero; the required nonzero coefficients follow from the identity.
-/

public section
open Finset
namespace PowerSeries
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
/-- The coefficients of an inverse quadratic coordinate through degree five depend only
on the phase coefficients through degree six. The composition identity itself forces
both the quadratic phase coefficient and the linear inverse coefficient to be nonzero. -/
theorem coeff_two_three_four_five_of_subst_eq_X_sq {P S : K⟦X⟧} {a b c d e h : K}
    (hS : constantCoeff S = 0) (hS1 : coeff 1 S = h)
    (hP0 : coeff 0 P = 0) (hP1 : coeff 1 P = 0)
    (hP2 : coeff 2 P = a) (hP3 : coeff 3 P = b)
    (hP4 : coeff 4 P = c) (hP5 : coeff 5 P = d) (hP6 : coeff 6 P = e)
    (heq : P.subst S = X ^ 2) :
    coeff 2 S = -b * h ^ 2 / (2 * a) ∧
    coeff 3 S = (5 * b ^ 2 - 4 * a * c) * h ^ 3 / (8 * a ^ 2) ∧
    coeff 4 S = (-2 * a ^ 2 * d + 6 * a * b * c - 4 * b ^ 3) * h ^ 4 /
      (4 * a ^ 3) ∧
    coeff 5 S = (-64 * a ^ 3 * e + 112 * a ^ 2 * (2 * b * d + c ^ 2) -
      504 * a * b ^ 2 * c + 231 * b ^ 4) * h ^ 5 / (128 * a ^ 4) := by
  have hS0 : coeff 0 S = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hS
  have heqs (n : ℕ) (hn : n < 7) :
      ∑ k ∈ range 7, coeff k P * coeff n (S ^ k) = coeff n (X ^ 2) := by
    rw [← coeff_subst_eq_sum_range_of_lt hS P hn, heq]
  have h2 := heqs 2 (by norm_num)
  have h3 := heqs 3 (by norm_num)
  have h4 := heqs 4 (by norm_num)
  have h5 := heqs 5 (by norm_num)
  have h6 := heqs 6 (by norm_num)
  norm_num [sum_range_succ, hP0, hP1, hP2, hP3, hP4, hP5, hP6, pow_succ,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hS0, hS1, coeff_X]
      at h2 h3 h4 h5 h6
  have hh : h ≠ 0 := by
    intro hz
    simp only [hz, mul_zero] at h2
    exact zero_ne_one h2
  have ha : a ≠ 0 := by
    intro hz
    simp only [hz, zero_mul] at h2
    exact zero_ne_one h2
  have h2S : coeff 2 S = -b * h ^ 2 / (2 * a) := by
    linear_combination (norm := field_simp [ha, hh]) h3 / (2 * a * h)
    ring
  refine ⟨h2S, ?_⟩
  rw [h2S] at h4 h5 h6
  have h3S : coeff 3 S = (5 * b ^ 2 - 4 * a * c) * h ^ 3 / (8 * a ^ 2) := by
    linear_combination (norm := field_simp [ha, hh]) h4 / (2 * a * h)
    ring
  refine ⟨h3S, ?_⟩
  rw [h3S] at h5 h6
  have h4S : coeff 4 S = (-2 * a ^ 2 * d + 6 * a * b * c - 4 * b ^ 3) * h ^ 4 /
      (4 * a ^ 3) := by
    linear_combination (norm := field_simp [ha, hh]) h5 / (2 * a * h)
    ring
  refine ⟨h4S, ?_⟩
  rw [h4S] at h6
  linear_combination (norm := field_simp [ha, hh]) h6 / (2 * a * h)
  ring


end PowerSeries
