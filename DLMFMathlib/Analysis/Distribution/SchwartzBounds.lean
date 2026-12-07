/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Decay bounds for finite Schwartz sums

Bounded scalar coefficients give a uniform decay estimate in terms of the Schwartz
seminorms of the finitely many summands. These bounds also control integrability
of polynomially weighted products.
-/

public section

open scoped SchwartzMap

namespace SchwartzMap

/-- A finite sum of real Schwartz functions with scalar coefficients of absolute value
at most one inherits the sum of their Schwartz seminorm bounds. -/
theorem one_add_pow_mul_abs_sum_smul_le {ι : Type*} (p : ℕ) (s : Finset ι)
    (w : ι → 𝓢(ℝ, ℝ)) (c : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) (x : ℝ) :
    (1 + |x| ^ p) * |(∑ i ∈ s, c i • w i) x| ≤
      ∑ i ∈ s, ((SchwartzMap.seminorm ℝ 0 0) (w i) + (SchwartzMap.seminorm ℝ p 0) (w i)) := by
  have hx : 0 ≤ 1 + |x| ^ p := add_nonneg zero_le_one (pow_nonneg (abs_nonneg x) p)
  simp only [sum_apply, smul_apply, smul_eq_mul]
  calc
    (1 + |x| ^ p) * |∑ i ∈ s, c i * w i x| ≤
        (1 + |x| ^ p) * ∑ i ∈ s, |c i * w i x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hx
    _ = ∑ i ∈ s, (1 + |x| ^ p) * |c i * w i x| := Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        (1 + |x| ^ p) * (|c i| * |w i x|) ≤ (1 + |x| ^ p) * |w i x| :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hc i hi)) hx
        _ ≤ _ := by
          rw [add_mul, one_mul]
          exact add_le_add (by simpa [Real.norm_eq_abs] using (w i).norm_le_seminorm ℝ x)
            (by simpa [Real.norm_eq_abs] using (w i).norm_pow_mul_le_seminorm ℝ p x)

open MeasureTheory

/-- A polynomially weighted product of real Schwartz functions is integrable
against any measure of temperate growth. -/
theorem integrable_pow_mul_mul {μ : Measure ℝ} [μ.HasTemperateGrowth] (r : ℕ)
    (f g : 𝓢(ℝ, ℝ)) : Integrable (fun x : ℝ => x ^ r * f x * g x) μ := by
  refine (g.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ r 0) f)).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (f.norm_pow_mul_le_seminorm ℝ r x) (norm_nonneg _)

end SchwartzMap
