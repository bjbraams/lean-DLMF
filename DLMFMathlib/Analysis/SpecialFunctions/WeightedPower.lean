/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limits of weighted sums of powers

`Real.tendsto_weighted_sum_rpow_rpow_inv_atTop` identifies the limiting weighted
power mean as the largest entry whenever one maximizer has positive weight.
The weights can have any positive total mass.
-/

public section

open Finset Filter Topology

namespace Real

variable {ι : Type*} [Fintype ι]

/-- `c ^ (1/r) → 1` as `r → ∞`, for `c > 0`. -/
private lemma tendsto_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c ^ (1 / r)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hc' := (Real.continuousAt_const_rpow (a := c) (b := 0) hc.ne').tendsto
  rw [Real.rpow_zero] at hc'
  exact hc'.comp h

/-- For nonnegative weights and inputs, if a maximal entry `c i₀` has positive weight,
`(∑ w_i c_i^r)^{1/r} → c i₀` as `r → ∞`. -/
theorem tendsto_weighted_sum_rpow_rpow_inv_atTop {w c : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 ≤ c i)
    {i₀ : ι} (hi₀ : ∀ i, c i ≤ c i₀) (hpos : 0 < w i₀) :
    Tendsto (fun r : ℝ => (∑ i, w i * c i ^ r) ^ (1 / r)) atTop (𝓝 (c i₀)) := by
  set W := ∑ i, w i with hW
  have hWpos : 0 < W := lt_of_lt_of_le hpos
    (single_le_sum (fun i _ => (hw i)) (mem_univ i₀))
  have hlow : Tendsto (fun r : ℝ => w i₀ ^ (1 / r) * c i₀) atTop (𝓝 (c i₀)) := by
    simpa using (tendsto_rpow_one_div_atTop hpos).mul_const (c i₀)
  have hupp : Tendsto (fun r : ℝ => W ^ (1 / r) * c i₀) atTop (𝓝 (c i₀)) := by
    simpa using (tendsto_rpow_one_div_atTop hWpos).mul_const (c i₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h1 : w i₀ * c i₀ ^ r ≤ ∑ i, w i * c i ^ r :=
      single_le_sum (f := fun i => w i * c i ^ r)
        (fun i _ => mul_nonneg (hw i) (rpow_nonneg (hc i) r)) (mem_univ i₀)
    have h2 := rpow_le_rpow (mul_nonneg (hw i₀) (rpow_nonneg (hc i₀) r)) h1
      (one_div_nonneg.2 hr.le)
    rwa [mul_rpow (hw i₀) (rpow_nonneg (hc i₀) r), one_div,
      rpow_rpow_inv (hc i₀) hr.ne', ← one_div] at h2
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h1 : ∑ i, w i * c i ^ r ≤ W * c i₀ ^ r := by
      rw [hW, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (rpow_le_rpow (hc i) (hi₀ i) hr.le) (hw i)
    have h2 := rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hw i)
      (rpow_nonneg (hc i) r)) h1 (one_div_nonneg.2 hr.le)
    rwa [mul_rpow hWpos.le (rpow_nonneg (hc i₀) r), one_div,
      rpow_rpow_inv (hc i₀) hr.ne', ← one_div] at h2

end Real
