/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# Square-root asymptotics with a constant perturbation

For every real `a`, `sqrt(a + x²) / x` tends to one and `sqrt(a + x²) - x` tends to zero
as `x` tends to positive infinity. No sign assumption on `a` is needed: the perturbed
radicand is eventually nonnegative. The difference limit follows by rationalization.
The complex quarter-root normalization
`(1 + exp(2t))^(1/4) exp(-t/2)` tends to one on the real axis.
-/

public noncomputable section
open Filter
open scoped Topology
namespace Real
/-- Adding any real constant inside a squared radicand does not change its leading
positive square-root asymptotic. -/
theorem tendsto_sqrt_add_sq_div_atTop (a : ℝ) :
    Tendsto (fun x : ℝ => Real.sqrt (a + x ^ 2) / x) atTop (𝓝 1) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (((tendsto_inv_atTop_zero.pow 2).const_mul a).const_add 1)
  norm_num only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_def]
  calc
    _ = Real.sqrt ((a + x ^ 2) / x ^ 2) := by congr 1; field_simp; ring
    _ = _ := by rw [Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq hx.le]
/-- The difference between `sqrt(a + x²)` and `x` tends to zero at positive infinity,
for every real `a`. The radicand is required to be nonnegative only eventually. -/
theorem tendsto_sqrt_add_sq_sub_atTop (a : ℝ) :
    Tendsto (fun x : ℝ => Real.sqrt (a + x ^ 2) - x) atTop (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ => Real.sqrt (a + x ^ 2) + x) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  have h := (tendsto_inv_atTop_zero.comp hden).const_mul a
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (|a| + 1)] with x hx
  have hxp : 0 < x := by linarith [abs_nonneg a]
  have hpos : 0 ≤ a + x ^ 2 := by nlinarith [neg_abs_le a, abs_nonneg a]
  have hd0 : Real.sqrt (a + x ^ 2) + x ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hxp).ne'
  dsimp only [Function.comp_def]
  rw [inv_eq_one_div]
  field_simp [hd0]
  nlinarith [Real.sq_sqrt hpos]
end Real

namespace Complex
/-- The principal complex quarter root has its expected real exponential normalization
as the real argument tends to positive infinity. -/
theorem tendsto_one_add_exp_two_mul_cpow_mul_exp_neg_half_atTop : Tendsto (fun t : ℝ =>
    (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (-(t : ℂ) / 2)) atTop (𝓝 1) := by
  have hr := (Real.tendsto_sqrt_add_sq_div_atTop 1).comp Real.tendsto_exp_atTop
  have hroot : Tendsto (fun t : ℝ => Real.sqrt (Real.sqrt (1 + Real.exp t ^ 2) / Real.exp t))
      atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hr
  have hs := (continuous_ofReal.tendsto 1).comp hroot
  norm_num only [ofReal_one] at hs
  apply hs.congr
  intro t
  have hquarter (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ) ^ (1 / 4 : ℂ) = (Real.sqrt (Real.sqrt r) : ℂ) := by
    rw [show (1 / 4 : ℂ) = (((1 / 4 : ℝ)) : ℂ) by norm_num, ← ofReal_cpow hr,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
    norm_num
  have he : exp (-(t : ℂ) / 2) = (Real.sqrt (Real.exp t) : ℂ)⁻¹ := by
    have hreal : Real.exp (-t / 2) = (Real.sqrt (Real.exp t))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
        ← Real.exp_neg]
      congr 1
      ring
    simpa only [ofReal_exp, ofReal_inv, ofReal_neg, ofReal_div, ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) hreal
  have harg : 1 + exp (2 * (t : ℂ)) = ((1 + Real.exp t ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_add, ofReal_one, ofReal_pow, ofReal_exp]
    congr 1
    simpa only [Nat.cast_ofNat] using exp_nat_mul (t : ℂ) 2
  dsimp only [Function.comp_def]
  rw [harg, hquarter _ (by positivity), he,
    Real.sqrt_div (Real.sqrt_nonneg _), ofReal_div, div_eq_mul_inv]

end Complex
