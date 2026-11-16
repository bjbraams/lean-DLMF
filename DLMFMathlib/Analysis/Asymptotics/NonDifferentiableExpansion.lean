/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import DLMFMathlib.Analysis.Asymptotics.ExactRemainders
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A null expansion whose derivative has no null expansion

Andrews, Askey and Roy, *Special Functions*, Appendix C, pp. 612–614
(synopsis AAR-C.1.1–C.2.2). The explicit smooth function
`exp(-x) sin(exp x)` is smaller than every inverse power, while its derivative
has an oscillating term of order one. A differentiable real expansion therefore
cannot in general be differentiated term by term. The null expansion reuses the proved
flat-exponential comparison. The derivative obstruction evaluates along the exact sequence
`log((n + 1) * 2π)`, using Mathlib's logarithmic limits and trigonometric special values.
-/

@[expose] public section

open Filter Asymptotics Set
open scoped Topology

namespace Real

/-- The exponentially damped oscillatory function has every inverse-power coefficient zero.
Andrews–Askey–Roy, *Special Functions*, Appendix C, pp. 612–614
(synopsis AAR-C.1.1–C.2.2). -/
theorem hasAsymptoticExpansion_exp_neg_mul_sin_exp :
    HasAsymptoticExpansion atTop (fun n (x : ℝ) => x⁻¹ ^ n)
      (fun _ => (0 : ℝ)) (fun x : ℝ => exp (-x) * sin (exp x)) := by
  intro n
  simp only [smul_zero, Finset.sum_const_zero, sub_zero]
  have hb : (fun x : ℝ => exp (-x) * sin (exp x)) =O[atTop] (fun x => exp (-x)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have hflat : (fun x : ℝ => exp (-x)) =O[atTop] (fun x : ℝ => x⁻¹ ^ n) := by
    have h : flatExample 0 1 =O[atTop] (fun x : ℝ => x⁻¹ ^ n) := by
      simpa only [rpow_neg_eq_inv_rpow, rpow_natCast] using
        (isLittleO_flatExample 0 1 (-(n : ℝ))).isBigO
    exact h.congr_left fun x => by simp only [flatExample, zero_sub, one_mul]
  exact hb.trans hflat

/-- The derivative of the explicit null-expansion example.
Andrews–Askey–Roy, *Special Functions*, Appendix C, pp. 612–614
(synopsis AAR-C.1.1–C.2.2). -/
theorem hasDerivAt_exp_neg_mul_sin_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-t) * sin (exp t))
      (cos (exp x) - exp (-x) * sin (exp x)) x := by
  convert ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul
    ((hasDerivAt_sin (exp x)).comp x (hasDerivAt_exp x)) using 1
  · rfl
  · dsimp only [Function.comp_def]
    rw [exp_neg]
    field_simp [exp_ne_zero]
    ring

/-- The derivative is not little-oh of one, despite all original coefficients vanishing.
Andrews–Askey–Roy, *Special Functions*, Appendix C, pp. 612–614
(synopsis AAR-C.1.1–C.2.2). -/
theorem not_deriv_exp_neg_mul_sin_exp_isLittleO_one :
    ¬ (fun x : ℝ => deriv (fun t : ℝ => exp (-t) * sin (exp t)) x)
      =o[atTop] (fun _ => (1 : ℝ)) := by
  let u (n : ℕ) := log ((n + 1 : ℝ) * (2 * Real.pi))
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop atTop := by
    have hv := (hnat.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      (by positivity : 0 < 2 * Real.pi)
    exact tendsto_log_atTop.comp (by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hv)
  have hvalue (n : ℕ) : deriv (fun t : ℝ => exp (-t) * sin (exp t)) (u n) = 1 := by
    rw [(hasDerivAt_exp_neg_mul_sin_exp (u n)).deriv]
    have hpos : 0 < (n + 1 : ℝ) * (2 * Real.pi) := by positivity
    have he : exp (u n) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simpa only [u, Nat.cast_add, Nat.cast_one] using exp_log hpos
    rw [he, cos_nat_mul_two_pi]
    have hs : sin (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [sub_zero, sin_zero, neg_zero] using sin_nat_mul_two_pi_sub 0 (n + 1)
    rw [hs, mul_zero, sub_zero]
  intro h
  have hzero := ((isLittleO_one_iff ℝ).mp h).comp hu
  have hone : Tendsto
      (fun n : ℕ => deriv (fun t : ℝ => exp (-t) * sin (exp t)) (u n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hvalue n).symm)
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

end Real
