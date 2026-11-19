/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import DLMFMathlib.Analysis.Integral.CauchyBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Complex arctangent transforms

For any measure on the real line, a complex density with integrable first moment
has an absolutely convergent arctangent transform throughout the right half-plane.
The density itself need not be integrable. A quadratic Cauchy denominator bound and
Mathlib’s dominated parameter differentiation give the derivative of the transform.
The arctangent is Mathlib’s principal branch.

## Main results

* `Complex.norm_arctan_div_le`: linear growth along a real numerator.
* `MeasureTheory.Integrable.mul_arctan_div`: integrability from the first moment.
* `MeasureTheory.hasDerivAt_integral_mul_arctan_div`: differentiation under the integral.
-/

public noncomputable section
open Complex Set Filter
open scoped Topology
namespace Complex
/-- On the right half-plane, arctangent grows at most linearly along a real numerator. -/
theorem norm_arctan_div_le {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ‖arctan ((t : ℂ) / z)‖ ≤ |t| * (‖z‖ / z.re ^ 2) := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => arctan ((u : ℂ) / z))
    (f' := fun u : ℝ => z / (z ^ 2 + (u : ℂ) ^ 2))
    (fun u _ => (hasDerivAt_arctan_div_const_real hz u).hasDerivWithinAt)
    (fun u _ => by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hz)
        (sq_re_le_norm_sq_add_sq z u)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [ofReal_zero, zero_div, arctan, zero_mul, add_zero, sub_zero, div_one,
    log_one, mul_zero, sub_zero, norm_zero, Real.norm_eq_abs, sub_zero, mul_comm] using h

end Complex

namespace MeasureTheory

/-- A density with an integrable first moment has an integrable arctangent transform on
any measure on the real line. No integrability of the density itself is required. -/
theorem Integrable.mul_arctan_div {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable (fun t : ℝ => (t : ℂ) * g t) μ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ => g t * arctan ((t : ℂ) / z)) μ := by
  have hc : Continuous (fun t : ℝ => arctan ((t : ℂ) / z)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_arctan_div_const_real hz t).continuousAt
  have hq : AEStronglyMeasurable (fun t : ℝ => arctan ((t : ℂ) / z) / t) μ :=
    (hc.measurable.div continuous_ofReal.measurable).aestronglyMeasurable
  have hbound (t : ℝ) : ‖arctan ((t : ℂ) / z) / t‖ ≤ ‖z‖ / z.re ^ 2 := by
    by_cases ht : t = 0
    · simp only [ht, ofReal_zero, div_zero, norm_zero]
      positivity
    · rw [norm_div, norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr ht)]
      simpa only [mul_comm] using norm_arctan_div_le hz t
  apply (hg.mul_bdd hq (Eventually.of_forall hbound)).congr
  filter_upwards [] with t
  by_cases ht : t = 0
  · simp [ht, arctan]
  · field_simp [ofReal_ne_zero.mpr ht]

/-- The arctangent transform of a density with an integrable first moment is holomorphic
on the right half-plane; its derivative is a quadratic Cauchy transform. -/
theorem hasDerivAt_integral_mul_arctan_div {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable (fun t : ℝ => (t : ℂ) * g t) μ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∫ t, g t * arctan ((t : ℂ) / w) ∂μ)
      (∫ t, -((t : ℂ) * g t) / (z ^ 2 + (t : ℂ) ^ 2) ∂μ) z := by
  let δ := z.re / 2
  have hδ : 0 < δ := half_pos hz
  have hlocal : ∀ w ∈ Metric.ball z δ, δ ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre := (abs_le.mp ((abs_re_le_norm (w - z)).trans hw.le)).1
    simp only [sub_re] at hre
    dsimp only [δ] at *
    linarith
  have hden : ∀ w ∈ Metric.ball z δ, ∀ t : ℝ,
      δ ^ 2 ≤ ‖w ^ 2 + (t : ℂ) ^ 2‖ := fun w hw t =>
    (pow_le_pow_left₀ hδ.le (hlocal w hw) 2).trans (sq_re_le_norm_sq_add_sq w t)
  have hmeas (w : ℂ) (hw : 0 < w.re) : AEStronglyMeasurable
      (fun t : ℝ => g t * arctan ((t : ℂ) / w)) μ :=
    (hg.mul_arctan_div hw).aestronglyMeasurable
  have hmd (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => -((t : ℂ) * g t) / (w ^ 2 + (t : ℂ) ^ 2)) μ :=
    hg.aestronglyMeasurable.neg.mul (by fun_prop :
      AEStronglyMeasurable (fun t : ℝ => (w ^ 2 + (t : ℂ) ^ 2)⁻¹) μ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun w t => g t * arctan ((t : ℂ) / w))
    (F' := fun w t => -((t : ℂ) * g t) / (w ^ 2 + (t : ℂ) ^ 2))
    (bound := fun t => ‖(t : ℂ) * g t‖ / δ ^ 2)
    (Metric.ball_mem_nhds z hδ) ?_ (hg.mul_arctan_div hz) (hmd z) ?_
    (hg.norm.div_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
    exact hmeas w (hδ.trans_le (hlocal w hw))
  · filter_upwards [] with t w hw
    rw [norm_div, norm_neg]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ) (hden w hw t)
  · filter_upwards [] with t w hw
    have h := (hasDerivAt_arctan_const_div (hδ.trans_le (hlocal w hw)) t).const_mul (g t)
    apply h.congr_deriv
    ring

end MeasureTheory
