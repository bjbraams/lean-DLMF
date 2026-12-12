/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Differentiation under an interval integral with a jointly continuous derivative

## Main results

* `intervalIntegral.hasDerivAt_integral_of_continuous_uncurry`: if `F : 𝕜 → ℝ → E` and the
  candidate derivative `F'` are jointly continuous and `F' z t` is the derivative of `F · t` at
  every `z`, then `z ↦ ∫ t in a..b, F z t` has derivative `∫ t in a..b, F' z₀ t` at `z₀`.
-/

public section

open MeasureTheory Filter Set

namespace intervalIntegral

/-- Differentiation under the integral sign over a compact interval, for a jointly continuous
integrand with a jointly continuous derivative in the parameter. -/
theorem hasDerivAt_integral_of_continuous_uncurry {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] {F F' : 𝕜 → ℝ → E}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ z t, HasDerivAt (fun w => F w t) (F' z t) z) (a b : ℝ) (z₀ : 𝕜) :
    HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, F' z₀ t) z₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have hFc : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  have hF'c : ∀ z, Continuous (F' z) := fun z => hF'.comp (Continuous.prodMk_right z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall fun z => (hFc z).aestronglyMeasurable)
    ((hFc z₀).intervalIntegrable _ _) (hF'c z₀).aestronglyMeasurable ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ z _ => hd z t)).2
  refine Eventually.of_forall fun t ht z hz => hC (z, t) ⟨Metric.ball_subset_closedBall hz, ?_⟩
  exact uIoc_subset_uIcc ht

end intervalIntegral
