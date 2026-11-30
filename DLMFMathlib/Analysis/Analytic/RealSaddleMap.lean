/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Real analytic matching of nondegenerate saddle phases

Two real analytic phases with nondegenerate critical points admit a local
phase-matching map with any prescribed nonzero derivative whose square matches
their second derivatives. Either sign of the derivative and either sign of
the common curvature are allowed. The map is constructed from the normalized
quadratic coordinate of one phase and the analytic quadratic inverse of the other.

## Main results

* `Real.exists_analytic_saddle_map`: a real analytic phase map with its prescribed derivative.
-/

public noncomputable section

open Filter
open scoped Topology

namespace Real

/-- Real analytic phases at nondegenerate critical points admit a phase-matching
map with any prescribed nonzero derivative compatible with their second derivatives.
The derivative may have either sign, and neither phase need have positive curvature. -/
theorem exists_analytic_saddle_map {F G : ℝ → ℝ} {s₀ t₀ d : ℝ}
    (hF : AnalyticAt ℝ F t₀) (hG : AnalyticAt ℝ G s₀)
    (hF' : deriv F t₀ = 0) (hG' : deriv G s₀ = 0)
    (hF'' : iteratedDeriv 2 F t₀ ≠ 0) (hd : d ≠ 0)
    (hsecond : iteratedDeriv 2 F t₀ * d ^ 2 = iteratedDeriv 2 G s₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g s₀ ∧ g s₀ = t₀ ∧ HasDerivAt g d s₀ ∧
      ∀ᶠ s in 𝓝 s₀, F (g s) - F t₀ = G s - G s₀ := by
  have hG'' : iteratedDeriv 2 G s₀ ≠ 0 := by
    rw [← hsecond]
    exact mul_ne_zero hF'' (pow_ne_zero _ hd)
  obtain ⟨r, hr, hr0, hrd, hre⟩ := exists_analytic_quadratic_inverse hF hF' hF''
  obtain ⟨v, hv, hv0, hvd, hve⟩ := exists_normalized_quadratic_coordinate hG hG' hG''
  let g : ℝ → ℝ := fun z => r (d * v z)
  have harg : d * v s₀ = 0 := by rw [hv0, mul_zero]
  have hg : AnalyticAt ℝ g s₀ := hr.comp_of_eq (analyticAt_const.mul hv) harg
  have hg0 : g s₀ = t₀ := by dsimp only [g]; rw [harg, hr0]
  have hgd : HasDerivAt g d s₀ := by
    have he := hrd.comp_of_eq s₀ (hvd.const_mul d) harg.symm
    simpa only [g, Function.comp_def, mul_one, one_mul] using he
  refine ⟨g, hg, hg0, hgd, ?_⟩
  have hdt : Tendsto (fun z => d * v z) (𝓝 s₀) (𝓝 (0 : ℝ)) :=
    harg ▸ (continuousAt_const.mul hv.continuousAt).tendsto
  filter_upwards [hdt.eventually hre, hve] with z hz hvz
  dsimp only [g]
  rw [hz, hvz, mul_pow]
  linear_combination (v z ^ 2 / 2) * hsecond


end Real
