/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import DLMF.Hypergeometric.FurtherTransformations.Quadratic

/-!
# The classical quadratic transformations as analytic germs

Andrews, Askey and Roy, *Special Functions*, §3.1, (3.1.1) and (3.1.3),
pp. 125–131. Both sides use the branch equal
to one for the elementary power at zero. Compatible continuation preserves
these germ identities; disconnected simultaneous convergence regions are avoided.
The proofs restrict the proved DLMF 15.8.13 and 15.8.16 transformations to a common
neighborhood of zero, retaining the original lower-parameter exclusions.

## Main results

* `eventuallyEq_quadratic_well_poised`: The well-poised quadratic transformation as a coherent germ
  at zero
* `eventuallyEq_quadratic_double_lower`: The doubled-lower-parameter quadratic transformation as a
  coherent germ at zero
-/

public noncomputable section
open Filter
open scoped Topology
namespace DLMF.Hypergeometric

/-- The well-poised quadratic transformation as a coherent germ at zero.
Andrews–Askey–Roy, equation (3.1.1). -/
theorem eventuallyEq_quadratic_well_poised (a b : ℂ)
    (hc : ∀ k : ℕ, 1 + a - b ≠ -(k : ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 0,
      ordinaryHypergeometric a b (1 + a - b) z =
        (1 - z) ^ (-a) * ordinaryHypergeometric (a / 2) ((a + 1) / 2 - b)
          (1 + a - b) (-4 * z / (1 - z) ^ 2) := by
  have hχ : Tendsto (fun z : ℂ => ‖-4 * z / (1 - z) ^ 2‖) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℂ => -4 * z / (1 - z) ^ 2) 0 :=
      (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
    simpa only [mul_zero, sub_zero, one_pow, zero_div, norm_zero] using h.norm.tendsto
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one,
    hχ.eventually (gt_mem_nhds zero_lt_one)] with z hz hχz
  have hc' : ∀ k : ℕ, a - b + 1 ≠ -(k : ℂ) := by
    simpa only [show a - b + 1 = 1 + a - b by ring] using hc
  simpa only [show a - b + 1 = 1 + a - b by ring,
    show a / 2 - b + 1 / 2 = (a + 1) / 2 - b by ring] using
      quadratic_well_poised_minus hc' (by simpa using hz) hχz

/-- The doubled-lower-parameter quadratic transformation as a coherent germ at zero.
Andrews–Askey–Roy, equation (3.1.3). -/
theorem eventuallyEq_quadratic_double_lower (a b : ℂ)
    (hc : ∀ k : ℕ, 2 * a ≠ -(k : ℂ))
    (hc' : ∀ k : ℕ, a + 1 / 2 ≠ -(k : ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 0,
      ordinaryHypergeometric a b (2 * a) z =
        (1 - z / 2) ^ (-b) * ordinaryHypergeometric (b / 2) ((b + 1) / 2)
          (a + 1 / 2) ((z / (2 - z)) ^ 2) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  rw [ordinaryHypergeometric_symm]
  exact quadratic_double_denominator hc hc' (by simpa using hz)

end DLMF.Hypergeometric
