/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic

/-!
# Scalar power series from absolute convergence

`FormalMultilinearSeries.analyticOnNhd_tsum_mul_pow_of_summable_norm` proves analyticity
on the unit ball when the coefficient norms give an absolutely convergent series at every
real radius less than one. It uses Mathlib's scalar formal multilinear series and their
radius of convergence.
`hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm` gives the full scalar
power-series representation on any prescribed positive radius.
-/

open Filter
open scoped Topology NNReal ENNReal
namespace FormalMultilinearSeries
/-- Absolute convergence at all smaller radii gives the scalar power-series representation
on a prescribed open disc over an arbitrary complete nontrivially normed field. -/
public theorem hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {a : ℕ → K} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖a n‖ * r ^ n)) :
    HasFPowerSeriesOnBall (fun z : K => ∑' n : ℕ, a n * z ^ n)
      (ofScalars K a) 0 (ENNReal.ofReal R) := by
  have hrad : ENNReal.ofReal R ≤ (ofScalars K a).radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hrR
    apply le_radius_of_summable_norm
    simpa only [ofScalars_norm] using ha r r.coe_nonneg (ENNReal.coe_lt_ofReal.mp hrR)
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {z} hz => ?_⟩
  have hzR : ‖z‖ < R := by
    simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm,
      ENNReal.coe_lt_ofReal, coe_nnnorm] using hz
  have hnorm : Summable (fun n => ‖a n * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using ha ‖z‖ (norm_nonneg _) hzR
  have hs : Summable (fun n => a n * z ^ n) := hnorm.of_norm
  simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using hs.hasSum

/-- Absolute convergence at every smaller radius gives an analytic scalar power series
on the open unit ball. -/
public theorem analyticOnNhd_tsum_mul_pow_of_summable_norm
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] (c : ℕ → K)
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖c n‖ * r ^ n)) :
    AnalyticOnNhd K (fun z : K => ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 1) := by
  simpa only [Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
      (a := c) (R := 1) zero_lt_one hc).analyticOnNhd
end FormalMultilinearSeries
