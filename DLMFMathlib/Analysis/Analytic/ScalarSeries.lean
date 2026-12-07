/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions

/-!
# Scalar power series from absolute convergence

`FormalMultilinearSeries.analyticOnNhd_tsum_mul_pow_of_summable_norm` proves analyticity
on the unit ball when the coefficient norms give an absolutely convergent series at every
real radius less than one. It uses Mathlib's scalar formal multilinear series and their
radius of convergence.
`hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm` gives the full scalar
power-series representation on any prescribed positive radius.

A convergent series of reciprocal powers defines a holomorphic function in its exterior domain.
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
    simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_ofReal, coe_nnNorm] using hz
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

namespace Complex

/-- A function represented by a convergent series in the reciprocal variable outside a
nonnegative radius is holomorphic throughout that exterior. -/
public theorem analyticAt_of_hasSum_inv_pow {a : ℝ} (ha : 0 ≤ a)
    {f : ℂ → ℂ} {fs : ℕ → ℂ}
    (hf : ∀ z : ℂ, a < ‖z‖ → HasSum (fun n => fs n * z⁻¹ ^ n) (f z))
    {z : ℂ} (hz : a < ‖z‖) : AnalyticAt ℂ f z := by
  obtain ⟨q, haq, hqz⟩ := exists_between hz
  have hq : 0 < q := ha.trans_lt haq
  have hq' : a < ‖(q : ℂ)‖ := by rwa [norm_real, Real.norm_of_nonneg hq.le]
  let R : ℝ≥0 := ⟨q⁻¹, inv_nonneg.mpr hq.le⟩
  let p := FormalMultilinearSeries.ofScalars ℂ fs
  have hrad : (R : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    change Tendsto (fun n => ‖p n‖ * q⁻¹ ^ n) atTop (𝓝 0)
    have h := (hf q hq').summable.tendsto_atTop_zero.norm
    simpa [p, norm_mul, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hq.le, inv_pow]
      using h
  have hz0 : z ≠ 0 := norm_pos_iff.mp (ha.trans_lt hz)
  have hzR : z⁻¹ ∈ Metric.eball (0 : ℂ) p.radius := by
    apply lt_of_lt_of_le _ hrad
    rw [edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm, norm_inv]
    exact (inv_lt_inv₀ (hq.trans hqz) hq).2 hqz
  refine (p.analyticOnNhd _ hzR).comp ((analyticAt_id : AnalyticAt ℂ id z).inv hz0) |>.congr ?_
  have hne : ∀ᶠ w in 𝓝 z, a < ‖w‖ :=
    (isOpen_lt continuous_const continuous_norm).eventually_mem hz
  filter_upwards [hne] with w hw
  change p.sum w⁻¹ = f w
  simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  exact (hf w hw).tsum_eq

end Complex
