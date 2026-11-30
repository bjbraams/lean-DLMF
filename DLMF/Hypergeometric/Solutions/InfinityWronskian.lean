/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussEquation
import DLMFMathlib.Analysis.Complex.SlitDisc
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMF.Hypergeometric.Basic.GaussSeries

/-!
# The infinity-solution Wronskian on its full complex branch domain

Rao and Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 1,
equations (1.58)–(1.80), pp. 1-10–1-13. The exterior disk is
intersected with the principal slit plane. Inverting the exterior variable transports
the analytic identity to a connected slit disc, where Mathlib’s identity theorem applies.

## Main results

* `infinity_wronskian_slit`: The infinity-pair Wronskian on the whole slit exterior disk
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- The infinity-pair Wronskian on the whole slit exterior disk. In the nonresonant
case `a-b∉ℤ`, its coefficient and both power factors are nonzero, giving the local
fundamental pair at every complex infinity germ on this branch.
Rao–Lakshminarayanan (1.58)–(1.80), pp. 1-10–1-13. -/
theorem infinity_wronskian_slit {a b c z : ℂ}
    (hc : ∀ k : ℕ, a - b + 1 ≠ -(k : ℂ))
    (hd : ∀ k : ℕ, b - a + 1 ≠ -(k : ℂ))
    (hz : 1 < ‖z‖) (hslit : z ∈ slitPlane) :
    ODE.wronskian (infinityFirst a b c) (infinityFirst b a c) z =
      (a - b) * z ^ (-c) * (z - 1) ^ (c - a - b - 1) := by
  let L (v : ℂ) := ODE.wronskian (infinityFirst a b c) (infinityFirst b a c) v
  let R (v : ℂ) := (a - b) * v ^ (-c) * (v - 1) ^ (c - a - b - 1)
  let U := Metric.ball (0 : ℂ) 1 ∩ slitPlane
  have hpc : IsPreconnected U :=
    (isPathConnected_ball_inter_slitPlane (by norm_num : (0 : ℝ) < 1)).isConnected.isPreconnected
  have hinv {w : ℂ} (hw : w ∈ U) : 1 < ‖w⁻¹‖ ∧ w⁻¹ ∈ slitPlane := by
    refine ⟨?_, inv_mem_slitPlane hw.2⟩
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr (slitPlane_ne_zero hw.2))]
    simpa only [Metric.mem_ball, dist_zero_right] using hw.1
  have hF {v : ℂ} (hv : 1 < ‖v‖) (hvs : v ∈ slitPlane) (p q : ℂ) :
      AnalyticAt ℂ (infinityFirst p q c) v := by
    have hvs0 := slitPlane_ne_zero hvs
    have hball : ‖(1 : ℂ) / v‖ < 1 := by
      rw [one_div, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hvs0)]
      exact hv
    have hi : AnalyticAt ℂ (fun x : ℂ => 1 / x) v :=
      analyticAt_const.div analyticAt_id hvs0
    exact (analyticAt_id.cpow analyticAt_const hvs).mul
      (((hasFPowerSeriesOnBall_ordinaryHypergeometric p (p - c + 1) (p - q + 1)).analyticAt_of_mem
        (mem_eball_one_of_norm_lt_one hball)).comp hi)
  have hL : AnalyticOnNhd ℂ (fun w : ℂ => L w⁻¹) U := by
    intro w hw
    have ⟨hwv, hws⟩ := hinv hw
    have hA := hF hwv hws a b
    have hB := hF hwv hws b a
    have hW : AnalyticAt ℂ L w⁻¹ :=
      (hA.mul hB.deriv).sub (hB.mul hA.deriv)
    exact hW.comp (analyticAt_id.inv (slitPlane_ne_zero hw.2))
  have hR : AnalyticOnNhd ℂ (fun w : ℂ => R w⁻¹) U := by
    intro w hw
    have ⟨hv, hvs⟩ := hinv hw
    have hvs' : w⁻¹ - 1 ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      rcases mem_slitPlane_iff.mp hvs with hre | him
      · by_cases him' : w⁻¹.im = 0
        · left
          have heq : ‖w⁻¹‖ = w⁻¹.re := by
            rw [← re_add_im w⁻¹, him', ofReal_zero, zero_mul, add_zero, norm_real,
              Real.norm_eq_abs, ofReal_re, abs_of_pos hre]
          simp only [sub_re, one_re]
          linarith
        · right
          simpa only [sub_im, one_im, sub_zero] using him'
      · right
        simpa only [sub_im, one_im, sub_zero] using him
    have hA : AnalyticAt ℂ R w⁻¹ :=
      (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hvs)).mul
        ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hvs')
    exact hA.comp (analyticAt_id.inv (slitPlane_ne_zero hw.2))
  let w₀ : ℂ := (2 : ℂ)⁻¹
  have hw₀ : w₀ ∈ U := by
    refine ⟨?_, inv_mem_slitPlane ?_⟩
    · simp only [w₀, Metric.mem_ball, dist_zero_right, norm_inv]
      norm_num
    · exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hnear : ∀ᶠ w : ℂ in 𝓝 w₀, 1 < (w⁻¹).re := by
    have hw₀' : w₀ ≠ 0 := by simp [w₀]
    exact (continuous_re.continuousAt.comp (continuousAt_inv₀ hw₀')).eventually
      (Ioi_mem_nhds (by norm_num [w₀] : 1 < (w₀⁻¹).re))
  have he : (fun w : ℂ => L w⁻¹) =ᶠ[𝓝 w₀] (fun w : ℂ => R w⁻¹) := by
    filter_upwards [hnear] with w hw
    exact infinity_wronskian hc hd hw
  have hz' : z⁻¹ ∈ U := by
    refine ⟨?_, inv_mem_slitPlane hslit⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_one₀
      (norm_pos_iff.mpr (slitPlane_ne_zero hslit))]
    exact hz
  have h := hL.eqOn_of_preconnected_of_eventuallyEq hR hpc hw₀ he hz'
  simpa only [inv_inv] using h

end DLMF.Hypergeometric
