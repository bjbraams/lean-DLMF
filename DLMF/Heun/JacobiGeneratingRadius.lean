/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
import DLMF.OrthogonalPolynomials.JacobiContinuation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Radius obstruction for the Jacobi generating series

For an argument of the form `(t + t⁻¹) / 2` with `1 < ‖t‖`, the generating function
of the continued Jacobi polynomials has a singularity at `t⁻¹`. This rules out the
smaller characteristic root in the recurrence for the Heun expansion basis.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology NNReal ENNReal

namespace DLMF.Heun.JacobiExpansion

open DLMF.OrthogonalPolynomials

/-- The product of two points in the right half-plane lies in the slit plane. -/
private theorem mul_mem_slitPlane_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    u * v ∈ slitPlane := by
  by_cases h : (u * v).im = 0
  · left
    rw [Complex.mul_im] at h
    have him : u.im * v.im ≤ 0 := by
      have he : u.re * (u.im * v.im) ≤ 0 := by
        nlinarith [congrArg (fun x : ℝ => u.im * x) h,
          mul_nonneg (sq_nonneg u.im) hv.le]
      exact nonpos_of_mul_nonpos_right he hu
    rw [Complex.mul_re]
    exact sub_pos.mpr (him.trans_lt (mul_pos hu hv))
  · exact Or.inr h

/-- The generating function is singular at the reciprocal of the exterior root. -/
theorem not_summable_norm_jacobiExtended_of_outer_root
    (α β : ℂ) {t : ℂ} (ht : 1 < ‖t‖) {R : ℝ} (hR : ‖t⁻¹‖ < R) :
    ¬ Summable (fun n : ℕ => ‖jacobiExtended α β n ((t + t⁻¹) / 2)‖ * R ^ n) := by
  intro hsum
  let u := t⁻¹
  let x := (t + u) / 2
  have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (by positivity)
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr (inv_ne_zero ht₀)
  have hu₁ : ‖u‖ < 1 := by rw [show u = t⁻¹ by rfl, norm_inv]; exact inv_lt_one_of_one_lt₀ ht
  have htu : t * u = 1 := mul_inv_cancel₀ ht₀
  let c := fun n : ℕ => jacobiExtended α β n x
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let F : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum c
  let r : ℝ≥0 := ⟨R, (hu₀.trans hR).le⟩
  have hp : ((r : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have hr' : (r : ℝ) = R := rfl
    simp only [p, FormalMultilinearSeries.ofScalars_norm, hr']
    exact hsum
  have hr : 0 < ((r : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hu₀.trans hR
  have hpF := p.hasFPowerSeriesOnBall (hr.trans_le hp)
  have hF (w : ℂ) (hw : ‖w‖ < R) : AnalyticAt ℂ F w := by
    have he : w ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball]
      apply lt_of_lt_of_le _ hp
      rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (hu₀.trans hR)).mpr hw
    exact hpF.analyticOnNhd w he
  let Δ := fun w : ℂ => 1 - 2 * x * w + w ^ 2
  let S := fun w : ℂ => Δ w ^ (1 / 2 : ℂ)
  let A := fun w : ℂ => 1 - w + S w
  let B := fun w : ℂ => 1 + w + S w
  let D := fun w : ℂ => S w * (A w) ^ α * (B w) ^ β
  let H := fun w : ℂ => F w * D w
  have hΔ (w : ℂ) : Δ w = (1 - t * w) * (1 - u * w) := by
    dsimp only [Δ, x]
    linear_combination -(w ^ 2) * htu
  have hΔ₀ : Δ u = 0 := by rw [hΔ, htu, sub_self, zero_mul]
  have hSre (w : ℂ) : 0 ≤ (S w).re := by
    simp only [S, one_div, cpow_inv_two_re, Real.sqrt_nonneg]
  have hAB {w : ℂ} (hw : ‖w‖ < 1) : 0 < (A w).re ∧ 0 < (B w).re := by
    have h := abs_re_le_norm w
    have h' := abs_lt.mp (h.trans_lt hw)
    simp only [A, B, add_re, sub_re, one_re]
    constructor <;> linarith [hSre w]
  have hΔs {w : ℂ} (hw : ‖w‖ < ‖u‖) : Δ w ∈ slitPlane := by
    rw [hΔ]
    have h₁ : ‖t * w‖ < 1 := by
      rw [norm_mul]
      calc
        ‖t‖ * ‖w‖ < ‖t‖ * ‖u‖ := mul_lt_mul_of_pos_left hw (zero_lt_one.trans ht)
        _ = 1 := by rw [← norm_mul, htu, norm_one]
    have h₂ : ‖u * w‖ < 1 := by
      rw [norm_mul]
      have h := mul_le_mul_of_nonneg_right hu₁.le (norm_nonneg w)
      rw [one_mul] at h
      exact h.trans_lt (hw.trans hu₁)
    apply mul_mem_slitPlane_of_re_pos
    · simp only [sub_re, one_re]
      linarith [(le_abs_self (t * w).re).trans (abs_re_le_norm (t * w))]
    · simp only [sub_re, one_re]
      linarith [(le_abs_self (u * w).re).trans (abs_re_le_norm (u * w))]
  have hHan : AnalyticOnNhd ℂ H (Metric.ball 0 ‖u‖) := by
    intro w hw
    have hw' : ‖w‖ < ‖u‖ := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hS : AnalyticAt ℂ S w := by
      unfold S Δ
      have h := hΔs hw'
      unfold Δ at h
      fun_prop (disch := assumption)
    obtain ⟨hA, hB⟩ := hAB (hw'.trans hu₁)
    have hA' : A w ∈ slitPlane := Or.inl hA
    have hB' : B w ∈ slitPlane := Or.inl hB
    have hD' : AnalyticAt ℂ D w := by
      unfold D A B
      unfold A at hA'
      unfold B at hB'
      fun_prop (disch := assumption)
    exact (hF w (hw'.trans hR)).mul hD'
  obtain ⟨δ, hδ, hgen⟩ := exists_hasSum_jacobiExtended_generating α β x
  let C := (2 : ℂ) ^ (α + β)
  have hev : H =ᶠ[𝓝 0] (fun _ => C) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ, Metric.ball_mem_nhds (0 : ℂ) hu₀]
      with w hw hw'
    simp only [Metric.mem_ball, dist_zero_right] at hw hw'
    have hDne : D w ≠ 0 := by
      obtain ⟨hA, hB⟩ := hAB (hw'.trans hu₁)
      exact mul_ne_zero (mul_ne_zero
        (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hΔs hw'))))
        (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl hA)))))
        (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl hB))))
    have he : F w = C / D w := by
      rw [show F w = ∑' n, c n * w ^ n by simp [F, FormalMultilinearSeries.ofScalars_sum_eq]]
      exact (hgen w hw).tsum_eq
    dsimp only [H]
    rw [he, div_mul_cancel₀ _ hDne]
  have heq : EqOn H (fun _ => C) (Metric.ball 0 ‖u‖) :=
    hHan.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const Metric.isPreconnected_ball
      (Metric.mem_ball_self hu₀) hev
  have hSu : S u = 0 := by simp [S, hΔ₀, zero_cpow]
  have hScont : ContinuousAt S u := by
    have hΔc : ContinuousAt Δ u := by unfold Δ; fun_prop
    have hc : ContinuousAt (fun q : ℂ => q ^ (1 / 2 : ℂ)) (Δ u) := by
      rw [hΔ₀]
      exact continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    exact hc.comp hΔc
  have hDcont : ContinuousAt D u := by
    obtain ⟨hA, hB⟩ := hAB hu₁
    have hAc : ContinuousAt A u := (continuousAt_const.sub continuousAt_id).add hScont
    have hBc : ContinuousAt B u := (continuousAt_const.add continuousAt_id).add hScont
    exact (hScont.mul ((continuousAt_cpow_const (Or.inl hA)).comp hAc)).mul
      ((continuousAt_cpow_const (Or.inl hB)).comp hBc)
  have hHcont : ContinuousAt H u := (hF u hR).continuousAt.mul hDcont
  have hHu : H u = 0 := by simp [H, D, hSu]
  have hline : Tendsto (fun q : ℝ => u * (q : ℂ)) (𝓝[<] 1) (𝓝 u) := by
    have hc : Continuous (fun q : ℝ => u * (q : ℂ)) := continuous_const.mul continuous_ofReal
    simpa only [ofReal_one, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hl := hHcont.tendsto.comp hline
  rw [hHu] at hl
  have hC : Tendsto (H ∘ (fun q : ℝ => u * (q : ℂ))) (𝓝[<] 1) (𝓝 C) := by
    apply tendsto_const_nhds.congr'
    have hpos : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 0 < q :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hpos] with q hq hq₀
    apply (heq ?_).symm
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hq₀]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hq hu₀
  exact (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) (tendsto_nhds_unique hC hl)

end DLMF.Heun.JacobiExpansion
