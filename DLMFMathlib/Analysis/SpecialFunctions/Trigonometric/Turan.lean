/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Turán's strict sine-transform positivity criterion

Andrews, Askey and Roy, *Special Functions*, Theorem 7.5.1,
pp. 383–385. The hypothesis is an actual
absolutely summable infinite half-integer sine series.
-/

noncomputable section

open Set Metric Filter
open scoped Topology BigOperators

namespace Turan

private theorem hasFPowerSeriesOnBall_tsum_mul_pow {a : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖)) :
    HasFPowerSeriesOnBall (fun z : ℂ => ∑' n, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal 1) := by
  refine FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
    zero_lt_one (fun r hr hr' => .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ha)
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr hr'.le)

private theorem norm_mul_pow_le {a z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖a * z ^ k‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg z) hz)

private theorem im_mul_exp_pow (a x : ℝ) (k : ℕ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I) ^ k).im = a * Real.sin (k * x) := by
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

private theorem continuousOn_oddSeries {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    ContinuousOn (fun z : ℂ => ∑' n, (a n : ℂ) * z ^ (2 * n + 1)) (closedBall 0 1) := by
  apply continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow _)).continuousOn) ha
  intro n z hz
  simpa using norm_mul_pow_le (a := (a n : ℂ)) (by simpa using hz) (2 * n + 1)

private theorem analyticOnNhd_oddSeries {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n, (a n : ℂ) * z ^ (2 * n + 1)) (ball 0 1) := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball 0 1) := by
    simpa only [Metric.eball_ofReal] using
      (hasFPowerSeriesOnBall_tsum_mul_pow (a := fun n => (a n : ℂ))
        (by simpa using ha)).analyticOnNhd
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have hz' : z ^ 2 ∈ ball (0 : ℂ) 1 := by
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hnorm (by decide : (2 : ℕ) ≠ 0)
  have hpow : AnalyticAt ℂ (fun w : ℂ => w ^ 2) z := analyticAt_id.pow 2
  have hcomp : AnalyticAt ℂ (fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * (w ^ 2) ^ n) z :=
    AnalyticAt.comp (f := fun w : ℂ => w ^ 2) (han _ hz') hpow
  have hlocal := (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := z)).mul hcomp
  refine hlocal.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have hpow : ‖w ^ 2‖ ≤ 1 := by
    have hw' : ‖w‖ < 1 := by simpa using hw
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) hw'.le
  have hs : Summable (fun n : ℕ => (a n : ℂ) * (w ^ 2) ^ n) :=
    .of_norm_bounded ha (fun n => by simpa using norm_mul_pow_le (a := (a n : ℂ)) hpow n)
  change w * (∑' n : ℕ, (a n : ℂ) * (w ^ 2) ^ n) = _
  rw [← hs.tsum_mul_left]
  congr 1
  funext n
  rw [pow_succ w (2 * n), pow_mul]
  ring

open Complex in
private theorem im_oddSeries_exp {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (x : ℝ) :
    (∑' n : ℕ, (a n : ℂ) * exp ((x : ℂ) * I) ^ (2 * n + 1)).im =
      ∑' n : ℕ, a n * Real.sin ((2 * n + 1 : ℕ) * x) := by
  let z := exp ((x : ℂ) * I)
  have hz : ‖z‖ ≤ 1 := (norm_exp_ofReal_mul_I x).le
  have hs : Summable (fun n : ℕ => (a n : ℂ) * z ^ (2 * n + 1)) :=
    .of_norm_bounded ha (fun n => by simpa using norm_mul_pow_le (a := (a n : ℂ)) hz (2 * n + 1))
  change imCLM (∑' n : ℕ, (a n : ℂ) * z ^ (2 * n + 1)) = _
  rw [imCLM.map_tsum hs]
  simp only [z, imCLM_apply, im_mul_exp_pow]

private theorem sin_odd_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin ((2 * n + 1 : ℕ) * (Real.pi - x)) =
      Real.sin ((2 * n + 1 : ℕ) * x) := by
  rw [mul_sub, Real.sin_nat_mul_pi_sub, pow_succ, pow_mul]
  norm_num

open Complex in
private theorem im_oddSeries_frontier_nonneg {a : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hpositive : ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ ∑' n : ℕ, a n * Real.sin (((n : ℝ) + 1 / 2) * φ))
    {z : ℂ} (hz : z ∈ frontier (ball 0 1 ∩ {z : ℂ | 0 < z.im})) :
    0 ≤ (∑' n : ℕ, (a n : ℂ) * z ^ (2 * n + 1)).im := by
  have hU : IsOpen (ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hsub : closure (ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}) ⊆
      closedBall 0 1 ∩ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (inter_subset_inter ball_subset_closedBall
      (fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le))
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
  obtain ⟨hzball, hzim⟩ := hsub hz.1
  have hnorm : ‖z‖ ≤ 1 := by simpa using hzball
  by_cases him : 0 < z.im
  · have hnorm' : ‖z‖ = 1 := by
      refine hnorm.antisymm (le_of_not_gt fun h => hz.2 ?_)
      rw [hU.interior_eq]
      exact ⟨by simpa using h, him⟩
    have hzarg : z = exp ((z.arg : ℂ) * I) := by
      simpa [hnorm'] using (norm_mul_exp_arg_mul_I z).symm
    have harg : 0 ≤ z.arg := arg_nonneg_iff.mpr hzim
    have hle : z.arg ≤ Real.pi := arg_le_pi z
    have hseries : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
        0 ≤ ∑' n : ℕ, a n * Real.sin ((2 * n + 1 : ℕ) * x) := by
      intro x hx
      have h := hpositive (2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have heq (n : ℕ) : ((n : ℝ) + 1 / 2) * (2 * x) = ((2 * n + 1 : ℕ) : ℝ) * x := by
        push_cast
        ring
      simpa only [heq] using h
    have heq := im_oddSeries_exp ha z.arg
    rw [← hzarg] at heq
    rw [heq]
    by_cases h : z.arg ≤ Real.pi / 2
    · exact hseries _ ⟨harg, h⟩
    · simpa only [sin_odd_mul_pi_sub] using
        hseries (Real.pi - z.arg) ⟨by linarith, by linarith⟩
  · have hzreal : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using (le_antisymm (le_of_not_gt him) hzim).symm
    have hrw : (∑' n : ℕ, (a n : ℂ) * z ^ (2 * n + 1)).im =
        (∑' n : ℕ, (a n : ℂ) * (z.re : ℂ) ^ (2 * n + 1)).im :=
      congrArg (fun w : ℂ => (∑' n : ℕ, (a n : ℂ) * w ^ (2 * n + 1)).im) hzreal.symm
    rw [hrw]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    let terms := fun n : ℕ => a n * z.re ^ (2 * n + 1)
    have hrealnorm : |z.re| ≤ 1 := (abs_re_le_norm z).trans hnorm
    have hs : Summable terms := .of_norm_bounded ha (fun n => by
      change ‖a n * z.re ^ (2 * n + 1)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hrealnorm))
    change 0 ≤ im (∑' n : ℕ, ofRealCLM (terms n))
    rw [← ofRealCLM.map_tsum hs]
    simp

private theorem oddSeries_ne_zero {a : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hne : ∃ n, a n ≠ 0) :
    ∃ z ∈ ball (0 : ℂ) 1, (∑' n : ℕ, (a n : ℂ) * z ^ (2 * n + 1)) ≠ 0 := by
  by_contra! h
  let c : ℕ → ℂ := fun n => a n
  let A := fun w : ℂ => ∑' n, c n * w ^ n
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hpower : HasFPowerSeriesOnBall A p 0 (ENNReal.ofReal 1) :=
    hasFPowerSeriesOnBall_tsum_mul_pow (by simpa [c] using ha)
  have hpunct : A =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwne
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < (2 : ℕ))
    have hzball : z ∈ ball (0 : ℂ) 1 := by
      have hw' : ‖w‖ < 1 := by simpa using hw
      rw [← hz, norm_pow] at hw'
      have hznorm : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
      simpa using hznorm
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
      exact hwne hz.symm
    have hsum : Summable (fun n : ℕ => c n * w ^ n) := .of_norm_bounded ha (fun n => by
      have hw' : ‖w‖ < 1 := by simpa using hw
      simpa [c] using norm_mul_pow_le (a := (a n : ℂ)) hw'.le n)
    have hseries : (∑' n : ℕ, c n * z ^ (2 * n + 1)) = z * ∑' n, c n * w ^ n := by
      rw [← hsum.tsum_mul_left]
      congr 1
      funext n
      rw [← hz, pow_succ, pow_mul]
      ring
    change (∑' n, c n * w ^ n) = 0
    have h' : (∑' n : ℕ, c n * z ^ (2 * n + 1)) = 0 := h z hzball
    rw [hseries] at h'
    exact (mul_eq_zero.mp h').resolve_left hz0
  have han : AnalyticOnNhd ℂ A (ball 0 1) := by
    simpa only [Metric.eball_ofReal] using hpower.analyticOnNhd
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self zero_lt_one) hpunct.frequently
  have hzero : A =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds _ zero_lt_one) (fun _ hw => heq hw)
  have hp0 : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) p 0 :=
    hpower.hasFPowerSeriesAt.congr hzero
  have hp_eq : p = 0 := hp0.eq_formalMultilinearSeries (by
    simpa using (hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ))))
  obtain ⟨n, hn⟩ := hne
  have hc : c = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ) (c := c)).mp hp_eq
  exact hn (Complex.ofReal_eq_zero.mp (congr_fun hc n))

open Complex in
private theorem im_oddSeries_pos {a : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hne : ∃ n, a n ≠ 0)
    (hpositive : ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ ∑' n : ℕ, a n * Real.sin (((n : ℝ) + 1 / 2) * φ))
    {z : ℂ} (hz : ‖z‖ < 1) (hzim : 0 < z.im) :
    0 < (∑' n : ℕ, (a n : ℂ) * z ^ (2 * n + 1)).im := by
  let F := fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * w ^ (2 * n + 1)
  let H := fun w : ℂ => exp (F w * I)
  let disk := ball (0 : ℂ) 1
  let upper := disk ∩ {w : ℂ | 0 < w.im}
  have hzU : z ∈ upper := ⟨by simpa [disk] using hz, hzim⟩
  have hU : IsOpen upper := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hpre : IsPreconnected upper := ((convex_ball _ _).inter
    (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0)).isPreconnected
  have hbounded : Bornology.IsBounded upper := isBounded_ball.subset inter_subset_left
  have hanF : AnalyticOnNhd ℂ F disk := analyticOnNhd_oddSeries ha
  have hanH : AnalyticOnNhd ℂ H disk := fun w hw =>
    ((hanF w hw).mul analyticAt_const).cexp
  have hdiffU : DifferentiableOn ℂ H upper := hanH.differentiableOn.mono inter_subset_left
  have hcntH : ContinuousOn H (closure upper) := by
    have hclos : closure upper ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
    exact (continuous_exp.comp_continuousOn ((continuousOn_oddSeries ha).mul
      continuousOn_const)).mono hclos
  -- The boundary sign condition bounds the modulus of `H = exp (F * I)` by one.
  have hmax : ∀ w ∈ upper, ‖H w‖ ≤ 1 := by
    intro w hw
    refine norm_le_of_forall_mem_frontier_norm_le hbounded ⟨hdiffU, hcntH⟩ ?_ (subset_closure hw)
    intro v hv
    change ‖exp (F v * I)‖ ≤ 1
    rw [norm_exp_mul_I, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (im_oddSeries_frontier_nonneg ha hpositive hv)
  change 0 < (F z).im
  by_contra! h
  have hnorm : ‖H z‖ = 1 := (hmax z hzU).antisymm (by
    change 1 ≤ ‖exp (F z * I)‖
    rw [norm_exp_mul_I, Real.one_le_exp_iff]
    exact neg_nonneg.mpr h)
  -- Equality in the interior would make `H` constant on the disk, and hence `F` zero.
  have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm hpre hU hdiffU hzU
    (show IsMaxOn (norm ∘ H) upper z from fun w hw => (hmax w hw).trans_eq hnorm.symm)
  have hevent : H =ᶠ[𝓝 z] Function.const ℂ (H z) :=
    Filter.Eventually.mono (hU.mem_nhds hzU) (fun _ hw => hconst hw)
  have hconst' := hanH.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hzU.1 hevent
  have hderiv : EqOn (deriv F) 0 disk := by
    intro w hw
    have hF := (hanF w hw).differentiableAt.hasDerivAt
    have hH : HasDerivAt H (exp (F w * I) * (deriv F w * I)) w := (hF.mul_const I).cexp
    have hconst_w : H =ᶠ[𝓝 w] Function.const ℂ (H z) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hw) (fun _ hv => hconst' hv)
    have hderivH : deriv H w = 0 := by
      rw [hconst_w.deriv_eq]
      exact deriv_const w (H z)
    have hmul : exp (F w * I) * (deriv F w * I) = 0 := hH.deriv.symm.trans hderivH
    have he := (mul_eq_zero.mp hmul).resolve_left (exp_ne_zero _)
    exact (mul_eq_zero.mp he).resolve_right I_ne_zero
  have hF0 : F 0 = 0 := by simp [F, pow_succ]
  obtain ⟨w, hw, hwne⟩ := oddSeries_ne_zero ha hne
  have hzero := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    hanF.differentiableOn hderiv hw (mem_ball_self zero_lt_one)
  exact hwne (hzero.trans hF0)

open Complex in
private theorem evenSeries_pos {a : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hne : ∃ n, a n ≠ 0)
    (hpositive : ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ ∑' n : ℕ, a n * Real.sin (((n : ℝ) + 1 / 2) * φ))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < ∑' n : ℕ, a n * Real.sin (((n : ℝ) + 1) * θ) / (n + 1) := by
  let g := fun (n : ℕ) (z : ℂ) => (a n / (n + 1) : ℂ) * z ^ ((2 * n + 1) + 1)
  let G := fun z : ℂ => ∑' n, g n z
  let F := fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * w ^ (2 * n + 1)
  have hcoef : ∀ n : ℕ, ‖(a n / (n + 1) : ℂ)‖ ≤ |a n| := by
    intro n
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_div, norm_real, Real.norm_eq_abs]
    rw [abs_div]
    exact div_le_self (abs_nonneg _)
      ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (le_abs_self _))
  have hg_bound : ∀ n z, ‖z‖ ≤ 1 → ‖g n z‖ ≤ |a n| :=
    fun n z hz => (norm_mul_pow_le hz ((2 * n + 1) + 1)).trans (hcoef n)
  have hGcont : ContinuousOn G (closedBall 0 1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow _)).continuousOn)
      ha (fun n z hz => hg_bound n z (by simpa using hz))
  have hGderiv : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt G (2 * F z) z := by
    intro z hz
    let g' := fun (n : ℕ) (w : ℂ) => 2 * (a n : ℂ) * w ^ (2 * n + 1)
    have hder n w : HasDerivAt (g n) (g' n w) w := by
      convert (hasDerivAt_pow ((2 * n + 1) + 1) w).const_mul (a n / (n + 1) : ℂ) using 1
      simp only [g', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      ring
    have hder_bound n w (hw : w ∈ ball (0 : ℂ) 1) : ‖g' n w‖ ≤ 2 * |a n| := by
      have hw' : ‖w‖ < 1 := by simpa using hw
      change ‖2 * (a n : ℂ) * w ^ (2 * n + 1)‖ ≤ _
      rw [mul_assoc, norm_mul]
      simpa using mul_le_mul_of_nonneg_left
        (norm_mul_pow_le (a := (a n : ℂ)) hw'.le (2 * n + 1)) (norm_nonneg (2 : ℂ))
    have hgzero : Summable (fun n => g n 0) := by simp [g]
    have hseries : (∑' n, g' n z) = 2 * F z := by
      have hs : Summable (fun n : ℕ => (a n : ℂ) * z ^ (2 * n + 1)) :=
        .of_norm_bounded ha (fun n => by
          simpa using norm_mul_pow_le (a := (a n : ℂ)) hz.le (2 * n + 1))
      rw [← hs.tsum_mul_left]
      exact tsum_congr fun n => mul_assoc _ _ _
    rw [← hseries]
    exact hasDerivAt_tsum_of_isPreconnected (ha.mul_left 2) isOpen_ball
      (convex_ball _ _).isPreconnected (fun n w _ => hder n w) hder_bound
      (mem_ball_self zero_lt_one) hgzero (by simpa using hz)
  let x := Real.cos (θ / 2)
  let y := Real.sin (θ / 2)
  let w := fun t : ℝ => (t : ℂ) + (y : ℂ) * I
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    simp [x, y]
  have hx : 0 < x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hy : 0 < y := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hw_norm : ∀ t : ℝ, ‖w t‖ ^ 2 = t ^ 2 + y ^ 2 := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w, mul_im, mul_re, pow_two]
  have hwclosed : MapsTo w (Icc 0 x) (closedBall (0 : ℂ) 1) := by
    intro t ht
    have ht2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.1 ht.2 _
    have := hw_norm t
    have hnorm := norm_nonneg (w t)
    simpa using (show ‖w t‖ ≤ 1 by nlinarith)
  have hwopen : ∀ t ∈ Ioo 0 x, ‖w t‖ < 1 := by
    intro t ht
    have ht2 : t ^ 2 < x ^ 2 := pow_lt_pow_left₀ ht.2 ht.1.le (by decide)
    have := hw_norm t
    have hnorm := norm_nonneg (w t)
    nlinarith
  have hwcont : Continuous w := continuous_ofReal.add continuous_const
  -- Along the horizontal segment from `iy` to `x + iy`, the imaginary derivative is positive.
  have hmono : StrictMonoOn (fun t => (G (w t)).im) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_im.comp_continuousOn (hGcont.comp hwcont.continuousOn hwclosed))
    intro t ht
    rw [interior_Icc] at ht
    have hcomplex : HasDerivAt (fun z : ℂ => G (z + (y : ℂ) * I)) (2 * F (w t)) (t : ℂ) :=
      (hGderiv _ (hwopen _ ht)).comp_add_const _
    have him_deriv : HasDerivAt (fun s => imCLM (G (w s))) (imCLM (2 * F (w t))) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomplex.comp_ofReal
    change 0 < deriv (fun s => imCLM (G (w s))) t
    rw [him_deriv.deriv]
    have him : 0 < (F (w t)).im := im_oddSeries_pos ha hne hpositive (hwopen _ ht)
      (by simpa [w, mul_im] using hy)
    change 0 < (2 * F (w t)).im
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) him
  have hG0 : (G (w 0)).im = 0 := by
    have ht : ‖w 0‖ ≤ 1 := by
      simpa using hwclosed (show (0 : ℝ) ∈ Icc 0 x from ⟨le_rfl, hx.le⟩)
    have hs : Summable (fun n => g n (w 0)) := .of_norm_bounded ha (fun n => hg_bound n _ ht)
    change imCLM (∑' n, g n (w 0)) = 0
    rw [imCLM.map_tsum hs]
    have heq (n : ℕ) : g n (w 0) = (((a n / (n + 1)) * (-(y ^ 2)) ^ (n + 1) : ℝ) : ℂ) := by
      have hexp : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      simp [g, w, hexp, pow_mul, mul_pow, I_sq, mul_neg]
    simp only [heq, imCLM_apply, ofReal_im, tsum_zero]
  have hGx : (G (w x)).im = ∑' n : ℕ, a n * Real.sin (((n : ℝ) + 1) * θ) / (n + 1) := by
    have hwx : w x = exp ((θ / 2 : ℝ) * I) := (exp_ofReal_mul_I _).symm
    have ht : ‖w x‖ ≤ 1 := by rw [hwx, norm_exp_ofReal_mul_I]
    have hs : Summable (fun n => g n (w x)) := .of_norm_bounded ha (fun n => hg_bound n _ ht)
    change imCLM (∑' n, g n (w x)) = _
    rw [imCLM.map_tsum hs]
    congr 1
    funext n
    have hexp : ((2 * n + 1 + 1 : ℕ) : ℝ) * (θ / 2) = ((n : ℝ) + 1) * θ := by
      push_cast
      ring
    simp only [g, imCLM_apply, hwx, ← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_div,
      im_mul_exp_pow, hexp]
    ring
  rw [← hGx, ← hG0]
  exact hmono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx

end Turan

public section

namespace Real

/-- A nonzero absolutely summable half-integer sine series that is nonnegative on the closed
half-period has a strictly positive integrated integer-frequency sine series inside it.
Andrews–Askey–Roy, Theorem 7.5.1. -/
theorem tsum_sin_div_pos_of_tsum_half_shift_sin_nonneg {a : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (hne : ∃ n, a n ≠ 0)
    (hpositive : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
      0 ≤ ∑' n : ℕ, a n * sin (((n : ℝ) + 1 / 2) * φ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable (fun n : ℕ => a n * sin (((n : ℝ) + 1) * θ) / (n + 1)) ∧
      0 < ∑' n : ℕ, a n * sin (((n : ℝ) + 1) * θ) / (n + 1) := by
  refine ⟨.of_norm_bounded ha (fun n => ?_), Turan.evenSeries_pos ha hne hpositive hθ⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  exact (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

end Real
