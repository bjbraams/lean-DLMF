/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Asymptotics.DiagonalSaddleInverse
public import DLMF.IncompleteGamma.Basic.Definitions
import DLMF.IncompleteGamma.Asymptotics.FixedRatioKernel
import DLMF.Confluent.Asymptotics.LogarithmicSector
import DLMF.Core.LogarithmicLaplace
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ray Laplace representation for the diagonal incomplete Gamma function

The phase variable is `u = v - log v - 1`. Its square-root coordinate is
`η = √(2r) e^{iy/2}` on the ray `u = r e^{iy}`. Rotating in two steps permits
total angles `|y| < 3π/2` while keeping the square root in a principal chart
during each rotation.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics DLMF.Core
open scoped Real Topology Interval

namespace DLMF.Confluent.IncompleteGammaAsymptotics

/-- The diagonal saddle coordinate on the phase ray of angle `y`. -/
@[expose] def diagonalRayPoint (y r : ℝ) : ℂ :=
  (Real.sqrt (2 * r) : ℂ) * exp ((y / 2 : ℝ) * I)

/-- The saddle coordinate on a ray has modulus `√(2r)`. -/
theorem norm_diagonalRayPoint (y r : ℝ) : ‖diagonalRayPoint y r‖ = Real.sqrt (2 * r) := by
  rw [diagonalRayPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Rays with angle strictly between `±3π/2` lie on the saddle sheet. -/
theorem diagonalRayPoint_mem {y r : ℝ} (hy : |y| < 3 * π / 2) (hr : 0 < r) :
    diagonalRayPoint y r ∈ diagonalSaddleSector := by
  have ht : |y / 2| < 3 * π / 4 := by
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by norm_num),
      show 3 * π / 4 * 2 = 3 * π / 2 by ring]
  have h := Real.cos_pos_of_mem_Ioo
    (show |y / 2| - π / 4 ∈ Ioo (-(π / 2)) (π / 2) by
      exact ⟨by linarith [abs_nonneg (y / 2), Real.pi_pos], by linarith⟩)
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_abs,
    ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])] at h
  have hsum : 0 < Real.cos (y / 2) + |Real.sin (y / 2)| := by
    have hh : 0 < (Real.cos (y / 2) + |Real.sin (y / 2)|) * (Real.sqrt 2 / 2) := by
      linarith only [h, add_mul (Real.cos (y / 2)) |Real.sin (y / 2)| (Real.sqrt 2 / 2)]
    exact pos_of_mul_pos_left hh (by positivity)
  have hs : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.mpr (by positivity)
  change 0 < (diagonalRayPoint y r).re + |(diagonalRayPoint y r).im|
  rw [diagonalRayPoint, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, abs_mul, abs_of_pos hs, ← mul_add]
  exact mul_pos hs hsum

/-- The density on a phase ray, viewed as a function of its real radius. -/
@[expose] def diagonalRayDensity (y r : ℝ) : ℂ :=
  diagonalSaddleDensity (diagonalRayPoint y r)

/-- At the saddle, the density has an integrable square-root singularity, uniformly in angle. -/
private theorem exists_norm_diagonalRayDensity_le_at_zero :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ ε → ∀ y : ℝ, |y| < 3 * π / 2 →
      ‖diagonalRayDensity y r‖ ≤ C * r ^ (1 / 2 - 1 : ℝ) := by
  have ha := IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog 0
    (Metric.mem_ball_self (by positivity : 0 < 2 * Real.sqrt π))
  have hb : ∀ᶠ η in 𝓝 (0 : ℂ), ‖deriv gammaUniformInverseLog η‖ <
      ‖deriv gammaUniformInverseLog 0‖ + 1 :=
    ha.deriv.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨d, hd, hclose⟩ := Metric.eventually_nhds_iff.mp
    (hb.and diagonalSaddleDensity_mul_eventuallyEq)
  refine ⟨d ^ 2 / 4, ‖deriv gammaUniformInverseLog 0‖ + 1, by positivity, by positivity,
    fun r hr hr' y hy => ?_⟩
  let η := diagonalRayPoint y r
  have hdist : dist η 0 < d := by
    rw [dist_zero_right, norm_diagonalRayPoint]
    exact (Real.sqrt_lt' hd).2 (by nlinarith [sq_pos_of_pos hd])
  obtain ⟨hK, hF⟩ := hclose hdist
  have hFn := congrArg norm (hF (diagonalRayPoint_mem hy hr))
  rw [norm_mul, norm_diagonalRayPoint] at hFn
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hle : Real.sqrt r ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt (by linarith)
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, le_div_iff₀ hs, mul_comm ‖_‖]
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (hFn ▸ hK.le)

/-- At large radii the density is bounded uniformly in angle. -/
private theorem norm_diagonalRayDensity_le_atTop {r y : ℝ} (hr : 5 + 2 * π ≤ r)
    (hy : |y| < 3 * π / 2) : ‖diagonalRayDensity y r‖ ≤ 2 := by
  have hr' : 0 < r := by linarith [Real.pi_pos]
  apply norm_diagonalSaddleDensity_le (diagonalRayPoint_mem hy hr')
  rw [norm_div, norm_pow, norm_diagonalRayPoint, Real.sq_sqrt (by positivity)]
  simpa using hr

/-- Rotated square root coordinate for the diagonal saddle. -/
private def diagonalRayChart (c : ℝ) (u : ℂ) : ℂ :=
  exp ((c / 2 : ℝ) * I) * ((2 : ℂ) * u) ^ (1 / 2 : ℂ)

/-- Evaluate the rotated chart along a ray. -/
private theorem diagonalRayChart_apply {c θ r : ℝ} (hθ : |θ| < π) (hr : 0 < r) :
    diagonalRayChart c (r * exp (θ * I)) = diagonalRayPoint (c + θ) r := by
  rw [diagonalRayChart, ← mul_assoc, ← ofReal_ofNat, ← ofReal_mul,
    ofReal_mul_exp_cpow (by positivity) (abs_lt.mp hθ).1 (abs_lt.mp hθ).2.le]
  rw [diagonalRayPoint, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

/-- Saddle density in the rotated square root coordinate. -/
private def diagonalChartDensity (c : ℝ) (u : ℂ) : ℂ :=
  diagonalSaddleDensity (diagonalRayChart c u)

/-- Admissible angles for the rotated diagonal chart. -/
private def diagonalChartAngles (c : ℝ) : Set ℝ :=
  Ioo (max (-π) (-3 * π / 2 - c)) (min π (3 * π / 2 - c))

/-- Characterize the admissible angles by inequalities. -/
private theorem mem_diagonalChartAngles {c θ : ℝ} :
    θ ∈ diagonalChartAngles c ↔ |θ| < π ∧ |c + θ| < 3 * π / 2 := by
  simp only [diagonalChartAngles, mem_Ioo, max_lt_iff, lt_min_iff, abs_lt]
  constructor <;> rintro ⟨⟨ha, hb⟩, hc, hd⟩ <;> exact
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Differentiability of the saddle density in chart coordinates. -/
private theorem differentiableAt_diagonalChartDensity {c θ r : ℝ} (hr : 0 < r)
    (hθ : θ ∈ diagonalChartAngles c) :
    DifferentiableAt ℂ (diagonalChartDensity c) (r * exp (θ * I)) := by
  obtain ⟨hθπ, hθlim⟩ := mem_diagonalChartAngles.mp hθ
  have hs : (2 : ℂ) * ((r : ℂ) * exp (θ * I)) ∈ slitPlane := by
    have ha : toIocMod Real.two_pi_pos (-π) θ = θ := (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
      ⟨(abs_lt.mp hθπ).1, by linarith [(abs_lt.mp hθπ).2]⟩
    rw [← mul_assoc, ← ofReal_ofNat, ← ofReal_mul, mem_slitPlane_iff_arg,
      arg_real_mul _ (by positivity), arg_exp_mul_I, ha]
    exact ⟨(abs_lt.mp hθπ).2.ne, mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (exp_ne_zero _)⟩
  have hlin : DifferentiableAt ℂ (fun u : ℂ => (2 : ℂ) * u) (r * exp (θ * I)) := by
    fun_prop
  have hd : DifferentiableAt ℂ (diagonalRayChart c) (r * exp (θ * I)) :=
    (hlin.cpow_const (c := (1 / 2 : ℂ)) hs).const_mul _
  have he : diagonalRayChart c ((r : ℂ) * exp (θ * I)) ∈ diagonalSaddleSector := by
    rw [diagonalRayChart_apply hθπ hr]
    exact diagonalRayPoint_mem hθlim hr
  exact (differentiableAt_diagonalSaddleDensity he).comp _ hd

/-- Laplace growth estimates for the rotated saddle density. -/
private theorem hasRayLaplaceBounds_diagonalChartDensity (c : ℝ) :
    HasRayLaplaceBounds (diagonalChartDensity c) 0 (1 / 2) (diagonalChartAngles c) := by
  have hsub {θ θ' y : ℝ} (hθ : θ ∈ diagonalChartAngles c)
      (hθ' : θ' ∈ diagonalChartAngles c) (hy : y ∈ uIcc θ θ') : y ∈ diagonalChartAngles c :=
    ⟨(lt_min hθ.1 hθ'.1).trans_le hy.1, hy.2.trans_lt (max_lt hθ.2 hθ'.2)⟩
  have heq {r y : ℝ} (hr : 0 < r) (hy : y ∈ diagonalChartAngles c) :
      diagonalChartDensity c (r * exp (y * I)) = diagonalRayDensity (c + y) r := by
    rw [diagonalChartDensity, diagonalRayChart_apply (mem_diagonalChartAngles.mp hy).1 hr,
      diagonalRayDensity]
  apply hasRayLaplaceBounds_of_local_bounds
  · intro θ hθ θ' hθ' r hr y hy
    exact (differentiableAt_diagonalChartDensity hr (hsub hθ hθ' hy)).continuousAt
  · obtain ⟨ε, C, hε, hC, hbound⟩ := exists_norm_diagonalRayDensity_le_at_zero
    intro θ hθ θ' hθ'
    refine ⟨ε, C, hε, hC, fun r hr hr' y hy => ?_⟩
    rw [heq hr (hsub hθ hθ' hy)]
    exact hbound r hr hr' _ (mem_diagonalChartAngles.mp (hsub hθ hθ' hy)).2
  · intro θ hθ θ' hθ'
    refine ⟨5 + 2 * π, 2, by norm_num, fun r hr y hy => ?_⟩
    rw [heq (by linarith [Real.pi_pos]) (hsub hθ hθ' hy), zero_mul, Real.exp_zero, mul_one]
    exact norm_diagonalRayDensity_le_atTop hr (mem_diagonalChartAngles.mp (hsub hθ hθ' hy)).2

/-- The diagonal saddle integral on the phase ray of angle `y`. -/
@[expose] def diagonalRayLaplace (y : ℝ) (w : ℂ) : ℂ :=
  exp (y * I) * ∫ r in Ioi (0 : ℝ),
    exp (-(exp (w + y * I) * r)) * diagonalRayDensity y r

/-- Identify the diagonal ray integral with the chart integral. -/
private theorem diagonalRayLaplace_eq_chart {c θ : ℝ} (hθ : |θ| < π) (w : ℂ) :
    diagonalRayLaplace (c + θ) w =
      exp (c * I) * rayLaplace (diagonalChartDensity c) θ (w + c * I) := by
  rw [diagonalRayLaplace, rayLaplace_def, ← mul_assoc, ← exp_add, ofReal_add, add_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [diagonalChartDensity, diagonalRayChart_apply hθ hr, diagonalRayDensity, add_assoc]

/-- Describe the ray Laplace domain for angle zero. -/
private theorem rayLaplaceDomain_zero (y : ℝ) :
    rayLaplaceDomain 0 y = {w : ℂ | |w.im + y| < π / 2} := by
  ext w
  refine and_iff_left_of_imp ?_
  intro hw
  rw [exp_add, re_cexp_mul_exp]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))

/-- Convexity of the ray Laplace domain at angle zero. -/
private theorem convex_rayLaplaceDomain_zero (y : ℝ) : Convex ℝ (rayLaplaceDomain 0 y) := by
  rw [rayLaplaceDomain_zero]
  convert (convex_halfSpace_im_gt (r := -π / 2 - y)).inter
    (convex_halfSpace_im_lt (r := π / 2 - y)) using 1
  ext w
  change |w.im + y| < π / 2 ↔ -π / 2 - y < w.im ∧ w.im < π / 2 - y
  rw [abs_lt]
  constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Translate the logarithmic coordinate into the appropriate Laplace domain. -/
private theorem mem_rayLaplaceDomain_translate (w : ℂ) (c θ : ℝ) :
    w + c * I ∈ rayLaplaceDomain 0 θ ↔ w ∈ rayLaplaceDomain 0 (c + θ) := by
  rw [rayLaplaceDomain_zero, rayLaplaceDomain_zero]
  simp [mul_im, add_assoc]

/-- Analyticity of the diagonal Laplace integral. -/
private theorem analyticOnNhd_diagonalRayLaplace {y : ℝ} (hy : |y| < 3 * π / 2) :
    AnalyticOnNhd ℂ (diagonalRayLaplace y) (rayLaplaceDomain 0 y) := by
  have h := rayLaplace_differentiableOn_and_eqOn (σ := 0) le_rfl (by norm_num)
    (fun r hr θ hθ => differentiableAt_diagonalChartDensity hr hθ)
    (hasRayLaplaceBounds_diagonalChartDensity y)
  have hy0 : (0 : ℝ) ∈ diagonalChartAngles y :=
    mem_diagonalChartAngles.mpr ⟨by simpa using Real.pi_pos, by simpa using hy⟩
  have ho : IsOpen (rayLaplaceDomain 0 0) := isOpen_rayLaplaceDomain 0 0
  intro w hw
  have ht : w + y * I ∈ rayLaplaceDomain 0 0 :=
    (mem_rayLaplaceDomain_translate w y 0).mpr (by simpa using hw)
  have ha := ((h.1 0 hy0).analyticOnNhd ho _ ht).comp_of_eq
    (analyticAt_id.fun_add analyticAt_const : AnalyticAt ℂ (fun z : ℂ => z + y * I) w) rfl
  have he (v : ℂ) :
      diagonalRayLaplace y v = exp (y * I) * rayLaplace (diagonalChartDensity y) 0 (v + y * I) := by
    simpa only [add_zero] using diagonalRayLaplace_eq_chart
      (c := y) (θ := 0) (by simpa using Real.pi_pos) v
  exact (analyticAt_const.fun_mul ha).congr (Eventually.of_forall fun v => (he v).symm)

/-- Agreement of the diagonal Laplace representations on their overlap. -/
private theorem eqOn_diagonalRayLaplace {y y' : ℝ} (hy : |y| < 3 * π / 2)
    (hy' : |y'| < 3 * π / 2) (hstep : |y' - y| < π) :
    EqOn (diagonalRayLaplace y) (diagonalRayLaplace y')
      (rayLaplaceDomain 0 y ∩ rayLaplaceDomain 0 y') := by
  have hr := rayLaplace_differentiableOn_and_eqOn (σ := 0) le_rfl (by norm_num)
    (fun r hr θ hθ => differentiableAt_diagonalChartDensity hr hθ)
    (hasRayLaplaceBounds_diagonalChartDensity y)
  have hy0 : (0 : ℝ) ∈ diagonalChartAngles y :=
    mem_diagonalChartAngles.mpr ⟨by simpa using Real.pi_pos, by simpa using hy⟩
  have hyθ : y' - y ∈ diagonalChartAngles y :=
    mem_diagonalChartAngles.mpr ⟨hstep, by simpa using hy'⟩
  intro w hw
  have hw0 : w + y * I ∈ rayLaplaceDomain 0 0 :=
    (mem_rayLaplaceDomain_translate w y 0).mpr (by simpa using hw.1)
  have hwθ : w + y * I ∈ rayLaplaceDomain 0 (y' - y) :=
    (mem_rayLaplaceDomain_translate w y (y' - y)).mpr (by simpa using hw.2)
  have ha := diagonalRayLaplace_eq_chart (c := y) (θ := 0) (by simpa using Real.pi_pos) w
  rw [add_zero] at ha
  have hb := diagonalRayLaplace_eq_chart (c := y) hstep w
  rw [add_sub_cancel] at hb
  rw [ha, hb, hr.2 0 hy0 (y' - y) hyθ ⟨hw0, hwθ⟩]

/-- Continued Tricomi function with parameter and argument on the diagonal. -/
private def diagonalTricomi (w : ℂ) : ℂ := kummerUContinuedOnLog 1 (1 + exp w) w

/-- Analyticity of the continued diagonal Tricomi function. -/
private theorem analyticAt_diagonalTricomi (w : ℂ) : AnalyticAt ℂ diagonalTricomi w := by
  exact (analyticAt_kummerUContinuedOnLog 1 (1 + exp w) w).comp_of_eq
    (analyticAt_const.prod ((analyticAt_const.fun_add analyticAt_cexp).prod analyticAt_id)) rfl

/-- Identify Tricomi values on the real axis with the unrotated integral. -/
private theorem diagonalTricomi_ofReal_eq_diagonalRayLaplace_zero (w : ℝ) :
    diagonalTricomi w = diagonalRayLaplace 0 w := by
  have hq (t : ℝ) (ht : 0 < t) :
      diagonalChartDensity 0 (↑(1 * (Real.exp t - 1) - 1 * t) : ℂ) = 1 / ↑(1 * Real.exp t - 1) := by
    simp only [one_mul]
    let r := Real.exp t - 1 - t
    have hr : 0 < r := by
      dsimp [r]
      nlinarith [Real.quadratic_le_exp_of_nonneg ht.le, sq_pos_of_pos ht]
    have he :=
      diagonalRayChart_apply (c := 0) (θ := 0) (by simpa using Real.pi_pos) hr
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one, add_zero] at he
    rw [diagonalChartDensity, show (↑(Real.exp t - 1 - t) : ℂ) = (r : ℂ) by rfl, he]
    simp only [diagonalRayPoint, zero_div, ofReal_zero, zero_mul, exp_zero, mul_one]
    apply diagonalSaddleDensity_ofReal_phase (Real.one_lt_exp_iff.mpr ht)
      (Real.sqrt_pos.mpr (by positivity))
    rw [Real.log_exp, Real.sq_sqrt (by positivity)]
    dsimp [r]
    ring
  have h := fixedRatio_eq_rayLaplace_zero (lam0 := 1) (s := 1) one_pos le_rfl hq w
  have he := diagonalRayLaplace_eq_chart (c := 0) (θ := 0) (by simpa using Real.pi_pos) w
  have he' : diagonalRayLaplace 0 (w : ℂ) = rayLaplace (diagonalChartDensity 0) 0 w := by
    simpa using he
  simpa only [one_mul, ofReal_one, Real.log_one, ofReal_zero, add_zero,
    diagonalTricomi, he'] using h

/-- Continue the unrotated diagonal identity throughout its domain. -/
private theorem eqOn_diagonalTricomi_diagonalRayLaplace_zero :
    EqOn diagonalTricomi (diagonalRayLaplace 0) (rayLaplaceDomain 0 0) := by
  have h0 : (0 : ℂ) ∈ rayLaplaceDomain 0 0 := by
    rw [rayLaplaceDomain_zero]; simp [Real.pi_pos]
  have hG : AnalyticOnNhd ℂ diagonalTricomi (rayLaplaceDomain 0 0) :=
    fun w _ => analyticAt_diagonalTricomi w
  have hL := analyticOnNhd_diagonalRayLaplace (y := 0) (by simp [Real.pi_pos])
  refine hG.eqOn_of_preconnected_of_frequently_eq hL
    (convex_rayLaplaceDomain_zero 0).isPreconnected h0 ?_
  exact (Complex.tendsto_ofReal_nhdsNE 0).frequently
    (Eventually.frequently (Eventually.of_forall diagonalTricomi_ofReal_eq_diagonalRayLaplace_zero))

/-- Propagate the diagonal identity between adjacent ray domains. -/
private theorem eqOn_diagonalTricomi_diagonalRayLaplace_step {y y' : ℝ}
    (hy : |y| < 3 * π / 2) (hy' : |y'| < 3 * π / 2) (hstep : |y' - y| < π)
    (h0 : EqOn diagonalTricomi (diagonalRayLaplace y) (rayLaplaceDomain 0 y)) :
    EqOn diagonalTricomi (diagonalRayLaplace y') (rayLaplaceDomain 0 y') := by
  let w₀ : ℂ := (↑(-(y + y') / 2 : ℝ) : ℂ) * I
  have him : w₀.im = -(y + y') / 2 := by simp [w₀, mul_im]
  have hw₀ : w₀ ∈ rayLaplaceDomain 0 y := by
    rw [rayLaplaceDomain_zero]
    change |w₀.im + y| < π / 2
    rw [him, abs_lt]
    obtain ⟨hl, hr⟩ := abs_lt.mp hstep
    exact ⟨by linarith, by linarith⟩
  have hw₀' : w₀ ∈ rayLaplaceDomain 0 y' := by
    rw [rayLaplaceDomain_zero]
    change |w₀.im + y'| < π / 2
    rw [him, abs_lt]
    obtain ⟨hl, hr⟩ := abs_lt.mp hstep
    exact ⟨by linarith, by linarith⟩
  have hG : AnalyticOnNhd ℂ diagonalTricomi (rayLaplaceDomain 0 y') :=
    fun w _ => analyticAt_diagonalTricomi w
  refine hG.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_diagonalRayLaplace hy')
    (convex_rayLaplaceDomain_zero y').isPreconnected hw₀' ?_
  filter_upwards [(isOpen_rayLaplaceDomain 0 y).mem_nhds hw₀,
    (isOpen_rayLaplaceDomain 0 y').mem_nhds hw₀'] with w hw hw'
  exact (h0 hw).trans (eqOn_diagonalRayLaplace hy hy' hstep ⟨hw, hw'⟩)

/-- The diagonal incomplete Gamma function on each logarithmic strip is its deformed
saddle integral times the original exponential prefactor. -/
theorem upperIncompleteGammaOnLog_diagonal_eq_rayLaplace {y : ℝ}
    (hy : |y| < 3 * π / 2) {w : ℂ} (hw : |w.im + y| < π / 2) :
    upperIncompleteGammaOnLog (exp w) w =
      exp (exp w * w - exp w) * diagonalRayLaplace y w := by
  have hstep : |y / 2| < π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_pos]
  have hym : |y / 2| < 3 * π / 2 := by linarith [Real.pi_pos]
  have hmid := eqOn_diagonalTricomi_diagonalRayLaplace_step
    (y := 0) (y' := y / 2) (by simp [Real.pi_pos]) hym (by simpa using hstep)
    eqOn_diagonalTricomi_diagonalRayLaplace_zero
  have h := eqOn_diagonalTricomi_diagonalRayLaplace_step hym hy
    (by simpa only [show y - y / 2 = y / 2 by ring] using hstep) hmid
  have hd : w ∈ rayLaplaceDomain 0 y := by rw [rayLaplaceDomain_zero]; exact hw
  rw [upperIncompleteGammaOnLog_eq_tricomi, add_comm (exp w)]
  exact congrArg (exp (exp w * w - exp w) * ·) (h hd)

/-- The density of each admissible ray is integrable against a decaying real exponential. -/
theorem integrableOn_exp_neg_mul_diagonalRayDensity {y : ℝ} (hy : |y| < 3 * π / 2) :
    IntegrableOn (fun r : ℝ => Real.exp (-1 * r) • diagonalRayDensity y r) (Ioi 0) := by
  have hy0 : (0 : ℝ) ∈ diagonalChartAngles y :=
    mem_diagonalChartAngles.mpr ⟨by simpa using Real.pi_pos, by simpa using hy⟩
  obtain ⟨C, hC, hB⟩ := hasRayLaplaceBounds_diagonalChartDensity y 0 hy0 0 hy0
  obtain ⟨h0, hinf⟩ := hB 0 (by simp)
  have hC0 : ContinuousOn (fun r : ℝ => diagonalChartDensity y (r * exp ((0 : ℝ) * I)))
      (Ioi 0) := by
    intro r hr
    exact ((differentiableAt_diagonalChartDensity (c := y) (θ := 0) hr hy0).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ) * exp ((0 : ℝ) * I)) (by fun_prop)).continuousWithinAt
  have h := integrableOn_rayLaplace_kernel (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) < 1 / 2) (z := 1) (by norm_num) hC0 h0 hinf
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  change exp (-((1 : ℂ) * r)) * diagonalChartDensity y (r * exp ((0 : ℝ) * I)) = _
  have hθ : |(0 : ℝ)| < π := by simpa using Real.pi_pos
  simp only [diagonalChartDensity, diagonalRayChart_apply hθ hr, add_zero,
    diagonalRayDensity, real_smul, ofReal_exp, ofReal_neg, one_mul, neg_mul]

end DLMF.Confluent.IncompleteGammaAsymptotics
