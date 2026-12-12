/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
import DLMF.ParabolicCylinder.IntegralTools
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.EquationAndIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Decay
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RemovableSingularity
public import DLMF.ParabolicCylinder.VerticalContours

/-!
# Contour tools for the parabolic cylinder integrals (DLMF 12.5.5–12.5.7)

This file supplies the completed Hankel loop of DLMF 12.5.5 for `U(a,z)`, the kernel of
DLMF 12.12.3 and a decay bound for `U` on the real line. The vertical and horizontal line
integrals (DLMF 12.5.6–12.5.7) and the loop integrand live in
`DLMF.ParabolicCylinder.VerticalContours`.

## Main definitions

* `CylinderContour.stieltjesKernel`: the kernel of the Stieltjes–Fourier integral of DLMF 12.12.3 in
  `w = log t`.

## Main results

* `CylinderContour.loop_value`: the value of the completed Hankel loop of DLMF 12.5.5, for all `a`.
* `CylinderContour.kernel`: for `0 < re μ < 2`, `x > 0`, `σ ≥ 0`,
  `∫₀^∞ t^{μ-1} cos(tσ + π/2 - πμ/2)/(x² + t²) dt = (π/2) x^{μ-2} e^{-xσ}`.
* `CylinderContour.U_decay`: `|e^{-t²/4} U(a,t)| ≤ M e^{-t}` on the real line, locally uniformly in
  `a`.

## Implementation notes

For the Hankel loop
, the integrand in the variable `w = log t` is the entire function
`CylinderContour.loopIntegrand`, and the circle part `CylinderContour.circleIntegral` at radius `r`
is its integral over the segment `log r + iθ`, `|θ| ≤ π`; the jump is
`κ(a) = e^{-iπ(a-1/2)} - e^{iπ(a-1/2)}`. For `re a > -1/2` the circle shrinks to zero
(`CylinderContour.loop_limit_of_re`), and DLMF 12.5.1 with the reflection formula
(`CylinderContour.jump_Gamma`) gives the value; holomorphy in `a` of the tail and of the circle part
extends it to all `a`.

For the kernel of DLMF 12.12.3, the two exponential halves are, in `w = log t`, integrals of
`CylinderContour.stieltjesKernel` over the lines `Im w = 0` and `Im w = π`; the vertical-shift
residue lemma `Complex.BarnesResidue.vertical_shift` (after rotating by `i`) relates them through
the residue at `w = log x + iπ/2` (`CylinderContour.kernel_shift`).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Metric DLMF DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Confluent

/-- Gaussian majorant of `CylinderContour.laplaceIntegrand` on `[r, ∞)`, uniform for
`‖a - 1/2‖ ≤ Q`, `‖z‖ ≤ Z`. -/
theorem CylinderContour.laplaceIntegrand_le {a z : ℂ} {Q Z r : ℝ} (hr : 0 < r) (hQ : ‖a-1/2‖ ≤ Q)
    (hZ : ‖z‖ ≤ Z) {t : ℝ}
    (ht : r ≤ t) :
    ‖CylinderContour.laplaceIntegrand a z t‖ ≤ Real.exp (Q*|Real.log r| + (Q+Z)^2) *
        Real.exp (-(1/4) * t^2) := by
  have ht0 : 0 < t := lt_of_lt_of_le hr ht
  unfold CylinderContour.laplaceIntegrand
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp, Real.rpow_def_of_pos ht0,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (-(t:ℂ)^2/2 - z*t).re = -t^2/2 - z.re*t := by
    simp [sq]
  rw [hre]
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hl1 : Real.log r ≤ Real.log t := Real.log_le_log hr ht
  have hl2 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  have hab : |Real.log t| ≤ |Real.log r| + t := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log r)]
    · linarith [abs_nonneg (Real.log r)]
  have h1 : Real.log t * (a - 1/2).re ≤ Q * (|Real.log r| + t) := by
    calc Real.log t * (a - 1/2).re ≤ |Real.log t * (a - 1/2).re| := le_abs_self _
      _ = |Real.log t| * |(a - 1/2).re| := abs_mul _ _
      _ ≤ (|Real.log r| + t) * Q := by gcongr; exact (abs_re_le_norm _).trans hQ
      _ = _ := by ring
  have h2 : -(z.re*t) ≤ Z*t := by
    have := neg_abs_le z.re
    have := (abs_re_le_norm z).trans hZ
    nlinarith
  nlinarith [sq_nonneg (Q + Z - t/2)]

/-- `CylinderContour.laplaceIntegrand` is integrable on `(r, ∞)` for every parameter. -/
theorem CylinderContour.laplaceIntegrand_integrableOn (a z : ℂ) {r : ℝ} (hr : 0 < r) : IntegrableOn
    (CylinderContour.laplaceIntegrand a z) (Ioi r) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul
    (Real.exp (‖a-1/2‖*|Real.log r| + (‖a-1/2‖+‖z‖)^2))).integrableOn)
    (((CylinderContour.continuousOn_laplaceIntegrand a z).mono
        (Ioi_subset_Ioi hr.le)).aestronglyMeasurable
        measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact CylinderContour.laplaceIntegrand_le hr le_rfl le_rfl (le_of_lt ht)

/-- The tail `∫_r^∞ t^{a-1/2} e^{-t²/2-zt} dt` is entire in `a`. -/
theorem CylinderContour.differentiable_tail (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (fun a => ∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) := by
  refine differentiableOn_univ.mp (differentiableOn_integral_of_locally_dominated isOpen_univ
    (fun a _ => ((CylinderContour.continuousOn_laplaceIntegrand a z).mono
        (Ioi_subset_Ioi hr.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht a _
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans hr ht).ne'
    unfold CylinderContour.laplaceIntegrand
    exact (((differentiableAt_id.sub_const _).const_cpow (Or.inl ht0)).mul
      (differentiableAt_const _)).differentiableWithinAt
  · intro a0 _
    refine ⟨ball a0 1, ball_mem_nhds _ one_pos,
      fun t => Real.exp ((‖a0-1/2‖+1)*|Real.log r| + ((‖a0-1/2‖+1)+‖z‖)^2) *
        Real.exp (-(1/4) * t^2),
      ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _).integrableOn, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht a ha
    refine CylinderContour.laplaceIntegrand_le hr ?_ le_rfl (le_of_lt ht)
    rw [mem_ball, dist_eq_norm] at ha
    calc ‖a - 1/2‖ = ‖(a0 - 1/2) + (a - a0)‖ := by ring_nf
      _ ≤ ‖a0 - 1/2‖ + ‖a - a0‖ := norm_add_le _ _
      _ ≤ ‖a0-1/2‖+1 := by linarith

/-- The circle part is entire in `a`. -/
theorem CylinderContour.differentiable_circleIntegral (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (fun a => CylinderContour.circleIntegral a z r) := by
  have hcont : ∀ a : ℂ,
      Continuous (fun θ : ℝ => I * CylinderContour.loopIntegrand a z (Real.log r + θ*I)) := fun a =>
    continuous_const.mul
        ((CylinderContour.differentiable_loopIntegrand a z).continuous.comp (by fun_prop))
  unfold CylinderContour.circleIntegral
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  refine differentiableOn_univ.mp (differentiableOn_integral_of_locally_dominated isOpen_univ
    (fun a _ => (hcont a).aestronglyMeasurable) ?_ ?_)
  · refine Eventually.of_forall fun θ a _ => ?_
    unfold CylinderContour.loopIntegrand
    exact (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => I * exp (z * exp ((Real.log r:ℂ) + θ*I) -
      exp ((Real.log r:ℂ) + θ*I) ^ 2 / 2 + (a + 1/2) *
          ((Real.log r:ℂ) + θ*I))) a).differentiableWithinAt
  · intro a0 _
    refine ⟨ball a0 1, ball_mem_nhds _ one_pos,
      fun _ => Real.exp (‖z‖*r + r^2/2 + (‖a0 + 1/2‖ + 1)*(|Real.log r| + π)),
      integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ a ha
    rw [norm_mul, norm_I, one_mul]
    refine (CylinderContour.norm_loopIntegrand_le a z _).trans (Real.exp_le_exp.mpr ?_)
    have he : ‖exp ((Real.log r:ℂ) + θ*I)‖ = r := by
      rw [Complex.norm_exp]; simp [Real.exp_log hr]
    rw [he]
    have hw : ‖(Real.log r:ℂ) + θ*I‖ ≤ |Real.log r| + π := by
      refine (norm_add_le _ _).trans ?_
      have : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one]
      linarith
    have ha' : ‖a + 1/2‖ ≤ ‖a0 + 1/2‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at ha
      calc ‖a + 1/2‖ = ‖(a0 + 1/2) + (a - a0)‖ := by ring_nf
        _ ≤ ‖a0 + 1/2‖ + ‖a - a0‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hre : ((a + 1/2) * ((Real.log r:ℂ) + θ*I)).re ≤ (‖a0 + 1/2‖ + 1)*(|Real.log r| + π) :=
      (re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_mul ha' hw (norm_nonneg _) (by positivity))
    linarith

/-- The jump times the reflection pair: `κ(a) Γ(1/2+a) Γ(1/2-a) = 2πi` when both Gammas are
finite and nonzero. -/
theorem CylinderContour.jump_Gamma {a : ℂ} (h1 : Gamma (1/2+a) ≠ 0) (h2 : Gamma (1/2-a) ≠ 0) :
    CylinderContour.jump a * Gamma (1/2+a) * Gamma (1/2-a) = 2*π*I := by
  have hr := Complex.Gamma_mul_Gamma_one_sub (1/2+a)
  rw [show (1:ℂ) - (1/2+a) = 1/2-a by ring] at hr
  have hs : Complex.sin (π*(1/2+a)) = -(CylinderContour.jump a * I / 2) := by
    rw [Complex.sin, CylinderContour.jump]
    have e1 : exp (-(π*(1/2+a))*I) = -exp (-(a-1/2)*π*I) := by
      rw [show -(π*(1/2+a))*I = -(a-1/2)*π*I + -(π*I) by ring, Complex.exp_add, Complex.exp_neg,
        exp_pi_mul_I]; ring
    have e2 : exp ((π*(1/2+a))*I) = -exp ((a-1/2)*π*I) := by
      rw [show (π*(1/2+a))*I = (a-1/2)*π*I + π*I by ring, Complex.exp_add, exp_pi_mul_I]; ring
    rw [show (↑π * (1 / 2 + a)) = (π*(1/2+a) : ℂ) from rfl, e1, e2]; ring
  have hne : Complex.sin (π*(1/2+a)) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hr; exact mul_ne_zero h1 h2 hr
  rw [hs] at hr hne
  have hk : CylinderContour.jump a ≠ 0 := fun h => hne (by rw [h]; ring)
  rw [mul_assoc, hr, mul_div_assoc', div_eq_iff hne]
  linear_combination (CylinderContour.jump a * π) * I_sq

/-- The completed Hankel loop: `κ(a) ∫_r^∞ g + C(r) = 2πi e^{z²/4} U(a,z) / Γ(1/2-a)` for all
`a`, `z` and `r > 0`. -/
theorem CylinderContour.loop_value (a z : ℂ) {r : ℝ} (hr : 0 < r) :
    CylinderContour.jump a * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
        CylinderContour.circleIntegral a z r =
      2*π*I * exp (z^2/4) * parabolicCylinderU a z * (Gamma (1/2-a))⁻¹ := by
  have hf : Differentiable ℂ
      (fun a => CylinderContour.jump a * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r) :=
    ((by unfold CylinderContour.jump; fun_prop : Differentiable ℂ CylinderContour.jump).mul
      (CylinderContour.differentiable_tail z hr)).add
          (CylinderContour.differentiable_circleIntegral z hr)
  have hg : Differentiable ℂ
      (fun a => 2*π*I * exp (z^2/4) * parabolicCylinderU a z * (Gamma (1/2-a))⁻¹) :=
    ((differentiable_parabolicCylinderU_order z).const_mul _).mul
        (differentiable_one_div_Gamma.comp (by fun_prop))
  have hopen : IsOpen {b : ℂ | -1/2 < b.re ∧ b.re < 1/2} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have heq : (fun a => CylinderContour.jump a *
      (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r) =ᶠ[𝓝 (0:ℂ)]
      (fun a => 2*π*I * exp (z^2/4) * parabolicCylinderU a z * (Gamma (1/2-a))⁻¹) := by
    filter_upwards [hopen.mem_nhds (show (0:ℂ) ∈ {b : ℂ | -1/2 < b.re ∧ b.re < 1/2} by
      simp only [mem_ofPred_eq, zero_re]; norm_num)] with b hb
    obtain ⟨hb1, hb2⟩ := hb
    rw [CylinderContour.loop_limit_of_re hb1 z hr]
    have h1 : Gamma (1/2+b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have h2 : Gamma (1/2-b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hU := parabolicCylinderU_eq_integral hb1 z
    have hk := CylinderContour.jump_Gamma h1 h2
    have he : exp (z^2/4) * exp (-z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
    have hJ : ∫ t in Ioi (0:ℝ), CylinderContour.laplaceIntegrand b z t =
        ∫ t in Ioi (0:ℝ), (t:ℂ)^(b-1/2) * exp (-(t:ℂ)^2/2 - z*t) := rfl
    rw [hJ, hU]
    generalize (∫ t in Ioi (0:ℝ), (t:ℂ)^(b-1/2) * exp (-(t:ℂ)^2/2 - z*t)) = J
    generalize Gamma (1/2+b) = G1 at h1 hk ⊢
    generalize Gamma (1/2-b) = G2 at h2 hk ⊢
    have he' : exp (z^2/4) * exp (-(z^2/4)) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
    rw [← hk]
    field_simp
    linear_combination (-(CylinderContour.jump b * J)) * he'
  have hf' : AnalyticOnNhd ℂ
      (fun a => CylinderContour.jump a * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r) univ := fun x _ => hf.analyticAt x
  exact hf'.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hg.analyticAt x) isPreconnected_univ
    (mem_univ 0) heq (mem_univ a)

/-- The kernel `e^{μw} e^{iσe^w}/(x² + e^{2w})` of the Stieltjes–Fourier integral in `w = log t`. -/
@[expose]
noncomputable def CylinderContour.stieltjesKernel (μ : ℂ) (x σ : ℝ) (w : ℂ) : ℂ :=
  exp (μ*w) * exp (I*σ*exp w) / ((x:ℂ)^2 + exp w ^ 2)

/-- Growth of `CylinderContour.stieltjesKernel` on the strip `0 ≤ Im w ≤ π`. -/
theorem CylinderContour.norm_stieltjesKernel_le (μ : ℂ) (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) {w : ℂ}
    (h0 : 0 ≤ w.im)
    (hπ : w.im ≤ π) (hd : x^2 ≠ Real.exp (2*w.re)) :
    ‖CylinderContour.stieltjesKernel μ x σ w‖ ≤ Real.exp (μ.re*w.re + |μ.im| * π) / |x^2 -
        Real.exp (2*w.re)| := by
  unfold CylinderContour.stieltjesKernel
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (μ*w).re ≤ μ.re*w.re + |μ.im| * π := by
    simp only [mul_re]
    have : -(μ.im*w.im) ≤ |μ.im| * π := by
      calc -(μ.im*w.im) ≤ |μ.im*w.im| := neg_le_abs _
        _ = |μ.im| * |w.im| := abs_mul _ _
        _ ≤ |μ.im| * π := by gcongr; rw [abs_of_nonneg h0]; exact hπ
    linarith
  have h2 : (I*σ*exp w).re ≤ 0 := by
    have : (I*σ*exp w).re = -(σ * (Real.exp w.re * Real.sin w.im)) := by
      simp [Complex.exp_re, Complex.exp_im, mul_re, mul_im]
    rw [this]
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
    have := Real.exp_pos w.re
    have : 0 ≤ σ * (Real.exp w.re * Real.sin w.im) := by positivity
    linarith
  have h3 : |x^2 - Real.exp (2*w.re)| ≤ ‖(x:ℂ)^2 + exp w ^ 2‖ := by
    have hn : ‖exp w ^ 2‖ = Real.exp (2*w.re) := by
      rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hx : ‖((x:ℂ))^2‖ = x^2 := by rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    have := abs_norm_sub_norm_le ((x:ℂ)^2) (-(exp w ^ 2))
    rw [norm_neg, sub_neg_eq_add] at this
    rw [← hn, ← hx]; exact this
  have h : 0 < |x^2 - Real.exp (2*w.re)| := abs_pos.mpr (sub_ne_zero.mpr hd)
  calc Real.exp (μ*w).re * Real.exp (I*σ*exp w).re / ‖(x:ℂ)^2 + exp w ^ 2‖
        ≤ Real.exp (μ.re*w.re + |μ.im| * π) * 1 / |x^2 - Real.exp (2*w.re)| := by
          gcongr
          exact Real.exp_le_one_iff.mpr h2
    _ = _ := by ring

/-- The Stieltjes–Fourier integrand `t^{μ-1} e^{iσt}/(x² + t²)`. -/
@[expose]
noncomputable def CylinderContour.stieltjesIntegrand (μ : ℂ) (x σ : ℝ) (t : ℝ) : ℂ :=
  (t:ℂ)^(μ-1) * exp (I*σ*t) / ((x:ℂ)^2 + (t:ℂ)^2)

/-- `CylinderContour.stieltjesKernel` on the real axis is `e^u g(e^u)` with
`g = CylinderContour.stieltjesIntegrand`. -/
theorem CylinderContour.stieltjesKernel_real (μ : ℂ) (x σ u : ℝ) :
    CylinderContour.stieltjesKernel μ x σ u = Real.exp u •
        CylinderContour.stieltjesIntegrand μ x σ (Real.exp u) := by
  unfold CylinderContour.stieltjesKernel CylinderContour.stieltjesIntegrand
  rw [CylinderContour.ofReal_cpow_eq_exp_log (Real.exp_pos u), Real.log_exp,
      Complex.real_smul, ofReal_exp]
  rw [show exp (μ*u) = exp (u:ℂ) * exp ((μ-1)*u) by rw [← Complex.exp_add]; ring_nf]
  ring

/-- `CylinderContour.stieltjesKernel` on the line `Im w = π`. -/
theorem CylinderContour.stieltjesKernel_shift (μ : ℂ) (x σ u : ℝ) :
    CylinderContour.stieltjesKernel μ x σ (u + π*I) = exp (μ*π*I) *
        CylinderContour.stieltjesKernel μ x (-σ) u := by
  unfold CylinderContour.stieltjesKernel
  have he : exp ((u:ℂ) + π*I) = -exp (u:ℂ) := by rw [Complex.exp_add, exp_pi_mul_I]; ring
  rw [he, show exp (μ*((u:ℂ) + π*I)) = exp (μ*π*I) * exp (μ*u) by rw [← Complex.exp_add]; ring_nf]
  push_cast
  rw [show I*σ*(-exp (u:ℂ)) = I*(-σ)*exp (u:ℂ) by ring, neg_sq]
  ring

/-- The modulus of `CylinderContour.stieltjesKernel` on the real axis. -/
theorem CylinderContour.norm_stieltjesKernel_real (μ : ℂ) (x σ u : ℝ) :
    ‖CylinderContour.stieltjesKernel μ x σ u‖ = Real.exp (μ.re*u) / (x^2 + Real.exp u^2) := by
  unfold CylinderContour.stieltjesKernel
  have hd : (x:ℂ)^2 + exp (u:ℂ)^2 = ((x^2 + Real.exp u^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hd, norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_real,
    Real.norm_of_nonneg (by positivity)]
  congr 1
  have h1 : (μ*u).re = μ.re*u := by simp
  have h2 : (I*σ*exp (u:ℂ)).re = 0 := by
    rw [← ofReal_exp]; simp
  rw [h1, h2, Real.exp_zero, mul_one]

/-- Exponential majorant of `e^{mu}/(x² + e^{2u})`. -/
theorem CylinderContour.line_bound (m : ℝ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    Real.exp (m*u) / (x^2 + Real.exp u^2) ≤ (1 + 1/x^2) * Real.exp (-(min m (2-m) * |u|)) := by
  have hx2 : 0 < x^2 := by positivity
  have he := Real.exp_pos u
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp (m*u) / (x^2 + Real.exp u^2) ≤ Real.exp (m*u) / Real.exp u^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : Real.exp (m*u) / Real.exp u^2 = Real.exp (-((2-m)*u)) := by
      rw [← Real.exp_nat_mul, div_eq_iff (by positivity), ← Real.exp_add]; push_cast; ring_nf
    have h3 : Real.exp (-((2-m)*u)) ≤ Real.exp (-(min m (2-m) * u)) := by
      apply Real.exp_le_exp.mpr; have := min_le_right m (2-m); nlinarith
    have h4 : Real.exp (-(min m (2-m) * u)) ≤ (1 + 1/x^2) * Real.exp (-(min m (2-m) * u)) := by
      have : 0 ≤ 1/x^2 := by positivity
      nlinarith [Real.exp_pos (-(min m (2-m) * u))]
    linarith
  · rw [abs_of_nonpos hu]
    have h1 : Real.exp (m*u) / (x^2 + Real.exp u^2) ≤ Real.exp (m*u) / x^2 :=
      div_le_div_of_nonneg_left (by positivity) hx2 (by nlinarith)
    have h3 : Real.exp (m*u) ≤ Real.exp (-(min m (2-m) * -u)) := by
      apply Real.exp_le_exp.mpr; have := min_le_left m (2-m); nlinarith
    have h4 : Real.exp (m*u) / x^2 ≤ (1/x^2) * Real.exp (-(min m (2-m) * -u)) := by
      rw [div_eq_mul_inv, mul_comm, one_div]; gcongr
    have : 0 ≤ Real.exp (-(min m (2-m) * -u)) := (Real.exp_pos _).le
    nlinarith

/-- `CylinderContour.stieltjesKernel` is integrable on the real axis for `0 < re μ < 2`. -/
theorem CylinderContour.integrable_stieltjesKernel_real {μ : ℂ} (hm0 : 0 < μ.re) (hm2 : μ.re < 2)
    {x : ℝ} (hx : 0 < x)
    (σ : ℝ) : Integrable (fun u : ℝ => CylinderContour.stieltjesKernel μ x σ u) := by
  have hc : Continuous (fun u : ℝ => CylinderContour.stieltjesKernel μ x σ u) := by
    unfold CylinderContour.stieltjesKernel
    refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    have : (x:ℂ)^2 + exp (u:ℂ)^2 = ((x^2 + Real.exp u^2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact ofReal_ne_zero.mpr (by positivity)
  refine ((TauCeti.integrable_exp_neg_mul_abs (a := min μ.re (2 - μ.re))
      (lt_min hm0 (by linarith))).const_mul
    (1 + 1/x^2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [CylinderContour.norm_stieltjesKernel_real]; exact CylinderContour.line_bound μ.re hx u

/-- The real majorant of the kernel on vertical cross-sections tends to zero at both ends. -/
theorem CylinderContour.cross_bound_tendsto {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) {x : ℝ}
    (hx : 0 < x) (c : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (m*u + c) / |x^2 - Real.exp (2*u)|) atBot (𝓝 0) ∧
    Tendsto (fun u : ℝ => Real.exp (m*u + c) / |x^2 - Real.exp (2*u)|) atTop (𝓝 0) := by
  have hx2 : x^2 ≠ 0 := by positivity
  constructor
  · have hn : Tendsto (fun u : ℝ => Real.exp (m*u + c)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ c
        (tendsto_id.const_mul_atBot hm0))
    have hd : Tendsto (fun u : ℝ => |x^2 - Real.exp (2*u)|) atBot (𝓝 (|x^2 - 0|)) :=
      ((tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot two_pos)))).abs
    have h := hn.div hd (by rw [sub_zero, abs_of_pos (by positivity)]; exact hx2)
    rw [zero_div] at h; exact h
  · have heq : (fun u : ℝ => Real.exp (m*u + c) / |x^2 - Real.exp (2*u)|) =
        fun u => Real.exp ((m-2)*u + c) / |x^2 * Real.exp (-(2*u)) - 1| := by
      funext u
      have h1 : x^2 - Real.exp (2*u) = Real.exp (2*u) * (x^2 * Real.exp (-(2*u)) - 1) := by
        rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (2*u)), mul_assoc, ← Real.exp_add]; simp
      rw [h1, abs_mul, abs_of_pos (Real.exp_pos _), ← div_div,
        show (m-2)*u + c = (m*u + c) - 2*u by ring, Real.exp_sub]
    rw [heq]
    have hn : Tendsto (fun u : ℝ => Real.exp ((m-2)*u + c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ c
        (tendsto_id.const_mul_atTop_of_neg (by linarith)))
    have hd : Tendsto (fun u : ℝ => |x^2 * Real.exp (-(2*u)) - 1|) atTop (𝓝 (|x^2 * 0 - 1|)) :=
      (((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (two_pos : (0:ℝ) < 2)))).const_mul
        (x^2)).sub tendsto_const_nhds).abs
    have h := hn.div hd (by norm_num)
    rw [zero_div] at h; exact h

/-- The residue identity behind the kernel of DLMF 12.12.3: shifting the line `Im w = 0` to
`Im w = π` across the pole `w = log x + iπ/2` of `CylinderContour.stieltjesKernel`. -/
theorem CylinderContour.kernel_shift {μ : ℂ} (hm0 : 0 < μ.re) (hm2 : μ.re < 2) {x : ℝ} (hx : 0 < x)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    exp (μ*π*I) * (∫ u : ℝ, CylinderContour.stieltjesKernel μ x (-σ) u) - ∫ u : ℝ,
        CylinderContour.stieltjesKernel μ x σ u =
      2*π * (I * exp (μ*((Real.log x:ℂ) + π/2*I)) * exp (-(x*σ:ℂ)) / (2*(x:ℂ)^2)) := by
  set p : ℂ := (Real.log x:ℂ) + π/2*I with hp
  set q : ℂ := -I*p with hq
  have hep : exp p = x*I := by
    rw [hp, Complex.exp_add, ← ofReal_exp, Real.exp_log hx, exp_pi_div_two_mul_I]
  have hIq : I*q = p := by rw [hq, ← mul_assoc, mul_neg, I_mul_I]; ring
  have hqre : q.re = π/2 := by simp [hq, hp]
  have hpim : p.im = π/2 := by simp [hp]
  have hpre : p.re = Real.log x := by simp [hp]
  set D : ℂ → ℂ := dslope exp p with hD
  set φ : ℂ → ℂ := fun s => exp (μ*(I*s)) * exp (I*σ*exp (I*s)) / (I * D (I*s) * (exp (I*s) + I*x))
    with hφ
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have key : ∀ s : ℂ, I*s ≠ p → φ s / (s - q) = CylinderContour.stieltjesKernel μ x σ (I*s) := by
    intro s hs
    have hsq : s - q ≠ 0 := fun h => hs (by rw [← hIq, sub_eq_zero.mp h])
    have hIs : I*s - p = I*(s - q) := by rw [mul_sub, hIq]
    simp only [hφ, hD, CylinderContour.stieltjesKernel]
    rw [dslope_of_ne _ hs, slope_def_field, hep, hIs, div_div]
    congr 1
    field_simp
    linear_combination (-(x:ℂ)^2) * I_sq
  have hDd : Differentiable ℂ D := fun z =>
    (((differentiableOn_dslope (Filter.univ_mem)).mpr differentiable_exp.differentiableOn) z
      (mem_univ z)).differentiableAt Filter.univ_mem
  -- nonvanishing of the denominator on the strip
  have hden : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ π → I * D (I*s) * (exp (I*s) + I*x) ≠ 0 := by
    intro s h0 hπ
    have hIsim : (I*s).im = s.re := by simp
    refine mul_ne_zero (mul_ne_zero I_ne_zero ?_) ?_
    · by_cases hs : I*s = p
      · rw [hs, hD, dslope_same, Complex.deriv_exp]; exact Complex.exp_ne_zero _
      · rw [hD, dslope_of_ne _ hs, slope_def_field]
        refine div_ne_zero (sub_ne_zero.mpr fun he => ?_) (sub_ne_zero.mpr hs)
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
        have him := congrArg Complex.im hn
        rw [hIsim] at him
        simp [hpim] at him
        have hπ0 := Real.pi_pos
        have hn0 : n = 0 := by
          have h1 : (n:ℝ) < 1 := by nlinarith
          have h2 : (-1:ℝ) < n := by nlinarith
          have : n < 1 := by exact_mod_cast h1
          have : -1 < n := by exact_mod_cast h2
          omega
        apply hs; rw [hn, hn0]; simp
    · intro h0'
      have he : exp (I*s) = -(I*x) := by linear_combination h0'
      have him := congrArg Complex.im he
      rw [Complex.exp_im, hIsim] at him
      simp at him
      have := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
      have := Real.exp_pos (-s.im)
      nlinarith
  have hφd : DifferentiableOn ℂ φ (re ⁻¹' Icc 0 π) := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [hφ]
    refine DifferentiableAt.div (by fun_prop) ?_ (hden s hs.1 hs.2)
    exact ((differentiableAt_const _).mul ((hDd _).comp s (by fun_prop))).mul (by fun_prop)
  -- value at the pole
  have hval : φ q = I * exp (μ*p) * exp (-(x*σ:ℂ)) / (2*(x:ℂ)^2) := by
    simp only [hφ, hIq, hD, dslope_same, Complex.deriv_exp, hep]
    rw [show I*σ*(x*I) = -(x*σ:ℂ) * (-(I*I)) by ring, I_mul_I]
    field_simp
    ring_nf
    rw [show I^4 = (I^2)^2 by ring, I_sq]; norm_num
  -- the two boundary lines
  have hl0 : ∀ y : ℝ, φ (((0:ℝ):ℂ) + y*I) / (((0:ℝ):ℂ) + y*I - q) =
      CylinderContour.stieltjesKernel μ x σ ((-y:ℝ):ℂ) := by
    intro y
    have hw : I*(((0:ℝ):ℂ) + y*I) = ((-y:ℝ):ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
    rw [key _ (by rw [hw]; intro h; have := congrArg Complex.im h; simp [hpim] at this;
                  linarith [Real.pi_pos]),
      hw]
  have hlπ : ∀ y : ℝ, φ ((π:ℂ) + y*I) / ((π:ℂ) + y*I - q) =
      exp (μ*π*I) * CylinderContour.stieltjesKernel μ x (-σ) ((-y:ℝ):ℂ) := by
    intro y
    have hw : I*((π:ℂ) + y*I) = ((-y:ℝ):ℂ) + π*I := by push_cast; ring_nf; rw [I_sq]; ring
    rw [key _ (by
      rw [hw]; intro h; have := congrArg Complex.im h; simp [hpim] at this; linarith [Real.pi_pos]),
      hw, CylinderContour.stieltjesKernel_shift]
  have hint := CylinderContour.integrable_stieltjesKernel_real hm0 hm2 hx σ
  have hint' := CylinderContour.integrable_stieltjesKernel_real hm0 hm2 hx (-σ)
  have hi₁ : Integrable fun y : ℝ => φ (((0:ℝ):ℂ) + y*I) / (((0:ℝ):ℂ) + y*I - q) := by
    rw [funext hl0]; exact hint.comp_neg
  have hi₂ : Integrable fun y : ℝ => φ ((π:ℂ) + y*I) / ((π:ℂ) + y*I - q) := by
    rw [funext hlπ]; exact hint'.comp_neg.const_mul _
  -- cross-sections
  have hx2 : ∀ T : ℝ, T ≠ -Real.log x → x^2 ≠ Real.exp (2*(-T)) := by
    intro T hT h
    rw [show x^2 = Real.exp (2*Real.log x) by
      rw [show 2*Real.log x = Real.log x + Real.log x by ring, Real.exp_add,
                                                           Real.exp_log hx]; ring] at h
    exact hT (by linarith [Real.exp_injective h])
  have hcross : ∀ T : ℝ, T ≠ -Real.log x →
      ‖∫ x' in (0:ℝ)..π, φ (x' + T*I) / (x' + T*I - q)‖ ≤
        Real.exp (μ.re*(-T) + |μ.im| * π) / |x^2 - Real.exp (2*(-T))| * |π - 0| := by
    intro T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x' hx' => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hx'
    have hw : I*((x':ℂ) + T*I) = ((-T:ℝ):ℂ) + x'*I := by push_cast; ring_nf; rw [I_sq]; ring
    have hne : I*((x':ℂ) + T*I) ≠ p := by
      rw [hw]; intro h; have := congrArg Complex.re h; simp [hpre] at this; exact hT (by linarith)
    rw [key _ hne, hw]
    have := CylinderContour.norm_stieltjesKernel_le μ x hσ (w := ((-T:ℝ):ℂ) + x'*I)
        (by simp; exact hx'.1.le)
      (by simp; exact hx'.2) (by simpa using hx2 T hT)
    simpa using this
  obtain ⟨hB1, hB2⟩ := CylinderContour.cross_bound_tendsto hm0 hm2 hx (|μ.im| * π)
  have htop : Tendsto (fun T : ℝ => ∫ x' in (0:ℝ)..π, φ (x' + T*I) / (x' + T*I - q))
      atTop (𝓝 0) := by
    have hl := (hB1.comp tendsto_neg_atTop_atBot).mul_const |π - 0|
    rw [zero_mul] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ne_atTop (-Real.log x)] with T hT using hcross T hT
  have hbot : Tendsto (fun T : ℝ => ∫ x' in (0:ℝ)..π, φ (x' + T*I) / (x' + T*I - q))
      atBot (𝓝 0) := by
    have hl := (hB2.comp tendsto_neg_atBot_atTop).mul_const |π - 0|
    rw [zero_mul] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ne_atBot (-Real.log x)] with T hT using hcross T hT
  have hB := Complex.BarnesResidue.vertical_shift (φ := φ) (c₁ := 0) (c₂ := π) (p := q)
    (by rw [hqre]; positivity) (by rw [hqre]; linarith [Real.pi_pos]) hφd hi₁ hi₂ htop hbot
  rw [integral_congr_ae (ae_of_all _ hlπ), integral_congr_ae (ae_of_all _ hl0), integral_const_mul,
    integral_neg_eq_self (fun u : ℝ => CylinderContour.stieltjesKernel μ x (-σ) u),
    integral_neg_eq_self (fun u : ℝ => CylinderContour.stieltjesKernel μ x σ u), hval] at hB
  exact hB

/-- The Stieltjes–Fourier kernel of DLMF 12.12.3: for `0 < re μ < 2`, `x > 0`, `σ ≥ 0`,
`∫₀^∞ t^{μ-1} cos(tσ + π/2 - πμ/2)/(x² + t²) dt = (π/2) x^{μ-2} e^{-xσ}`. -/
theorem CylinderContour.kernel {μ : ℂ} (hm0 : 0 < μ.re) (hm2 : μ.re < 2) {x : ℝ} (hx : 0 < x)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(μ-1) * cos (t*σ + (π/2 - π*μ/2)) / ((x:ℂ)^2 + (t:ℂ)^2))
      (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (t:ℂ)^(μ-1) * cos (t*σ + (π/2 - π*μ/2)) / ((x:ℂ)^2 + (t:ℂ)^2) =
      π/2 * (x:ℂ)^(μ-2) * exp (-(x*σ:ℂ)) := by
  have hA : ∀ s : ℝ, IntegrableOn (CylinderContour.stieltjesIntegrand μ x s) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), CylinderContour.stieltjesIntegrand μ x s t = ∫ u : ℝ,
          CylinderContour.stieltjesKernel μ x s u := fun s => by
    have hf : (fun u : ℝ => CylinderContour.stieltjesKernel μ x s u) = fun u => Real.exp u •
        CylinderContour.stieltjesIntegrand μ x s (Real.exp u) :=
      funext fun u => CylinderContour.stieltjesKernel_real μ x s u
    refine ⟨(integrable_comp_exp _).mp
        (hf ▸ CylinderContour.integrable_stieltjesKernel_real hm0 hm2 hx s), ?_⟩
    rw [hf, integral_comp_exp]
  obtain ⟨i1, v1⟩ := hA σ
  obtain ⟨i2, v2⟩ := hA (-σ)
  set c : ℂ := π/2 - π*μ/2
  have hfun : (fun t : ℝ => (t:ℂ)^(μ-1) * cos (t*σ + c) / ((x:ℂ)^2 + (t:ℂ)^2)) =
      fun t => (exp (c*I) * CylinderContour.stieltjesIntegrand μ x σ t + exp (-(c*I)) *
          CylinderContour.stieltjesIntegrand μ x (-σ) t) / 2 := by
    funext t
    simp only [CylinderContour.stieltjesIntegrand, Complex.cos]
    rw [show ((t:ℂ)*σ + c)*I = I*σ*t + c*I by ring, show -((t:ℂ)*σ + c)*I =
                                                I*((-σ:ℝ):ℂ)*t + -(c*I) by
      push_cast; ring, Complex.exp_add, Complex.exp_add]
    ring
  rw [hfun]
  refine ⟨((i1.const_mul _).add (i2.const_mul _)).div_const 2, ?_⟩
  rw [integral_div, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, v1, v2]
  have hs := CylinderContour.kernel_shift hm0 hm2 hx hσ
  generalize (∫ u : ℝ, CylinderContour.stieltjesKernel μ x σ u) = A at hs ⊢
  generalize (∫ u : ℝ, CylinderContour.stieltjesKernel μ x (-σ) u) = B at hs ⊢
  have e1 : exp (c*I) = I * exp (-(μ*π/2*I)) := by
    rw [show c*I = π/2*I + -(μ*π/2*I) by simp only [c]; ring, Complex.exp_add, exp_pi_div_two_mul_I]
  have e2 : exp (-(c*I)) = -(exp (c*I) * exp (μ*π*I)) := by
    rw [← Complex.exp_add, show -(c*I) = (c*I + μ*π*I) + -(π*I) by simp only [c]; ring,
      Complex.exp_add (c*I + μ*π*I), Complex.exp_neg, exp_pi_mul_I]; ring
  have e3 : exp (μ*((Real.log x:ℂ) + π/2*I)) = (x:ℂ)^μ * exp (μ*π/2*I) := by
    rw [CylinderContour.ofReal_cpow_eq_exp_log hx, ← Complex.exp_add]; ring_nf
  have e4 : (x:ℂ)^(μ-2) = (x:ℂ)^μ / (x:ℂ)^2 := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_two]
  have e5 : exp (-(μ*π/2*I)) * exp (μ*π/2*I) = 1 := by rw [← Complex.exp_add]; simp
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [e2, e1, e4]
  rw [e3] at hs
  rw [show (I * exp (-(μ*π/2*I)) * A + -(I * exp (-(μ*π/2*I)) * exp (μ*π*I)) * B) / 2 =
      -(I * exp (-(μ*π/2*I)) / 2) * (exp (μ*π*I) * B - A) by ring, hs]
  set P : ℂ := π * (x:ℂ)^μ * exp (-(x*σ:ℂ)) / (2*(x:ℂ)^2)
  linear_combination P * e5 + (-(P * exp (-(μ*π/2*I)) * exp (μ*π/2*I))) * I_sq

/-- Exponential decay of `e^{-t²/4} U(a,t)` on the real line, uniform for `‖-a-1/2‖ ≤ P`
(from the vertical-line representation 12.5.6 at `c = 1`). -/
theorem CylinderContour.U_decay (P : ℝ) : ∃ M : ℝ, ∀ a : ℂ, ‖-a-1/2‖ ≤ P → ∀ t : ℝ,
    ‖exp (-(t:ℂ)^2/4) * parabolicCylinderU a t‖ ≤ M * Real.exp (-t) := by
  have hs : (0:ℝ) < Real.sqrt (2*π) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(∫ y, CylinderContour.gaussMajorant 0 P 1 y) / Real.sqrt (2*π), fun a ha t => ?_⟩
  have hV := CylinderContour.vertical a t (c := 1) one_pos
  have hval : exp (-(t:ℂ)^2/4) * parabolicCylinderU a t =
      (∫ y : ℝ, exp (-(t:ℂ)*(((1:ℝ):ℂ)+y*I) + (((1:ℝ):ℂ)+y*I)^2/2) * (((1:ℝ):ℂ)+y*I)^(-a-1/2)) /
        Real.sqrt (2*π) := by
    rw [hV]; field_simp
  rw [hval, norm_div, norm_real, Real.norm_of_nonneg hs.le]
  rw [div_le_iff₀ hs, show (∫ y, CylinderContour.gaussMajorant 0 P 1 y) / Real.sqrt (2*π) *
      Real.exp (-t) *
      Real.sqrt (2*π)
    = ∫ y, Real.exp (-t) * CylinderContour.gaussMajorant 0 P 1 y by
      rw [integral_const_mul]; field_simp]
  refine norm_integral_le_of_norm_le ((CylinderContour.integrable_gaussMajorant 0 P 1).const_mul _)
    (Eventually.of_forall fun y => ?_)
  have hb := CylinderContour.vertical_le (z := 0) (p := -a-1/2) (Z := 0) (P := P)
      one_pos (by simp) ha y
  have he : exp (-(t:ℂ)*(((1:ℝ):ℂ)+y*I) + (((1:ℝ):ℂ)+y*I)^2/2) =
      exp (-(t:ℂ)) * exp (((-(t*y):ℝ):ℂ)*I) * exp (-0*(((1:ℝ):ℂ)+y*I) + (((1:ℝ):ℂ)+y*I)^2/2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
  rw [he, mul_assoc, norm_mul, norm_mul, ← ofReal_neg, ← ofReal_exp, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end DLMF.Confluent
