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

/-!
# Vertical and loop contours for the parabolic cylinder integrals

Gaussian majorants, the vertical and horizontal line integrals of `U(a,z)`
(DLMF 12.5.6–12.5.7), and the Hankel-loop integrand of DLMF 12.5.5 with Cauchy's theorem on
the logarithmic rectangle.

## Main definitions

* `CylinderContour.gaussMajorant`: a Gaussian majorant for `e^{-zt+t²/2} t^p` on vertical lines
  `t = c + iy`.
* `CylinderContour.loopIntegrand`, `CylinderContour.circleIntegral`, `CylinderContour.jump`: the
  Hankel-loop integrand in `w = log t`, the circle part of the loop and the jump of `t^{a-1/2}`
  across the negative axis.

## Main results

* `CylinderContour.vertical_le`, `CylinderContour.gauss_vertical`: the Gaussian majorant, locally
  uniform in `z` and `p`, and the shifted Gaussian integral `∫ e^{-wt+t²/2} dy = √(2π) e^{-w²/2}`.
* `CylinderContour.vertical`: DLMF 12.5.6 in integral form, for all parameters.
* `CylinderContour.horizontal_upper`, `CylinderContour.horizontal_lower`: the horizontal lines
  `t = x ± ic` of DLMF 12.5.7.
* `CylinderContour.circleIntegral_sub`: Cauchy's theorem on the logarithmic rectangle,
  `CylinderContour.circleIntegral r₂ - CylinderContour.circleIntegral r₁ = κ(a) ∫_{r₁}^{r₂}
  t^{a-1/2} e^{-t²/2-zt} dt`.

## Implementation notes

For `re a > -1/2`, Euler's integral `Γ(a+1/2) t^{-a-1/2} = ∫₀^∞ s^{a-1/2} e^{-ts} ds` (complex
scale, `integral_cpow_mul_cexp_neg_mul_Ioi`), Fubini and the Gaussian reduce the vertical
integral to DLMF 12.5.1 (`parabolicCylinderU_eq_integral`); holomorphy in `a`
(`CylinderContour.differentiable_vertical`) and the identity theorem give all `a`. The horizontal
lines are the vertical lines rotated by `±π/2`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Metric DLMF DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Confluent

/-- Growth of `e^{-zt+t²/2}` on the vertical line `t = c+iy`. -/
theorem CylinderContour.norm_exp_le (z : ℂ) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    ‖exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2)‖ ≤
      Real.exp (‖z‖*c + c^2/2 + ‖z‖*|y| - y^2/2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2).re = -(z.re*c) + z.im*y + (c^2 - y^2)/2 := by
    simp [sq]; ring
  rw [h1]
  have hr := abs_re_le_norm z
  have hi := abs_im_le_norm z
  have e1 : -(z.re*c) ≤ ‖z‖*c := by
    nlinarith [neg_abs_le z.re]
  have e2 : z.im*y ≤ ‖z‖*|y| := by
    calc z.im*y ≤ |z.im*y| := le_abs_self _
      _ = |z.im| * |y| := abs_mul _ _
      _ ≤ ‖z‖*|y| := by gcongr
  linarith

/-- Growth of `t^p` on the vertical line `t = c+iy`, `c > 0`. -/
theorem CylinderContour.norm_cpow_vertical_le (p : ℂ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖((c:ℂ)+y*I)^p‖ ≤ Real.exp (‖p‖*(|Real.log c| + π) + ‖p‖/c*|y|) := by
  set t : ℂ := (c:ℂ)+y*I
  have ht1 : c ≤ ‖t‖ := by
    have := re_le_norm t; simpa [t] using this
  have ht2 : ‖t‖ ≤ c + |y| := by
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_pos hc]
  have htp : 0 < ‖t‖ := lt_of_lt_of_le hc ht1
  refine (CylinderIntegrals.norm_cpow_le_exp_abs_im t p).trans ?_
  rw [Real.rpow_def_of_pos htp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl1 : Real.log c ≤ Real.log ‖t‖ := Real.log_le_log hc ht1
  have hl2 : Real.log ‖t‖ ≤ Real.log c + |y|/c := by
    have : Real.log ‖t‖ ≤ Real.log (c + |y|) := Real.log_le_log htp ht2
    have h2 : Real.log (c + |y|) = Real.log c + Real.log (1 + |y|/c) := by
      rw [← Real.log_mul hc.ne' (by positivity)]; congr 1; field_simp
    have h3 : Real.log (1 + |y|/c) ≤ |y|/c := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + |y|/c by positivity); linarith
    linarith
  have hab : |Real.log ‖t‖| ≤ |Real.log c| + |y|/c := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log c)]
    · linarith [le_abs_self (Real.log c)]
  have hre : Real.log ‖t‖ * p.re ≤ ‖p‖ * (|Real.log c| + |y|/c) := by
    calc Real.log ‖t‖ * p.re ≤ |Real.log ‖t‖ * p.re| := le_abs_self _
      _ = |Real.log ‖t‖| * |p.re| := abs_mul _ _
      _ ≤ (|Real.log c| + |y|/c) * ‖p‖ := by gcongr; exact abs_re_le_norm p
      _ = _ := by ring
  have him : π * |p.im| ≤ ‖p‖ * π := by
    rw [mul_comm]; gcongr; exact abs_im_le_norm p
  have : ‖p‖ * (|Real.log c| + |y|/c) = ‖p‖*|Real.log c| + ‖p‖/c*|y| := by ring
  nlinarith

/-- Dominating Gaussian for the vertical-line integrands. -/
@[expose]
noncomputable def CylinderContour.gaussMajorant (Z P c y : ℝ) : ℝ :=
  Real.exp (Z*c + c^2/2 + P*(|Real.log c| + π) + (Z + P/c)^2) * Real.exp (-(1/4) * y^2)

/-- The majorant `CylinderContour.gaussMajorant` is integrable. -/
theorem CylinderContour.integrable_gaussMajorant (Z P c : ℝ) : Integrable
    (CylinderContour.gaussMajorant Z P c) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _

/-- The vertical-line integrand is dominated by `CylinderContour.gaussMajorant`, uniformly for
`‖z‖ ≤ Z`, `‖p‖ ≤ P`. -/
theorem CylinderContour.vertical_le {z p : ℂ} {Z P c : ℝ} (hc : 0 < c) (hZ : ‖z‖ ≤ Z)
    (hP : ‖p‖ ≤ P) (y : ℝ) :
    ‖exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^p‖ ≤
        CylinderContour.gaussMajorant Z P c y := by
  rw [norm_mul]
  have h1 := CylinderContour.norm_exp_le z hc.le y
  have h2 := CylinderContour.norm_cpow_vertical_le p hc y
  refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [CylinderContour.gaussMajorant, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy := abs_nonneg y
  have hy2 : |y|^2 = y^2 := sq_abs y
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hP
  have hl : 0 ≤ |Real.log c| + π := by positivity
  have k1 : ‖z‖*c ≤ Z*c := by gcongr
  have k2 : ‖z‖*|y| ≤ Z*|y| := by gcongr
  have k3 : ‖p‖*(|Real.log c| + π) ≤ P*(|Real.log c| + π) := by gcongr
  have k4 : ‖p‖/c*|y| ≤ P/c*|y| := by gcongr
  nlinarith [sq_nonneg (Z + P/c - |y|/2)]

/-- The Gaussian on a vertical line: `∫ e^{-wt+t²/2} dy = √(2π) e^{-w²/2}`, `t = c+iy`. -/
theorem CylinderContour.gauss_vertical (w : ℂ) (c : ℝ) :
    ∫ y : ℝ, exp (-w*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) = (Real.sqrt (2*π) : ℂ) * exp (-w^2/2) := by
  have h : (fun y : ℝ => exp (-w*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2)) =
      fun y : ℝ => exp ((-1/2:ℂ) * y^2 + ((c - w)*I) * y + (c^2/2 - w*c)) := by
    funext y; congr 1; ring_nf; rw [I_sq]; ring
  rw [h, integral_cexp_quadratic (by norm_num) _ _]
  have e1 : (π / -(-1/2:ℂ)) ^ (1/2:ℂ) = (Real.sqrt (2*π) : ℂ) := by
    rw [show (π / -(-1/2:ℂ)) = ((2*π : ℝ) : ℂ) by push_cast; ring, Real.sqrt_eq_rpow,
      ofReal_cpow (by positivity)]
    norm_num
  rw [e1]; congr 2
  field_simp
  ring_nf; rw [I_sq]; ring

/-- Integrability of the Gaussian on a vertical line. -/
theorem CylinderContour.integrable_gauss_vertical (w : ℂ) (c : ℝ) :
    Integrable (fun y : ℝ => exp (-w*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2)) := by
  have h : (fun y : ℝ => exp (-w*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2)) =
      fun y : ℝ => exp ((-1/2:ℂ) * y^2 + ((c - w)*I) * y + (c^2/2 - w*c)) := by
    funext y; congr 1; ring_nf; rw [I_sq]; ring
  rw [h]; exact integrable_cexp_quadratic' (by norm_num) _ _

/-- Continuity of the vertical-line integrand in `y`. -/
theorem CylinderContour.continuous_vertical (z p : ℂ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun y : ℝ => exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^p) := by
  refine (by fun_prop : Continuous fun y : ℝ => exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2)).mul ?_
  exact (by fun_prop : Continuous fun y : ℝ => (c:ℂ)+y*I).cpow continuous_const fun y =>
    mem_slitPlane_iff.mpr (Or.inl (by simp [hc]))

/-- Integrability of the vertical-line integrand. -/
theorem CylinderContour.integrable_vertical (z p : ℂ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^p) :=
  (CylinderContour.integrable_gaussMajorant ‖z‖ ‖p‖ c).mono'
      (CylinderContour.continuous_vertical z p hc).aestronglyMeasurable
    (Eventually.of_forall fun y => CylinderContour.vertical_le hc le_rfl le_rfl y)

/-- DLMF 12.5.6 in integral form for `re a > -1/2` (Fubini against Euler's integral). -/
theorem CylinderContour.vertical_of_re {a : ℂ} (ha : -1/2 < a.re) (z : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2) =
      (Real.sqrt (2*π) : ℂ) * exp (-z^2/4) * parabolicCylinderU a z := by
  set T : ℝ → ℂ := fun y => (c:ℂ)+y*I with hT
  set E : ℝ → ℂ := fun y => exp (-z*T y + (T y)^2/2) with hE
  have hs : 0 < (a+1/2).re := by simp; linarith
  have hTre : ∀ y, 0 < (T y).re := fun y => by simp [hT, hc]
  have hEul : ∀ y, ∫ s in Ioi (0:ℝ), (s:ℂ)^(a-1/2) * exp (-(T y * s)) =
      Gamma (a+1/2) * (T y)^(-a-1/2) := fun y => by
    have := integral_cpow_mul_cexp_neg_mul_Ioi hs (hTre y)
    rw [show a + 1/2 - 1 = a - 1/2 by ring, show -(a+1/2) = -a-1/2 by ring] at this
    exact this
  set F : ℝ × ℝ → ℂ := fun q => E q.1 * ((q.2:ℂ)^(a-1/2) * exp (-(T q.1 * q.2))) with hF
  -- integrability on the product
  have hEn : ∀ y, ‖E y‖ ≤ CylinderContour.gaussMajorant ‖z‖ 0 c y := fun y => by
    have := CylinderContour.vertical_le (z := z) (p := 0) (P := 0) hc le_rfl (by simp) y
    simpa [hE, hT] using this
  have hSi : Integrable (fun s : ℝ => s^(a.re - 1/2) * Real.exp (-c*s))
      (volume.restrict (Ioi 0)) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a.re - 1/2) (b := c)
      (by linarith) one_pos hc
    simpa only [Real.rpow_one, IntegrableOn] using this
  have hprod : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    have hP := (CylinderContour.integrable_gaussMajorant ‖z‖ 0 c).mul_prod hSi
    refine hP.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hF, hE, hT]
      fun_prop
    · have hae := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := volume.restrict (Ioi (0:ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with q hq
      have hq : 0 < q.2 := hq
      rw [hF]; dsimp only
      have h1 : (-(T q.1 * (q.2:ℂ))).re = -c * q.2 := by simp [hT]
      have h2 : (a - 1/2).re = a.re - 1/2 := by simp
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_exp (-(T q.1 * (q.2:ℂ))),
        h1, h2]
      exact mul_le_mul_of_nonneg_right (hEn q.1) (by positivity)
  have hG0 : Gamma (a+1/2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hL : Gamma (a+1/2) * ∫ y : ℝ, E y * (T y)^(-a-1/2) = ∫ y : ℝ,
      ∫ s in Ioi (0:ℝ), F (y, s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF]
    rw [integral_const_mul, hEul]; ring
  have hR : ∀ s : ℝ, ∫ y : ℝ, F (y, s) =
      (s:ℂ)^(a-1/2) * ((Real.sqrt (2*π) : ℂ) * exp (-(z+s)^2/2)) := fun s => by
    rw [← CylinderContour.gauss_vertical (z+s) c, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, hE, hT]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [integral_integral_swap hprod] at hL
  simp_rw [hR] at hL
  have hU := parabolicCylinderU_eq_integral (show -1/2 < a.re from ha) z
  have hJ : ∫ s in Ioi (0:ℝ), (s:ℂ)^(a-1/2) * ((Real.sqrt (2*π) : ℂ) * exp (-(z+s)^2/2)) =
      (Real.sqrt (2*π) : ℂ) * exp (-z^2/2) *
        ∫ t in Ioi (0:ℝ), (t:ℂ)^(a-1/2) * exp (-(t:ℂ)^2/2 - z*t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [show (-(z+s)^2/2 : ℂ) = -z^2/2 + (-(s:ℂ)^2/2 - z*s) by ring, Complex.exp_add]; ring
  rw [hJ] at hL
  have hGa : Gamma (1/2+a) = Gamma (a+1/2) := by rw [add_comm]
  rw [hGa] at hU
  have he : exp (-z^2/2) = exp (-z^2/4) * exp (-z^2/4) := by rw [← Complex.exp_add]; ring_nf
  apply mul_left_cancel₀ hG0
  rw [hL, hU, he]
  generalize Gamma (a+1/2) = G at hG0 ⊢
  generalize (∫ t in Ioi (0:ℝ), (t:ℂ)^(a-1/2) * exp (-(t:ℂ)^2/2 - z*t)) = J
  field_simp

/-- The vertical-line integral is entire in the parameter. -/
theorem CylinderContour.differentiable_vertical (z : ℂ) {c : ℝ} (hc : 0 < c) :
    Differentiable ℂ (fun a : ℂ =>
      ∫ y : ℝ, exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2)) := by
  refine differentiableOn_univ.mp (differentiableOn_integral_of_locally_dominated isOpen_univ
    (fun a _ => (CylinderContour.continuous_vertical z (-a-1/2) hc).aestronglyMeasurable) ?_ ?_)
  · refine Eventually.of_forall fun y a _ => ?_
    have hT0 : ((c:ℂ)+y*I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact ((differentiableAt_const _).mul
      ((differentiableAt_id.neg.sub_const _).const_cpow (Or.inl hT0))).differentiableWithinAt
  · intro a0 _
    refine ⟨ball a0 1, ball_mem_nhds _ one_pos, CylinderContour.gaussMajorant ‖z‖ (‖a0‖+3/2) c,
      CylinderContour.integrable_gaussMajorant _ _ _, Eventually.of_forall fun y a ha => ?_⟩
    refine CylinderContour.vertical_le hc le_rfl ?_ y
    rw [mem_ball, dist_eq_norm] at ha
    calc ‖-a-1/2‖ ≤ ‖a‖ + ‖(1/2:ℂ)‖ := by
          rw [show -a-1/2 = -(a + 1/2) by ring, norm_neg]; exact norm_add_le _ _
      _ ≤ (‖a0‖ + 1) + 1/2 := by
          gcongr
          · have := norm_le_norm_add_norm_sub' a a0
            linarith [norm_sub_rev a a0]
          · simp
      _ = ‖a0‖+3/2 := by ring

/-- DLMF 12.5.6 in integral form, all parameters. -/
theorem CylinderContour.vertical (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2) =
      (Real.sqrt (2*π) : ℂ) * exp (-z^2/4) * parabolicCylinderU a z := by
  have hf := CylinderContour.differentiable_vertical z hc
  have hg : Differentiable ℂ
      (fun a : ℂ => (Real.sqrt (2*π) : ℂ) * exp (-z^2/4) * parabolicCylinderU a z) :=
    (differentiable_parabolicCylinderU_order z).const_mul _
  have heq : (fun a : ℂ =>
      ∫ y : ℝ, exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2)) =ᶠ[𝓝 (1:ℂ)]
      (fun a : ℂ => (Real.sqrt (2*π) : ℂ) * exp (-z^2/4) * parabolicCylinderU a z) := by
    have hopen : IsOpen {b : ℂ | -1/2 < b.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show -1/2 < (1:ℂ).re by norm_num)] with b hb
    exact CylinderContour.vertical_of_re hb z hc
  have hf' : AnalyticOnNhd ℂ (fun a : ℂ =>
      ∫ y : ℝ, exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2)) univ :=
    fun x _ => hf.analyticAt x
  exact hf'.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hg.analyticAt x) isPreconnected_univ
    (mem_univ 1) heq (mem_univ a)

/-- `(± i s)^w = s^w e^{± iπw/2}` for `re s > 0`. -/
theorem CylinderContour.I_mul_cpow {s : ℂ} (hs : 0 < s.re) (w : ℂ) :
    (I*s)^w = s^w * exp (π/2*I*w) ∧ (-I*s)^w = s^w * exp (-(π/2)*I*w) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hz : |arg s| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  obtain ⟨h1, h2⟩ := abs_lt.mp hz
  have ha1 : arg (I*s) = arg s + π/2 := by
    rw [arg_mul I_ne_zero hs0 (by rw [arg_I]; constructor <;> linarith), arg_I]; ring
  have ha2 : arg (-I*s) = arg s - π/2 := by
    rw [arg_mul (neg_ne_zero.mpr I_ne_zero) hs0 (by rw [arg_neg_I]; constructor <;> linarith),
      arg_neg_I]; ring
  have hl1 : log (I*s) = log s + π/2*I := by
    apply Complex.ext
    · simp [log_re]
    · rw [log_im, ha1, add_im, log_im]; simp
  have hl2 : log (-I*s) = log s - π/2*I := by
    apply Complex.ext
    · simp [log_re]
    · rw [log_im, ha2, sub_im, log_im]; simp
  constructor
  · rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hs0), cpow_def_of_ne_zero hs0, hl1,
      ← Complex.exp_add]; congr 1; ring
  · rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hs0),
      cpow_def_of_ne_zero hs0, hl2, ← Complex.exp_add]; congr 1; ring

/-- The horizontal line above the axis, for DLMF 12.5.7. -/
theorem CylinderContour.horizontal_upper (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => exp (z*((x:ℂ)+c*I) - ((x:ℂ)+c*I)^2/2) * ((x:ℂ)+c*I)^(a-1/2)) ∧
    ∫ x : ℝ, exp (z*((x:ℂ)+c*I) - ((x:ℂ)+c*I)^2/2) * ((x:ℂ)+c*I)^(a-1/2) =
      exp (I*π*(a/2-1/4)) *
          ((Real.sqrt (2*π) : ℂ) * exp (z^2/4) * parabolicCylinderU (-a) (-I*z)) := by
  set G : ℝ → ℂ := fun y => exp (-(-I*z)*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(a-1/2)
  have hfun : (fun x : ℝ => exp (z*((x:ℂ)+c*I) - ((x:ℂ)+c*I)^2/2) * ((x:ℂ)+c*I)^(a-1/2)) =
      fun x => exp (I*π*(a/2-1/4)) * G (-x) := by
    funext x
    have hs : 0 < ((c:ℂ) + ((-x:ℝ):ℂ)*I).re := by simp [hc]
    have ht : (x:ℂ)+c*I = I*((c:ℂ) + ((-x:ℝ):ℂ)*I) := by push_cast; ring_nf; rw [I_sq]; ring
    rw [ht, (CylinderContour.I_mul_cpow hs _).1]
    simp only [G]
    rw [show exp (z*(I*((c:ℂ) + ((-x:ℝ):ℂ)*I)) - (I*((c:ℂ) + ((-x:ℝ):ℂ)*I))^2/2) =
      exp (-(-I*z)*((c:ℂ)+((-x:ℝ):ℂ)*I) + ((c:ℂ)+((-x:ℝ):ℂ)*I)^2/2) by
        congr 1; linear_combination (-((c:ℂ)+((-x:ℝ):ℂ)*I)^2/2) * I_sq,
      show exp (π/2*I*(a-1/2)) = exp (I*π*(a/2-1/4)) by congr 1; ring]
    ring
  have hG : Integrable G := CylinderContour.integrable_vertical (-I*z) _ hc
  have hV := CylinderContour.vertical (-a) (-I*z) hc
  rw [show (-I*z)^2 = -z^2 by rw [mul_pow, neg_sq, I_sq]; ring] at hV
  simp only [neg_neg] at hV
  rw [hfun]
  refine ⟨hG.comp_neg.const_mul _, ?_⟩
  rw [integral_const_mul, integral_neg_eq_self (fun y => G y)]
  simp only [G]; rw [hV]

/-- The horizontal line below the axis, for DLMF 12.5.7. -/
theorem CylinderContour.horizontal_lower (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => exp (z*((x:ℂ)-c*I) - ((x:ℂ)-c*I)^2/2) * ((x:ℂ)-c*I)^(a-1/2)) ∧
    ∫ x : ℝ, exp (z*((x:ℂ)-c*I) - ((x:ℂ)-c*I)^2/2) * ((x:ℂ)-c*I)^(a-1/2) =
      exp (-I*π*(a/2-1/4)) *
          ((Real.sqrt (2*π) : ℂ) * exp (z^2/4) * parabolicCylinderU (-a) (I*z)) := by
  set G : ℝ → ℂ := fun y => exp (-(I*z)*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(a-1/2)
  have hfun : (fun x : ℝ => exp (z*((x:ℂ)-c*I) - ((x:ℂ)-c*I)^2/2) * ((x:ℂ)-c*I)^(a-1/2)) =
      fun x => exp (-I*π*(a/2-1/4)) * G x := by
    funext x
    have hs : 0 < ((c:ℂ) + (x:ℂ)*I).re := by simp [hc]
    have ht : (x:ℂ)-c*I = -I*((c:ℂ) + (x:ℂ)*I) := by ring_nf; rw [I_sq]; ring
    rw [ht, (CylinderContour.I_mul_cpow hs _).2]
    simp only [G]
    rw [show exp (z*(-I*((c:ℂ) + (x:ℂ)*I)) - (-I*((c:ℂ) + (x:ℂ)*I))^2/2) =
      exp (-(I*z)*((c:ℂ)+(x:ℂ)*I) + ((c:ℂ)+(x:ℂ)*I)^2/2) by
        congr 1; linear_combination (-((c:ℂ)+(x:ℂ)*I)^2/2) * I_sq,
      show exp (-(π/2)*I*(a-1/2)) = exp (-I*π*(a/2-1/4)) by congr 1; ring]
    ring
  have hG : Integrable G := CylinderContour.integrable_vertical (I*z) _ hc
  have hV := CylinderContour.vertical (-a) (I*z) hc
  rw [show (I*z)^2 = -z^2 by rw [mul_pow, I_sq]; ring] at hV
  simp only [neg_neg] at hV
  rw [hfun]
  refine ⟨hG.const_mul _, ?_⟩
  rw [integral_const_mul]
  simp only [G]; rw [hV]

/-- The Hankel-loop integrand in the logarithmic variable `w = log t`:
`F(w) = exp(z e^w - e^{2w}/2 + (a+1/2) w)`, entire in `w` and in `a`. -/
@[expose]
noncomputable def CylinderContour.loopIntegrand (a z w : ℂ) : ℂ :=
    exp (z * exp w - exp w ^ 2 / 2 + (a + 1/2) * w)

/-- The Laplace integrand `t^{a-1/2} e^{-t²/2-zt}` of DLMF 12.5.1. -/
@[expose]
noncomputable def CylinderContour.laplaceIntegrand (a z : ℂ) (t : ℝ) : ℂ := (t:ℂ)^(a-1/2) *
    exp (-(t:ℂ)^2/2 - z*t)

/-- The circle part of the Hankel loop, as an integral of `F` over `log r + iθ`, `|θ| ≤ π`. -/
@[expose]
noncomputable def CylinderContour.circleIntegral (a z : ℂ) (r : ℝ) : ℂ :=
  ∫ θ in -π..π, I * CylinderContour.loopIntegrand a z (Real.log r + θ*I)

/-- The jump `e^{-iπ(a-1/2)} - e^{iπ(a-1/2)}` of `t^{a-1/2}` across the negative axis. -/
@[expose]
noncomputable def CylinderContour.jump (a : ℂ) : ℂ := exp (-(a-1/2)*π*I) - exp ((a-1/2)*π*I)

/-- `F` is entire. -/
theorem CylinderContour.differentiable_loopIntegrand (a z : ℂ) : Differentiable ℂ
    (CylinderContour.loopIntegrand a z) := by
  unfold CylinderContour.loopIntegrand; fun_prop

/-- `(t : ℂ)^w = exp (w log t)` for `t > 0`. -/
theorem CylinderContour.ofReal_cpow_eq_exp_log {t : ℝ} (ht : 0 < t) (w : ℂ) : (t:ℂ)^w =
    exp (w * Real.log t) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le, mul_comm]

/-- `F` on the two edges `x ± iπ` of the logarithmic strip. -/
theorem CylinderContour.loopIntegrand_edge (a z : ℂ) (x : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    CylinderContour.loopIntegrand a z (x + (s*π:ℝ)*I) = -exp (s*(a-1/2)*π*I) *
        (Real.exp x * CylinderContour.laplaceIntegrand a z (Real.exp x)) := by
  have he : exp (((s*π:ℝ):ℂ)*I) = -1 := by
    rcases hs with rfl | rfl
    · simp [exp_pi_mul_I]
    · push_cast; rw [show (-1*(π:ℂ))*I = -(π*I) by ring, Complex.exp_neg, exp_pi_mul_I]; norm_num
  unfold CylinderContour.loopIntegrand CylinderContour.laplaceIntegrand
  rw [CylinderContour.ofReal_cpow_eq_exp_log (Real.exp_pos x), Real.log_exp, Complex.exp_add (x:ℂ),
      he, ofReal_exp]
  have h2 : (-(exp (x:ℂ)))^2 = exp (x:ℂ)^2 := by ring
  rw [mul_neg_one, h2]
  rw [show (exp (x:ℂ):ℂ) = exp (x:ℂ) from rfl]
  rw [show -exp (↑s*(a-1/2)*↑π*I) *
      (exp (x:ℂ) * (exp ((a-1/2)*x) * exp (-exp (x:ℂ)^2/2 - z*exp x))) =
      -exp (↑s*(a-1/2)*↑π*I) * exp (x + (a-1/2)*x + (-exp (x:ℂ)^2/2 - z*exp x)) by
    rw [Complex.exp_add, Complex.exp_add]; ring]
  rw [show -exp (↑s*(a-1/2)*↑π*I) = exp (↑s*(a-1/2)*↑π*I) * exp (((s*π:ℝ):ℂ)*I) by rw [he]; ring,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `CylinderContour.laplaceIntegrand` is continuous on the open half-line. -/
theorem CylinderContour.continuousOn_laplaceIntegrand (a z : ℂ) : ContinuousOn
    (CylinderContour.laplaceIntegrand a z) (Ioi 0) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  unfold CylinderContour.laplaceIntegrand
  refine ContinuousAt.mul ?_ (by fun_prop)
  exact (continuous_ofReal.continuousAt).cpow continuousAt_const
    (ofReal_mem_slitPlane.mpr ht)

/-- Cauchy's theorem on the logarithmic rectangle: the circle parts at two radii differ by
the jump across the cut. -/
theorem CylinderContour.circleIntegral_sub (a z : ℂ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    CylinderContour.circleIntegral a z r₂ - CylinderContour.circleIntegral a z r₁ =
        CylinderContour.jump a * ∫ t in r₁..r₂, CylinderContour.laplaceIntegrand a z t := by
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (CylinderContour.loopIntegrand a z)
    ⟨Real.log r₁, -π⟩ ⟨Real.log r₂, π⟩
        (CylinderContour.differentiable_loopIntegrand a z).differentiableOn
  simp only at hR
  have ep : ∀ x : ℝ, CylinderContour.loopIntegrand a z (x + π*I) =
      -exp ((a-1/2)*π*I) *
          (Real.exp x * CylinderContour.laplaceIntegrand a z (Real.exp x)) := fun x => by
    have := CylinderContour.loopIntegrand_edge a z x 1 (Or.inl rfl); simpa using this
  have em : ∀ x : ℝ, CylinderContour.loopIntegrand a z (x + ((-π:ℝ):ℂ)*I) =
      -exp (-(a-1/2)*π*I) *
          (Real.exp x * CylinderContour.laplaceIntegrand a z (Real.exp x)) := fun x => by
    have := CylinderContour.loopIntegrand_edge a z x (-1) (Or.inr rfl); simpa using this
  have hsub : ∫ x in Real.log r₁..Real.log r₂,
      ((Real.exp x:ℂ) * CylinderContour.laplaceIntegrand a z (Real.exp x)) =
      ∫ t in r₁..r₂, CylinderContour.laplaceIntegrand a z t := by
    have := intervalIntegral.integral_deriv_smul_comp' (a := Real.log r₁) (b := Real.log r₂)
      (f := Real.exp) (f' := Real.exp) (g := CylinderContour.laplaceIntegrand a z)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
      ((CylinderContour.continuousOn_laplaceIntegrand a z).mono (by
        rintro _ ⟨x, _, rfl⟩; exact Real.exp_pos x))
    rw [Real.exp_log h₁, Real.exp_log h₂] at this
    rw [← this]
    simp only [Function.comp, Complex.real_smul]
  simp_rw [em, ep] at hR
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsub] at hR
  unfold CylinderContour.circleIntegral CylinderContour.jump
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul] at hR
  linear_combination hR

/-- The Hankel loop of DLMF 12.5.5 (the body of `parabolicCylinderNegativeLoop`) in terms of the
jump and the
circle part. -/
theorem CylinderContour.loop_eq (a z : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t-π*I))) +
      (∫ θ : ℝ in -π..π, let t := r*exp (I*θ); exp (z*t-t^2/2)*exp ((a-1/2)*(Real.log r+I*θ))*I*t) -
      (∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t+π*I))) =
    CylinderContour.jump a * (∫ t in r..R, CylinderContour.laplaceIntegrand a z t) +
        CylinderContour.circleIntegral a z r := by
  have hpos : ∀ t ∈ uIcc r R, 0 < t := fun t ht => by
    rcases le_total r R with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_lt_of_le hr ht.1
    · rw [uIcc_of_ge h] at ht; exact lt_of_lt_of_le hR ht.1
  have h1 : ∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t-π*I)) =
      ∫ t : ℝ in r..R, exp (-(a-1/2)*π*I) * CylinderContour.laplaceIntegrand a z t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [CylinderContour.laplaceIntegrand]
    rw [CylinderContour.ofReal_cpow_eq_exp_log (hpos t ht), ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
    congr 1; ring
  have h3 : ∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t+π*I)) =
      ∫ t : ℝ in r..R, exp ((a-1/2)*π*I) * CylinderContour.laplaceIntegrand a z t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [CylinderContour.laplaceIntegrand]
    rw [CylinderContour.ofReal_cpow_eq_exp_log (hpos t ht), ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
    congr 1; ring
  have h2 : (∫ θ : ℝ in -π..π, let t := r*exp (I*θ);
      exp (z*t-t^2/2)*exp ((a-1/2)*(Real.log r+I*θ))*I*t) =
      CylinderContour.circleIntegral a z r := by
    unfold CylinderContour.circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hexp : exp ((Real.log r:ℂ) + θ*I) = r*exp (I*θ) := by
      rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hr, mul_comm (θ:ℂ) I]
    simp only [CylinderContour.loopIntegrand, hexp]
    rw [show (r:ℂ)*exp (I*θ) = exp ((Real.log r:ℂ) + θ*I) from hexp.symm, ← Complex.exp_add]
    rw [show (I:ℂ) * exp (z * exp (↑(Real.log r) + ↑θ * I) - exp (↑(Real.log r) + ↑θ * I) ^ 2 / 2 +
        (a + 1 / 2) * (↑(Real.log r) + ↑θ * I)) = I * (exp (z * exp (↑(Real.log r) + ↑θ * I) -
        exp (↑(Real.log r) + ↑θ * I) ^ 2 / 2 + (a - 1 / 2) * (↑(Real.log r) + I * ↑θ)) *
        exp (↑(Real.log r) + ↑θ * I)) by
      rw [← Complex.exp_add]; congr 2; ring]
    ring
  rw [h1, h2, h3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold CylinderContour.jump; ring

/-- Growth of `F`. -/
theorem CylinderContour.norm_loopIntegrand_le (a z w : ℂ) :
    ‖CylinderContour.loopIntegrand a z w‖ ≤
        Real.exp (‖z‖*‖exp w‖ + ‖exp w‖^2/2 + ((a+1/2)*w).re) := by
  unfold CylinderContour.loopIntegrand
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [add_re, sub_re]
  have h1 : (z * exp w).re ≤ ‖z‖*‖exp w‖ := (re_le_norm _).trans (norm_mul _ _).le
  have h2 : -((exp w ^ 2 / 2).re) ≤ ‖exp w‖^2/2 := by
    rw [Complex.div_ofNat_re]
    have := neg_le_abs (exp w ^ 2).re
    have h' := abs_re_le_norm (exp w ^ 2)
    rw [norm_pow] at h'
    linarith
  linarith

/-- The circle part on the circle of radius `ρ`. -/
theorem CylinderContour.norm_loopIntegrand_circle_le (a z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    (hθ : |θ| ≤ π) :
    ‖CylinderContour.loopIntegrand a z (Real.log ρ + θ*I)‖ ≤
      Real.exp (‖z‖*ρ + ρ^2/2 + |a.im| * π) * ρ^(a.re + 1/2) := by
  refine (CylinderContour.norm_loopIntegrand_le a z _).trans ?_
  have he : ‖exp ((Real.log ρ:ℂ) + θ*I)‖ = ρ := by
    rw [Complex.norm_exp]; simp [Real.exp_log hρ]
  rw [he, Real.rpow_def_of_pos hρ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : ((a+1/2)*((Real.log ρ:ℂ) + θ*I)).re = (a.re+1/2)*Real.log ρ - a.im*θ := by
    simp
  rw [hre]
  have : -(a.im*θ) ≤ |a.im| * π := by
    calc -(a.im*θ) ≤ |a.im*θ| := neg_le_abs _
      _ = |a.im| * |θ| := abs_mul _ _
      _ ≤ |a.im| * π := by gcongr
  nlinarith

/-- The circle part tends to zero as the radius shrinks, for `re a > -1/2`. -/
theorem CylinderContour.circleIntegral_tendsto_zero {a : ℂ} (ha : -1/2 < a.re) (z : ℂ) :
    Tendsto (CylinderContour.circleIntegral a z) (𝓝[>] 0) (𝓝 0) := by
  set s : ℝ := a.re + 1/2
  have hs : 0 < s := by simp only [s]; linarith
  set M : ℝ := Real.exp (‖z‖ + 1/2 + |a.im| * π) * (2*π)
  have hlim : Tendsto (fun ρ : ℝ => M * ρ^s) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto).const_mul M
    rw [Real.zero_rpow hs.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  unfold CylinderContour.circleIntegral
  have hb : ∀ θ ∈ uIoc (-π) π, ‖I * CylinderContour.loopIntegrand a z (Real.log ρ + θ*I)‖ ≤
      Real.exp (‖z‖ + 1/2 + |a.im| * π) * ρ^s := by
    intro θ hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ' : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    rw [norm_mul, norm_I, one_mul]
    refine (CylinderContour.norm_loopIntegrand_circle_le a z hρ0 hθ').trans ?_
    gcongr
    · nlinarith [norm_nonneg z]
    · nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [show π - -π = 2*π by ring, abs_of_pos (by linarith [Real.pi_pos] : (0:ℝ) < 2*π)]
  simp only [M]; ring

/-- For `re a > -1/2` the loop collapses onto the two sides of the cut. -/
theorem CylinderContour.loop_limit_of_re {a : ℂ} (ha : -1/2 < a.re) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    CylinderContour.jump a * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
        CylinderContour.circleIntegral a z r =
      CylinderContour.jump a * ∫ t in Ioi (0:ℝ), CylinderContour.laplaceIntegrand a z t := by
  have hg0 : IntegrableOn (CylinderContour.laplaceIntegrand a z) (Ioi 0) :=
    integrableOn_parabolicCylinderIntegrand (c := a - 1/2) (by simp; linarith) z
  set J := ∫ t in Ioi (0:ℝ), CylinderContour.laplaceIntegrand a z t with hJ
  set κ := CylinderContour.jump a
  have hEq : ∀ ρ ∈ Ioo (0:ℝ) r, κ * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r =
      κ * (J - ∫ t in (0:ℝ)..ρ, CylinderContour.laplaceIntegrand a z t) +
          CylinderContour.circleIntegral a z ρ := by
    intro ρ hρ
    have h1 := CylinderContour.circleIntegral_sub a z hρ.1 hr
    have h2 := intervalIntegral.integral_interval_add_Ioi (hg0.mono_set (Ioi_subset_Ioi hρ.1.le))
      (hg0.mono_set (Ioi_subset_Ioi hr.le))
    have h3 := intervalIntegral.integral_interval_add_Ioi hg0
      (hg0.mono_set (Ioi_subset_Ioi hρ.1.le))
    rw [← hJ] at h3
    linear_combination h1 + κ * h2 + κ * h3
  have hint : IntegrableOn (CylinderContour.laplaceIntegrand a z) (uIcc 0 r) := by
    rw [uIcc_of_le hr.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg0.mono_set Ioc_subset_Ioi_self
  have hprim : Tendsto (fun ρ => ∫ t in (0:ℝ)..ρ, CylinderContour.laplaceIntegrand a z t)
      (𝓝[>] 0) (𝓝 0) := by
    have hc := (intervalIntegral.continuousOn_primitive_interval hint (0:ℝ) left_mem_uIcc).tendsto
    rw [intervalIntegral.integral_same] at hc
    refine hc.mono_left (nhdsWithin_le_of_mem ?_)
    rw [uIcc_of_le hr.le]; exact Icc_mem_nhdsGT hr
  have hT : Tendsto (fun ρ => κ * (J - ∫ t in (0:ℝ)..ρ, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z ρ)
      (𝓝[>] 0) (𝓝 (κ * J)) := by
    have := ((tendsto_const_nhds (x := J)).sub hprim).const_mul κ |>.add
        (CylinderContour.circleIntegral_tendsto_zero ha z)
    simpa using this
  have hev : (fun _ : ℝ => κ * (∫ t in Ioi r, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r) =ᶠ[𝓝[>] 0]
      (fun ρ => κ * (J - ∫ t in (0:ℝ)..ρ, CylinderContour.laplaceIntegrand a z t) +
          CylinderContour.circleIntegral a z ρ) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ using hEq ρ hρ
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hT

end DLMF.Confluent
