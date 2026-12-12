/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.Core.Basic
import DLMF.ParabolicCylinder.Integrals.Representations
import DLMF.ParabolicCylinder.ContourTools
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.EquationAndIntegrals
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy

/-!
# Integral products of parabolic cylinder functions

The integrals of DLMF 12.12.1–12.12.3 follow from the Weber equation, oscillatory
representations and Gaussian majorants. Parameter restrictions in each identity
ensure convergence with the principal normalization of `U` and `V`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent
/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp
(-t^2/4)*(t:ℂ)^(μ-1)*parabolicCylinderU a t) 0 (Real.sqrt π*2^(-(μ+a+1/2)/2)*Gamma μ/Gamma
((μ+a+3/2)/2))`. -/
@[dlmf 12.12.E1]
theorem hasIntegralAtTop_exp_mul_cpow_mul_parabolicCylinderU {μ : ℂ} (hμ : 0 < μ.re) (a : ℂ) :
    HasIntegralAtTop (fun t : ℝ => exp (-t^2/4)*(t:ℂ)^(μ-1)*parabolicCylinderU a t) 0
        (Real.sqrt π*2^(-(μ+a+1/2)/2)*Gamma μ/Gamma ((μ+a+3/2)/2)) := by
  obtain ⟨hI, hV⟩ := laplace_kummerU_gauss (a := a/2+1/4) (b := μ/2) (c := 1/2) (z := 1)
    (by simp; linarith) (by simp; linarith) (by simp)
  obtain ⟨hI2, hV2⟩ := CylinderIntegrals.sq_half_subst hI
  set C : ℂ := (2:ℂ)^(-(1/4)-a/2) * (2:ℂ)^(μ/2-1)
  have heq : EqOn (fun t : ℝ => C * ((t:ℂ) * tricomiLaplaceKernel (a/2+1/4) (μ/2) (1/2) 1 (t^2/2)))
      (fun t : ℝ => exp (-t^2/4)*(t:ℂ)^(μ-1)*parabolicCylinderU a t) (Ioi 0) :=
    fun t ht => (CylinderIntegrals.integrand_exp_neg_sq_div_four_eq μ a ht).symm
  have H := IntegrableOn.congr_fun (hI2.const_mul C) heq measurableSet_Ioi
  have T := hasIntegralAtTop_of_integrableOn H
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hV2, hV, sub_self,
    CylinderIntegrals.regularizedGaussHypergeometric_zero] at T
  have hd := Complex.Gamma_mul_Gamma_add_half (μ/2)
  rw [show 2*(μ/2) = μ by ring] at hd
  have h2 : C * (2:ℂ)^(1-μ) = (2:ℂ)^(-(μ+a+1/2)/2) := by
    simp only [C]
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]; ring_nf
  have hval : C * (Gamma (μ / 2) * Gamma (μ / 2 + 1 / 2) *
      (Gamma (a / 2 + 1 / 4 + μ / 2 - 1 / 2 + 1))⁻¹) =
      Real.sqrt π*2^(-(μ+a+1/2)/2)*Gamma μ/Gamma ((μ+a+3/2)/2) := by
    rw [hd, show a/2+1/4 + μ/2 - 1/2 + 1 = (μ+a+3/2)/2 by ring]
    generalize Gamma ((μ+a+3/2)/2) = G
    linear_combination (Real.sqrt π * Gamma μ / G) * h2
  rw [show μ/2 - 1/2 + 1 = μ/2 + 1/2 by ring] at T
  rw [hval] at T
  exact T

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp
(-3*t^2/4)*(t:ℂ)^(-a-3/2)*parabolicCylinderU a t) 0 (2^(1/4+a/2)*Gamma (-a-1/2)*cos
((a/4+1/8)*π))`. -/
@[dlmf 12.12.E2]
theorem hasIntegralAtTop_exp_three_mul_cpow_mul_parabolicCylinderU {a : ℂ} (ha : a.re < -1/2) :
    HasIntegralAtTop (fun t : ℝ => exp (-3*t^2/4)*(t:ℂ)^(-a-3/2)*parabolicCylinderU a t) 0
        (2^(1/4+a/2)*Gamma (-a-1/2)*cos ((a/4+1/8)*π)) := by
  set μ : ℂ := -a-1/2 with hμ
  have hb : 0 < (μ/2).re := by simp [hμ]; linarith
  have hab : a/2+1/4 = -(μ/2) := by rw [hμ]; ring
  have hI := (laplace_kummerU_gauss (a := a/2+1/4) (b := μ/2) (c := 1/2) (z := 2) hb
    (by simp [hμ]; linarith) (by simp)).1
  obtain ⟨hI2, hV2⟩ := CylinderIntegrals.sq_half_subst hI
  set C : ℂ := (2:ℂ)^(-(1/4)-a/2) * (2:ℂ)^(μ/2-1)
  have heq : EqOn (fun t : ℝ => C * ((t:ℂ) * tricomiLaplaceKernel (a/2+1/4) (μ/2) (1/2) 2 (t^2/2)))
      (fun t : ℝ => exp (-3*t^2/4)*(t:ℂ)^(-a-3/2)*parabolicCylinderU a t) (Ioi 0) := fun t ht => by
    rw [show -a-3/2 = μ - 1 by rw [hμ]; ring]
    exact (CylinderIntegrals.integrand_exp_neg_three_sq_div_four_eq μ a ht).symm
  have H := IntegrableOn.congr_fun (hI2.const_mul C) heq measurableSet_Ioi
  have T := hasIntegralAtTop_of_integrableOn H
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hV2, hab,
    CylinderIntegrals.laplace_two hb] at T
  have hd := Complex.Gamma_mul_Gamma_add_half (μ/2)
  rw [show 2*(μ/2) = μ by ring] at hd
  have h2 : C * (2:ℂ)^(1-μ) * (2:ℂ)^(-(μ/2)) = (2:ℂ)^(1/4+a/2) := by
    simp only [C]
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero, hμ]
    ring_nf
  have hc : cos (μ/2*π/2) = cos ((a/4+1/8)*π) := by
    rw [← Complex.cos_neg, hμ]; ring_nf
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hval : C * (Gamma (μ/2) * Gamma (μ/2 + 1/2) * (2:ℂ)^(-(μ/2)) * cos (μ/2*π/2) / Real.sqrt π) =
      2^(1/4+a/2)*Gamma (-a-1/2)*cos ((a/4+1/8)*π) := by
    rw [hd, hc, ← hμ]
    calc C * (Gamma μ * (2:ℂ)^(1-μ) * Real.sqrt π * (2:ℂ)^(-(μ/2)) * cos ((a/4+1/8)*π) / Real.sqrt
        π)
        = (C * (2:ℂ)^(1-μ) * (2:ℂ)^(-(μ/2))) * Gamma μ * cos ((a/4+1/8)*π) *
            ((Real.sqrt π : ℂ) / Real.sqrt π) := by ring
      _ = _ := by rw [h2, div_self hs]; ring
  rw [hval] at T
  exact T

/-- `‖cos w‖ ≤ e^{|Im w|}`. -/
theorem CylinderContour.norm_cos_le (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖exp (w*I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp; linarith [neg_abs_le w.im]
  have h2 : ‖exp (-w*I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp; linarith [le_abs_self w.im]
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by simp]
  have := norm_add_le (exp (w*I)) (exp (-w*I))
  linarith

/-- DLMF 12.5.4 as a Lebesgue integral: `e^{-t²/4} U(a,t) = √(2/π) ∫₀^∞ s^{-a-1/2} e^{-s²/2}
cos(ts + (a/2+1/4)π) ds` for `re a < 1/2`, real `t`. -/
theorem CylinderContour.U_cos {a : ℂ} (ha : a.re < 1/2) (t : ℝ) :
    IntegrableOn (fun s : ℝ => (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2) * cos (t*s + (a/2+1/4)*π)) (Ioi 0)
        ∧
    exp (-(t:ℂ)^2/4) * parabolicCylinderU a t =
      (Real.sqrt (2/π):ℂ) * ∫ s in Ioi (0:ℝ), (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2) * cos
          (t*s + (a/2+1/4)*π) := by
  have hc : -1 < (-a-1/2).re := by simp; linarith
  have hI : IntegrableOn (fun s : ℝ => (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2) * cos (t*s + (a/2+1/4)*π))
      (Ioi 0) := by
    refine Integrable.mono' (((integrableOn_parabolicCylinderIntegrand hc 0).norm).mul_const
      (Real.exp |((a/2+1/4)*π).im|)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) (by fun_prop)
      exact (continuous_ofReal.continuousAt).cpow continuousAt_const (ofReal_mem_slitPlane.mpr hs)
    · refine Eventually.of_forall fun s => ?_
      have e : (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2 - 0*s) = (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2) := by
        simp
      rw [e, norm_mul]
      refine mul_le_mul_of_nonneg_left ((CylinderContour.norm_cos_le _).trans (le_of_eq ?_))
          (norm_nonneg _)
      congr 2; simp
  refine ⟨hI, ?_⟩
  have h4 := hasIntegralAtTop_parabolicCylinderU_cos ha (t:ℂ)
  have hT := intervalIntegral_tendsto_integral_Ioi 0
    (hI.const_mul ((Real.sqrt (2/π):ℂ)*exp ((t:ℂ)^2/4))) tendsto_id
  have hU := tendsto_nhds_unique h4.tendsto (hT.congr fun R => by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rfl)
  rw [hU, integral_const_mul]
  have he : exp (-(t:ℂ)^2/4) * exp ((t:ℂ)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  linear_combination ((Real.sqrt (2/π):ℂ) * ∫ s in Ioi (0:ℝ), (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2) *
    cos (t*s + (a/2+1/4)*π)) * he

/-- DLMF 12.12.3 on the strip `-1/2 < re a < 1/2`, as a Lebesgue integral (Fubini against
12.5.4 and the kernel `CylinderContour.kernel`). -/
theorem CylinderContour.integral_3_strip {a : ℂ} (ha1 : -1/2 < a.re) (ha2 : a.re < 1/2)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ =>
        exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t =
      (Real.sqrt (π/2):ℂ)*Gamma (1/2-a)*(x:ℂ)^(-a-3/2)*exp (x^2/4)*parabolicCylinderU (-a) x := by
  set μ : ℂ := 1/2 - a with hμ
  have hm0 : 0 < μ.re := by simp [hμ]; linarith
  have hm2 : μ.re < 2 := by simp [hμ]; linarith
  have hμ1 : μ - 1 = -a-1/2 := by rw [hμ]; ring
  set θ : ℂ := (a/2+1/4)*π with hθ
  have hθμ : θ = π/2 - π*μ/2 := by rw [hθ, hμ]; ring
  -- the two factors
  set G1 : ℝ → ℂ := fun t => (t:ℂ)^(-a-1/2) / ((x:ℂ)^2 + (t:ℂ)^2)
  set G2 : ℝ → ℂ := fun s => (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2)
  have hG1 : IntegrableOn G1 (Ioi 0) := by
    have h := (integrable_comp_exp (CylinderContour.stieltjesIntegrand μ x 0)).mp
      ((funext (CylinderContour.stieltjesKernel_real μ x 0)) ▸
          CylinderContour.integrable_stieltjesKernel_real hm0 hm2 hx 0)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [CylinderContour.stieltjesIntegrand, G1, hμ1]
  have hc : -1 < (-a-1/2).re := by simp; linarith
  have hG2 : IntegrableOn G2 (Ioi 0) := by
    refine (integrableOn_parabolicCylinderIntegrand hc 0).congr_fun (fun s _ => ?_)
        measurableSet_Ioi
    simp [G2]
  set F : ℝ × ℝ → ℂ := fun q => G1 q.1 * (G2 q.2 * cos (q.1*q.2 + θ)) with hF
  have hprod : Integrable F ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine ((hG1.norm.mul_prod hG2.norm).mul_const (Real.exp |θ.im|)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hF, G1, G2]
      fun_prop
    · refine Eventually.of_forall fun q => ?_
      simp only [hF, norm_mul]
      have hcos : ‖cos ((q.1:ℂ)*q.2 + θ)‖ ≤ Real.exp |θ.im| :=
        (CylinderContour.norm_cos_le _).trans (le_of_eq (by simp))
      calc ‖G1 q.1‖ * (‖G2 q.2‖ * ‖cos ((q.1:ℂ)*q.2 + θ)‖)
          ≤ ‖G1 q.1‖ * (‖G2 q.2‖ * Real.exp |θ.im|) := by gcongr
        _ = _ := by ring
  have hfeq : ∀ t : ℝ, exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t =
      (Real.sqrt (2/π):ℂ) * ∫ s in Ioi (0:ℝ), F (t, s) := by
    intro t
    have h := (CylinderContour.U_cos ha2 t).2
    rw [show exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t =
      G1 t * (exp (-(t:ℂ)^2/4) * parabolicCylinderU a t) by simp only [G1]; ring, h,
                                                              ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hF, G2, hθ]; ring
  have hint : IntegrableOn
      (fun t : ℝ => exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t)
      (Ioi 0) := by
    rw [funext hfeq]; exact hprod.integral_prod_left.const_mul _
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hfeq), integral_const_mul]
  rw [show (∫ t in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), F (t, s)) = ∫ s in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), F
      (t, s)
    from integral_integral_swap hprod]
  have hin : ∀ s ∈ Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), F (t, s) =
      π/2 * (x:ℂ)^(-a-3/2) * ((s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2 - x*s)) := by
    intro s hs
    have hk := (CylinderContour.kernel hm0 hm2 hx (le_of_lt hs)).2
    rw [hμ1, ← hθμ, show μ - 2 = -a-3/2 by rw [hμ]; ring] at hk
    rw [show (fun t : ℝ => F (t, s)) = fun t : ℝ => G2 s * ((t:ℂ)^(-a-1/2) * cos (t*s + θ) /
      ((x:ℂ)^2 + (t:ℂ)^2)) from funext fun t => by simp only [hF, G1]; ring, integral_const_mul, hk]
    simp only [G2]
    rw [show -(s:ℂ)^2/2 - x*s = -(s:ℂ)^2/2 + -(x*s) by ring, Complex.exp_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul]
  have hU := parabolicCylinderU_eq_integral (a := -a) (by simp; linarith) (x:ℂ)
  rw [show (-a) - 1/2 = -a-1/2 by ring, show (1/2:ℂ) + -a = 1/2 - a by ring] at hU
  have hΓ : Gamma (1/2 - a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have he : exp ((x:ℂ)^2/4) * exp (-(x:ℂ)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have hs : (Real.sqrt (2/π):ℂ) * (π/2) = Real.sqrt (π/2) := by
    have : Real.sqrt (π/2) = Real.sqrt (2/π) * (π/2) := by
      rw [show π/2 = 2/π * (π/2)^2 by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      field_simp
    rw [this]; push_cast; ring
  rw [hU]
  generalize (∫ s in Ioi (0:ℝ), (s:ℂ)^(-a-1/2) * exp (-(s:ℂ)^2/2 - x*s)) = J
  generalize Gamma (1/2 - a) = G at hΓ ⊢
  rw [← hs]
  have hG' : G * G⁻¹ = 1 := mul_inv_cancel₀ hΓ
  set K : ℂ := (Real.sqrt (2/π):ℂ) * (π/2) * (x:ℂ)^(-a-3/2) * J
  linear_combination (-K) * he + (-K * exp ((x:ℂ)^2/4) * exp (-(x:ℂ)^2/4)) * hG'

/-- Elementary: `t^r ≤ t^{q₁} + t^{q₂}` for `t > 0` and `q₁ ≤ r ≤ q₂`. -/
theorem CylinderContour.rpow_le_add {t q1 q2 r : ℝ} (ht : 0 < t) (h1 : q1 ≤ r) (h2 : r ≤ q2) :
    t ^ r ≤ t ^ q1 + t ^ q2 := by
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h h1
    have := Real.rpow_nonneg ht.le q2
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    have := Real.rpow_nonneg ht.le q1
    linarith

/-- Local domination for the integrand of 12.12.3 in the parameter `a`. -/
theorem CylinderContour.integral_3_gaussMajorant {a0 : ℂ} (ha0 : a0.re < 1/2) {x : ℝ} (hx : 0 < x) :
    ∃ V ∈ 𝓝 a0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ t ∈ Ioi (0:ℝ), ∀ a ∈ V,
      ‖exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t‖ ≤ g t := by
  set δ := (1/2 - a0.re)/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨M, hM⟩ := CylinderContour.U_decay (‖a0‖ + δ + 1/2)
  set q1 := -a0.re - 1/2 - δ
  set q2 := -a0.re - 1/2 + δ
  refine ⟨Metric.ball a0 δ, Metric.ball_mem_nhds _ hδ0,
    fun t => M / x^2 * ((Real.exp (-t) * t ^ (q1+1-1)) + (Real.exp (-t) * t ^ (q2+1-1))), ?_, ?_⟩
  · refine Integrable.const_mul (Integrable.add ?_ ?_) _
    · exact Real.GammaIntegral_convergent (by simp only [q1, hδ]; linarith)
    · exact Real.GammaIntegral_convergent (by simp only [q2, hδ]; linarith)
  · intro t ht a ha
    have ht : 0 < t := ht
    have hda : ‖a - a0‖ < δ := by simpa [dist_eq_norm] using ha
    have hre : |a.re - a0.re| < δ := by
      have := abs_re_le_norm (a - a0); simp at this; linarith
    have hP : ‖-a-1/2‖ ≤ ‖a0‖ + δ + 1/2 := by
      calc ‖-a-1/2‖ ≤ ‖a‖ + 1/2 := by
            have := norm_add_le (-a) (-(1/2:ℂ)); simp [sub_eq_add_neg] at this ⊢
            norm_num at this ⊢; linarith
        _ ≤ ‖a0‖ + δ + 1/2 := by
            have := norm_le_norm_add_norm_sub' a a0; linarith
    have hU := hM a hP t
    have hc : ‖(t:ℂ)^(-a-1/2)‖ = t ^ (-a.re - 1/2) := by
      rw [norm_cpow_eq_rpow_re_of_pos ht]; simp
    have hden : x^2 ≤ ‖((x:ℂ)^2+(t:ℂ)^2)‖ := by
      rw [show ((x:ℂ)^2+(t:ℂ)^2) = ((x^2+t^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      nlinarith
    have hrp := CylinderContour.rpow_le_add (r := -a.re - 1/2) ht (q1 := q1) (q2 := q2)
      (by simp only [q1]; linarith [(abs_lt.mp hre).2])
          (by simp only [q2]; linarith [(abs_lt.mp hre).1])
    have hx2 : 0 < x^2 := by positivity
    simp only [add_sub_cancel_right]
    calc ‖exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t‖
        = ‖(t:ℂ)^(-a-1/2)‖ / ‖((x:ℂ)^2+(t:ℂ)^2)‖ * ‖exp (-(t:ℂ)^2/4) * parabolicCylinderU a t‖ := by
          rw [norm_mul, norm_div, norm_mul, norm_mul]; ring
      _ ≤ (t ^ q1 + t ^ q2) / x^2 * (M * Real.exp (-t)) := by
          rw [hc]
          apply mul_le_mul _ hU (norm_nonneg _) (by positivity)
          exact div_le_div₀ (by positivity) hrp hx2 hden
      _ = _ := by ring
/-- DLMF 12.12.3 as a Lebesgue integral on `(0,∞)`, for all `Re a < 1/2`. -/
theorem CylinderContour.integral_3_all {a : ℂ} (ha : a.re < 1/2) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ =>
        exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t =
      (Real.sqrt (π/2):ℂ)*Gamma (1/2-a)*(x:ℂ)^(-a-3/2)*exp (x^2/4)*parabolicCylinderU (-a) x := by
  set Ω : Set ℂ := {a | a.re < 1/2} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
  have hint : ∀ b ∈ Ω, IntegrableOn
      (fun t : ℝ => exp (-t^2/4)*(t:ℂ)^(-b-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU b t) (Ioi 0) := by
    intro b hb
    obtain ⟨V, hV, g, hg, hle⟩ := CylinderContour.integral_3_gaussMajorant (a0 := b) hb hx
    refine Integrable.mono' hg ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht : (0:ℝ) < t := ht
      refine ContinuousAt.continuousWithinAt ?_
      have hden : ((x:ℂ)^2 + (t:ℂ)^2) ≠ 0 := by
        rw [show ((x:ℂ)^2+(t:ℂ)^2) = ((x^2+t^2 : ℝ) : ℂ) by push_cast; ring]
        exact_mod_cast (by positivity : (0:ℝ) < x^2+t^2).ne'
      have hcp : ContinuousAt (fun s : ℝ => (s:ℂ)^(-b-1/2)) t :=
        Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.ofReal_mem_slitPlane.mpr ht)
      have hU : ContinuousAt (fun s : ℝ => parabolicCylinderU b s) t :=
        ((differentiable_parabolicCylinderU b).continuous.comp
            Complex.continuous_ofReal).continuousAt
      exact (((by fun_prop : Continuous fun s : ℝ => exp (-(s:ℂ)^2/4)).continuousAt.mul hcp).div
        (by fun_prop) hden).mul hU
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht => hle t ht b (mem_of_mem_nhds hV))
  refine ⟨hint a ha, ?_⟩
  set Λ : ℂ → ℂ := fun b => ∫ t in Ioi (0:ℝ),
    exp (-t^2/4)*(t:ℂ)^(-b-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU b t
  set R : ℂ → ℂ := fun b =>
    (Real.sqrt (π/2):ℂ)*Gamma (1/2-b)*(x:ℂ)^(-b-3/2)*exp (x^2/4)*parabolicCylinderU (-b) x
  have hΛ : DifferentiableOn ℂ Λ Ω := by
    refine differentiableOn_integral_of_locally_dominated hΩo
      (fun b hb => (hint b hb).aestronglyMeasurable) ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht : (0:ℝ) < t := ht
      have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      refine Differentiable.differentiableOn ?_
      exact (((differentiable_const _).mul
        ((by fun_prop : Differentiable ℂ fun b : ℂ => -b-1/2).const_cpow (Or.inl htc))).div_const
        _).mul (differentiable_parabolicCylinderU_order (t:ℂ))
    · intro b hb
      obtain ⟨V, hV, g, hg, hle⟩ := CylinderContour.integral_3_gaussMajorant (a0 := b) hb hx
      exact ⟨V, hV, g, hg, (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht c hc => hle t ht c hc)⟩
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hR : DifferentiableOn ℂ R Ω := by
    intro b hb
    have hb : b.re < 1/2 := hb
    have hG : DifferentiableAt ℂ (fun c : ℂ => Gamma (1/2-c)) b := by
      refine (Complex.differentiableAt_Gamma _ ?_).comp b (by fun_prop)
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have : (0:ℝ) ≤ m := m.cast_nonneg
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((((differentiableAt_const _).mul hG).mul
      ((by fun_prop : Differentiable ℂ fun c : ℂ => -c-3/2).const_cpow (Or.inl hxc) b)).mul
      (differentiableAt_const _)).mul
      ((differentiable_parabolicCylinderU_order (x:ℂ)).comp
          (by fun_prop : Differentiable ℂ fun c : ℂ => -c) b)
  have h0 : (0:ℂ) ∈ Ω := by simp [hΩ]
  have hev : Λ =ᶠ[𝓝 (0:ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2)] with b hb
    have hb' : ‖b‖ < 1/2 := by simpa using hb
    have := abs_re_le_norm b
    exact (CylinderContour.integral_3_strip (by linarith [neg_abs_le b.re])
        (by linarith [le_abs_self b.re])
      hx).2
  exact (hΛ.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq (hR.analyticOnNhd hΩo)
    (convex_halfSpace_re_lt (1/2)).isPreconnected h0 hev ha

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp
(-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t) 0 ((Real.sqrt (π/2):ℂ)*Gamma
(1/2-a)*(x:ℂ)^(-a-3/2)*exp (x^2/4)*parabolicCylinderU (-a) x)`. -/
@[dlmf 12.12.E3]
theorem hasIntegralAtTop_div_sq_add_sq_mul_parabolicCylinderU {a : ℂ} (ha : a.re < 1/2) {x : ℝ}
    (hx : 0 < x) :
    HasIntegralAtTop (fun t : ℝ => exp (-t^2/4)*(t:ℂ)^(-a-1/2)/(x^2+t^2:ℂ)*parabolicCylinderU a t) 0
        ((Real.sqrt (π/2):ℂ)*Gamma (1/2-a)*(x:ℂ)^(-a-3/2)*exp
            (x^2/4)*parabolicCylinderU (-a) x) := by
  obtain ⟨hI, hv⟩ := CylinderContour.integral_3_all ha hx
  rw [← hv]
  exact hasIntegralAtTop_of_integrableOn hI

end DLMF.Confluent
