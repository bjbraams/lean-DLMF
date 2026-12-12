/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Convergence
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Complex.LaplaceInversion
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Convex
import DLMF.Hypergeometric.Basic.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Inverse Laplace representation of the generalized hypergeometric function

DLMF 16.5.4 inserts one lower parameter by a vertical inverse Laplace integral.
Subtracting the series' constant term leaves an absolutely integrable remainder.
The constant term is handled by integration by parts on each half-line. The
remainder is evaluated by termwise integration and then by analytic continuation.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open Finset (sum_range_one)
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- The upward parameterization of a vertical inverse Laplace line. -/
private def hgVerticalLine (c y : ℝ) : ℂ := c + y * I

/-- Continuity of the vertical inversion contour. -/
private theorem continuous_hgVerticalLine (c : ℝ) : Continuous (hgVerticalLine c) := by
  unfold hgVerticalLine
  fun_prop

/-- The inverse-Laplace kernel of a principal power, at unit argument. -/
private def hgBromwichKernel (c : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  exp (hgVerticalLine c y) * hgVerticalLine c y ^ (-β)

/-- The vertical line stays in the right half-plane. -/
private theorem hgVerticalLine_re (c y : ℝ) : (hgVerticalLine c y).re = c := by
  simp [hgVerticalLine]

/-- A positive vertical line avoids zero. -/
private theorem hgVerticalLine_ne_zero {c : ℝ} (hc : 0 < c) (y : ℝ) :
    hgVerticalLine c y ≠ 0 := by
  apply ne_of_apply_ne Complex.re
  simpa only [hgVerticalLine_re, zero_re] using hc.ne'

/-- The horizontal coordinate bounds the modulus from below. -/
private theorem le_norm_hgVerticalLine (c y : ℝ) : c ≤ ‖hgVerticalLine c y‖ := by
  simpa only [hgVerticalLine_re] using re_le_norm (hgVerticalLine c y)

/-- The vertical coordinate also bounds the modulus from below. -/
private theorem abs_le_norm_hgVerticalLine (c y : ℝ) : |y| ≤ ‖hgVerticalLine c y‖ := by
  simpa [hgVerticalLine] using abs_im_le_norm (hgVerticalLine c y)

/-- The argument factor in the complex power has a uniform bound along the line. -/
private theorem norm_hgBromwichKernel_le {β : ℂ} {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖hgBromwichKernel c β y‖ ≤ (Real.exp c * Real.exp (π * |β.im|)) *
      ‖hgVerticalLine c y‖^(-β.re) := by
  rw [hgBromwichKernel, norm_mul, norm_exp, hgVerticalLine_re]
  have h := norm_cpow_le_rpow_mul_exp (hgVerticalLine_ne_zero hc y) (-β)
  simp only [neg_re, neg_im, abs_neg] at h
  calc
    _ ≤ Real.exp c * (‖hgVerticalLine c y‖^(-β.re) * Real.exp (π * |β.im|)) := by gcongr
    _ = _ := by ring

/-- Differentiate the kernel along the positive vertical line. -/
private theorem hasDerivAt_hgBromwichKernel {c : ℝ} (hc : 0 < c) (β : ℂ) (y : ℝ) :
    HasDerivAt (hgBromwichKernel c β) (I * (hgBromwichKernel c β y - β *
      hgBromwichKernel c (β + 1) y)) y := by
  let s := hgVerticalLine c y
  have hs : s ∈ slitPlane := Or.inl (by simpa only [s, hgVerticalLine_re] using hc)
  have h₁ := (hasDerivAt_id s).cexp
  have h₂ := (hasDerivAt_id s).cpow_const (c := -β) hs
  have h₃ := (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)).comp_ofReal
  have h := (h₁.fun_mul h₂).scomp y h₃
  convert h using 1
  · rfl
  · simp only [one_mul, id_eq, smul_eq_mul, hgBromwichKernel]
    rw [show -(β + 1) = -β - 1 by ring]
    change I * (exp s * s^(-β) - β * (exp s * s^(-β - 1))) = _
    ring

/-- The inverse kernel is continuous along the line. -/
private theorem continuous_hgBromwichKernel {c : ℝ} (hc : 0 < c) (β : ℂ) :
    Continuous (hgBromwichKernel c β) := continuous_iff_continuousAt.mpr fun y =>
  (hasDerivAt_hgBromwichKernel hc β y).continuousAt

/-- Powers of real order greater than one give absolute convergence. -/
private theorem integrable_hgBromwichKernel {β : ℂ} {c : ℝ} (hc : 0 < c) (hβ : 1 < β.re) :
    Integrable (hgBromwichKernel c β) := by
  have h := (Complex.integrable_norm_vertical_rpow hβ hc).1
  exact ((h.const_mul (Real.exp c * Real.exp (π * |β.im|))).mono'
    (continuous_hgBromwichKernel hc β).aestronglyMeasurable
    (Eventually.of_forall (norm_hgBromwichKernel_le hc)))

/-- Fourier inversion evaluates the absolutely convergent vertical power integral. -/
private theorem integral_hgBromwichKernel {β : ℂ} {c : ℝ} (hc : 0 < c) (hβ : 1 < β.re) :
    (∫ y : ℝ, hgBromwichKernel c β y) = 2 * Real.pi / Gamma β := by
  have hβ₀ := zero_lt_one.trans hβ
  let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t : ℝ => (t : ℂ) ^ (β - 1)
  let L : ℝ → ℂ := fun y => Gamma β * hgVerticalLine c y ^ (-β)
  have he (y : ℝ) : ‖hgVerticalLine c y ^ (-β)‖ ≤
      Real.exp (π * |β.im|) * ‖hgVerticalLine c y‖^(-β.re) := by
    simpa only [neg_re, neg_im, abs_neg, mul_comm] using
      norm_cpow_le_rpow_mul_exp (hgVerticalLine_ne_zero hc y) (-β)
  have hL₀ : Integrable (fun y : ℝ => hgVerticalLine c y ^ (-β)) := by
    refine (((Complex.integrable_norm_vertical_rpow hβ hc).1).const_mul
      (Real.exp (π * |β.im|))).mono' ?_ (Eventually.of_forall he)
    exact (continuous_iff_continuousAt.mpr fun y =>
      (continuous_hgVerticalLine c).continuousAt.cpow continuousAt_const
        (Or.inl (by simpa only [hgVerticalLine_re] using hc))).aestronglyMeasurable
  have hLi : Integrable L := hL₀.const_mul _
  have hf : Integrable (fun y : ℝ => exp (-(c : ℂ) * y) • f y) := by
    have h := integrableOn_exp_neg_mul_smul_cpow_sub_one hβ₀ hc
    rw [← integrable_indicator_iff measurableSet_Ioi] at h
    convert h using 1
    funext y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp [f, indicator_of_mem hy, real_smul, ofReal_exp, ofReal_mul, ofReal_neg]
    · simp [f, indicator_of_notMem hy]
  have hL (y : ℝ) : L y = ∫ t : ℝ, exp (-hgVerticalLine c y * t) • f t := by
    rw [show (fun t : ℝ => exp (-hgVerticalLine c y * t) • f t) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (β - 1) *
          exp (-(hgVerticalLine c y * t))) by
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp [f, ht, mul_comm]
      · simp [f, ht]]
    rw [integral_indicator measurableSet_Ioi,
      integral_cpow_mul_cexp_neg_mul_Ioi hβ₀ (by rwa [hgVerticalLine_re])]
  have hx : ContinuousAt f 1 := by
    have hc' : ContinuousAt (fun t : ℝ => (t : ℂ)^(β - 1)) 1 :=
      continuous_ofReal.continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.mpr (zero_lt_one : (0 : ℝ) < 1))
    refine hc'.congr ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
    exact (indicator_of_mem hy (fun t : ℝ => (t : ℂ)^(β - 1))).symm
  have hi := integral_vertical_laplace_eq hf hL hLi hx
  have hΓ := Gamma_ne_zero (ne_neg_natCast_of_re_pos hβ₀)
  simp only [ofReal_one, mul_one, smul_eq_mul, show f 1 = 1 by simp [f]] at hi
  have hh : (fun y : ℝ => exp ((c : ℂ) + y * I) * L y) =
      fun y => Gamma β * hgBromwichKernel c β y := by
    funext y
    simp only [L, hgBromwichKernel, hgVerticalLine]
    ring
  rw [hh, integral_const_mul] at hi
  field_simp [Real.pi_ne_zero, hΓ] at hi ⊢
  linear_combination hi

/-- The boundary values of the undifferentiated kernel decay on either tail. -/
private theorem tendsto_hgBromwichKernel_zero {β : ℂ} {c : ℝ} {l : Filter ℝ}
    (hc : 0 < c) (hβ : 0 < β.re) (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (hgBromwichKernel c β) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_atTop_mono (abs_le_norm_hgVerticalLine c) hl
  have ht := ((tendsto_rpow_neg_atTop hβ).comp h).const_mul
    (Real.exp c * Real.exp (π * |β.im|))
  simp only [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (norm_hgBromwichKernel_le hc)) ht

/-- Integration of the derivative transfers each power-kernel tail to an absolute integral. -/
private theorem hasIntegralWholeLine_hgBromwichKernel {β : ℂ} {c : ℝ}
    (hc : 0 < c) (hβ : 0 < β.re) :
    DLMF.Core.HasIntegralWholeLine (hgBromwichKernel c β) (2 * Real.pi / Gamma β) := by
  let K := hgBromwichKernel c β
  let K' := hgBromwichKernel c (β + 1)
  have hβ' : 1 < (β + 1).re := by simp only [add_re, one_re]; linarith
  have hi := integrable_hgBromwichKernel hc hβ'
  have h0 := continuous_hgBromwichKernel hc β
  have hp := continuous_hgBromwichKernel hc (β + 1)
  have hI (a b : ℝ) : (∫ y in a..b, K y) =
      (K b - K a) / I + β * (∫ y in a..b, K' y) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_hgBromwichKernel hc β y)
      ((continuous_const.mul (h0.sub (continuous_const.mul hp))).intervalIntegrable a b)
    change (∫ y in a..b, I * (K y - β * K' y)) = K b - K a at h
    have h₀ : IntervalIntegrable K volume a b := h0.intervalIntegrable a b
    have h₁ : IntervalIntegrable (fun y => β * K' y) volume a b :=
      hp.intervalIntegrable a b |>.const_mul β
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₀ h₁,
      intervalIntegral.integral_const_mul] at h
    field_simp [I_ne_zero]
    linear_combination h
  let u := K 0 / I + β * ∫ y : ℝ in Iic 0, K' y
  let v := -K 0 / I + β * ∫ y : ℝ in Ioi 0, K' y
  refine ⟨u, v, ⟨fun _ _ => h0.intervalIntegrable _ _, ?_⟩,
    ⟨fun _ _ => h0.intervalIntegrable _ _, ?_⟩, ?_⟩
  · have ht := (((tendsto_const_nhds (x := K 0)).sub (tendsto_hgBromwichKernel_zero hc hβ
      tendsto_abs_atBot_atTop)).div_const I).add
        ((intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id).const_mul β)
    have h : Tendsto (fun R : ℝ => (K 0 - K R) / I + β * (∫ y in R..0, K' y)) atBot (𝓝 u) :=
      by simpa only [u, K, K', id_eq, sub_zero] using ht
    exact h.congr fun R => (hI R 0).symm
  · have ht := (((tendsto_hgBromwichKernel_zero hc hβ tendsto_abs_atTop_atTop).sub
      (tendsto_const_nhds (x := K 0))).div_const I).add
        ((intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).const_mul β)
    have h : Tendsto (fun R : ℝ => (K R - K 0) / I + β * (∫ y in 0..R, K' y)) atTop (𝓝 v) :=
      by simpa only [v, K, K', id_eq, zero_sub] using ht
    exact h.congr fun R => (hI 0 R).symm
  · dsimp only [u, v]
    calc
      _ = β * ((∫ y : ℝ in Iic 0, K' y) + ∫ y : ℝ in Ioi 0, K' y) := by ring
      _ = β * ∫ y : ℝ, K' y := by
        rw [intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
      _ = _ := by
        have hne : β ≠ 0 := Complex.ne_zero_of_re_pos hβ
        change β * (∫ y : ℝ, hgBromwichKernel c (β + 1) y) = _
        rw [integral_hgBromwichKernel hc hβ', Gamma_add_one _ hne]
        field_simp [hne, Gamma_ne_zero (Complex.ne_neg_natCast_of_re_pos hβ)]

/-- The subtracted integrand gains a power of decay at infinity. -/
private def hgInverseRemainder (f : ℂ → ℂ) (c : ℝ) (β : ℂ) (w : ℂ) (y : ℝ) : ℂ :=
  hgBromwichKernel c (β + 1) y * (w * dslope f 0 (w / hgVerticalLine c y))

/-- Rewrite the inverse Laplace remainder. -/
private theorem hgInverseRemainder_eq (f : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (β w : ℂ) (y : ℝ) :
    hgInverseRemainder f c β w y =
      hgBromwichKernel c β y * (f (w / hgVerticalLine c y) - f 0) := by
  let s := hgVerticalLine c y
  have h := sub_smul_dslope f 0 (w / s)
  simp only [sub_zero, smul_eq_mul] at h
  rw [← h]
  simp only [hgInverseRemainder, hgBromwichKernel]
  change exp s * s^(-(β + 1)) * (w * dslope f 0 (w / s)) = _
  rw [show -(β + 1) = -β - 1 by ring, cpow_sub _ _ (hgVerticalLine_ne_zero hc y), cpow_one]
  ring

/-- Every compact parameter neighborhood inside the holomorphy domain admits one
integrable majorant for the subtracted integrand. -/
private theorem hgInverseRemainder_locally_dominated {f : ℂ → ℂ} {U S : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hunit : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ U)
    (hS : IsOpen S) {c : ℝ} (hc : 0 < c) {β : ℂ} (hβ : 0 < β.re)
    (hmap : ∀ w ∈ S, ∀ y : ℝ, w / hgVerticalLine c y ∈ U) (w₀ : ℂ) (hw₀ : w₀ ∈ S) :
    ∃ V ∈ 𝓝 w₀, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ y : ℝ, ∀ w ∈ V, ‖hgInverseRemainder f c β w y‖ ≤ g y := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hS w₀ hw₀
  let V := Metric.closedBall w₀ (ε / 2)
  have hVS : V ⊆ S := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεS
  have hV : V ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds _ (by positivity)
  have hcompact : IsCompact V := isCompact_closedBall _ _
  let M := ‖w₀‖ + ε / 2
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hM (w : ℂ) (hw : w ∈ V) : ‖w‖ ≤ M := by
    have hh : ‖w - w₀‖ ≤ ε / 2 := by
      simpa only [V, Metric.mem_closedBall, dist_eq_norm] using hw
    calc
      ‖w‖ = ‖w - w₀ + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ M := by dsimp only [M]; linarith
  let T := 2 * M + 1
  have hd := hf.dslope 0
  have hv := continuous_hgVerticalLine c
  have hQ : Continuous (fun p : ℂ × ℝ => p.1 / hgVerticalLine c p.2) :=
    Continuous.div (f := Prod.fst) (g := fun p : ℂ × ℝ => hgVerticalLine c p.2)
      continuous_fst (hv.comp continuous_snd) (fun p => hgVerticalLine_ne_zero hc p.2)
  have hQui : MapsTo (fun p : ℂ × ℝ => p.1 / hgVerticalLine c p.2)
      (V ×ˢ Icc (-T) T) U := fun p hp => hmap p.1 (hVS hp.1) p.2
  obtain ⟨A, hA⟩ := (hcompact.prod isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.comp hQ.continuousOn hQui)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hd.continuousOn.mono hunit)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self (by norm_num)))
  have ht (w : ℂ) (hw : w ∈ V) (y : ℝ) :
      ‖dslope f 0 (w / hgVerticalLine c y)‖ ≤ max A B := by
    by_cases hy : y ∈ Icc (-T) T
    · exact (hA (w, y) ⟨hw, hy⟩).trans (le_max_left _ _)
    · apply (hB _ ?_).trans (le_max_right _ _)
      suffices h : T < |y| by
        rw [Metric.mem_closedBall, dist_zero_right, norm_div]
        apply (div_le_iff₀ (norm_pos_iff.mpr (hgVerticalLine_ne_zero hc y))).mpr
        have h' := (le_of_lt h).trans (abs_le_norm_hgVerticalLine c y)
        dsimp only [T] at h'
        linarith [hM w hw]
      by_contra! h
      exact hy (abs_le.mp h)
  have hβ' : 1 < (β + 1).re := by simp only [add_re, one_re]; linarith
  refine ⟨V, hV, fun y => (M * max A B) * ‖hgBromwichKernel c (β + 1) y‖,
    (integrable_hgBromwichKernel hc hβ').norm.const_mul _, fun y w hw => ?_⟩
  simp only [hgInverseRemainder, norm_mul, mul_comm (M * max A B)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hM w hw) (ht w hw y) (norm_nonneg _) hM₀) (norm_nonneg _)

/-- Integrability and analyticity of the inversion remainder. -/
private theorem hgInverseRemainder_integrable_and_analytic {f : ℂ → ℂ} {U S : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hunit : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ U)
    (hS : IsOpen S) {c : ℝ} (hc : 0 < c) {β : ℂ} (hβ : 0 < β.re)
    (hmap : ∀ w ∈ S, ∀ y : ℝ, w / hgVerticalLine c y ∈ U) :
    (∀ w ∈ S, Integrable (hgInverseRemainder f c β w)) ∧
      AnalyticOnNhd ℂ (fun w => ∫ y, hgInverseRemainder f c β w y) S := by
  have hv := continuous_hgVerticalLine c
  have hd := hf.dslope 0
  have hmeas (w : ℂ) (hw : w ∈ S) :
      AEStronglyMeasurable (hgInverseRemainder f c β w) volume := by
    have hQ : Continuous (fun y : ℝ => w / hgVerticalLine c y) :=
      Continuous.div (f := fun _ : ℝ => w) (g := hgVerticalLine c) continuous_const hv
        (hgVerticalLine_ne_zero hc)
    have hm : Continuous (fun y => dslope f 0 (w / hgVerticalLine c y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (f := fun t : ℝ => w / hgVerticalLine c t) (g := dslope f 0)
          (hd _ (hmap w hw y)).continuousAt hQ.continuousAt
    unfold hgInverseRemainder
    exact ((continuous_hgBromwichKernel hc (β + 1)).mul
      (Continuous.mul (f := fun _ : ℝ => w) continuous_const hm)).aestronglyMeasurable
  have hdom := hgInverseRemainder_locally_dominated hf hunit hS hc hβ hmap
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨V, hV, g, hg, h⟩ := hdom w hw
    exact hg.mono' (hmeas w hw) (Eventually.of_forall fun y => h y w (mem_of_mem_nhds hV))
  apply DifferentiableOn.analyticOnNhd _ hS
  refine differentiableOn_integral_of_locally_dominated hS hmeas
    (Eventually.of_forall fun y w hw => ?_) (fun w hw => ?_)
  · have hQ : AnalyticAt ℂ (fun w : ℂ => w / hgVerticalLine c y) w :=
      analyticAt_id.div_const
    have hds : AnalyticAt ℂ (fun w : ℂ => dslope f 0 (w / hgVerticalLine c y)) w :=
      AnalyticAt.comp (g := dslope f 0) (f := fun w : ℂ => w / hgVerticalLine c y)
        (hd _ (hmap w hw y)) hQ
    unfold hgInverseRemainder
    exact (analyticAt_const.mul (analyticAt_id.mul hds)).differentiableWithinAt
  · obtain ⟨V, hV, g, hg, h⟩ := hdom w hw
    exact ⟨V, hV, g, hg, Eventually.of_forall h⟩

/-- Natural parameter shift in the Bromwich kernel. -/
private theorem hgBromwichKernel_add_nat {c : ℝ} (hc : 0 < c) (β : ℂ) (n : ℕ) (y : ℝ) :
    hgBromwichKernel c (β + n) y = hgBromwichKernel c β y / hgVerticalLine c y ^ n := by
  simp only [hgBromwichKernel, show -(β + (n : ℂ)) = -β - n by ring,
    cpow_sub _ _ (hgVerticalLine_ne_zero hc y), cpow_natCast, mul_div_assoc]

/-- Adjoining a parameter with positive real part preserves regularity. -/
private theorem lowerParametersRegular_cons_of_re_pos {β : ℂ} (hβ : 0 < β.re)
    {b : Multiset ℂ} (hb : LowerParametersRegular b) : LowerParametersRegular (β ::ₘ b) := by
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact ne_neg_natCast_of_re_pos hβ
  · exact hb _ ht

/-- Absorb a reciprocal gamma factor into a series coefficient. -/
private theorem generalizedHypergeometricCoeff_mul_inv_Gamma {a b : Multiset ℂ}
    {β : ℂ} (hβ : 0 < β.re) (n : ℕ) :
    generalizedHypergeometricCoeff a b n / Gamma (β + n) =
      generalizedHypergeometricCoeff a (β ::ₘ b) n / Gamma β := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons, Gamma_add_nat_eq_pochhammer_mul_Gamma hβ, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Identify the hypergeometric value with the constant coefficient. -/
private theorem generalizedHypergeometric_eq_coeff_zero {a b : Multiset ℂ}
    (hcard : a.card ≤ b.card + 1) (hb : LowerParametersRegular b) :
    generalizedHypergeometric a b 0 = generalizedHypergeometricCoeff a b 0 := by
  have hs := hasSum_generalizedHypergeometric_of_norm_lt_one hcard hb (z := 0)
    (by simp)
  rw [← hs.tsum_eq]
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero, mul_one]

/-- Inside the disk the remainder can be integrated term by term, with a summable
geometric majorant times an absolutely integrable shifted kernel. -/
private theorem integral_hgInverseRemainder_of_norm_lt {a b : Multiset ℂ}
    (hcard : a.card ≤ b.card + 1) (hb : LowerParametersRegular b) {c : ℝ} (hc : 0 < c)
    {β : ℂ} (hβ : 0 < β.re) {w : ℂ} (hw : ‖w‖ < c) :
    (∫ y : ℝ, hgInverseRemainder (generalizedHypergeometric a b) c β w y) =
      (2 * Real.pi / Gamma β) *
        (generalizedHypergeometric a (β ::ₘ b) w - generalizedHypergeometric a b 0) := by
  let f := generalizedHypergeometric a b
  let T (n : ℕ) (y : ℝ) := (generalizedHypergeometricCoeff a b (n + 1) * w^(n + 1)) *
    hgBromwichKernel c (β + (n + 1 : ℕ)) y
  have hβn (n : ℕ) : 1 < (β + ↑(n + 1 : ℕ)).re := by
    simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi (n : ℕ) : Integrable (T n) := (integrable_hgBromwichKernel hc (hβn n)).const_mul _
  have hshift : Integrable (hgBromwichKernel c (β + 1)) := by
    simpa using integrable_hgBromwichKernel hc (hβn 0)
  have hcw : ‖w / (c : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hc.le, div_lt_one hc]
    exact hw
  let C (n : ℕ) := ‖generalizedHypergeometricCoeff a b (n + 1) * (w / (c : ℂ))^(n + 1)‖
  have hC : Summable C := (summable_nat_add_iff 1).2
    (hasSum_generalizedHypergeometric_of_norm_lt_one hcard hb hcw).summable.norm
  have hT (n : ℕ) (y : ℝ) : ‖T n y‖ ≤ (c * C n) * ‖hgBromwichKernel c (β + 1) y‖ := by
    have hcn : 0 < c^n := pow_pos hc n
    have hs : 0 < ‖hgVerticalLine c y‖ := hc.trans_le (le_norm_hgVerticalLine c y)
    have hsn := pow_pos hs n
    unfold T
    rw [show β + ↑(n + 1 : ℕ) = β + 1 + ↑n by push_cast; ring,
      hgBromwichKernel_add_nat hc, norm_mul, norm_div, norm_pow]
    calc
      _ ≤ ‖generalizedHypergeometricCoeff a b (n + 1) * w^(n + 1)‖ *
          (‖hgBromwichKernel c (β + 1) y‖ / c^n) := by
        gcongr
        exact le_norm_hgVerticalLine c y
      _ = _ := by
        simp only [C, div_pow, norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hc.le,
          pow_succ c]
        field_simp [hc.ne', hcn.ne']
  have hs : Summable fun n => ∫ y, ‖T n y‖ := by
    refine ((hC.mul_left c).mul_right (∫ y, ‖hgBromwichKernel c (β + 1) y‖)).of_norm_bounded
      fun n => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), ← integral_const_mul]
    exact integral_mono (hi n).norm (hshift.norm.const_mul _) (hT n)
  have hsum (y : ℝ) : HasSum (fun n => T n y) (hgInverseRemainder f c β w y) := by
    have hz : ‖w / hgVerticalLine c y‖ < 1 := by
      rw [norm_div, div_lt_one (hc.trans_le (le_norm_hgVerticalLine c y))]
      exact hw.trans_le (le_norm_hgVerticalLine c y)
    have h := (hasSum_nat_add_iff' 1).mpr
      (hasSum_generalizedHypergeometric_of_norm_lt_one hcard hb hz)
    simp only [sum_range_one, pow_zero, mul_one, ← generalizedHypergeometric_eq_coeff_zero
      hcard hb] at h
    rw [hgInverseRemainder_eq f hc]
    refine (h.mul_left (hgBromwichKernel c β y)).congr_fun fun n => ?_
    unfold T
    rw [hgBromwichKernel_add_nat hc, div_pow]
    ring
  have hInt := hasSum_integral_of_summable_integral_norm hi hs
  have hterm (n : ℕ) : (∫ y, T n y) = (2 * Real.pi / Gamma β) *
      (generalizedHypergeometricCoeff a (β ::ₘ b) (n + 1) * w^(n + 1)) := by
    rw [show T n = fun y =>
      (generalizedHypergeometricCoeff a b (n + 1) * w^(n + 1)) *
        hgBromwichKernel c (β + (n + 1 : ℕ)) y from rfl, integral_const_mul,
      integral_hgBromwichKernel hc (hβn n)]
    calc
      _ = (2 * Real.pi * w^(n + 1)) *
          (generalizedHypergeometricCoeff a b (n + 1) / Gamma (β + (n + 1 : ℕ))) := by ring
      _ = _ := by rw [generalizedHypergeometricCoeff_mul_inv_Gamma hβ]; ring
  have hcard' : a.card ≤ (β ::ₘ b).card := by simpa only [Multiset.card_cons] using hcard
  have hb' := lowerParametersRegular_cons_of_re_pos hβ hb
  have hfull := (hasSum_nat_add_iff' 1).mpr
    (hasSum_generalizedHypergeometric hcard' hb' w)
  have hzero : generalizedHypergeometricCoeff a (β ::ₘ b) 0 = f 0 := by
    dsimp only [f]
    rw [generalizedHypergeometric_eq_coeff_zero hcard hb]
    simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
  simp only [sum_range_one, pow_zero, mul_one, hzero] at hfull
  have h := (hfull.mul_left (2 * Real.pi / Gamma β)).congr_fun hterm
  rw [show (fun y => ∑' n, T n y) = hgInverseRemainder f c β w from
    funext fun y => (hsum y).tsum_eq] at hInt
  exact hInt.unique h

/-- Adding an absolute integral to a scaled conditionally convergent integral preserves
convergence of both tails. -/
private theorem hasIntegralWholeLine_const_mul_add {f g : ℝ → ℂ}
    (hfc : Continuous f) {v : ℂ} (hf : DLMF.Core.HasIntegralWholeLine f v)
    (hg : Integrable g) (A : ℂ) :
    DLMF.Core.HasIntegralWholeLine (fun y => A * f y + g y) (A * v + ∫ y, g y) := by
  obtain ⟨l, r, hl, hr, h⟩ := hf
  let L := A * l + ∫ y in Iic (0 : ℝ), g y
  let R := A * r + ∫ y in Ioi (0 : ℝ), g y
  have intAdd (s t : ℝ) : (∫ y in s..t, A * f y + g y) =
      A * (∫ y in s..t, f y) + (∫ y in s..t, g y) := by
    rw [intervalIntegral.integral_add ((hfc.intervalIntegrable s t).const_mul A)
      (hg.intervalIntegrable (a := s) (b := t)), intervalIntegral.integral_const_mul]
  have hi (s t : ℝ) : IntervalIntegrable (fun y => A * f y + g y) volume s t :=
    ((hfc.intervalIntegrable s t).const_mul A).add (hg.intervalIntegrable)
  refine ⟨L, R, ⟨fun s _ => hi s 0, ?_⟩, ⟨fun t _ => hi 0 t, ?_⟩, ?_⟩
  · have hh : Tendsto (fun s : ℝ => A * (∫ y in s..0, f y) + (∫ y in s..0, g y)) atBot
        (𝓝 L) := (hl.tendsto.const_mul A).add
      (intervalIntegral_tendsto_integral_Iic 0 hg.integrableOn tendsto_id)
    exact hh.congr fun s => (intAdd s 0).symm
  · have hh : Tendsto (fun t : ℝ => A * (∫ y in 0..t, f y) + (∫ y in 0..t, g y)) atTop
        (𝓝 R) := (hr.tendsto.const_mul A).add
      (intervalIntegral_tendsto_integral_Ioi 0 hg.integrableOn tendsto_id)
    exact hh.congr fun t => (intAdd 0 t).symm
  · dsimp only [L, R]
    rw [← h, ← intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn (b := 0)]
    ring

/-- Inverse Laplace integral with separate oscillatory tails and the full p=q+1 extension. -/
@[dlmf 16.5.E4]
theorem generalizedHypergeometric_inverse_laplace (a b : Multiset ℂ) (b₀ : ℂ)
    (hb : LowerParametersRegular b) (hb₀ : 0 < b₀.re)
    {c : ℝ} (hc : 0 < c) (z : ℂ)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ max 0 z.re < c)) :
    DLMF.Core.HasIntegralWholeLine (fun y : ℝ =>
      Complex.exp (c + y * I) * (c + y * I) ^ (-b₀) *
          generalizedHypergeometric a b (z / (c + y * I)))
      (2 * Real.pi / Gamma b₀ * generalizedHypergeometric a (b₀ ::ₘ b) z) := by
  have hcard : a.card ≤ b.card + 1 := h.elim (fun h => by omega) (fun h => h.1.le)
  let f := generalizedHypergeometric a b
  let U : Set ℂ := if a.card ≤ b.card then univ else cutPlane
  let S : Set ℂ := if a.card ≤ b.card then univ else {w | w.re < c}
  have hS : IsOpen S := by
    by_cases hle : a.card ≤ b.card
    · simpa only [S, ite_eq_left hle] using isOpen_univ
    · simpa only [S, ite_eq_right hle] using isOpen_lt continuous_re (continuous_const (y := c))
  have hS' : IsPreconnected S := by
    by_cases hle : a.card ≤ b.card
    · simpa only [S, ite_eq_left hle] using isPreconnected_univ
    · simpa only [S, ite_eq_right hle] using (convex_halfSpace_re_lt c).isPreconnected
  have hf : AnalyticOnNhd ℂ f U := by
    by_cases hle : a.card ≤ b.card
    · simpa only [U, ite_eq_left hle] using analyticOnNhd_generalizedHypergeometric hle
    · simpa only [U, ite_eq_right hle] using generalizedHypergeometric_principal_analytic
        (a := a) (b := b) (by omega)
  have hunit : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ U := by
    intro w hw
    by_cases hle : a.card ≤ b.card
    · simp [U, hle]
    simp only [U, ite_eq_right hle]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact mem_cutPlane_of_norm_lt_one (hw.trans_lt (by norm_num))
  have hmap (w : ℂ) (hw : w ∈ S) (y : ℝ) : w / hgVerticalLine c y ∈ U := by
    by_cases hle : a.card ≤ b.card
    · simp [U, hle]
    simp only [U, ite_eq_right hle]
    have hw' : w.re < c := by simpa only [S, ite_eq_right hle, mem_ofPred_eq] using hw
    by_contra hq
    have hq' : 1 - w / hgVerticalLine c y ∉ slitPlane := hq
    simp only [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero,
      not_or, not_lt, not_not] at hq'
    have he := congrArg Complex.re (div_mul_cancel₀ w (hgVerticalLine_ne_zero hc y))
    rw [mul_re, hgVerticalLine_re, hq'.2, zero_mul, sub_zero] at he
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ (w / hgVerticalLine c y).re by
      linarith [hq'.1]) hc.le
    linarith
  have hz : z ∈ S := by
    by_cases hle : a.card ≤ b.card
    · simp [S, hle]
    simp only [S, ite_eq_right hle, mem_ofPred_eq]
    exact (le_max_right 0 z.re).trans_lt ((h.resolve_left hle).2)
  have h₀ : (0 : ℂ) ∈ S := by
    by_cases hle : a.card ≤ b.card <;> simp [S, hle, hc]
  obtain ⟨hi, ha⟩ := hgInverseRemainder_integrable_and_analytic hf hunit hS hc hb₀ hmap
  let G : ℂ → ℂ := fun w => (2 * Real.pi / Gamma b₀) *
    (generalizedHypergeometric a (b₀ ::ₘ b) w - f 0)
  have hG : AnalyticOnNhd ℂ G S := by
    have hcard' : a.card ≤ (b₀ ::ₘ b).card := by simpa only [Multiset.card_cons] using hcard
    exact analyticOnNhd_const.mul (((analyticOnNhd_generalizedHypergeometric hcard').mono
      (subset_univ S)).sub analyticOnNhd_const)
  have hEq := ha.eqOn_of_preconnected_of_eventuallyEq hG hS' h₀ (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with w hw
    exact integral_hgInverseRemainder_of_norm_lt hcard hb hc hb₀
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw))
  have hsum := hasIntegralWholeLine_const_mul_add (continuous_hgBromwichKernel hc b₀)
    (hasIntegralWholeLine_hgBromwichKernel hc hb₀) (hi z hz) (f 0)
  have hh : (∫ y : ℝ, hgInverseRemainder f c b₀ z y) = G z := hEq hz
  rw [hh] at hsum
  convert hsum using 1
  · funext y
    rw [hgInverseRemainder_eq f hc]
    simp only [hgBromwichKernel, hgVerticalLine, f]
    ring
  · dsimp only [G, f]
    ring

end DLMF.Hypergeometric
