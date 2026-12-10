/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import all DLMF.Mathieu.IntegralEquationBesselKernel
import all DLMF.Mathieu.IntegralEquationKernels
import DLMF.Mathieu.IntegralEquations
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A derivative Bessel-kernel equation for the even Mathieu sine functions

Differentiating the Bessel-kernel integral against the derivative of the angular
function cancels the inhomogeneous term from differentiating Mathieu's equation.
The same cancellation on the characteristic triangle gives the normalization
by the derivative of the fundamental even solution at the quarter period.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Real Topology Interval

namespace DLMF.Mathieu.SineKernel

/-- The argument of the regularized Bessel series in the quarter-period kernel. -/
private def kernelArgument (q z t : ℂ) : ℂ := -q / 2 * (cos (2 * z) + cos (2 * t))

/-- The Bessel J kernel of DLMF 28.10.9 written as an entire series. -/
private def kernel (q z : ℂ) (t : ℝ) : ℂ := besselKernelSeries 1 (kernelArgument q z t)

/-- The first kernel derivative in the spectral argument. -/
private def kernelZ (q z : ℂ) (t : ℝ) : ℂ :=
  besselKernelSeries 2 (kernelArgument q z t) * (q * sin (2 * z))

/-- The first kernel derivative in the integration variable. -/
private def kernelT (q z : ℂ) (t : ℝ) : ℂ :=
  besselKernelSeries 2 (kernelArgument q z t) * (q * sin (2 * (t : ℂ)))

/-- The second kernel derivative in the spectral argument. -/
private def kernelZZ (q z : ℂ) (t : ℝ) : ℂ :=
  besselKernelSeries 3 (kernelArgument q z t) * (q * sin (2 * z)) ^ 2 +
    besselKernelSeries 2 (kernelArgument q z t) * (2 * q * cos (2 * z))

/-- The second kernel derivative in the integration variable. -/
private def kernelTT (q z : ℂ) (t : ℝ) : ℂ :=
  besselKernelSeries 3 (kernelArgument q z t) * (q * sin (2 * (t : ℂ))) ^ 2 +
    besselKernelSeries 2 (kernelArgument q z t) * (2 * q * cos (2 * (t : ℂ)))

/-- The coefficient in the second-order Mathieu equation. -/
private def potential (q a z : ℂ) : ℂ := 2 * q * cos (2 * z) - a

/-- The derivative of the Mathieu equation coefficient. -/
private def potentialDeriv (q z : ℂ) : ℂ := -4 * q * sin (2 * z)

/-- The first derivative of the Mathieu equation coefficient. -/
private lemma hasDerivAt_potential (q a z : ℂ) :
    HasDerivAt (potential q a) (potentialDeriv q z) z := by
  convert ((((hasDerivAt_id' z).const_mul (2 : ℂ)).ccos).const_mul (2 * q)).sub_const a using 1
  · rfl
  · unfold potentialDeriv; ring

/-- The derivative of the series argument in the first variable. -/
private lemma hasDerivAt_kernelArgument_left (q z t : ℂ) :
    HasDerivAt (fun z => kernelArgument q z t) (q * sin (2 * z)) z := by
  convert ((((hasDerivAt_id' z).const_mul (2 : ℂ)).ccos).add_const (cos (2 * t))).const_mul
    (-q / 2) using 1
  · rfl
  · ring

/-- The derivative of the series argument in the second variable. -/
private lemma hasDerivAt_kernelArgument_right (q z t : ℂ) :
    HasDerivAt (kernelArgument q z) (q * sin (2 * t)) t := by
  convert ((((hasDerivAt_id' t).const_mul (2 : ℂ)).ccos).const_add (cos (2 * z))).const_mul
    (-q / 2) using 1
  · rfl
  · ring

/-- Differentiate the kernel in the spectral argument. -/
private lemma hasDerivAt_kernel_left (q z : ℂ) (t : ℝ) :
    HasDerivAt (fun z => kernel q z t) (kernelZ q z t) z := by
  convert (hasDerivAt_besselKernelSeries 1 _).comp z (hasDerivAt_kernelArgument_left q z t) using 1
  · rfl
  · norm_num [kernelZ]

/-- Differentiate the kernel in the real integration variable. -/
private lemma hasDerivAt_kernel_right (q z : ℂ) (t : ℝ) :
    HasDerivAt (kernel q z) (kernelT q z t) t := by
  convert ((hasDerivAt_besselKernelSeries 1 _).comp (t : ℂ)
    (hasDerivAt_kernelArgument_right q z (t : ℂ))).comp_ofReal using 1
  · rfl
  · norm_num [kernelT]

/-- The spectral derivative of the first spectral derivative. -/
private lemma hasDerivAt_kernelZ (q z : ℂ) (t : ℝ) :
    HasDerivAt (fun z => kernelZ q z t) (kernelZZ q z t) z := by
  have H := ((hasDerivAt_besselKernelSeries 2 _).comp z (hasDerivAt_kernelArgument_left q z t)).mul
    (((hasDerivAt_id' z).const_mul (2 : ℂ)).csin.const_mul q)
  convert H using 1
  · rfl
  · simp only [kernelZZ, Function.comp_apply, show (2 : ℂ) + 1 = 3 by norm_num]
    ring

/-- The real derivative of the first derivative in the integration variable. -/
private lemma hasDerivAt_kernelT (q z : ℂ) (t : ℝ) :
    HasDerivAt (kernelT q z) (kernelTT q z t) t := by
  have H := ((hasDerivAt_besselKernelSeries 2 _).comp (t : ℂ)
    (hasDerivAt_kernelArgument_right q z (t : ℂ))).mul
    (((hasDerivAt_id' (t : ℂ)).const_mul (2 : ℂ)).csin.const_mul q)
  convert H.comp_ofReal using 1
  · rfl
  · simp only [kernelTT, Function.comp_apply, show (2 : ℂ) + 1 = 3 by norm_num]
    ring

/-- The kernel is jointly continuous. -/
private lemma continuous_kernel (q : ℂ) : Continuous fun p : ℂ × ℝ => kernel q p.1 p.2 := by
  have hc : Continuous fun p : ℂ × ℝ => kernelArgument q p.1 p.2 := by
    unfold kernelArgument
    fun_prop
  exact (continuous_besselKernelSeries 1).comp hc

/-- The first spectral derivative is jointly continuous. -/
private lemma continuous_kernelZ (q : ℂ) : Continuous fun p : ℂ × ℝ => kernelZ q p.1 p.2 := by
  have hc : Continuous fun p : ℂ × ℝ => kernelArgument q p.1 p.2 := by
    unfold kernelArgument
    fun_prop
  exact ((continuous_besselKernelSeries 2).comp hc).mul (by fun_prop)

/-- The second spectral derivative is jointly continuous. -/
private lemma continuous_kernelZZ (q : ℂ) : Continuous fun p : ℂ × ℝ => kernelZZ q p.1 p.2 := by
  have hc : Continuous fun p : ℂ × ℝ => kernelArgument q p.1 p.2 := by
    unfold kernelArgument
    fun_prop
  exact (((continuous_besselKernelSeries 3).comp hc).mul (by fun_prop)).add
    (((continuous_besselKernelSeries 2).comp hc).mul (by fun_prop))

/-- The second integration-variable derivative is continuous. -/
private lemma continuous_kernelTT (q z : ℂ) : Continuous (kernelTT q z) := by
  have hc : Continuous fun t : ℝ => kernelArgument q z t := by unfold kernelArgument; fun_prop
  exact (((continuous_besselKernelSeries 3).comp hc).mul (by fun_prop)).add
    (((continuous_besselKernelSeries 2).comp hc).mul (by fun_prop))

/-- The two Mathieu differential operators agree on the kernel. -/
private lemma kernel_pde (q a z : ℂ) (t : ℝ) :
    kernelZZ q z t - potential q a z * kernel q z t =
      kernelTT q z t - potential q a t * kernel q z t := by
  have h := DLMF.Bessel.regularized0F1_contiguous 1 (kernelArgument q z t)
  change besselKernelSeries 1 _ = 1 * besselKernelSeries (1 + 1) _ +
    kernelArgument q z t * besselKernelSeries (1 + 1 + 1) _ at h
  norm_num at h
  let c := cos (2 * z)
  let d := cos (2 * (t : ℂ))
  have hs₁ := Complex.sin_sq_add_cos_sq (2 * z)
  have hs₂ := Complex.sin_sq_add_cos_sq (2 * (t : ℂ))
  have hact : kernelArgument q z t = -q / 2 * (c + d) := rfl
  unfold kernelZZ kernelTT potential kernel
  linear_combination -(2 * q * (c - d)) * h +
    q ^ 2 * besselKernelSeries 3 (kernelArgument q z t) * (hs₁ - hs₂) -
    2 * q * (c - d) * besselKernelSeries 3 (kernelArgument q z t) *
      hact

/-- The cross-products with the derivatives of the Mathieu coefficient agree. -/
private lemma kernel_potentialDeriv (q z : ℂ) (t : ℝ) :
    kernelZ q z t * potentialDeriv q t = potentialDeriv q z * kernelT q z t := by
  unfold kernelZ kernelT potentialDeriv
  ring

/-- The first spectral derivative vanishes at zero. -/
private lemma kernelZ_zero (q : ℂ) (t : ℝ) : kernelZ q 0 t = 0 := by simp [kernelZ]

/-- The first spectral derivative is odd in the spectral argument. -/
private lemma kernelZ_neg (q z : ℂ) (t : ℝ) : kernelZ q (-z) t = -kernelZ q z t := by
  simp only [kernelZ, kernelArgument, mul_neg, cos_neg, sin_neg]

/-- The integration-variable derivative vanishes at the origin. -/
private lemma kernelT_zero (q z : ℂ) : kernelT q z 0 = 0 := by simp [kernelT]

/-- The integration-variable derivative vanishes at the quarter period. -/
private lemma kernelT_half_pi (q z : ℂ) : kernelT q z (π / 2) = 0 := by
  simp only [kernelT, ofReal_div, ofReal_ofNat]
  rw [show (2 : ℂ) * (π / 2 : ℂ) = π by ring, sin_pi, mul_zero, mul_zero]

/-- Reflection about the midpoint of the quarter period in the doubled argument. -/
private lemma two_mul_reflected_half_pi (x : ℝ) :
    (2 : ℂ) * ((π / 2 - x : ℝ) : ℂ) = π - 2 * x := by push_cast; ring

/-- The kernel equals one on the characteristic line. -/
private lemma kernel_edge (q : ℂ) (x : ℝ) : kernel q x (π / 2 - x) = 1 := by
  rw [kernel, kernelArgument, two_mul_reflected_half_pi, cos_pi_sub, add_neg_cancel, mul_zero]
  exact besselKernelSeries_one_zero

/-- The two partial derivatives agree on the characteristic line. -/
private lemma kernel_partialDeriv_edge (q : ℂ) (x : ℝ) :
    kernelZ q x (π / 2 - x) = kernelT q x (π / 2 - x) := by
  simp only [kernelZ, kernelT, two_mul_reflected_half_pi, sin_pi_sub]

/-- The coefficient derivative is invariant under reflection in the quarter-period midpoint. -/
private lemma potentialDeriv_edge (q : ℂ) (x : ℝ) :
    potentialDeriv q (π / 2 - x : ℝ) = potentialDeriv q x := by
  rw [potentialDeriv, two_mul_reflected_half_pi, sin_pi_sub]
  rfl

/-- The Mathieu coefficient restricted to the real line is continuous. -/
private lemma continuous_potential_real (q a : ℂ) :
    Continuous (fun t : ℝ => potential q a t) := by unfold potential; fun_prop

/-- The derivative of the Mathieu coefficient is continuous on the real line. -/
private lemma continuous_potentialDeriv_real (q : ℂ) :
    Continuous (fun t : ℝ => potentialDeriv q t) := by unfold potentialDeriv; fun_prop

/-- The regularized series agrees with Bessel J of order zero. -/
private lemma kernel_eq_bessel (q z : ℂ) (t : ℝ) :
    kernel q z t = besselJ 0 (2 * (q * ((Real.cos t : ℂ) ^ 2 - sin z ^ 2)) ^ (1 / 2 : ℂ)) := by
  have h : kernelArgument q z t = -(q * ((Real.cos t : ℂ) ^ 2 - sin z ^ 2)) := by
    unfold kernelArgument
    rw [Complex.cos_two_mul (t : ℂ), Complex.cos_two_mul z, ← Complex.ofReal_cos]
    linear_combination -q * Complex.sin_sq_add_cos_sq z
  rw [kernel, h, besselKernelSeries_eq_besselJ]


/-- Differentiate the forcing of the second-order Mathieu equation. -/
private lemma hasDerivAt_potential_mul {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (fun t : ℝ => potential q a t * f t)
      (potentialDeriv q t * f t + potential q a t * f' t) t :=
  ((hasDerivAt_potential q a t).comp_ofReal.mul (hf t))

/-- Green integration with the derivative of the angular solution. -/
private lemma integral_kernelZZ_mul_deriv {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (potential q a t * f t) t) (z : ℂ) (b : ℝ) :
    let flux (t : ℝ) := kernelT q z t * f' t - kernel q z t * (potential q a t * f t)
    ∫ t in (0 : ℝ)..b, kernelZZ q z t * f' t =
      potential q a z * (∫ t in (0 : ℝ)..b, kernel q z t * f' t) +
        (∫ t in (0 : ℝ)..b, kernel q z t * (potentialDeriv q t * f t)) + flux b - flux 0 := by
  let flux (t : ℝ) := kernelT q z t * f' t - kernel q z t * (potential q a t * f t)
  let df (t : ℝ) := kernelTT q z t * f' t -
    kernel q z t * (potentialDeriv q t * f t + potential q a t * f' t)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hd : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hK : Continuous (kernel q z) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kernel_right q z t).continuousAt
  have hc : Continuous df := ((continuous_kernelTT q z).mul hd).sub
    (hK.mul (((continuous_potentialDeriv_real q).mul hfc).add
      ((continuous_potential_real q a).mul hd)))
  have hdf (t : ℝ) : HasDerivAt flux (df t) t := by
    refine (((hasDerivAt_kernelT q z t).mul (hf' t)).sub
      ((hasDerivAt_kernel_right q z t).mul (hasDerivAt_potential_mul hf t))).congr_deriv ?_
    unfold df
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdf t)
    (hc.intervalIntegrable (μ := volume) 0 b)
  have he (t : ℝ) : kernelZZ q z t * f' t =
      (potential q a z * (kernel q z t * f' t) +
        kernel q z t * (potentialDeriv q t * f t)) + df t := by
    unfold df
    linear_combination f' t * kernel_pde q a z t
  change _ = _ + flux b - flux 0
  simp_rw [he]
  have h₁ := ((hK.mul hd).const_mul (potential q a z)).intervalIntegrable (μ := volume) 0 b
  have h₂ := (hK.mul ((continuous_potentialDeriv_real q).mul hfc)).intervalIntegrable
    (μ := volume) 0 b
  simp only [Pi.mul_apply] at h₁
  change IntervalIntegrable (fun t : ℝ => kernel q z t * (potentialDeriv q t * f t))
    volume 0 b at h₂
  rw [intervalIntegral.integral_add (h₁.add h₂) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, hI, add_sub_assoc]

/-- The potential-derivative forcing reduces to a boundary term and the original integral. -/
private lemma integral_kernelZ_mul_potentialDeriv {q : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'c : Continuous f') (z : ℂ) (b : ℝ) :
    ∫ t in (0 : ℝ)..b, kernelZ q z t * (potentialDeriv q t * f t) =
      potentialDeriv q z * (kernel q z b * f b - kernel q z 0 * f 0 -
        ∫ t in (0 : ℝ)..b, kernel q z t * f' t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hK : Continuous (kernel q z) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kernel_right q z t).continuousAt
  have hT : Continuous (kernelT q z) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kernelT q z t).continuousAt
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := kernel q z) (u' := f') (v' := kernelT q z) (a := 0) (b := b)
    hfc.continuousOn hK.continuousOn (fun t _ => hf t) (fun t _ => hasDerivAt_kernel_right q z t)
    (hf'c.intervalIntegrable _ _) (hT.intervalIntegrable _ _)
  have H' : (∫ t in (0 : ℝ)..b, kernelT q z t * f t) =
      kernel q z b * f b - kernel q z 0 * f 0 - ∫ t in (0 : ℝ)..b, kernel q z t * f' t := by
    simp_rw [mul_comm (f _) (kernelT q z _), mul_comm (f _) (kernel q z _),
      mul_comm (f' _) (kernel q z _)] at H
    exact H
  have he (t : ℝ) : kernelZ q z t * (potentialDeriv q t * f t) =
      potentialDeriv q z * (kernelT q z t * f t) := by
    rw [← mul_assoc, kernel_potentialDeriv, mul_assoc]
  simp_rw [he, intervalIntegral.integral_const_mul, H']

/-- The fixed-endpoint integral against the derivative of the angular solution. -/
private def fullIntegral (q : ℂ) (f' : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), kernel q z t * f' t

/-- The spectral derivative of the fixed-endpoint integral. -/
private def fullIntegralDerivative (q : ℂ) (f' : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), kernelZ q z t * f' t

/-- The forcing caused by differentiating the angular equation. -/
private def fullIntegralForcing (q : ℂ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), kernel q z t * (potentialDeriv q t * f t)

/-- Differentiate the fixed-endpoint integral under the integral sign. -/
private lemma hasDerivAt_fullIntegral {q : ℂ} {f' : ℝ → ℂ} (hf' : Continuous f') (z : ℂ) :
    HasDerivAt (fullIntegral q f') (fullIntegralDerivative q f' z) z :=
  hasDerivAt_intervalIntegral_of_continuous_kernel
    (fun z t => (hasDerivAt_kernel_left q z t).mul_const (f' t))
    ((continuous_kernel q).mul (hf'.comp continuous_snd))
    ((continuous_kernelZ q).mul (hf'.comp continuous_snd)) z

/-- The second derivative is the Mathieu expression plus the forcing. -/
private lemma hasDerivAt_fullIntegralDerivative {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (potential q a t * f t) t)
    (h₀ : f 0 = 0) (hL : f (π / 2) = 0) (z : ℂ) :
    HasDerivAt (fullIntegralDerivative q f')
      (potential q a z * fullIntegral q f' z + fullIntegralForcing q f z) z := by
  have hd : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have H := hasDerivAt_intervalIntegral_of_continuous_kernel (a := 0) (b := π / 2)
    (fun z t => (hasDerivAt_kernelZ q z t).mul_const (f' t))
    ((continuous_kernelZ q).mul (hd.comp continuous_snd))
    ((continuous_kernelZZ q).mul (hd.comp continuous_snd)) z
  refine H.congr_deriv ?_
  have h := integral_kernelZZ_mul_deriv hf hf' z (π / 2)
  dsimp only at h
  simpa only [kernelT_zero, kernelT_half_pi, zero_mul, h₀, hL, mul_zero, sub_zero,
    add_zero, fullIntegral, fullIntegralForcing] using h

/-- Differentiating the forcing cancels the derivative of the spectral coefficient. -/
private lemma hasDerivAt_fullIntegralForcing {q : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'c : Continuous f')
    (h₀ : f 0 = 0) (hL : f (π / 2) = 0) (z : ℂ) :
    HasDerivAt (fullIntegralForcing q f) (-(potentialDeriv q z * fullIntegral q f' z)) z := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hc := (continuous_potentialDeriv_real q).mul hfc
  have H := hasDerivAt_intervalIntegral_of_continuous_kernel (a := 0) (b := π / 2)
    (fun z t => (hasDerivAt_kernel_left q z t).mul_const (potentialDeriv q t * f t))
    ((continuous_kernel q).mul (hc.comp continuous_snd))
    ((continuous_kernelZ q).mul (hc.comp continuous_snd)) z
  refine H.congr_deriv ?_
  simpa only [h₀, hL, mul_zero, sub_zero, zero_sub, mul_neg, fullIntegral] using
    integral_kernelZ_mul_potentialDeriv hf hf'c z (π / 2)

/-- The derivative of the fixed-endpoint integral solves Mathieu’s equation. -/
private lemma isMathieuSolution_fullIntegralDerivative {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (potential q a t * f t) t)
    (h₀ : f 0 = 0) (hL : f (π / 2) = 0) :
    IsMathieuSolution a q (fullIntegralDerivative q f') := by
  have hfc : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have h (z : ℂ) := hasDerivAt_fullIntegralDerivative hf hf' h₀ hL z
  refine ⟨fun z => (h z).differentiableAt, fun z => ?_⟩
  rw [funext fun z => (h z).deriv]
  have H := ((hasDerivAt_potential q a z).mul (hasDerivAt_fullIntegral (q := q) hfc z)).add
    (hasDerivAt_fullIntegralForcing (q := q) hf hfc h₀ hL z)
  convert H using 1
  unfold potential
  ring

/-- The integral up to the characteristic line. -/
private def movingIntegral (q : ℂ) (f' : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2 - x), kernel q x t * f' t

/-- The derivative along the moving endpoint, including its endpoint contribution. -/
private def movingIntegralDerivative (q : ℂ) (f' : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..(π / 2 - x), kernelZ q x t * f' t) - f' (π / 2 - x)

/-- The angular forcing integrated up to the characteristic line. -/
private def movingIntegralForcing (q : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2 - x), kernel q x t * (potentialDeriv q t * f t)

/-- The characteristic endpoint contributes the negative angular derivative. -/
private lemma hasDerivAt_movingIntegral {q : ℂ} {f' : ℝ → ℂ} (hf'c : Continuous f') (x : ℝ) :
    HasDerivAt (movingIntegral q f') (movingIntegralDerivative q f' x) x := by
  have H := hasDerivAt_integral_sub_kernel
    (fun z t => (hasDerivAt_kernel_left q z t).mul_const (f' t))
    ((continuous_kernel q).mul (hf'c.comp continuous_snd))
    ((continuous_kernelZ q).mul (hf'c.comp continuous_snd)) (π / 2) x
  unfold movingIntegral
  simpa only [kernel_edge, one_mul, movingIntegralDerivative] using H

/-- Green integration gives the second derivative on the characteristic triangle. -/
private lemma hasDerivAt_movingIntegralDerivative {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (potential q a t * f t) t)
    (h₀ : f 0 = 0) (x : ℝ) :
    HasDerivAt (movingIntegralDerivative q f')
      (potential q a x * movingIntegral q f' x + movingIntegralForcing q f x) x := by
  have hfc : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have H := hasDerivAt_integral_sub_kernel
    (fun z t => (hasDerivAt_kernelZ q z t).mul_const (f' t))
    ((continuous_kernelZ q).mul (hfc.comp continuous_snd))
    ((continuous_kernelZZ q).mul (hfc.comp continuous_snd)) (π / 2) x
  have hD : HasDerivAt (fun x : ℝ => f' (π / 2 - x))
      (-(potential q a (π / 2 - x : ℝ) * f (π / 2 - x))) x := by
    change HasDerivAt (f' ∘ (π / 2 - ·)) _ x
    simpa only [neg_one_smul] using (hf' (π / 2 - x)).scomp x
      ((hasDerivAt_id' x).const_sub (π / 2))
  refine (H.sub hD).congr_deriv ?_
  have h := integral_kernelZZ_mul_deriv hf hf' (x : ℂ) (π / 2 - x)
  dsimp only at h
  rw [kernel_edge, ← kernel_partialDeriv_edge, kernelT_zero, h₀, zero_mul, mul_zero,
    mul_zero, sub_zero, one_mul] at h
  unfold movingIntegral movingIntegralForcing
  linear_combination h

/-- Reflection of the potential derivative cancels the moving endpoint forcing. -/
private lemma hasDerivAt_movingIntegralForcing {q : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'c : Continuous f')
    (h₀ : f 0 = 0) (x : ℝ) :
    HasDerivAt (movingIntegralForcing q f) (-(potentialDeriv q x * movingIntegral q f' x)) x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hc := (continuous_potentialDeriv_real q).mul hfc
  have H := hasDerivAt_integral_sub_kernel
    (fun z t => (hasDerivAt_kernel_left q z t).mul_const (potentialDeriv q t * f t))
    ((continuous_kernel q).mul (hc.comp continuous_snd))
    ((continuous_kernelZ q).mul (hc.comp continuous_snd)) (π / 2) x
  refine H.congr_deriv ?_
  have h := integral_kernelZ_mul_potentialDeriv (q := q) hf hf'c (x : ℂ) (π / 2 - x)
  rw [kernel_edge, h₀, one_mul, mul_zero, sub_zero] at h
  rw [potentialDeriv_edge, kernel_edge, one_mul, h]
  unfold movingIntegral
  ring

/-- The derivative along the moving endpoint solves the homogeneous equation. -/
private lemma hasDerivAt_movingIntegralSecondDerivative {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (h₀ : f 0 = 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => potential q a x * movingIntegral q f' x + movingIntegralForcing q f x)
      (potential q a x * movingIntegralDerivative q f' x) x :=
  ((((hasDerivAt_potential q a x).comp_ofReal).mul (hasDerivAt_movingIntegral hf' x)).add
    (hasDerivAt_movingIntegralForcing hf hf' h₀ x)).congr_deriv (by ring)

/-- A constant Wronskian gives the initial derivative in terms of the quarter-period data. -/
private lemma deriv_fullIntegralDerivative_zero {q a : ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (potential q a t * f t) t)
    (h₀ : f 0 = 0) (hL : f (π / 2) = 0) :
    deriv (fullIntegralDerivative q f') 0 = deriv (mathieuWI a q) (π / 2) * f' 0 := by
  let L : ℝ := π / 2
  let U := movingIntegralDerivative q f'
  let U' (x : ℝ) := potential q a x * movingIntegral q f' x + movingIntegralForcing q f x
  let v (x : ℝ) := mathieuWI a q x
  let v' (x : ℝ) := deriv (mathieuWI a q) x
  have hd : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hU (x : ℝ) : HasDerivAt U (U' x) x := hasDerivAt_movingIntegralDerivative hf hf' h₀ x
  have hU' (x : ℝ) : HasDerivAt U' (potential q a x * U x) x :=
    hasDerivAt_movingIntegralSecondDerivative hf hd h₀ x
  have hv (x : ℝ) : HasDerivAt v (v' x) x :=
    ((isMathieuSolution_mathieuWI a q).differentiable (x : ℂ)).hasDerivAt.comp_ofReal
  have hv' (x : ℝ) : HasDerivAt v' (potential q a x * v x) x :=
    ((isMathieuSolution_mathieuWI a q).hasDerivAt_deriv (x : ℂ)).comp_ofReal
  let W (x : ℝ) := v x * U' x - v' x * U x
  have hW (x : ℝ) : HasDerivAt W 0 x :=
    (((hv x).mul (hU' x)).sub ((hv' x).mul (hU x))).congr_deriv (by ring)
  have he := is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt)
    (fun x => (hW x).deriv) 0 L
  have hv₀ : v 0 = 1 := by simpa only [v, ofReal_zero] using mathieuWI_apply_zero a q
  have hv'₀ : v' 0 = 0 := by simpa only [v', ofReal_zero] using deriv_mathieuWI_apply_zero a q
  have hU₀ : U' 0 = deriv (fullIntegralDerivative q f') 0 := by
    rw [(hasDerivAt_fullIntegralDerivative hf hf' h₀ hL 0).deriv]
    simp only [U', movingIntegral, movingIntegralForcing, fullIntegral, fullIntegralForcing,
      sub_zero, ofReal_zero]
  have hUL : U L = -f' 0 := by
    simp only [U, L, movingIntegralDerivative, sub_self, intervalIntegral.integral_same, zero_sub]
  have hU'L : U' L = 0 := by
    simp only [U', L, movingIntegral, movingIntegralForcing, sub_self,
      intervalIntegral.integral_same, mul_zero, add_zero]
  change v 0 * U' 0 - v' 0 * U 0 = v L * U' L - v' L * U L at he
  rw [hv₀, hv'₀, hU₀, hUL, hU'L, one_mul, zero_mul, mul_zero, sub_zero, mul_neg,
    zero_sub, neg_neg] at he
  simpa only [v', L, ofReal_div, ofReal_ofNat] using he

/-- Differentiate the Bessel kernel integral against the derivative of an even-index
Mathieu sine function. The resulting odd solution is normalized by the derivative
of the fundamental even solution at the quarter period. -/
theorem hasDerivAt_integral_besselJ_mathieuSe_even (n : ℕ) (q : ℝ) (z : ℂ) :
    HasDerivAt (fun z => ∫ t in (0 : ℝ)..(π / 2),
      besselJ 0 (2 * ((q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin z ^ 2)) ^ (1 / 2 : ℂ)) *
        deriv (fun w => mathieuSe (2 * n + 2) w q) t)
      (deriv (mathieuWI (mathieuB (2 * n + 2) q) q) (π / 2) * mathieuSe (2 * n + 2) z q) z := by
  let a := (mathieuB (2 * n + 2) q : ℂ)
  let f (t : ℝ) := mathieuSe (2 * n + 2) t q
  let f' (t : ℝ) := deriv (fun w => mathieuSe (2 * n + 2) w q) t
  have hf (t : ℝ) : HasDerivAt f (f' t) t := hasDerivAt_mathieuSe_ofReal _ _ _
  have hf' (t : ℝ) : HasDerivAt f' (potential q a t * f t) t :=
    hasDerivAt_deriv_mathieuSe_ofReal _ _ _
  have h₀ : f 0 = 0 := by simpa only [f, ofReal_zero] using mathieuSe_zero (2 * n + 2) q
  have hL : f (π / 2) = 0 := mathieuSe_even_pi_div_two n q
  have hg := isMathieuSolution_fullIntegralDerivative hf hf' h₀ hL
  have hodd (z : ℂ) : fullIntegralDerivative q f' (-z) = -fullIntegralDerivative q f' z := by
    simp only [fullIntegralDerivative, kernelZ_neg, neg_mul, intervalIntegral.integral_neg]
  have hG := eq_mul_mathieuSe_of_odd hg hodd z
  have hd₀ := deriv_fullIntegralDerivative_zero hf hf' h₀ hL
  have hf'₀ : f' 0 ≠ 0 := by
    rw [show f' 0 = deriv (fun w => mathieuSe (2 * n + 2) w q) 0 by rfl, deriv_mathieuSe_zero]
    exact ofReal_ne_zero.mpr (mathieuSeDerivZero_pos (2 * n + 2) q).ne'
  rw [hd₀, ← show f' 0 = deriv (fun w => mathieuSe (2 * n + 2) w q) 0 by rfl,
    mul_div_cancel_right₀ _ hf'₀] at hG
  have hc : Continuous f' := continuous_iff_continuousAt.2 fun t => (hf' t).continuousAt
  have h := (hasDerivAt_fullIntegral hc z).congr_deriv hG
  have he : fullIntegral q f' = fun z => ∫ t in (0 : ℝ)..(π / 2),
      besselJ 0 (2 * ((q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin z ^ 2)) ^ (1 / 2 : ℂ)) * f' t := by
    funext z
    unfold fullIntegral
    simp_rw [kernel_eq_bessel]
  rw [he] at h
  exact h

end DLMF.Mathieu.SineKernel
