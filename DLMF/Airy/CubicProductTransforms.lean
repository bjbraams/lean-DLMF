/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Properties
public import DLMF.Airy.CubicProductRays
import DLMF.Airy.SquareTools
import DLMF.Airy.IntegralRepresentations
import DLMF.Airy.Integrals.PrimitivesAndLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Laplace transforms for the cubic Airy product

The Gaussian average of Ai gives the bilateral Laplace transform of Ai squared.
The Airy ray integral for Ai + i Bi is moved to a positive abscissa so that
Fubini's theorem applies to each of its contributions after damping the product.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Airy.CubicProducts

/-- Cube of the scaling factor in the cubic integral. -/
private theorem scale_cube :
    (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = 4 := by
  rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Half-line Gaussian integral for a complex rate with positive real part. -/
private theorem gaussian_factor {p : ℂ} (hp : 0 < p.re) :
    (∫ t : ℝ in Ioi 0, exp (-p * (t : ℂ)^2)) =
      (Real.sqrt π : ℂ) * p ^ (-(1 / 2) : ℂ) / 2 := by
  rw [integral_gaussian_complex_Ioi hp, div_eq_mul_inv (π : ℂ),
    TauCeti.ofReal_mul_cpow Real.pi_pos.le]
  have hInv : (p⁻¹) ^ (1 / 2 : ℂ) = p ^ (-(1 / 2) : ℂ) := by
    rw [← cpow_neg_one p, ← cpow_mul]
    · ring_nf
    · simp only [mul_neg, mul_one, neg_im, log_im]
      exact neg_lt_neg (arg_lt_pi_iff.mpr (Or.inl hp.le))
    · simp only [mul_neg, mul_one, neg_im, log_im]
      linarith [neg_pi_lt_arg p]
  rw [hInv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]

/-- The bilateral Laplace transform of Ai squared, obtained from its Gaussian average. -/
theorem airyAi_sq_bilateral_laplace {p : ℂ} (hp : 0 < p.re) :
    Integrable (fun x : ℝ => exp (p * x) * airyAi x ^ 2) ∧
      (∫ x : ℝ, exp (p * x) * airyAi x ^ 2) =
        exp (p ^ 3 / 12) * p ^ (-(1 / 2) : ℂ) / (2 * Real.sqrt π) := by
  let c : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  let A (x : ℝ) := airyAi x
  let f (z : ℂ) (x : ℝ) := exp (z * x) * A x
  let K (t x : ℝ) := exp (p * x) * A (c * (x + t ^ 2))
  let j (t : ℝ) := exp (-p * (t : ℂ) ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₀ : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hpc : 0 < (p / (c : ℂ)).re := by
    rw [div_eq_mul_inv, ← ofReal_inv, re_mul_ofReal]
    exact mul_pos hp (inv_pos.mpr hc)
  have hF := airyAi_bilateral_laplace hpc
  have hS : Integrable (fun x : ℝ => f (p / c) (c * x)) :=
    (integrable_comp_mul_left_iff _ hc.ne').mpr hF.1
  have hJ : Integrable j := integrable_cexp_neg_mul_sq hp
  have hFac (t x : ℝ) : K t x = j t * f (p / c) (c * (x + t ^ 2)) := by
    dsimp only [K, j, f]
    push_cast
    rw [← mul_assoc, ← exp_add]
    congr 2
    field_simp [hc₀]
    ring
  have hP : Integrable (fun u : ℝ × ℝ => K u.1 u.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hAc : Continuous A := differentiable_airyAi.continuous.comp continuous_ofReal
    have hK : Continuous (fun u : ℝ × ℝ => K u.1 u.2) := by unfold K; fun_prop
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun t => by
        simp_rw [hFac]
        exact ((hS.comp_add_right (t ^ 2)).const_mul (j t))
    · simp_rw [hFac, norm_mul, integral_const_mul,
        integral_add_right_eq_self (fun x : ℝ => ‖f (p / c) (c * x)‖)]
      exact (hJ.norm.mul_const _).integrableOn
  have hA (x : ℝ) : exp (p * x) * A x ^ 2 =
      (c / π : ℝ) * (∫ t : ℝ in Ioi 0, K t x) := by
    change exp (p * x) * airyAi x ^ 2 = _
    rw [(airyAi_sq_eq_integral x).2, ← mul_left_comm, ← integral_const_mul]
  change Integrable (fun x : ℝ => exp (p * x) * A x ^ 2) ∧
      (∫ x : ℝ, exp (p * x) * A x ^ 2) = _
  constructor
  · simp_rw [hA]
    exact hP.integral_prod_right.const_mul _
  calc
    _ = (c / π : ℝ) * ∫ t : ℝ in Ioi 0, ∫ x : ℝ, K t x := by
      simp_rw [hA]
      rw [integral_const_mul, integral_integral_swap (f := fun x t => K t x) hP.swap]
    _ = _ := by
      simp_rw [hFac, integral_const_mul,
        integral_add_right_eq_self (fun x : ℝ => f (p / c) (c * x))]
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
      change _ * (∫ t : ℝ in Ioi 0, j t * ((c⁻¹ : ℝ) * ∫ x : ℝ, f (p / c) x)) = _
      rw [show (∫ x : ℝ, f (p / c) x) = exp ((p / (c : ℂ)) ^ 3 / 3) from hF.2,
        integral_mul_const, show (∫ t : ℝ in Ioi 0, j t) = _ from gaussian_factor hp]
      have hsc : (c : ℂ) ^ 3 = 4 := scale_cube
      rw [div_pow, hsc, div_div]
      norm_num
      have hπ : (π : ℂ) = (Real.sqrt π : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
      have hR : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [hπ]
      field_simp [hc₀, hR]

open IntegralRepresentation

/-- Real part of the kernel exponent along a vertical contour. -/
private theorem re_kernelExponent_vertical (x c y : ℝ) :
    (((c : ℂ) + y * I) ^ 3 / 3 - (x : ℂ) * (c + y * I)).re =
      c ^ 3 / 3 - x * c - c * y ^ 2 := by
  have H (z : ℂ) : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    rw [pow_succ, sq, mul_re, mul_re, mul_im]
    ring
  rw [sub_re, div_ofNat_re, H]
  simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

/-- Real part of the exponent difference on a vertical contour. -/
private theorem re_kernelExponent_vertical_sub (x c y : ℝ) :
    (((c : ℂ) - y * I) ^ 3 / 3 - (x : ℂ) * (c - y * I)).re =
      c ^ 3 / 3 - x * c - c * y ^ 2 := by
  simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg, neg_sq] using
    re_kernelExponent_vertical x c (-y)

/-- Integrability along the shifted vertical contour. -/
private theorem integrable_shiftedVertical (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => kernel x ((c : ℂ) - t * I)) := by
  refine ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c ^ 3 / 3 - x * c))).mono'
    ((continuous_kernel x).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall
      fun t => ?_)
  rw [kernel_def, norm_exp, re_kernelExponent_vertical_sub, sub_eq_add_neg, Real.exp_add, neg_mul]

/-- Vanishing of the horizontal contributions at infinity. -/
private theorem tendsto_shiftedHorizontal (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..c, kernel x ((t : ℂ) - R * I)) atTop (𝓝 0) := by
  let C := Real.exp (c ^ 3 / 3 + |x| * c)
  apply squeeze_zero_norm' (a := fun R : ℝ => C / R ^ 2) ?_
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR₀ : 0 < R ^ 2 := by positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..c, C * Real.exp (-(R ^ 2 * t)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hc.le (Eventually.of_forall fun
        t ht => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      change _ ≤ Real.exp (c ^ 3 / 3 + |x| * c) * _
      rw [kernel_def, norm_exp, re_kernelExponent_vertical_sub, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht₀ := ht.1.le
      have ht₁ := ht.2
      have h₁ := pow_le_pow_left₀ ht₀ ht₁ 3
      have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs x) ht₀
      have h₃ := mul_le_mul_of_nonneg_left ht₁ (abs_nonneg x)
      linarith
    _ = C * ∫ t in (0 : ℝ)..c, Real.exp (-(R ^ 2 * t)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ C * (1 / R ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_exp_neg_le hR₀ c) (Real.exp_pos _).le
    _ = _ := by ring

/-- Moving the descending imaginary ray to a positive real abscissa adds the real segment. -/
private theorem w_eq_shiftedVertical (x : ℝ) {c : ℝ} (hc : 0 < c) :
    w x = (∫ t in (0 : ℝ)..c, kernel x t) -
      I * (∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t * I)) := by
  obtain ⟨P, hP⟩ := kernel_primitive x
  have hFc := continuous_kernel x
  have he (R : ℝ) :
      (-I) * (∫ t in (0 : ℝ)..R, oscillatory x t) =
       (∫ t in (0 : ℝ)..c, kernel x t) -
         I * (∫ t in (0 : ℝ)..R, kernel x ((c : ℂ) - t * I)) -
         ∫ t in (0 : ℝ)..c, kernel x ((t : ℂ) - R * I) := by
    have hOsc (t : ℝ) : oscillatory x t = kernel x (-((t : ℂ) * I)) := by
      rw [oscillatory_def, kernel_def]
      congr 1
      have hi : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
      rw [neg_pow, mul_pow, hi]
      ring
    have H₀ : (-I) * (∫ t in (0 : ℝ)..R, oscillatory x t) =
        P (-((R : ℂ) * I)) - P 0 := by
      rw [← intervalIntegral.integral_const_mul]
      simpa only [ofReal_zero, zero_mul, add_zero, zero_add, mul_neg, neg_zero, hOsc] using
        integral_line hP hFc 0 (-I) 0 R
    have H₁ : (∫ t in (0 : ℝ)..c, kernel x t) = P c - P 0 := by
      simpa only [ofReal_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] using
        integral_line hP hFc 0 1 0 c
    have H₂ : (-I) * (∫ t in (0 : ℝ)..R, kernel x ((c : ℂ) - t * I)) =
        P ((c : ℂ) - R * I) - P c := by
      rw [← intervalIntegral.integral_const_mul]
      simpa only [ofReal_zero, zero_mul, add_zero, mul_neg, ← sub_eq_add_neg, sub_zero] using
        integral_line hP hFc c (-I) 0 R
    have H₃ : (∫ t in (0 : ℝ)..c, kernel x ((t : ℂ) - R * I)) =
        P ((c : ℂ) - R * I) - P (-((R : ℂ) * I)) := by
      simpa only [ofReal_zero, zero_mul, add_zero, mul_one, one_mul, neg_mul,
        ← sub_eq_add_neg, neg_add_eq_sub] using integral_line hP hFc (-(R : ℂ) * I) 1 0 c
    rw [show -I * (∫ t in (0 : ℝ)..R, kernel x ((c : ℂ) - t * I)) =
      -(I * (∫ t in (0 : ℝ)..R, kernel x ((c : ℂ) - t * I))) from neg_mul _ _] at H₂
    rw [H₀, H₁, H₃]
    linear_combination -H₂
  have hL := (tendsto_oscillatory x).const_mul (-I)
  have heL : -I * (I * w x) = w x := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [heL] at hL
  have hR := ((intervalIntegral_tendsto_integral_Ioi 0 (integrable_shiftedVertical x
    hc).integrableOn
    tendsto_id).const_mul I).const_sub (∫ t in (0 : ℝ)..c, kernel x t)
  have h := hR.sub (tendsto_shiftedHorizontal x hc)
  rw [sub_zero] at h
  exact tendsto_nhds_unique hL (h.congr fun R => (he R).symm)

/-- Identity obtained by shifting the real integration line. -/
private theorem shiftedReal_eq (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t)) =
      (∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) +
        (∫ t in (0 : ℝ)..c, kernel x t) := by
  let f (t : ℝ) := kernel x t
  have hf : Continuous f := (continuous_kernel x).comp continuous_ofReal
  have hF : IntegrableOn f (Iic c) := by
    rw [← Iic_union_Ioc_eq_Iic hc.le, integrableOn_union]
    refine ⟨?_, hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩
    have H := (airyBi_real_integral x).1
    have He : IntegrableOn (fun t : ℝ => f (-t)) (Ioi 0) := by
      convert H using 1
      funext t
      simp only [f, kernel_def, ofReal_neg]
      congr 1
      ring
    have He' : IntegrableOn (fun t : ℝ => f (-t)) (Ici 0) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have e : MeasurableEmbedding (fun t : ℝ => -t) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), e.integrableOn_map_iff]
    simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero] using He'
  have hp : (fun t : ℝ => t + c) ⁻¹' Iic c = Iic 0 := by
    ext t
    change t + c ≤ c ↔ t ≤ 0
    exact add_le_iff_nonpos_left
  have H := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding f (Iic c)
  rw [hp] at H
  have h₁ : (∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t)) = ∫ t in Iic c, f t := by
    have H₀ := integral_comp_neg_Ioi 0 (fun t : ℝ => f (t + c))
    simp only [neg_zero] at H₀
    calc
      _ = ∫ t in Ioi (0 : ℝ), f (-t + c) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        change kernel x ((c : ℂ) - t) = kernel x ((-t + c : ℝ) : ℂ)
        rw [ofReal_add, ofReal_neg, neg_add_eq_sub]
      _ = _ := H₀.trans H
  have hSplit : (∫ t in Iic c, f t) =
       (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..c, f t := by
    have hd : Disjoint (Iic (0 : ℝ)) (Ioc 0 c) := Iic_disjoint_Ioc le_rfl
    have H := setIntegral_union hd measurableSet_Ioc
      (hF.mono_set (Iic_subset_Iic.mpr hc.le)) (hF.mono_set Ioc_subset_Iic_self)
    rw [Iic_union_Ioc_eq_Iic hc.le, ← intervalIntegral.integral_of_le hc.le] at H
    exact H
  have hNeg : (∫ t in Iic (0 : ℝ), f t) =
      (∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, f (-t) := by simpa only [neg_zero] using (integral_comp_neg_Ioi
        0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        change kernel x ((-(t : ℝ) : ℝ) : ℂ) = _
        rw [kernel_def, ofReal_neg]
        congr 1
        ring
  exact h₁.trans (hSplit.trans (congrArg (fun z => z + ∫ t in (0 : ℝ)..c, f t) hNeg))

/-- A descending vertical ray through `c>0` and the real ray to its left give
`π(Ai(x)+i Bi(x))`. The real ray absorbs the connector from zero to `c`. -/
private theorem pi_airyAi_add_I_airyBi_eq_rays (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (π : ℂ) * (airyAi x + I * airyBi x) =
      (∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t * I)) +
        I * ∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t) := by
  have hA := pi_airyAi x
  have hB := pi_airyBi x
  have hW := w_eq_shiftedVertical x hc
  have hR := shiftedReal_eq x hc
  have h (z : ℂ) : -(z.im : ℂ) + I * (z.re : ℂ) = I * z := by
    apply Complex.ext <;> simp
  rw [mul_add, mul_left_comm (π : ℂ), hA, eq_add_of_sub_eq hB, mul_add,
    ← add_assoc, ofReal_neg, h (w x), hW, hR, mul_add, mul_sub]
  linear_combination -(∫ t in Ioi (0 : ℝ), kernel x ((c : ℂ) - t * I)) * I_sq

open IntegralRepresentation

/-- The cubic Airy product `Ai²(Ai+i Bi)`. -/
@[expose]
def airyCubicProduct (x : ℝ) : ℂ := airyAi x ^ 2 * (airyAi x + I * airyBi x)

/-- Weighted Airy square times the cubic contour kernel. -/
private def airyCubicFubiniKernel (δ : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  exp ((δ : ℂ) * x) * airyAi x ^ 2 * kernel x s

/-- Separate the variables of the weighted cubic kernel. -/
private theorem airyCubicFubiniKernel_factor (δ : ℝ) (s : ℂ) (x : ℝ) :
    airyCubicFubiniKernel δ s x =
      exp (s ^ 3 / 3) * (exp (((δ : ℂ) - s) * x) * airyAi x ^ 2) := by
  rw [airyCubicFubiniKernel, kernel_def]
  have h : exp ((δ : ℂ) * x) * exp (s ^ 3 / 3 - (x : ℂ) * s) =
      exp (s ^ 3 / 3) * exp (((δ : ℂ) - s) * x) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  linear_combination airyAi x ^ 2 * h

/-- Norm of the Laplace transform of the Airy square. -/
private theorem airySquareLaplace_norm (p : ℂ) (x : ℝ) :
    ‖exp (p * x) * airyAi x ^ 2‖ =
      Real.exp (p.re * x) * DLMF.Airy.Real.airyAi x ^ 2 := by
  rw [norm_mul, norm_exp, re_mul_ofReal, airyAi_ofReal_eq, norm_pow, norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Integrate the absolute value of the weighted cubic kernel. -/
private theorem integral_norm_airyCubicFubiniKernel (δ : ℝ) (s : ℂ) (h : s.re < δ) :
    (∫ x : ℝ, ‖airyCubicFubiniKernel δ s x‖) =
      Real.exp ((s ^ 3 / 3).re) *
        ‖exp ((((δ - s.re : ℝ) : ℂ)) ^ 3 / 12) *
          (((δ - s.re : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) / (2 * Real.sqrt π)‖ := by
  let d := δ - s.re
  have hd : 0 < d := sub_pos.mpr h
  have hF := airyAi_sq_bilateral_laplace (p := (d : ℂ)) (by simpa only [ofReal_re] using hd)
  have he (x : ℝ) :
      ‖exp (((δ : ℂ) - s) * x) * airyAi x ^ 2‖ =
        Real.exp (d * x) * DLMF.Airy.Real.airyAi x ^ 2 := by
    rw [airySquareLaplace_norm]
    rfl
  have hI : (∫ x : ℝ, exp ((d : ℂ) * x) * airyAi x ^ 2) =
      ((∫ x : ℝ, Real.exp (d * x) * DLMF.Airy.Real.airyAi x ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    rw [airyAi_ofReal_eq, ofReal_mul, ofReal_exp, ofReal_mul, ofReal_pow]
  have hN := congrArg (fun z : ℂ => ‖z‖) (hI.symm.trans hF.2)
  change ‖((∫ x : ℝ, Real.exp (d * x) * DLMF.Airy.Real.airyAi x ^ 2 : ℝ) : ℂ)‖ = _ at hN
  rw [norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => by positivity))] at hN
  have hn (x : ℝ) : ‖airyCubicFubiniKernel δ s x‖ =
      Real.exp ((s ^ 3 / 3).re) * (Real.exp (d * x) * DLMF.Airy.Real.airyAi x ^ 2) := by
    rw [airyCubicFubiniKernel_factor, norm_mul, norm_exp (s ^ 3 / 3), he]
  simp_rw [hn]
  rw [integral_const_mul, hN]

/-- Evaluate the inner integral using the Airy square transform. -/
private theorem integral_airyCubicFubiniKernel (δ : ℝ) (s : ℂ) (h : s.re < δ) :
    (∫ x : ℝ, airyCubicFubiniKernel δ s x) =
      productLaplaceKernel δ s / (2 * Real.sqrt π) := by
  simp_rw [airyCubicFubiniKernel_factor, integral_const_mul]
  have hp : 0 < ((δ : ℂ) - s).re := by simp only [sub_re, ofReal_re]; linarith
  rw [(airyAi_sq_bilateral_laplace hp).2, productLaplaceKernel, exp_add]
  ring

/-- Joint integrability of the weighted cubic kernel. -/
private theorem integrable_prod_airyCubicFubiniKernel {δ : ℝ} {S : ℝ → ℂ}
    (hS : Continuous S) (h : ∀ t : ℝ, 0 < t → (S t).re < δ)
    (hM : IntegrableOn (fun t : ℝ => ∫ x : ℝ, ‖airyCubicFubiniKernel δ (S t) x‖) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (S p.1) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hA := differentiable_airyAi.continuous
  have hf : Continuous (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (S p.1) p.2) := by
    unfold airyCubicFubiniKernel kernel
    fun_prop
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, hM⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hγ : 0 < ((δ : ℂ) - S t).re := by
    rw [sub_re, ofReal_re]
    exact sub_pos.mpr (h t ht)
  simp_rw [airyCubicFubiniKernel_factor]
  exact ((airyAi_sq_bilateral_laplace hγ).1).const_mul _

/-- Interchange the Airy and contour integrations. -/
private theorem integral_airyCubicFubiniKernel_swap {δ : ℝ} {S : ℝ → ℂ}
    (h : ∀ t : ℝ, 0 < t → (S t).re < δ)
    (hI : Integrable (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (S p.1) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :
    (∫ x : ℝ, ∫ t : ℝ in Ioi 0, airyCubicFubiniKernel δ (S t) x) =
      (∫ t : ℝ in Ioi 0, productLaplaceKernel δ (S t)) / (2 * Real.sqrt π) := by
  rw [integral_integral_swap (f := fun x t => airyCubicFubiniKernel δ (S t) x) hI.swap]
  have hE : (∫ t : ℝ in Ioi 0, ∫ x : ℝ, airyCubicFubiniKernel δ (S t) x) =
      ∫ t : ℝ in Ioi 0, productLaplaceKernel δ (S t) / (2 * Real.sqrt π) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_airyCubicFubiniKernel δ
      (S t) (h t ht)
  rw [hE]
  simp_rw [div_eq_mul_inv, integral_mul_const]

/-- A positive exponential weight converts the cubic Airy product to two absolute ray
integrals by the bilateral Laplace transform of Ai squared. -/
theorem airyCubicProduct_damped {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    Integrable (fun x : ℝ => exp ((δ : ℂ) * x) * airyCubicProduct x) ∧
      (∫ x : ℝ, exp ((δ : ℂ) * x) * airyCubicProduct x) =
        ((∫ t : ℝ in Ioi 0, productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t * I)) +
          I * ∫ t : ℝ in Ioi 0, productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t)) /
            (2 * π * Real.sqrt π) := by
  let c := δ / 3
  let S (t : ℝ) := (c : ℂ) - (t : ℂ) * I
  let R (t : ℝ) := (c : ℂ) - (t : ℂ)
  let W (x : ℝ) := exp ((δ : ℂ) * x) * airyCubicProduct x
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c < δ := by change δ / 3 < δ; linarith
  have hS (t : ℝ) : (S t).re = c := by simp [S, sub_re, mul_re]
  have hR (t : ℝ) : (R t).re = c - t := by simp [R, sub_re]
  have hs (t : ℝ) (_ : 0 < t) : (S t).re < δ := (hS t).trans_lt hcd
  have hr (t : ℝ) (ht : 0 < t) : (R t).re < δ := by rw [hR]; linarith
  have hV : Integrable (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (S p.1) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    apply integrable_prod_airyCubicFubiniKernel (by unfold S; fun_prop) hs
    have H (t : ℝ) : (∫ x : ℝ, ‖airyCubicFubiniKernel δ (S t) x‖) =
        Real.exp (c ^ 3 / 3) * Real.exp (-(c * t ^ 2)) *
          ‖exp ((((δ - c : ℝ) : ℂ)) ^ 3 / 12) *
            (((δ - c : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) / (2 * Real.sqrt π)‖ := by
      rw [integral_norm_airyCubicFubiniKernel δ (S t) (by rw [hS]; exact hcd), hS]
      have hE : (((S t) ^ 3 / 3).re) = c ^ 3 / 3 - c * t ^ 2 := by
        simpa [S] using re_kernelExponent_vertical_sub 0 c t
      rw [hE, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    simp_rw [H]
    simpa only [neg_mul] using (((integrable_exp_neg_mul_sq hc).const_mul (Real.exp
      (c^3/3))).mul_const
      ‖exp (((δ - c : ℝ) : ℂ) ^ 3 / 12) * ((δ - c : ℝ) : ℂ) ^ (-(1/2) : ℂ) /
        (2 * Real.sqrt π)‖).integrableOn
  have hL : Integrable (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (R p.1) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    apply integrable_prod_airyCubicFubiniKernel (by unfold R; fun_prop) hr
    have hMeas : AEStronglyMeasurable (fun t : ℝ => ∫ x : ℝ, ‖airyCubicFubiniKernel δ (R t) x‖)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hA := differentiable_airyAi.continuous
      have hK : Continuous (fun p : ℝ × ℝ => airyCubicFubiniKernel δ (R p.1) p.2) := by
        unfold airyCubicFubiniKernel kernel R
        fun_prop
      exact hK.norm.aestronglyMeasurable.integral_prod_right'
    have hZ : 0 < ‖(2 * Real.sqrt π : ℂ)‖ := norm_pos_iff.mpr (mul_ne_zero
      two_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
    apply ((integrableOn_productKernel_bound (Real.exp 9) (by norm_num : (0 : ℝ) < 1 / 8)).div_const
      ‖(2 * Real.sqrt π : ℂ)‖).mono' hMeas
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      integral_norm_airyCubicFubiniKernel δ (R t) (hr t ht)]
    have he : (((δ - (R t).re : ℝ) : ℂ)) = (δ : ℂ) - R t := by
      rw [hR]
      change ((δ - (c - t) : ℝ) : ℂ) = (δ : ℂ) - (c - t)
      rw [ofReal_sub, ofReal_sub]
    rw [he, ← norm_exp, ← norm_mul, ← mul_div_assoc, ← mul_assoc, ← exp_add, ← productLaplaceKernel,
      norm_div]
    exact div_le_div_of_nonneg_right (norm_productKernel_real_le hδ.le h1 ht) hZ.le
  have hE (x : ℝ) : (π : ℂ) * W x =
      (∫ t : ℝ in Ioi 0, airyCubicFubiniKernel δ (S t) x) +
        I * ∫ t : ℝ in Ioi 0, airyCubicFubiniKernel δ (R t) x := by
    simp_rw [airyCubicFubiniKernel, integral_const_mul]
    simp only [W, airyCubicProduct, S, R]
    linear_combination (exp ((δ : ℂ) * x) * airyAi x ^ 2) * pi_airyAi_add_I_airyBi_eq_rays x hc
  have hW : Integrable W := by
    have he (x : ℝ) : W x = (π : ℂ)⁻¹ *
        ((∫ t : ℝ in Ioi 0, airyCubicFubiniKernel δ (S t) x) +
          I * ∫ t : ℝ in Ioi 0, airyCubicFubiniKernel δ (R t) x) := by
      rw [← hE, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
    change Integrable (fun x : ℝ => W x)
    simp_rw [he]
    exact (hV.integral_prod_right.add (hL.integral_prod_right.const_mul I)).const_mul _
  refine ⟨hW, ?_⟩
  have H := integral_congr_ae (μ := (volume : Measure ℝ)) (Eventually.of_forall hE)
  rw [integral_const_mul, integral_add hV.integral_prod_right (hL.integral_prod_right.const_mul I),
    integral_const_mul, integral_airyCubicFubiniKernel_swap hs hV,
    integral_airyCubicFubiniKernel_swap hr hL] at H
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  change (∫ x : ℝ, W x) = _
  field_simp [hπ, hP] at H ⊢
  simp only [S, R, c, mul_comm I] at H ⊢
  linear_combination H

end DLMF.Airy.CubicProducts
