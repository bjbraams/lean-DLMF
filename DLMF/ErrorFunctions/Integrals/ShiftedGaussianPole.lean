/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian integral on a shifted line below a pole

A Laplace representation of the pole and the Gaussian Fourier integral evaluate
the shifted contour integral. Positive displacement from the pole allows the formula
also when the pole is on the unshifted real axis.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Confluent

/-- Complete the square to evaluate the Gaussian half-line integral with linear tilt. -/
private theorem integral_gaussian_exp_linear_Ioi {a η : ℝ} (ha : 0 < a) (hη : η ≤ 0) :
    ∫ w in Ioi (0 : ℝ), Real.exp (η * w - w ^ 2 / (4 * a)) =
      Real.exp (a * η ^ 2) * (Real.sqrt π * Real.sqrt a) *
        TauCeti.Real.erfc (-η * Real.sqrt a) := by
  let r := Real.sqrt a
  let k := Real.sqrt π * r
  let u (w : ℝ) := w / (2 * r) - η * r
  let F (w : ℝ) := -k * TauCeti.Real.erfc (u w)
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : r ^ 2 = a := Real.sq_sqrt ha.le
  have hu (w : ℝ) : HasDerivAt u ((2 * r)⁻¹) w := by
    simpa only [u, id_eq, div_eq_mul_inv, one_mul] using
      (((hasDerivAt_id w).div_const (2 * r)).sub_const (η * r))
  have hd (w : ℝ) : HasDerivAt F (Real.exp (-(u w) ^ 2)) w := by
    have H := ((TauCeti.Real.hasDerivAt_erfc (u w)).comp w (hu w)).const_mul (-k)
    refine (show HasDerivAt F _ w from H).congr_deriv ?_
    unfold k
    field_simp [hr.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hU : Tendsto u atTop atTop := by
    simpa only [u, sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-(η * r))
        (tendsto_id.atTop_div_const (by positivity : 0 < 2 * r))
  have hF : Tendsto F atTop (𝓝 0) := by
    have H := (TauCeti.Real.tendsto_erfc_atTop.comp hU).const_mul (-k)
    simpa only [F, Function.comp_def, mul_zero] using H
  have he (w : ℝ) : Real.exp (η * w - w ^ 2 / (4 * a)) =
      Real.exp (a * η ^ 2) * Real.exp (-(u w) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    unfold u
    rw [← hs]
    field_simp [hr.ne']
    ring
  have hi : IntegrableOn (fun w : ℝ => Real.exp (-(u w) ^ 2)) (Ioi 0) := by
    have hb : 0 < (4 * a)⁻¹ := by positivity
    have h := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi (0 : ℝ))
    refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    have hw₀ : 0 < w := hw
    have hu₀ : w / (2 * r) ≤ u w := by dsimp only [u]; nlinarith
    have hu₁ : 0 ≤ w / (2 * r) := by positivity
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have heq : -(4 * a)⁻¹ * w ^ 2 = -(w / (2 * r)) ^ 2 := by
      rw [div_pow, mul_pow, hs]
      ring
    rw [heq]
    exact neg_le_neg (pow_le_pow_left₀ hu₁ hu₀ 2)
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ => hd w) hi hF]
  simp only [F, u, zero_div, zero_sub, neg_mul, neg_neg, k, r]
  ring

/-- The integral of a Gaussian shifted below a simple pole, expressed by the
complementary error function. -/
theorem integral_gaussian_shifted_pole {a ε η : ℝ} (ha : 0 < a) (hε : 0 < ε) (hη : η ≤ 0) :
    (∫ v : ℝ, exp (-(a : ℂ) * ((v : ℂ) - I * ε) ^ 2) / ((v : ℂ) - I * ε + I * η)) =
      (π : ℂ) * I * exp ((a * η ^ 2 : ℝ) : ℂ) * (TauCeti.Real.erfc (-η * Real.sqrt a) : ℂ) := by
  let b := ε - η
  let F (p : ℝ × ℝ) : ℂ := exp (-(a : ℂ) * ((p.1 : ℂ) - I * ε) ^ 2) *
    exp (-(b + I * (p.1 : ℂ)) * (p.2 : ℂ))
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hb : 0 < b := by dsimp only [b]; linarith
  have hf : Integrable F (volume.prod ν) := by
    have hi := ((integrable_exp_neg_mul_sq ha).const_mul (Real.exp (a * ε ^ 2))).mul_prod
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0)
    refine hi.mono' (by dsimp only [F]; fun_prop) (ae_of_all _ fun p => ?_)
    have eq1 : (-(a : ℂ) * ((p.1 : ℂ) - I * ε) ^ 2).re = a * ε ^ 2 - a * p.1 ^ 2 := by
      simp [mul_re, mul_im, pow_two]
      ring
    have eq2 : (-(b + I * (p.1 : ℂ)) * (p.2 : ℂ)).re = -b * p.2 := by
      simp only [mul_re, neg_re, ofReal_re, ofReal_im, add_re,
        I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    change ‖F p‖ ≤ (Real.exp (a * ε ^ 2) * Real.exp (-a * p.1 ^ 2)) * Real.exp (-b * p.2)
    dsimp only [F]
    rw [norm_mul, norm_exp, norm_exp, eq1, eq2, sub_eq_add_neg, ← neg_mul a, Real.exp_add]
  have hin (v : ℝ) : (∫ w in Ioi (0 : ℝ), F (v, w)) =
      exp (-(a : ℂ) * ((v : ℂ) - I * ε) ^ 2) / (b + I * v) := by
    have hr : (-(b + I * (v : ℂ)) : ℂ).re < 0 := by
      simpa only [neg_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero] using neg_neg_of_pos hb
    simp only [F, MeasureTheory.integral_const_mul]
    rw [integral_exp_mul_complex_Ioi hr, ofReal_zero, mul_zero, exp_zero]
    calc
      _ = exp (-(a : ℂ) * ((v : ℂ) - I * ε) ^ 2) * (b + I * v)⁻¹ := by
        simp only [div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
      _ = _ := (div_eq_mul_inv _ _).symm
  have hout (w : ℝ) : (∫ v : ℝ, F (v, w)) = (Real.sqrt (π / a) : ℂ) *
      (Real.exp (η * w - w ^ 2 / (4 * a)) : ℂ) := by
    let c : ℂ := (2 * (a : ℂ) * ε - w) * I
    let d : ℂ := (a : ℂ) * ε ^ 2 - b * w
    have he : (fun v : ℝ => F (v, w)) = fun v : ℝ => exp (-(a : ℂ) * v ^ 2 + c * v + d) := by
      funext v
      unfold F
      rw [← Complex.exp_add]
      congr 1
      dsimp only [c, d]
      ring_nf
      rw [I_sq]
      ring
    have hd : d - c ^ 2 / (4 * -(a : ℂ)) = ((η * w - w ^ 2 / (4 * a) : ℝ) : ℂ) := by
      unfold c d b
      push_cast
      field_simp [ofReal_ne_zero.mpr ha.ne']
      ring_nf
      rw [I_sq]
      ring
    have hroot : ((π : ℂ) / -(-(a : ℂ))) ^ (1 / 2 : ℂ) = Real.sqrt (π / a) := by
      rw [neg_neg, ← ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      ring
    rw [he, integral_cexp_quadratic (by simpa only [neg_re, ofReal_re] using neg_neg_of_pos ha),
      hd, hroot, ofReal_exp]
  have hFub := integral_integral_swap (f := fun v w => F (v, w)) hf
  have hleft : (∫ v : ℝ, exp (-(a : ℂ) * ((v : ℂ) - I * ε) ^ 2) /
      ((v : ℂ) - I * ε + I * η)) = I * (∫ v : ℝ, ∫ w in Ioi (0 : ℝ), F (v, w)) := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      dsimp only
      rw [hin]
      have hn : (b + I * (v : ℂ)) ≠ 0 := by
        intro h
        have H := congrArg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
          mul_zero, zero_mul, sub_zero, add_zero, zero_re] at H
        exact hb.ne' H
      have he : (b + I * (v : ℂ)) = I * ((v : ℂ) - I * ε + I * η) := by
        unfold b
        push_cast
        ring_nf
        rw [I_sq]
        ring
      have hN : (v : ℂ) - I * ε + I * η ≠ 0 := by
        intro h
        exact hn (by rw [he, h, mul_zero])
      rw [he]
      field_simp [I_ne_zero, hN]
  rw [hleft, hFub]
  change I * (∫ w in Ioi (0 : ℝ), ∫ v : ℝ, F (v, w)) = _
  simp_rw [hout, MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_gaussian_exp_linear_Ioi ha hη]
  have he : Real.sqrt (π / a) * (Real.sqrt π * Real.sqrt a) = π := by
    rw [← Real.sqrt_mul (y := a) Real.pi_pos.le, ← Real.sqrt_mul (by positivity : 0 ≤ π / a)]
    rw [show (π / a) * (π * a) = π ^ 2 by field_simp]
    exact Real.sqrt_sq Real.pi_pos.le
  have hC : (Real.sqrt (π / a) : ℂ) * (Real.sqrt π * Real.sqrt a) = (π : ℂ) := by exact_mod_cast he
  push_cast at hC ⊢
  linear_combination I * exp ((a : ℂ) * (η : ℂ) ^ 2) *
    (TauCeti.Real.erfc (-η * Real.sqrt a) : ℂ) * hC

end DLMF.Confluent
