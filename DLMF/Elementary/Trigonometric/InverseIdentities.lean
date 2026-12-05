/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Elementary.ArcsineContinuedFraction
import DLMF.Elementary.LogarithmContinuedFraction
import DLMF.Elementary.LogExpAnalysis
import DLMF.Elementary.OddContinuedFraction
import DLMF.Elementary.Trigonometric.TanScaledFraction
public import DLMF.Elementary.Trigonometric.InverseBranches
public import DLMF.Elementary.Trigonometric.DirectIdentities
public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Complex.Sqrt
import Pochhammer.BinomialSeries
import ToMathlib.Algebra.Polynomial.PochhammerIdentities
import TauCeti.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMF.Elementary.Trigonometric.InverseValues

/-!
# Inverse trigonometric functions: derivatives, addition and continued fractions

This file proves Euler's arctangent series, the derivatives, addition formulas and continued
fractions of the inverse trigonometric functions (DLMF §§4.24–4.25). The general-value formulas,
real and imaginary parts and the other series live in
`DLMF.Elementary.Trigonometric.InverseValues`. The Gudermannian and its inverse are in
`DLMF.Elementary.Basic.Gudermannian`.

## Main definitions

* `inverseTrigSum`: Minkowski addition with an independently chosen sign.

## Main results

* `hasSum_arctan_euler`: Euler's transformed arctangent series (DLMF 4.24.5).
* `hasDerivAt_arcsin_principal`, `hasDerivAt_arctan_principal`, `hasDerivAt_arccot_principal`:
  derivatives (DLMF 4.24.7–4.24.12).
* `arcsin_general_add`, `arccos_general_add`, `arctan_general_add`, `arcsin_arccos_general_add`,
  `arctan_arccot_general_add`: addition formulas with consistent branches
  (DLMF 4.24.13–4.24.17).
* `tan_continued_fraction`, `tan_scaled_continued_fraction`, `arcsin_continued_fraction`,
  `arctan_continued_fraction`, `exp_arccot_continued_fraction`: DLMF 4.25.1–4.25.5.

## Implementation notes

Euler's transformed series integrates a dominated geometric kernel whose factorial moments come
from Mathlib's Beta integral.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-- Integer Beta integrals give the factorial moments of the weight `4t(1-t)`. -/
private lemma euler_beta_moment (n : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, ((4*t*(1-t):ℝ):ℂ)^n) =
      (4:ℂ)^n*(n.factorial:ℂ)^2/((2*n+1).factorial:ℂ) := by
  have hh : Complex.betaIntegral ((n:ℂ)+1) ((n:ℂ)+1) =
      (n.factorial:ℂ)^2/((2*n+1).factorial:ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; positivity) (by simp; positivity),
      Complex.Gamma_nat_eq_factorial]
    rw [show (n:ℂ)+1+(n+1) = ((2*n+1:ℕ):ℂ)+1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
    ring
  rw [mul_div_assoc, ← hh, Complex.betaIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one, mul_pow]
  ring
/-- Integrating a dominated geometric series gives the factorial-coefficient Euler kernel. -/
private lemma euler_kernel_series {w : ℂ} (hw : ‖w‖<1) :
    HasSum (fun n : ℕ => (4:ℂ)^n*(n.factorial:ℂ)^2/((2*n+1).factorial:ℂ)*w^n)
      (∫ t : ℝ in (0:ℝ)..1, (1-((4*t*(1-t):ℝ):ℂ)*w)⁻¹) := by
  let F : ℕ → ℝ → ℂ := fun n t => (((4*t*(1-t):ℝ):ℂ)*w)^n
  have hb {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ 4*t*(1-t) ∧ 4*t*(1-t) ≤ 1 := by
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
    · nlinarith [sq_nonneg (2*t-1)]
  have hnorm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖((4*t*(1-t):ℝ):ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb ht).1]
    nlinarith [(hb ht).2, norm_nonneg w]
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖F n t‖ ≤ ‖w‖^n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
        (hnorm ⟨by simpa using le_of_lt ht.1, by simpa using ht.2⟩) n
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 1) (fun n _ => ‖w‖^n)
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hbound n))
    (Eventually.of_forall fun t ht => summable_geometric_of_lt_one (norm_nonneg _) hw)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ∑' n : ℕ, ‖w‖^n) volume 0 1)
    (Eventually.of_forall fun t ht =>
      hasSum_geometric_of_norm_lt_one
          ((hnorm ⟨by simpa using le_of_lt ht.1, by simpa using ht.2⟩).trans_lt hw))
  convert hsum using 1
  ext n
  dsimp only [F]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_mul_const, euler_beta_moment]
/-- The parabolic convergence domain remains in the principal arctangent cut plane under real
contractions. -/
private lemma arctan_scaled_cut {z : ℂ} (hz : -(1/2:ℝ)<(z^2).re)
    {u : ℝ} (hu : |u|≤1) : (u:ℂ)*z ∈ arctanCutPlane := by
  by_cases hu0 : u=0
  · simp [hu0, arctanCutPlane]
  by_cases hx0 : z.re=0
  · right
    have hh : |z.im|<1 := by
      rw [pow_two, Complex.mul_re, hx0] at hz
      rw [abs_lt]
      constructor <;> nlinarith
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
      abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_lt (by simpa using hh)
  · left
    simpa using mul_ne_zero hu0 hx0
/-- The arctangent derivative evaluates the Euler kernel along the symmetric segment from `-z` to
`z`. -/
private lemma euler_arctan_integral {z : ℂ} (hz : -(1/2:ℝ)<(z^2).re) :
    (∫ t : ℝ in (0:ℝ)..1, z/(1+z^2*((2*t-1:ℝ):ℂ)^2)) = Complex.arctan z := by
  have hdom {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) : ((2*t-1:ℝ):ℂ)*z ∈ arctanCutPlane := by
    apply arctan_scaled_cut hz
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    rw [abs_le]
    constructor <;> linarith [ht'.1,ht'.2]
  have hden {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) : 1+z^2*((2*t-1:ℝ):ℂ)^2 ≠ 0 := by
    have h := Complex.slitPlane_ne_zero (Trigonometric.one_add_sq_slit (hdom ht))
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => z/(1+z^2*((2*t-1:ℝ):ℂ)^2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    exact fun t ht => hden ht
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => Complex.arctan (((2*u-1:ℝ):ℂ)*z)/2)
        (z/(1+z^2*((2*t-1:ℝ):ℂ)^2)) t := by
    have hu : HasDerivAt (fun u : ℝ => ((2*u-1:ℝ):ℂ)*z) (2*z) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (2:ℂ)).sub_const 1).mul_const z
    have hh := ((Trigonometric.hasDerivAt_arctan (hdom ht)).comp_hasFDerivAt t
        hu.hasFDerivAt).hasDerivAt
    convert hh.div_const (2:ℂ) using 1
    · rfl
    · simp only [smul_apply, smul_eq_mul]
      simp
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hzdom := arctan_scaled_cut hz (u:=1) (by norm_num)
  simp only [Complex.ofReal_one, one_mul] at hzdom
  convert h using 1
  norm_num [arctan_principal_neg hzdom]
  ring

/-- Euler’s transformed arctangent series on `Re (z²) > -1/2`, including the removable value at
zero. -/
@[dlmf 4.24.E5]
theorem hasSum_arctan_euler {z : ℂ} (hz : -(1/2:ℝ)<(z^2).re) :
    HasSum (fun n : ℕ => z/(1+z^2)*(4:ℂ)^n*(n.factorial:ℂ)^2/(2*n+1)!*(z^2/(1+z^2))^n)
      (Complex.arctan z) := by
  have hden : 1+z^2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hw : ‖z^2/(1+z^2)‖<1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
    have hs : ‖1+z^2‖^2 = ‖z^2‖^2+1+2*(z^2).re := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg (1+z^2),norm_nonneg (z^2)]
  have h := (euler_kernel_series hw).mul_left (z/(1+z^2))
  have he : z/(1+z^2)*(∫ t : ℝ in (0:ℝ)..1,
      (1-((4*t*(1-t):ℝ):ℂ)*(z^2/(1+z^2)))⁻¹) = Complex.arctan z := by
    rw [← intervalIntegral.integral_const_mul, ← euler_arctan_integral hz]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    have hp : 1-((4*t*(1-t):ℝ):ℂ)*(z^2/(1+z^2)) =
        (1+z^2*((2*t-1:ℝ):ℂ)^2)/(1+z^2) := by
      field_simp
      push_cast
      ring
    rw [hp, inv_div]
    field_simp
  rw [he] at h
  convert h using 1
  ext n
  ring

/-- DLMF 4.24.E6: arctan euler domain. -/
@[dlmf 4.24.E6]
theorem arctan_euler_domain (z : ℂ) : -(1/2:ℝ)<(z^2).re ↔ -(1/2:ℝ)<z.re^2-z.im^2 := by
  simp [Complex.mul_re,pow_two]

/-- DLMF 4.24.E7: hasDerivAt arcsin principal. -/
@[dlmf 4.24.E7]
theorem hasDerivAt_arcsin_principal {z : ℂ} (hz : z∈arcsinCutPlane) : HasDerivAt arcsinPrincipal
    ((Complex.sqrt (1-z^2))⁻¹) z := by
  exact Trigonometric.hasDerivAt_arcsin hz

/-- DLMF 4.24.E8: hasDerivAt arccos principal. -/
@[dlmf 4.24.E8]
theorem hasDerivAt_arccos_principal {z : ℂ} (hz : z∈arcsinCutPlane) : HasDerivAt arccosPrincipal
    (-(Complex.sqrt (1-z^2))⁻¹) z := by
  exact (Trigonometric.hasDerivAt_arcsin hz).const_sub ((π:ℂ)/2)

/-- DLMF 4.24.E9: hasDerivAt arctan principal. -/
@[dlmf 4.24.E9]
theorem hasDerivAt_arctan_principal {z : ℂ} (hz : z∈arctanCutPlane) : HasDerivAt Complex.arctan
    ((1+z^2)⁻¹) z := by
  exact Trigonometric.hasDerivAt_arctan hz

/-- Real and imaginary parts of the principal square root. -/
lemma re_sqrt_and_im_sqrt (a : ℂ) :
    (Complex.sqrt a).re = √((‖a‖ + a.re) / 2) ∧
    (Complex.sqrt a).im = (if 0 ≤ a.im then 1 else -1) * √((‖a‖ - a.re) / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  constructor <;> split_ifs <;> simp

/-- The principal square root has positive real part off the closed negative axis. -/
private lemma re_sqrt_pos {a : ℂ} (h : a.im ≠ 0 ∨ 0 < a.re) : 0 < (Complex.sqrt a).re := by
  rw [(re_sqrt_and_im_sqrt a).1]
  apply Real.sqrt_pos.mpr
  rcases h with h | h
  · have := (Complex.abs_re_lt_norm).mpr h
    have := neg_abs_le a.re
    linarith
  · linarith [Complex.re_le_norm a]

/-- The principal square root preserves a positive imaginary part. -/
private lemma im_sqrt_pos {a : ℂ} (h : 0 < a.im) : 0 < (Complex.sqrt a).im := by
  rw [(re_sqrt_and_im_sqrt a).2, ite_eq_left_of_eq_true _ _ (eq_true h.le), one_mul]
  apply Real.sqrt_pos.mpr
  have := (Complex.abs_re_lt_norm).mpr h.ne'
  have := le_abs_self a.re
  linarith

/-- The principal square root preserves a negative imaginary part. -/
private lemma im_sqrt_neg {a : ℂ} (h : a.im < 0) : (Complex.sqrt a).im < 0 := by
  rw [(re_sqrt_and_im_sqrt a).2,
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h)), neg_one_mul,
    neg_lt_zero]
  apply Real.sqrt_pos.mpr
  have := (Complex.abs_re_lt_norm).mpr h.ne
  have := le_abs_self a.re
  linarith

/-- The reciprocal square-root branch identity off the reciprocal cuts. -/
private lemma mul_sqrt_one_sub_inv_sq_eq_sign_mul_sqrt {z : ℂ} (hz : z∈arccscCutPlane)
    (hr : z.re≠0) :
    z*Complex.sqrt (1-(z⁻¹)^2) = (if 0<z.re then 1 else -1)*Complex.sqrt (z^2-1) := by
  obtain ⟨hz0, hc⟩ := hz
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hu : (z⁻¹).re = z.re / Complex.normSq z := Complex.inv_re z
  have hv : (z⁻¹).im = -z.im / Complex.normSq z := Complex.inv_im z
  have hw1im : (1-(z⁻¹)^2).im = -2*(z⁻¹).re*(z⁻¹).im := by simp [pow_two, Complex.mul_im]; ring
  have hw1re : (1-(z⁻¹)^2).re = 1-(z⁻¹).re^2+(z⁻¹).im^2 := by simp [pow_two, Complex.mul_re]; ring
  have hw2im : (z^2-1).im = 2*z.re*z.im := by simp [pow_two, Complex.mul_im]; ring
  have hw2re : (z^2-1).re = z.re^2-z.im^2-1 := by simp [pow_two, Complex.mul_re]
  have hzai : (z*Complex.sqrt (1-(z⁻¹)^2)).im =
      z.re*(Complex.sqrt (1-(z⁻¹)^2)).im + z.im*(Complex.sqrt (1-(z⁻¹)^2)).re := by
    simp [Complex.mul_im]
  have hzar : (z*Complex.sqrt (1-(z⁻¹)^2)).re =
      z.re*(Complex.sqrt (1-(z⁻¹)^2)).re - z.im*(Complex.sqrt (1-(z⁻¹)^2)).im := by
    simp [Complex.mul_re]
  set a := Complex.sqrt (1-(z⁻¹)^2) with ha
  set b := Complex.sqrt (z^2-1) with hb
  set s : ℂ := if 0<z.re then 1 else -1 with hs
  have hs2 : s^2 = 1 := by rw [hs]; split_ifs <;> norm_num
  have hsq : (z*a)^2 = (s*b)^2 := by
    rw [mul_pow, mul_pow, hs2, ha, hb, Complex.sq_sqrt,
        Complex.sq_sqrt, one_mul]
    field_simp
  have hne : z*a + s*b ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_im, hzai] at him
    rw [Complex.add_re, hzar] at hre
    by_cases hy : z.im = 0
    · have hv0 : (z⁻¹).im = 0 := by rw [hv, hy]; simp
      have hlt : |(z⁻¹).re| < 1 := hc.resolve_left (not_not.mpr hv0)
      have hre1 : 0 < (1-(z⁻¹)^2).re := by
        rw [hw1re, hv0]; nlinarith [abs_mul_abs_self (z⁻¹).re, abs_nonneg (z⁻¹).re]
      have hNx : Complex.normSq z = z.re^2 := by rw [Complex.normSq_apply, hy]; ring
      have hux : (z⁻¹).re * z.re = 1 := by
        rw [hu, hNx]; field_simp
      have hre2 : 0 < (z^2-1).re := by
        rw [hw2re, hy]
        have h1 : ((z⁻¹).re * z.re)^2 = 1 := by rw [hux]; norm_num
        nlinarith [abs_mul_abs_self (z⁻¹).re, abs_nonneg (z⁻¹).re, sq_nonneg z.re]
      have hapos := re_sqrt_pos (Or.inr hre1)
      have hbpos := re_sqrt_pos (Or.inr hre2)
      rw [hy] at hre
      by_cases hx : 0 < z.re
      · rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hx), one_mul] at hre
        simp at hre
        nlinarith
      · have hx' : z.re < 0 := lt_of_le_of_ne (not_lt.mp hx) hr
        rw [hs, ite_eq_right_of_eq_false _ _ (eq_false hx)] at hre
        simp at hre
        nlinarith
    · have hw1 : (1-(z⁻¹)^2).im = 2*z.re*z.im/(Complex.normSq z)^2 := by
        rw [hw1im, hu, hv]; field_simp
      have hN2 : 0 < (Complex.normSq z)^2 := by positivity
      have hapos : 0 < a.re := by
        rw [ha]; apply re_sqrt_pos; left; rw [hw1]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) hy) hN2.ne'
      rcases lt_or_gt_of_ne hr with hx | hx <;> rcases lt_or_gt_of_ne hy with hy' | hy'
      · -- x<0, y<0
        have hxy : 0 < z.re*z.im := mul_pos_of_neg_of_neg hx hy'
        have h1 : 0 < a.im := by
          rw [ha]; apply im_sqrt_pos; rw [hw1]; apply div_pos _ hN2; linarith
        have h2 : 0 < b.im := by rw [hb]; apply im_sqrt_pos; rw [hw2im]; linarith
        rw [hs, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx.le))] at him
        simp at him; linarith
            [mul_pos_of_neg_of_neg hx (neg_neg_of_pos h1), mul_neg_of_neg_of_pos hy' hapos]
      · -- x<0, y>0
        have hxy : z.re*z.im < 0 := mul_neg_of_neg_of_pos hx hy'
        have h1 : a.im < 0 := by
          rw [ha]; apply im_sqrt_neg; rw [hw1]; apply div_neg_of_neg_of_pos _ hN2; linarith
        have h2 : b.im < 0 := by rw [hb]; apply im_sqrt_neg; rw [hw2im]; linarith
        rw [hs, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx.le))] at him
        simp at him; linarith [mul_pos_of_neg_of_neg hx h1, mul_pos hy' hapos]
      · -- x>0, y<0
        have hxy : z.re*z.im < 0 := mul_neg_of_pos_of_neg hx hy'
        have h1 : a.im < 0 := by
          rw [ha]; apply im_sqrt_neg; rw [hw1]; apply div_neg_of_neg_of_pos _ hN2; linarith
        have h2 : b.im < 0 := by rw [hb]; apply im_sqrt_neg; rw [hw2im]; linarith
        rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hx), one_mul] at him
        simp at him; linarith [mul_neg_of_pos_of_neg hx h1, mul_neg_of_neg_of_pos hy' hapos]
      · -- x>0, y>0
        have hxy : 0 < z.re*z.im := mul_pos hx hy'
        have h1 : 0 < a.im := by
          rw [ha]; apply im_sqrt_pos; rw [hw1]; apply div_pos _ hN2; linarith
        have h2 : 0 < b.im := by rw [hb]; apply im_sqrt_pos; rw [hw2im]; linarith
        rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hx), one_mul] at him
        simp at him; linarith [mul_pos hx h1, mul_pos hy' hapos]
  have hprod : (z*a - s*b)*(z*a + s*b) = 0 := by linear_combination hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

/-- DLMF 4.24.E10: hasDerivAt arccsc principal. -/
@[dlmf 4.24.E10]
theorem hasDerivAt_arccsc_principal {z : ℂ} (hz : z∈arccscCutPlane) (hr : z.re≠0) : HasDerivAt
    arccscPrincipal (-(if 0<z.re then 1 else -1)/(z*Complex.sqrt (z^2-1))) z := by
  have hb := mul_sqrt_one_sub_inv_sq_eq_sign_mul_sqrt hz hr
  have hz0 := hz.1
  have hd := (hasDerivAt_arcsin_principal hz.2).comp z (hasDerivAt_inv hz0)
  convert hd using 1
  · funext w; rfl
  set a := Complex.sqrt (1-(z⁻¹)^2)
  set s : ℂ := if 0<z.re then 1 else -1 with hs
  have hs2 : s*s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hb' : Complex.sqrt (z^2-1) = s*(z*a) := by rw [hb, ← mul_assoc, hs2, one_mul]
  rw [hb']
  by_cases ha : a = 0
  · simp [ha]
  · have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
    field_simp

/-- DLMF 4.24.E11: hasDerivAt arcsec principal. -/
@[dlmf 4.24.E11]
theorem hasDerivAt_arcsec_principal {z : ℂ} (hz : z∈arccscCutPlane) (hr : z.re≠0) : HasDerivAt
    arcsecPrincipal ((if 0<z.re then 1 else -1)/(z*Complex.sqrt (z^2-1))) z := by
  have h := (hasDerivAt_arccsc_principal hz hr).const_sub ((π:ℂ)/2)
  convert h using 1
  · funext w; rw [arcsec_principal_complement]
  · ring

/-- DLMF 4.24.E12: hasDerivAt arccot principal. -/
@[dlmf 4.24.E12]
theorem hasDerivAt_arccot_principal {z : ℂ} (hz : z∈arccotCutPlane) : HasDerivAt arccotPrincipal
    (-(1+z^2)⁻¹) z := by
  have hd:=(Trigonometric.hasDerivAt_arctan hz.2).comp z ((hasDerivAt_id z).inv hz.1)
  convert hd using 1
  · rfl
  · dsimp only [id]
    field_simp [hz.1]
    ring

/-- Minkowski addition with an independently chosen sign. -/
@[expose]
def inverseTrigSum (A B : Set ℂ) (σ : ℂ) : Set ℂ := {w | ∃ a∈A,∃ b∈B,w=a+σ*b}

/-- Membership in `inverseTrigSum`. -/
theorem mem_inverseTrigSum (A B : Set ℂ) (σ : ℂ) {w} :
    w ∈ inverseTrigSum A B σ ↔ ∃ a∈A,∃ b∈B,w=a+σ*b := Iff.rfl

/-- Arcsine addition with root signs correlated to the chosen inverse values. -/
@[dlmf 4.24.E13]
theorem arcsin_general_add (u v a b σ : ℂ) (hσ : σ=1 ∨ σ= -1)
    (ha : a∈arcsinGeneral u) (hb : b∈arcsinGeneral v) :
    (Complex.cos a)^2=1-u^2 ∧ (Complex.cos b)^2=1-v^2 ∧
    a+σ*b∈arcsinGeneral (u*Complex.cos b+σ*v*Complex.cos a) := by
  simp only [arcsinGeneral,mem_ofPred_eq] at ha hb ⊢
  rcases hσ with rfl | rfl <;>
    simp_all [Complex.cos_sq', Complex.sin_add, Complex.sin_neg, Complex.cos_neg, mul_comm]

/-- DLMF 4.24.E14: arccos general add. -/
@[dlmf 4.24.E14]
theorem arccos_general_add (u v σ : ℂ) (hσ : σ=1 ∨ σ= -1) :
    inverseTrigSum (arccosGeneral u) (arccosGeneral v) σ=
      {w | ∃ r : ℂ,r^2=(1-u^2)*(1-v^2) ∧ w∈arccosGeneral (u*v-σ*r)} := by
  ext w
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    change Complex.cos a=u at ha
    change Complex.cos b=v at hb
    refine ⟨Complex.sin a*Complex.sin b,?_,?_⟩
    · simp only [mul_pow,Complex.sin_sq,ha,hb]
    · change Complex.cos (a+σ*b)=u*v-σ*(Complex.sin a*Complex.sin b)
      rcases hσ with rfl|rfl <;>
        simp [Complex.cos_add,Complex.cos_neg,Complex.sin_neg,ha,hb]
  · rintro ⟨r,hr,hc⟩
    change Complex.cos w=u*v-σ*r at hc
    have hs:(v-u*Complex.cos w)^2=(Complex.sin w*Complex.sin (arccosPrincipal u))^2 := by
      simp only [mul_pow,Complex.sin_sq,cos_arccos_principal,hc]
      rcases hσ with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> linear_combination hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs|hs
    · refine ⟨arccosPrincipal u,cos_arccos_principal u,σ*(w-arccosPrincipal u),?_,?_⟩
      · change Complex.cos (σ*(w-arccosPrincipal u))=v
        rcases hσ with rfl|rfl <;> simp only [one_mul,neg_one_mul,Complex.cos_neg] <;>
          rw [Complex.cos_sub,cos_arccos_principal] <;> linear_combination -hs
      · rcases hσ with rfl|rfl <;> ring
    · refine ⟨-arccosPrincipal u,?_,σ*(w+arccosPrincipal u),?_,?_⟩
      · change Complex.cos (-arccosPrincipal u)=u
        rw [Complex.cos_neg,cos_arccos_principal]
      · change Complex.cos (σ*(w+arccosPrincipal u))=v
        rcases hσ with rfl|rfl <;> simp only [one_mul,neg_one_mul,Complex.cos_neg] <;>
          rw [Complex.cos_add,cos_arccos_principal] <;> linear_combination -hs
      · rcases hσ with rfl|rfl <;> ring

/-- The principal arctangent is a general arctangent value off the branch points `±i`. -/
private lemma arctan_mem_arctanGeneral {u : ℂ} (h1 : u≠I) (h2 : u≠ -I) : Complex.arctan
    u∈arctanGeneral u := by
  refine ⟨fun h => ?_, Complex.tan_arctan h1 h2⟩
  have ht := Complex.tan_arctan h1 h2
  rw [Complex.tan_eq_sin_div_cos, h, div_zero] at ht
  subst ht
  rw [show Complex.arctan 0 = 0 by simp [Complex.arctan], Complex.cos_zero] at h
  exact one_ne_zero h

/-- `1+u^2≠0` off the branch points `±i`. -/
private lemma one_add_sq_ne_zero_of_ne_I_of_ne_neg_I {u : ℂ} (h1 : u≠I) (h2 : u≠ -I) : 1+u^2≠0 := by
  intro h
  have : (u-I)*(u+I)=0 := by linear_combination h - Complex.I_sq
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (by linear_combination h)
  · exact h2 (by linear_combination h)

/-- The tangent of a sum and its nonvanishing cosine, for general arctangent values. -/
private lemma add_mem_arctanGeneral {a b u v σ : ℂ} (hσ : σ=1 ∨ σ= -1) (ha : a∈arctanGeneral u)
    (hb : b∈arctanGeneral v) (hd : 1-σ*u*v≠0) : a+σ*b∈arctanGeneral ((u+σ*v)/(1-σ*u*v)) := by
  obtain ⟨ca, ta⟩ := ha
  obtain ⟨cb, tb⟩ := hb
  rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca] at ta
  rw [Complex.tan_eq_sin_div_cos, div_eq_iff cb] at tb
  have hc : Complex.cos (a+σ*b) = Complex.cos a*Complex.cos b*(1-σ*u*v) := by
    rcases hσ with rfl | rfl
    · rw [one_mul, Complex.cos_add, ta, tb]; ring
    · rw [neg_one_mul, ← sub_eq_add_neg, Complex.cos_sub, ta, tb]; ring
  have hs : Complex.sin (a+σ*b) = Complex.cos a*Complex.cos b*(u+σ*v) := by
    rcases hσ with rfl | rfl
    · rw [one_mul, Complex.sin_add, ta, tb]; ring
    · rw [neg_one_mul, ← sub_eq_add_neg, Complex.sin_sub, ta, tb]; ring
  have hne : Complex.cos (a+σ*b) ≠ 0 := by rw [hc]; exact mul_ne_zero (mul_ne_zero ca cb) hd
  refine ⟨hne, ?_⟩
  rw [Complex.tan_eq_sin_div_cos, hs, hc]
  field_simp

/-- DLMF 4.24.E15: arctan general add. -/
@[dlmf 4.24.E15]
theorem arctan_general_add (u v σ : ℂ) (hσ : σ=1 ∨ σ= -1)
    (hu : u≠I ∧ u≠ -I) (hd : 1-σ*u*v≠0) :
    inverseTrigSum (arctanGeneral u) (arctanGeneral v) σ=arctanGeneral ((u+σ*v)/(1-σ*u*v)) := by
  ext w
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem_arctanGeneral hσ ha hb hd
  · rintro ⟨cw, tw⟩
    have ha := arctan_mem_arctanGeneral hu.1 hu.2
    set a := Complex.arctan u
    obtain ⟨ca, ta⟩ := ha
    have hu2 := one_add_sq_ne_zero_of_ne_I_of_ne_neg_I hu.1 hu.2
    have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca] at ta
    rw [Complex.tan_eq_sin_div_cos, div_eq_iff cw] at tw
    set t := (u+σ*v)/(1-σ*u*v) with ht
    have ht' : t*(1-σ*u*v) = u+σ*v := by rw [ht, div_mul_cancel₀ _ hd]
    clear_value t a
    have h1 : 1+t*u ≠ 0 := by
      intro h0
      apply hu2
      linear_combination (1-σ*u*v)*h0 - u*ht'
    refine ⟨a, ⟨ca, by rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca]; exact ta⟩,
        σ*(w-a), ⟨?_, ?_⟩, ?_⟩
    · have hc : Complex.cos (σ*(w-a)) = Complex.cos w*Complex.cos a*(1+t*u) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.cos_sub, ta, tw]; ring
        · rw [neg_one_mul, Complex.cos_neg, Complex.cos_sub, ta, tw]; ring
      rw [hc]; exact mul_ne_zero (mul_ne_zero cw ca) h1
    · have hc : Complex.cos (σ*(w-a)) = Complex.cos w*Complex.cos a*(1+t*u) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.cos_sub, ta, tw]; ring
        · rw [neg_one_mul, Complex.cos_neg, Complex.cos_sub, ta, tw]; ring
      have hs : Complex.sin (σ*(w-a)) = σ*(Complex.cos w*Complex.cos a*(t-u)) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.sin_sub, ta, tw]; ring
        · rw [neg_one_mul, Complex.sin_neg, Complex.sin_sub, ta, tw]; ring
      rw [Complex.tan_eq_sin_div_cos, hs, hc, div_eq_iff (mul_ne_zero (mul_ne_zero cw ca) h1)]
      have : σ*(t-u) = v*(1+t*u) := by
        linear_combination σ*ht' + (t*u*v+v)*hσ2
      linear_combination Complex.cos w*Complex.cos a*this
    · rw [← mul_assoc, hσ2]; ring

/-- Mixed addition with consistent inverse and square-root branches. -/
@[dlmf 4.24.E16]
theorem arcsin_arccos_general_add (u v a b σ : ℂ) (hσ : σ=1 ∨ σ= -1)
    (ha : a∈arcsinGeneral u) (hb : b∈arccosGeneral v) :
    (Complex.cos a)^2=1-u^2 ∧ (Complex.sin b)^2=1-v^2 ∧
    a+σ*b∈arcsinGeneral (u*v+σ*Complex.cos a*Complex.sin b) ∧
    a+σ*b∈arccosGeneral (v*Complex.cos a-σ*u*Complex.sin b) := by
  simp only [arcsinGeneral,arccosGeneral,mem_ofPred_eq] at ha hb ⊢
  rcases hσ with rfl | rfl <;>
    simp_all [Complex.cos_sq',Complex.sin_sq,Complex.sin_add,Complex.cos_add,
      Complex.sin_neg,Complex.cos_neg,mul_comm]

/-- For a nonzero value, general arctangents and general arccotangents of the reciprocal agree. -/
private lemma arctanGeneral_eq_arccotGeneral_inv {x : ℂ} (hx : x≠0) :
    arctanGeneral x=arccotGeneral x⁻¹ := by
  ext w
  simp only [arctanGeneral, arccotGeneral, Set.mem_ofPred_eq, Complex.tan_eq_sin_div_cos,
    Complex.cot_eq_cos_div_sin]
  constructor
  · rintro ⟨hc, ht⟩
    have hs : Complex.sin w = x*Complex.cos w := by rw [← ht]; field_simp
    have hs0 : Complex.sin w ≠ 0 := by rw [hs]; exact mul_ne_zero hx hc
    exact ⟨hs0, by rw [hs]; field_simp⟩
  · rintro ⟨hs, ht⟩
    have hc : Complex.cos w = x⁻¹*Complex.sin w := by rw [← ht]; field_simp
    have hc0 : Complex.cos w ≠ 0 := by rw [hc]; exact mul_ne_zero (inv_ne_zero hx) hs
    exact ⟨hc0, by rw [hc]; field_simp⟩

/-- DLMF 4.24.E17: arctan arccot general add. -/
@[dlmf 4.24.E17]
theorem arctan_arccot_general_add (u v σ : ℂ) (hσ : σ=1 ∨ σ= -1)
    (hu : u≠I ∧ u≠ -I)
    (h1 : v-σ*u≠0) (h2 : u*v+σ≠0) :
    inverseTrigSum (arctanGeneral u) (arccotGeneral v) σ=arctanGeneral ((u*v+σ)/(v-σ*u)) ∧
    inverseTrigSum (arctanGeneral u) (arccotGeneral v) σ=arccotGeneral ((v-σ*u)/(u*v+σ)) := by
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have first : inverseTrigSum (arctanGeneral u) (arccotGeneral v) σ =
      arctanGeneral ((u*v+σ)/(v-σ*u)) := by
    ext w
    constructor
    · rintro ⟨a, ⟨ca, ta⟩, b, ⟨sb, tb⟩, rfl⟩
      rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca] at ta
      rw [Complex.cot_eq_cos_div_sin, div_eq_iff sb] at tb
      have hc : Complex.cos (a+σ*b) = Complex.cos a*Complex.sin b*(v-σ*u) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.cos_add, ta, tb]; ring
        · rw [neg_one_mul, ← sub_eq_add_neg, Complex.cos_sub, ta, tb]; ring
      have hs : Complex.sin (a+σ*b) = Complex.cos a*Complex.sin b*(u*v+σ) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.sin_add, ta, tb]; ring
        · rw [neg_one_mul, ← sub_eq_add_neg, Complex.sin_sub, ta, tb]; ring
      have hne : Complex.cos (a+σ*b) ≠ 0 := by rw [hc]; exact mul_ne_zero (mul_ne_zero ca sb) h1
      refine ⟨hne, ?_⟩
      rw [Complex.tan_eq_sin_div_cos, hs, hc]
      field_simp
    · rintro ⟨cw, tw⟩
      have ha := arctan_mem_arctanGeneral hu.1 hu.2
      set a := Complex.arctan u
      obtain ⟨ca, ta⟩ := ha
      have hu2 := one_add_sq_ne_zero_of_ne_I_of_ne_neg_I hu.1 hu.2
      rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca] at ta
      rw [Complex.tan_eq_sin_div_cos, div_eq_iff cw] at tw
      set t := (u*v+σ)/(v-σ*u) with ht
      have ht' : t*(v-σ*u) = u*v+σ := by rw [ht, div_mul_cancel₀ _ h1]
      clear_value t a
      have hsub : t-u ≠ 0 := by
        intro h0
        apply hu2
        have htu : t = u := by linear_combination h0
        rw [htu] at ht'
        linear_combination (-σ)*ht' - (u^2+1)*hσ2
      have hc : Complex.cos (σ*(w-a)) = Complex.cos w*Complex.cos a*(1+t*u) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.cos_sub, ta, tw]; ring
        · rw [neg_one_mul, Complex.cos_neg, Complex.cos_sub, ta, tw]; ring
      have hs : Complex.sin (σ*(w-a)) = σ*(Complex.cos w*Complex.cos a*(t-u)) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.sin_sub, ta, tw]; ring
        · rw [neg_one_mul, Complex.sin_neg, Complex.sin_sub, ta, tw]; ring
      have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ2
      have hsne : Complex.sin (σ*(w-a)) ≠ 0 := by
        rw [hs]; exact mul_ne_zero hσ0 (mul_ne_zero (mul_ne_zero cw ca) hsub)
      refine ⟨a, ⟨ca, by rw [Complex.tan_eq_sin_div_cos, div_eq_iff ca]; exact ta⟩, σ*(w-a),
        ⟨hsne, ?_⟩, ?_⟩
      · rw [Complex.cot_eq_cos_div_sin, div_eq_iff hsne, hs, hc]
        have : 1+t*u = v*(σ*(t-u)) := by linear_combination (-σ)*ht' - (1+t*u)*hσ2
        linear_combination Complex.cos w*Complex.cos a*this
      · rw [← mul_assoc, hσ2]; ring
  refine ⟨first, ?_⟩
  rw [first, arctanGeneral_eq_arccotGeneral_inv (div_ne_zero h2 h1), inv_div]

/-- DLMF 4.25.E1: tan continued fraction. -/
@[dlmf 4.25.E1]
theorem tan_continued_fraction {z : ℂ} (hz : Complex.cos z≠0) :
    DLMF.Core.HasContinuedFraction (fun k => if k=0 then z else -z^2)
      (fun k => 2*k+1) (Complex.tan z) :=
  hasContinuedFraction_tan hz

/-- DLMF 4.25.E2: tan scaled continued fraction. -/
@[dlmf 4.25.E2]
theorem tan_scaled_continued_fraction (a : ℂ) {z : ℂ} (hz : |z.re|<π/2) (ha : Complex.cos (a*z)≠0) :
    DLMF.Core.HasContinuedFraction
      (fun k => if k=0 then a*Complex.tan z else ((k:ℂ)^2-a^2)*(Complex.tan z)^2)
      (fun k => 2*k+1) (Complex.tan (a*z)) :=
  TanScaledFraction.tan_scaled_continued_fraction' a hz ha

/-- DLMF 4.25.E3: arcsin continued fraction. -/
@[dlmf 4.25.E3]
theorem arcsin_continued_fraction {z : ℂ} (hz : z∈arcsinCutPlane) :
    DLMF.Core.HasContinuedFraction
      (fun k => if k=0 then z else -(((2*((k+1)/2)-1)*(2*((k+1)/2)):ℕ):ℂ)*z^2)
      (fun k => 2*k+1) (arcsinPrincipal z/Complex.sqrt (1-z^2)) := by
  exact ArcsineContinuedFraction.hasContinuedFraction_arcsin hz

/-- DLMF 4.25.E4: arctan continued fraction. -/
@[dlmf 4.25.E4]
theorem arctan_continued_fraction {z : ℂ} (hz : z∈arctanCutPlane) :
    DLMF.Core.HasContinuedFraction (fun k => if k=0 then z else (k:ℂ)^2*z^2)
      (fun k => 2*k+1) (Complex.arctan z) := by
  exact LogarithmContinuedFraction.hasContinuedFraction_arctan hz

/-- DLMF 4.25.E5: exp arccot continued fraction. -/
@[dlmf 4.25.E5]
theorem exp_arccot_continued_fraction (a : ℂ) {z : ℂ} (hz : z∈arccotCutPlane) :
    DLMF.Core.HasContinuedFraction (fun k => if k=0 then 2*a else a^2+(k:ℂ)^2)
      (fun k => if k=0 then z-a else (2*k+1)*z) (Complex.exp (2*a*arccotPrincipal z)-1) :=
  TanScaledFraction.exp_arccot_continued_fraction' a hz

end DLMF.Elementary
end
