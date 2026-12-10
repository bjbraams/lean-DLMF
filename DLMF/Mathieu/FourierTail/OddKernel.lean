/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Bessel.BesselIntegral
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.LargeIntegerOrder
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.IntegralEquations
import all DLMF.Mathieu.IntegralEquationKernels
import DLMFMathlib.MeasureTheory.Integral.PathParametric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fourier extraction from the odd-index Mathieu cosine kernel

The order-zero Bessel integral rewrites the kernel of DLMF 28.10.10 as an average
of plane waves. Taking an odd Fourier coefficient leaves a weighted sine integral
multiplied by an integer-order Bessel function.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics Polynomial
open scoped Real Topology Interval

namespace DLMF.Mathieu.FourierTail.Odd

open DLMF.Bessel

/-- Take the cosine Fourier coefficient of a plane wave using Bessel’s integral. -/
private lemma integral_exp_mul_cos_eq_besselJ (z : ℂ) (m : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), exp (I * z * cos x) * cos ((m : ℂ) * x) =
      (2 * π : ℂ) * I ^ m * besselJ (m : ℂ) z := by
  let f (x : ℝ) := exp (I * (z * sin x - (m : ℂ) * x))
  let g (x : ℝ) := exp (I * z * cos x) * exp (-(I * (m : ℂ) * x))
  let g' (x : ℝ) := exp (I * z * cos x) * exp (I * (m : ℂ) * x)
  have fperiod : Function.Periodic f (2 * π) := by
    intro x
    unfold f
    rw [ofReal_add, ofReal_mul, ofReal_ofNat, Complex.sin_add_two_pi,
      show I * (z * sin (x : ℂ) - (m : ℂ) * ((x : ℂ) + 2 * π)) =
        I * (z * sin (x : ℂ) - (m : ℂ) * x) + ((-(m : ℤ)) : ℂ) * (2 * π * I)
        by push_cast; ring, exp_add, ← Int.cast_neg, exp_int_mul_two_pi_mul_I, mul_one]
  have hfg (x : ℝ) : f (x + π / 2) = (I ^ m)⁻¹ * g x := by
    unfold f g
    simp only [ofReal_add, ofReal_div, ofReal_ofNat, sin_add_pi_div_two]
    rw [show I * (z * cos (x : ℂ) - (m : ℂ) * ((x : ℂ) + π / 2)) =
      -((m : ℂ) * (π / 2 * I)) + I * z * cos x + -(I * (m : ℂ) * x) by ring,
      exp_add, exp_add, exp_neg, exp_nat_mul, exp_pi_div_two_mul_I]
    ring
  have hf := besselJ_int_eq_integral_exp (m : ℤ) z
  change besselJ ((m : ℤ) : ℂ) z = (1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), f x at hf
  rw [Int.cast_natCast] at hf
  have hshift := fperiod.intervalIntegral_add_eq (π / 2) 0
  have H := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π) f (π / 2)
  rw [zero_add] at H
  rw [zero_add, add_comm (π / 2) (2 * π), ← H] at hshift
  simp_rw [hfg, intervalIntegral.integral_const_mul] at hshift
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : I ^ m ≠ 0 := pow_ne_zero m I_ne_zero
  have h₁ : ∫ x in (0 : ℝ)..(2 * π), g x = (2 * π : ℂ) * I ^ m * besselJ (m : ℂ) z := by
    rw [hf, ← hshift]
    field_simp
  have hreflect (x : ℝ) : g (2 * π - x) = g' x := by
    unfold g g'
    rw [ofReal_sub, ofReal_mul, ofReal_ofNat, Complex.cos_sub, Complex.cos_two_pi,
      Complex.sin_two_pi, one_mul, zero_mul, add_zero,
      show -(I * (m : ℂ) * (2 * π - x : ℂ)) =
        I * (m : ℂ) * x + ((-(m : ℤ)) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_add, ← Int.cast_neg, exp_int_mul_two_pi_mul_I, mul_one]
  have h₂ : (∫ x in (0 : ℝ)..(2 * π), g' x) = ∫ x in (0 : ℝ)..(2 * π), g x := by
    simpa only [sub_self, sub_zero, hreflect] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) g (2 * π)
  have hg : Continuous g := by unfold g; fun_prop
  have hg' : Continuous g' := by unfold g'; fun_prop
  have he (x : ℝ) : g x + g' x = 2 * (exp (I * z * cos x) * cos ((m : ℂ) * x)) := by
    unfold g g'
    have hcos : cos ((m : ℂ) * x) =
        (exp (I * (m : ℂ) * x) + exp (-(I * (m : ℂ) * x))) / 2 := by
      rw [Complex.cos, show (m : ℂ) * x * I = I * (m : ℂ) * x by ring,
        show -((m : ℂ) * x) * I = -(I * (m : ℂ) * x) by ring]
    rw [hcos]
    ring
  have H := intervalIntegral.integral_add (μ := volume)
    (hg.intervalIntegrable 0 (2 * π)) (hg'.intervalIntegrable 0 (2 * π))
  simp_rw [he, intervalIntegral.integral_const_mul, h₂, h₁] at H
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (H.trans (by ring))

/-- Evaluate the cosine Fourier coefficient of a shifted order-zero Bessel kernel. -/
private lemma integral_besselJ_zero_add_cos (w z : ℂ) (m : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), besselJ 0 (w + z * cos x) * cos ((m : ℂ) * x) =
      I ^ m * ∫ t in (0 : ℝ)..(2 * π), exp (I * w * sin t) * besselJ (m : ℂ) (z * sin t) := by
  let F (x t : ℝ) := exp (I * ((w + z * cos x) * sin t)) * cos ((m : ℂ) * x)
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = (1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), ∫ t in (0 : ℝ)..(2 * π), F x t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      have H := besselJ_int_eq_integral_exp 0 (w + z * cos (x : ℂ))
      simp only [Int.cast_zero, zero_mul, sub_zero] at H
      dsimp only
      rw [H]
      simp only [F, intervalIntegral.integral_mul_const, mul_assoc]
    _ = I ^ m * ∫ t in (0 : ℝ)..(2 * π), exp (I * w * sin t) * besselJ (m : ℂ) (z * sin t) := by
      rw [intervalIntegral_integral_swap_continuous hc (by positivity) (by positivity)]
      have he (t : ℝ) :
          ∫ x in (0 : ℝ)..(2 * π), F x t =
            (2 * π : ℂ) * I ^ m * (exp (I * w * sin t) * besselJ (m : ℂ) (z * sin t)) := by
        have hterm (x : ℝ) : F x t =
            exp (I * w * sin t) * (exp (I * (z * sin t) * cos x) * cos ((m : ℂ) * x)) := by
          unfold F
          rw [show I * ((w + z * cos (x : ℂ)) * sin t) =
            I * w * sin t + I * (z * sin t) * cos x by ring, exp_add]
          ring
        simp_rw [hterm, intervalIntegral.integral_const_mul, integral_exp_mul_cos_eq_besselJ]
        ring
      simp_rw [he, intervalIntegral.integral_const_mul]
      field_simp
      simp only [mul_comm (sin _) z]


/-- The sine kernel integrated against an odd-index Mathieu cosine function on the quarter period.
-/
def sineKernelIntegral (n : ℕ) (q : ℝ) (h s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), sin (2 * h * cos t * s) * mathieuCe (2 * n + 1) t q

/-- Differentiate the quarter-period integral with respect to the kernel argument. -/
lemma hasDerivAt_sineKernelIntegral (n : ℕ) (q : ℝ) (h s : ℂ) :
    HasDerivAt (sineKernelIntegral n q h)
      (∫ t in (0 : ℝ)..(π / 2), 2 * h * cos t * cos (2 * h * cos t * s) *
        mathieuCe (2 * n + 1) t q) s := by
  have hc : Continuous fun t : ℝ => mathieuCe (2 * n + 1) t q :=
    (isMathieuSolution_mathieuCe (2 * n + 1) q).differentiable.continuous.comp continuous_ofReal
  have hz (s : ℂ) (t : ℝ) : HasDerivAt (fun s => sin (2 * h * cos (t : ℂ) * s))
      (2 * h * cos t * cos (2 * h * cos t * s)) s := by
    convert (((hasDerivAt_id' s).const_mul (2 * h * cos (t : ℂ))).csin) using 1
    ring
  have hf : Continuous (fun p : ℂ × ℝ => mathieuCe (2 * n + 1) p.2 q) :=
    hc.comp continuous_snd
  exact hasDerivAt_intervalIntegral_of_continuous_kernel
    (fun s t => (hz s t).mul_const (mathieuCe (2 * n + 1) t q))
    ((by fun_prop : Continuous fun p : ℂ × ℝ => sin (2 * h * cos p.2 * p.1)).mul hf)
    ((by fun_prop : Continuous fun p : ℂ × ℝ => 2 * h * cos p.2 *
      cos (2 * h * cos p.2 * p.1)).mul hf) s

/-- The sine integral is odd in the kernel argument. -/
private lemma sineKernelIntegral_neg (n : ℕ) (q : ℝ) (h s : ℂ) :
    sineKernelIntegral n q h (-s) = -sineKernelIntegral n q h s := by
  simp only [sineKernelIntegral, mul_neg, sin_neg, neg_mul, intervalIntegral.integral_neg]

/-- Reflect the exponential kernel to express its integral by the sine integral. -/
private lemma oddCe_exponential_integral (n : ℕ) (q : ℝ) (h s : ℂ) :
    ∫ t in (0 : ℝ)..π, exp (I * (2 * h * cos t * s)) * mathieuCe (2 * n + 1) t q =
      2 * I * sineKernelIntegral n q h s := by
  let f (t : ℝ) := exp (I * (2 * h * cos t * s)) * mathieuCe (2 * n + 1) t q
  let g (t : ℝ) := -(exp (-(I * (2 * h * cos t * s))) * mathieuCe (2 * n + 1) t q)
  have hc : Continuous fun t : ℝ => mathieuCe (2 * n + 1) t q :=
    (isMathieuSolution_mathieuCe (2 * n + 1) q).differentiable.continuous.comp continuous_ofReal
  have hf : Continuous f := (by fun_prop : Continuous
    fun t : ℝ => exp (I * (2 * h * cos t * s))).mul hc
  have hg : Continuous g := ((by fun_prop : Continuous
    fun t : ℝ => exp (-(I * (2 * h * cos t * s)))).mul hc).neg
  have hfg (t : ℝ) : f (π - t) = g t := by
    unfold f g
    simp only [ofReal_sub, cos_pi_sub]
    rw [show (π : ℂ) - t = -(t : ℂ) + π by ring, mathieuCe_odd_add_pi, mathieuCe_neg]
    simp only [mul_neg]
    rw [show I * (-(2 * h * cos (t : ℂ)) * s) = -(I * (2 * h * cos t * s)) by ring]
  have hI : (∫ t in (π / 2)..π, f t) = ∫ t in (0 : ℝ)..(π / 2), g t := by
    have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) f π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at H
    simpa only [hfg] using H.symm
  have he (t : ℝ) : f t + g t = 2 * I * (sin (2 * h * cos t * s) *
      mathieuCe (2 * n + 1) t q) := by
    unfold f g
    rw [Complex.sin, show (2 * h * cos (t : ℂ) * s) * I = I * (2 * h * cos t * s) by ring,
      show -(2 * h * cos (t : ℂ) * s) * I = -(I * (2 * h * cos t * s)) by ring]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  change (∫ t in (0 : ℝ)..π, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (π / 2)) (hf.intervalIntegrable (π / 2) π), hI,
    ← intervalIntegral.integral_add (hf.intervalIntegrable 0 (π / 2))
      (hg.intervalIntegrable 0 (π / 2))]
  simp_rw [he, intervalIntegral.integral_const_mul, sineKernelIntegral]

/-- Reflection of the argument of a positive integer-order Bessel function. -/
private lemma besselJ_nat_neg_argument (m : ℕ) (z : ℂ) :
    besselJ (m : ℂ) (-z) = (-1 : ℂ) ^ m * besselJ (m : ℂ) z := by
  have H : normalizedBesselJ m (-z) = normalizedBesselJ m z := by
    simp only [normalizedBesselJ, neg_div, neg_sq]
  rw [besselJ_nat_eq_monomial_mul_normalized, H,
    besselJ_nat_eq_monomial_mul_normalized, neg_div, neg_pow, mul_div_assoc, mul_assoc]

/-- Fubini extracts the cosine Fourier coefficient of the Bessel kernel. -/
private lemma integral_kernel_mul_cos (n k : ℕ) (q : ℝ) (h : ℂ) :
    (∫ x in (0 : ℝ)..2 * π,
      (∫ t in (0 : ℝ)..π, besselJ 0 (2 * h * (cos t + cos x)) *
        mathieuCe (2 * n + 1) t q) * cos ((k : ℂ) * x)) =
      I ^ k * ∫ t in (0 : ℝ)..π, ∫ y in (0 : ℝ)..2 * π,
        exp (I * (2 * h * cos t) * sin y) * besselJ (k : ℂ) (2 * h * sin y) *
          mathieuCe (2 * n + 1) t q := by
  let f (t : ℝ) := mathieuCe (2 * n + 1) t q
  let K (x t : ℝ) := besselJ 0 (2 * h * (cos t + cos x))
  have hc : Continuous f :=
    (isMathieuSolution_mathieuCe (2 * n + 1) q).differentiable.continuous.comp continuous_ofReal
  have hb (j : ℕ) : Continuous (besselJ (j : ℂ)) := by
    simpa only [Int.cast_natCast] using continuousOn_univ.mp
      (Complex.analyticOnNhd_besselJ_int (j : ℤ)).continuousOn
  have hK : Continuous (Function.uncurry (fun x t => K x t * f t * cos ((k : ℂ) * x))) := by
    unfold Function.uncurry K
    have hu : Continuous fun p : ℝ × ℝ => 2 * h * (cos p.2 + cos p.1) := by fun_prop
    have hv : Continuous fun p : ℝ × ℝ => cos ((k : ℂ) * p.1) := by fun_prop
    have hb₀ : Continuous (besselJ 0) := by simpa only [Nat.cast_zero] using hb 0
    convert (((hb₀.comp hu).mul (hc.comp continuous_snd)).mul hv) using 1
    funext p
    rfl
  have hJ (t : ℝ) : (∫ x in (0 : ℝ)..2 * π, K x t * cos ((k : ℂ) * x)) =
      I ^ k * ∫ y in (0 : ℝ)..2 * π, exp (I * (2 * h * cos t) * sin y) *
        besselJ (k : ℂ) (2 * h * sin y) := by
    simpa only [K, mul_add] using integral_besselJ_zero_add_cos (2 * h * cos t) (2 * h) k
  have h₁ (x : ℝ) : (∫ t in (0 : ℝ)..π, K x t * f t) * cos ((k : ℂ) * x) =
      ∫ t in (0 : ℝ)..π, K x t * f t * cos ((k : ℂ) * x) := by
    exact (intervalIntegral.integral_mul_const (cos ((k : ℂ) * x)) (fun t => K x t * f t)).symm
  change (∫ x in (0 : ℝ)..2 * π, (∫ t in (0 : ℝ)..π, K x t * f t) * cos ((k : ℂ) * x)) = _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [h₁]
  rw [intervalIntegral_integral_swap_continuous hK (by positivity) Real.pi_pos.le]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have he (x : ℝ) : K x t * f t * cos ((k : ℂ) * x) =
      (K x t * cos ((k : ℂ) * x)) * f t := by ring
  simp_rw [he, intervalIntegral.integral_mul_const, hJ, mul_assoc (I ^ k)]
  rfl

/-- Integrate the resulting phase kernel against the odd Mathieu cosine function. -/
private lemma integral_phaseKernel_mul_ce (n k : ℕ) (q : ℝ) (h : ℂ) :
    (∫ t in (0 : ℝ)..π, ∫ y in (0 : ℝ)..2 * π, exp (I * (2 * h * cos t) * sin y) *
      besselJ (k : ℂ) (2 * h * sin y) * mathieuCe (2 * n + 1) t q) =
      2 * I * ∫ y in (0 : ℝ)..2 * π,
        sineKernelIntegral n q h (sin y) * besselJ (k : ℂ) (2 * h * sin y) := by
  let f (t : ℝ) := mathieuCe (2 * n + 1) t q
  have hc : Continuous f :=
    (isMathieuSolution_mathieuCe (2 * n + 1) q).differentiable.continuous.comp continuous_ofReal
  have hb (j : ℕ) : Continuous (besselJ (j : ℂ)) := by
    simpa only [Int.cast_natCast] using continuousOn_univ.mp
      (Complex.analyticOnNhd_besselJ_int (j : ℤ)).continuousOn
  have hH : Continuous (Function.uncurry (fun (t y : ℝ) =>
      exp (I * (2 * h * cos t) * sin y) * besselJ (k : ℂ) (2 * h * sin y) * f t)) := by
    unfold Function.uncurry
    have hu : Continuous fun p : ℝ × ℝ => 2 * h * sin p.2 := by fun_prop
    have hv : Continuous fun p : ℝ × ℝ => exp (I * (2 * h * cos p.1) * sin p.2) := by fun_prop
    exact (hv.mul ((hb k).comp hu)).mul (hc.comp continuous_fst)
  rw [intervalIntegral_integral_swap_continuous hH Real.pi_pos.le (by positivity)]
  have ht (t y : ℝ) : exp (I * (2 * h * cos t) * sin y) *
        besselJ (k : ℂ) (2 * h * sin y) * f t =
      (exp (I * (2 * h * cos t * sin y)) * f t) * besselJ (k : ℂ) (2 * h * sin y) := by
    rw [mul_assoc I]
    ring
  have hInner (y : ℝ) :
      ∫ t in (0 : ℝ)..π, exp (I * (2 * h * cos t) * sin y) *
          besselJ (k : ℂ) (2 * h * sin y) * f t =
        2 * I * sineKernelIntegral n q h (sin y) * besselJ (k : ℂ) (2 * h * sin y) := by
    simp_rw [ht, intervalIntegral.integral_mul_const]
    unfold f
    rw [oddCe_exponential_integral n q h]
  have he (y : ℝ) : 2 * I * sineKernelIntegral n q h (sin y) *
      besselJ (k : ℂ) (2 * h * sin y) = (2 * I) *
        (sineKernelIntegral n q h (sin y) * besselJ (k : ℂ) (2 * h * sin y)) := by ring
  simp_rw [hInner, he, intervalIntegral.integral_const_mul]

/-- The odd Mathieu Fourier coefficient from the Bessel-kernel equation and reflection. -/
lemma integral_oddCosineKernel_fourier (n m : ℕ) {q : ℝ} {h : ℂ}
    (hQ : h = (q : ℂ) ^ (1 / 2 : ℂ)) :
    mathieuWII (mathieuA (2 * n + 1) q) q π * mathieuFourierA (2 * n + 1) (2 * m + 1) q =
      (4 / π) * (-1 : ℂ) ^ (m + 1) * ∫ t in (0 : ℝ)..π,
        besselJ ((2 * m + 1 : ℕ) : ℂ) (2 * h * sin t) * sineKernelIntegral n q h (sin t) := by
  let k := 2 * m + 1
  let f (t : ℝ) := mathieuCe (2 * n + 1) t q
  let W := mathieuWII (mathieuA (2 * n + 1) q) q π
  let K (x t : ℝ) := besselJ 0 (2 * h * (cos t + cos x))
  have hk (x : ℝ) : (∫ t in (0 : ℝ)..π, K x t * f t) = W * f x := by
    simpa only [K, f, W, hQ, ofReal_cos] using integral_besselJ_mathieuCe (2 * n + 1) q (x : ℂ)
  have hb (j : ℕ) : Continuous (besselJ (j : ℂ)) := by
    simpa only [Int.cast_natCast] using continuousOn_univ.mp
      (Complex.analyticOnNhd_besselJ_int (j : ℤ)).continuousOn
  let G (y : ℝ) := sineKernelIntegral n q h (sin y) * besselJ (k : ℂ) (2 * h * sin y)
  have hperiod (y : ℝ) : G (y + π) = G y := by
    simp only [G, ofReal_add, Complex.sin_add_pi, sineKernelIntegral_neg, mul_neg,
      besselJ_nat_neg_argument]
    rw [show (-1 : ℂ) ^ k = -1 by unfold k; rw [pow_add, pow_mul]; norm_num]
    ring
  have hG : Continuous G := by
    have hs : Continuous (sineKernelIntegral n q h) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_sineKernelIntegral n q h s).continuousAt
    have hsin : Continuous fun y : ℝ => sineKernelIntegral n q h (sin y) :=
      hs.comp (by fun_prop)
    exact hsin.mul ((hb k).comp (by fun_prop))
  have hhalf : (∫ y in (0 : ℝ)..(2 * π), G y) = 2 * ∫ y in (0 : ℝ)..π, G y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable 0 π) (hG.intervalIntegrable π (2 * π))]
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := π) G π
    rw [zero_add, show π + π = 2 * π by ring] at hshift
    rw [← hshift]
    simp_rw [hperiod]
    ring
  have hI := integral_kernel_mul_cos n k q h
  change (∫ x in (0 : ℝ)..2 * π, (∫ t in (0 : ℝ)..π, K x t * f t) * cos ((k : ℂ) * x)) = _ at hI
  simp_rw [hk, mul_assoc W, intervalIntegral.integral_const_mul] at hI
  rw [integral_phaseKernel_mul_ce] at hI
  change _ = I ^ k * (2 * I * ∫ y in (0 : ℝ)..2 * π, G y) at hI
  rw [hhalf] at hI
  have hk₀ : k ≠ 0 := by unfold k; omega
  rw [mathieuFourierA_def, ite_eq_right hk₀]
  change W * (1 / π * (∫ x in (0 : ℝ)..2 * π, f x * cos ((k : ℂ) * x))) = _
  have he : W * (1 / π * (∫ x in (0 : ℝ)..2 * π, f x * cos ((k : ℂ) * x))) =
      (1 / π) * (W * (∫ x in (0 : ℝ)..2 * π, f x * cos ((k : ℂ) * x))) := by ring
  rw [he, hI, show I ^ k * (2 * I * (2 * ∫ y in (0 : ℝ)..π, G y)) =
      2 * (I ^ k * (2 * I)) * (∫ y in (0 : ℝ)..π, G y) by ring]
  have hpow : I ^ k * (2 * I) = 2 * (-1 : ℂ) ^ (m + 1) := by
    rw [show I ^ k * (2 * I) = 2 * I ^ (k + 1) by rw [pow_succ]; ring,
      show k + 1 = 2 * (m + 1) by unfold k; omega, pow_mul, I_sq]
  rw [hpow]
  unfold G
  dsimp only [k]
  simp_rw [mul_comm (sineKernelIntegral n q h _) (besselJ _ _)]
  ring


end DLMF.Mathieu.FourierTail.Odd
