/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
public import DLMF.Bessel.Basic.Definitions
import DLMF.Confluent.Confluence
import DLMF.Confluent.Whittaker
import DLMF.Bessel.KIntegralRep
import DLMF.Hypergeometric.IntegralRepresentations
import Carlson.Elliptic.Addition
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Hypergeometric.Solutions.Connections
import DLMF.Confluent.Regularized
import DLMF.Confluent.KummerProperties
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler and Laplace integral representations

Euler, parameter and Bessel-`J` integrals for the regularized Kummer function and the Laplace
integral for Tricomi's function (DLMF 13.4.1–13.4.4).

## Main results

* `regularized_euler_integral`: Euler's integral for `𝐌(a,b,z)` (DLMF 13.4.1).
* `regularized_parameter_integral`: raising the denominator parameter by a Beta integral
  (DLMF 13.4.2).
* `regularized_bessel_integral`: a Bessel-`J` integral for `𝐌(a,b,-z)` (DLMF 13.4.3).
* `besselJ_two_sqrt`, `besselI_two_sqrt`: `J_ν(2√(zt))` and `I_ν(2√(zt))` through the
  regularized `₀F₁`.
* `kummerU_laplace`: Tricomi's Laplace integral (DLMF 13.4.4) in its full stated region.

## Implementation notes

The `M` form of 13.4.1 is `kummerM_eq_euler_integral` in `DLMF.Confluent.KummerProperties`.

Tricomi's Laplace representation is first proved off the integer second parameters: the Gauss
connection formula tends to the defining Tricomi connection, while its Euler integral tends to
the Laplace integral. The Tau Ceti contributors' second Beta integrability theorem supplies the
fixed majorant; Mathlib's real Bernoulli inequality and dominated convergence justify the limit.
Holomorphic continuation in the argument and continuity in the second parameter cover every
parameter.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public section

open Complex Filter MeasureTheory intervalIntegral

open scoped Real Topology ENNReal

open DLMF.Hypergeometric

open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

/-- Euler's integral (DLMF 13.4.1): for `Re b > Re a > 0`,
`𝐌(a,b,z) = (1/(Γ(a)Γ(b-a))) ∫₀¹ e^{zt} t^{a-1} (1-t)^{b-a-1} dt`. -/
@[dlmf 13.4.E1]
theorem regularized_euler_integral {a b z : ℂ} (ha : 0 < a.re) (hba : 0 < (b - a).re) :
    regularizedHGFun {a} {b} z =
      1 / (Gamma a * Gamma (b - a)) *
        ∫ t : ℝ in (0 : ℝ)..1,
          exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) := by
  have hb : ∀ k : ℕ, b ≠ -k := Complex.ne_neg_natCast_of_re_pos (by
    have h : b.re = a.re + (b - a).re := by simp [sub_re]
    linarith)
  have hG : Gamma b ≠ 0 := Gamma_ne_zero hb
  have hM := kummerM_eq_euler_integral (a := a) (c := b) (z := z) ha hba
  rw [kummerM_eq_mul_regularizedHGFun hb] at hM
  apply mul_left_cancel₀ hG
  rw [hM]
  have hinter :
      (∫ t : ℝ in (0 : ℝ)..1,
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) * exp (z * t)) =
      ∫ t : ℝ in (0 : ℝ)..1,
        exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [hinter]
  simp [div_eq_mul_inv, mul_assoc]

/-- Raising the denominator parameter by termwise Beta integration of the entire
regularized Kummer series. -/
@[dlmf 13.4.E2]
theorem regularized_parameter_integral {a b c z : ℂ}
    (hc : 0 < c.re) (hbc : 0 < (b - c).re) :
    regularizedHGFun {a} {b} z =
      1 / Gamma (b - c) *
        ∫ t : ℝ in (0 : ℝ)..1,
          regularizedHGFun {a} {c} (z * t) * (t : ℂ) ^ (c - 1) *
            (1 - (t : ℂ)) ^ (b - c - 1) := by
  let w : ℝ → ℂ := fun t => (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (b - c - 1)
  let d : ℕ → ℂ := fun n => regularizedHGFunCoeff {a} {c} n * z ^ n
  let F : ℕ → ℝ → ℂ := fun n t => w t * (d n * (t : ℂ) ^ n)
  have hw : IntervalIntegrable w volume 0 1 := betaIntegral_convergent hc hbc
  have hd : Summable (fun n => ‖d n‖) :=
    ((hasFPowerSeriesOnBall_regularizedConfluent a c).hasSum_mul_pow
      (z := z) (by simp)).summable.norm
  have hFi (n : ℕ) : IntervalIntegrable (F n) volume 0 1 :=
    hw.mul_continuousOn (by fun_prop)
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 1) (μ := volume)
    (F := F) (f := fun t => w t * regularizedHGFun {a} {c} (z * t))
    (fun n t => ‖d n‖ * ‖w t‖) (fun n => (hFi n).def'.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun t ht => ?_)
    (Filter.Eventually.of_forall fun t _ => hd.mul_right ‖w t‖)
    (by simp_rw [tsum_mul_right]; exact hw.norm.const_mul _)
    (Filter.Eventually.of_forall fun t _ => ?_)
  · have hterm (n : ℕ) : (∫ t : ℝ in (0 : ℝ)..1, F n t) =
        d n * betaIntegral (c + n) (b - c) := by
      rw [betaIntegral, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [show c + n - 1 = (c - 1) + n by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'), cpow_natCast]
      dsimp [F, w]
      ring
    have hscaled (n : ℕ) : 1 / Gamma (b - c) * (∫ t : ℝ in (0 : ℝ)..1, F n t) =
        regularizedHGFunCoeff {a} {b} n * z ^ n := by
      have hcn : 0 < (c + n).re := by simp; positivity
      have hbn : 0 < (b + n).re := by
        have he : b.re = c.re + (b - c).re := by simp
        simp only [add_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hbeta : betaIntegral (c + n) (b - c) =
          Gamma (c + n) * Gamma (b - c) / Gamma (b + n) := by
        apply (eq_div_iff (Gamma_ne_zero_of_re_pos hbn)).mpr
        have he := Gamma_mul_Gamma_eq_betaIntegral hcn hbc
        rw [show c + n + (b - c) = b + n by ring] at he
        simpa [mul_comm] using he.symm
      rw [hterm, hbeta]
      dsimp only [d]
      rw [regularizedHGFunCoeff_singleton, regularizedHGFunCoeff_singleton]
      field_simp [Gamma_ne_zero_of_re_pos hbc, Gamma_ne_zero_of_re_pos hcn]
    have ht := hs.mul_left (1 / Gamma (b - c))
    simp_rw [hscaled] at ht
    have hseries := (hasFPowerSeriesOnBall_regularizedConfluent a b).hasSum_mul_pow
      (z := z) (by simp)
    rw [← ht.unique hseries]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [w]
    ring
  · rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    change ‖w t * (d n * (t : ℂ) ^ n)‖ ≤ ‖d n‖ * ‖w t‖
    simp only [norm_mul, norm_pow]
    calc
      ‖w t‖ * (‖d n‖ * ‖(t : ℂ)‖ ^ n) ≤ ‖w t‖ * (‖d n‖ * 1) := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) ht1
      _ = _ := by ring
  · convert ((hasFPowerSeriesOnBall_regularizedConfluent a c).hasSum_mul_pow
      (z := z * t) (by simp)).mul_left (w t) using 1
    funext n
    simp only [F, d, mul_pow]
    ring

/-- Gamma-weighted integral of regularized `₀F₁`, a generalization of
`integral_regularized0F1_gamma`: `∫₀^∞ e^{-t} t^{a-1} ₀F̃₁(;c;wt) dt = Γ(a) M̃(a,c,w)`. -/
theorem integral_exp_cpow_regularized0F1 {a c w : ℂ} (ha : 0 < a.re) :
    ∫ t : ℝ in Set.Ioi 0, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
      regularizedHGFun ∅ {c} (w * t) = Gamma a * regularizedHGFun {a} {c} w := by
  let d := regularizedHGFunCoeff (∅ : Multiset ℂ) {c}
  let F : ℕ → ℝ → ℂ := fun n t =>
    (d n * w ^ n) * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a + n - 1))
  have han (n : ℕ) : 0 < (a + n).re := by simp; positivity
  have hFi (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) :=
    (GammaIntegral_convergent (han n)).const_mul _
  have hnorm (n : ℕ) : (∫ t : ℝ in Set.Ioi 0, ‖F n t‖) =
      ‖d n * w ^ n‖ * Real.Gamma (a.re + n) := by
    rw [Real.Gamma_eq_integral (by positivity : 0 < a.re + n), ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [F, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, add_re, natCast_re, one_re]
  have hcoeff (n : ℕ) : Gamma (a.re : ℂ) * regularizedHGFunCoeff {(a.re : ℂ)} {c} n =
      Gamma ((a.re : ℂ) + n) * d n := by
    dsimp only [d]
    have hp : pochhammer (a.re : ℂ) n = Gamma ((a.re : ℂ) + n) / Gamma (a.re : ℂ) :=
      (Gamma_add_nat_div_Gamma_eq (n := n) (a.re : ℂ)
        (Complex.ne_neg_natCast_of_re_pos (by simpa using ha))).symm
    rw [regularizedHGFunCoeff_singleton, DLMF.Bessel.regularizedHGFunCoeff_empty, hp]
    field_simp [Gamma_ne_zero_of_re_pos (show 0 < (a.re : ℂ).re by simpa using ha)]
  have hnorm' (n : ℕ) : (∫ t : ℝ in Set.Ioi 0, ‖F n t‖) =
      Real.Gamma a.re *
        ‖regularizedHGFunCoeff {(a.re : ℂ)} {c} n * (‖w‖ : ℂ) ^ n‖ := by
    rw [hnorm]
    have he := congrArg norm (hcoeff n)
    simp only [norm_mul, Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le] at he
    rw [show (a.re : ℂ) + n = ((a.re + n : ℝ) : ℂ) by push_cast; rfl,
      Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le] at he
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_norm]
    linear_combination -(‖w‖ ^ n) * he
  have hsum : Summable (fun n => ∫ t : ℝ in Set.Ioi 0, ‖F n t‖) := by
    simp_rw [hnorm']
    exact ((hasFPowerSeriesOnBall_regularizedConfluent (a.re : ℂ) c).hasSum_mul_pow
      (z := (‖w‖ : ℂ)) (by simp)).summable.norm.mul_left _
  have hterm (n : ℕ) : (∫ t : ℝ in Set.Ioi 0, F n t) =
      Gamma a * (regularizedHGFunCoeff {a} {c} n * w ^ n) := by
    rw [show F n = fun t => (d n * w ^ n) *
      ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a + n - 1)) from rfl,
      MeasureTheory.integral_const_mul, ← GammaIntegral, ← Gamma_eq_integral (han n)]
    dsimp only [d]
    have hp : pochhammer a n = Gamma (a + n) / Gamma a :=
      (Gamma_add_nat_div_Gamma_eq (n := n) a (Complex.ne_neg_natCast_of_re_pos ha)).symm
    rw [DLMF.Bessel.regularizedHGFunCoeff_empty, regularizedHGFunCoeff_singleton, hp]
    field_simp [Gamma_ne_zero_of_re_pos ha]
  have hpoint (t : ℝ) (ht : 0 < t) : (∑' n, F n t) =
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * regularizedHGFun ∅ {c} (w * t) := by
    have hs := ((DLMF.Bessel.hasFPowerSeriesOnBall_regularized0F1 c).hasSum_mul_pow
      (z := w * t) (by simp)).mul_left ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1))
    convert hs.tsum_eq using 1
    apply tsum_congr
    intro n
    dsimp only [F, d]
    rw [show a + n - 1 = (a - 1) + n by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_natCast, mul_pow]
    ring
  have hi := hasSum_integral_of_summable_integral_norm hFi hsum
  simp_rw [hterm] at hi
  have he := ((hasFPowerSeriesOnBall_regularizedConfluent a c).hasSum_mul_pow
    (z := w) (by simp)).mul_left (Gamma a)
  rw [← hi.unique he]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hpoint t ht).symm)

/-- `(z t)^w = z^w t^w` for `t > 0`. -/
private lemma mul_ofReal_cpow_of_pos {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (z * t) ^ w = z ^ w * (t : ℂ) ^ w := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hz ht0), log_mul_ofReal t ht z hz,
    cpow_def_of_ne_zero hz, cpow_def_of_ne_zero ht0, ← ofReal_log ht.le, ← Complex.exp_add]
  ring_nf

/-- `((z t)^{1/2})^ν = z^{ν/2} t^{ν/2}` for `t > 0`. -/
private lemma sqrt_mul_cpow {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) (ν : ℂ) :
    ((z * t) ^ (1 / 2 : ℂ)) ^ ν = z ^ (ν / 2) * (t : ℂ) ^ (ν / 2) := by
  have hzt : z * t ≠ 0 := mul_ne_zero hz (ofReal_ne_zero.mpr ht.ne')
  have him : (log (z * t) * (1 / 2 : ℂ)).im = arg (z * t) / 2 := by
    simp [log_im]; ring
  rw [← cpow_mul _ (by rw [him]; linarith [neg_pi_lt_arg (z * t), Real.pi_pos])
      (by rw [him]; linarith [arg_le_pi (z * t), Real.pi_pos]),
    show 1 / 2 * ν = ν / 2 by ring, mul_ofReal_cpow_of_pos hz ht]

/-- `J_ν(2√(zt)) = z^{ν/2} t^{ν/2} ₀F̃₁(ν+1; -zt)`. -/
theorem besselJ_two_sqrt {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) (ν : ℂ) :
    besselJ ν (2 * (z * t) ^ (1 / 2 : ℂ)) =
      z ^ (ν / 2) * (t : ℂ) ^ (ν / 2) * regularizedHGFun ∅ {ν + 1} (-z * t) := by
  rw [besselJ_eq_regularized, show 2 * (z * t) ^ (1 / 2 : ℂ) / 2 = (z * t) ^ (1 / 2 : ℂ) by ring,
    sqrt_mul_cpow hz ht, mul_pow, Carlson.cpow_half_sq]
  congr 2
  ring

/-- `I_ν(2√(zt)) = z^{ν/2} t^{ν/2} ₀F̃₁(ν+1; zt)`. -/
theorem besselI_two_sqrt {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) (ν : ℂ) :
    besselI ν (2 * (z * t) ^ (1 / 2 : ℂ)) =
      z ^ (ν / 2) * (t : ℂ) ^ (ν / 2) * regularizedHGFun ∅ {ν + 1} (z * t) := by
  rw [besselI, show 2 * (z * t) ^ (1 / 2 : ℂ) / 2 = (z * t) ^ (1 / 2 : ℂ) by ring,
    sqrt_mul_cpow hz ht, mul_pow, Carlson.cpow_half_sq]
  congr 2
  ring

/-- The Bessel integral (DLMF 13.4.3): for `Re a > 0` and `Re z > 0`,
`𝐌(a,b,-z) = (z^{(1-b)/2}/Γ(a)) ∫₀^∞ e^{-t} t^{a-b/2-1/2} J_{b-1}(2√(zt)) dt`. -/
@[dlmf 13.4.E3]
theorem regularized_bessel_integral {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    regularizedHGFun {a} {b} (-z) =
      z ^ ((1 - b) / 2) / Gamma a *
        ∫ t : ℝ in Set.Ioi 0,
          exp (-(t : ℂ)) * (t : ℂ) ^ (a - b / 2 - 1 / 2) *
              besselJ (b - 1) (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hG : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      exp (-(t : ℂ)) * (t : ℂ) ^ (a - b / 2 - 1 / 2) *
          besselJ (b - 1) (2 * (z * t) ^ (1 / 2 : ℂ)) =
        z ^ ((b - 1) / 2) * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
          regularizedHGFun ∅ {b} (-z * t)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [besselJ_two_sqrt hz0 ht, show b - 1 + 1 = b by ring, ofReal_exp, ofReal_neg]
    have hp : (t : ℂ) ^ (a - b / 2 - 1 / 2) * (t : ℂ) ^ ((b - 1) / 2) = (t : ℂ) ^ (a - 1) := by
      rw [← cpow_add _ _ ht0]; ring_nf
    linear_combination (exp (-(t : ℂ)) * z ^ ((b - 1) / 2) *
      regularizedHGFun ∅ {b} (-z * t)) * hp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_exp_cpow_regularized0F1 ha]
  have hzz : z ^ ((1 - b) / 2) * z ^ ((b - 1) / 2) = 1 := by
    rw [← cpow_add _ _ hz0]; ring_nf; exact cpow_zero z
  rw [div_mul_eq_mul_div, eq_div_iff hG]
  linear_combination (-(Gamma a * regularizedHGFun {a} {b} (-z))) * hzz

/-- Absolute convergence of Tricomi's Laplace kernel throughout its stated
parameter region. A natural power of `1+t` supplies a finite Gamma majorant. -/
theorem integrable_kummerU_laplace {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * t) * (t : ℂ) ^ (a - 1) *
      (1 + (t : ℂ)) ^ (b - a - 1)) (Set.Ioi 0) := by
  let N : ℕ := ⌈(b - a - 1).re⌉₊
  let G : ℕ → ℝ → ℝ := fun k t => (N.choose k : ℝ) *
    (t ^ (a.re + k - 1) * Real.exp (-z.re * t))
  have hG (k : ℕ) : IntegrableOn (G k) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (s := a.re + k - 1) (b := z.re)
      (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hz
    simp only [Real.rpow_one] at h
    exact h.const_mul _
  have hsum : IntegrableOn (fun t => ∑ k ∈ Finset.range (N + 1), G k t) (Set.Ioi 0) :=
    integrable_finsetSum _ (fun k _ => hG k)
  have hmajor (t : ℝ) (ht : 0 < t) : (∑ k ∈ Finset.range (N + 1), G k t) =
      Real.exp (-z.re * t) * t ^ (a.re - 1) * (1 + t) ^ N := by
    rw [add_comm (1 : ℝ) t, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [G]
    rw [show a.re + k - 1 = (a.re - 1) + k by ring,
      Real.rpow_add ht, Real.rpow_natCast, one_pow]
    ring
  refine Integrable.mono' hsum (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [hmajor t ht, norm_mul, norm_mul, Complex.norm_exp,
    norm_cpow_eq_rpow_re_of_pos ht,
    show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + t)]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by simpa [N] using Nat.le_ceil (b - a - 1).re)

/-- Tricomi's normalized Laplace integral is continuous in the second parameter.
A fixed integer power dominates every kernel in a neighborhood of that parameter. -/
theorem continuous_kummerU_laplace_integral {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    Continuous (fun b : ℂ => 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) := by
  apply continuous_iff_continuousAt.mpr
  intro b₀
  apply ContinuousAt.const_mul
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b₀.re - a.re ≤ N := exists_nat_ge _
  let F (b : ℂ) (t : ℝ) := exp (-z * t) * (t : ℂ) ^ (a - 1) *
    (1 + (t : ℂ)) ^ (b - a - 1)
  have hmeas (b : ℂ) : AEStronglyMeasurable (F b) (volume.restrict (Set.Ioi 0)) :=
    Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)
  apply continuousAt_of_dominated (F := F) (bound := fun t => ‖F (a + N + 1) t‖)
    (Eventually.of_forall hmeas) ?_ (integrable_kummerU_laplace (b := a + N + 1) ha hz).norm ?_
  · filter_upwards [Metric.ball_mem_nhds b₀ (by norm_num : (0 : ℝ) < 1)] with b hb
    have hbR : b.re < b₀.re + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hb
      have hh := (abs_lt.mp ((abs_re_le_norm (b - b₀)).trans_lt hb)).2
      simp only [sub_re] at hh
      linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + t),
      norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + t)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    simp only [sub_re, add_re, one_re, natCast_re]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hbase : 1 + (t : ℂ) ≠ 0 := by
      have hh : 0 < (1 + (t : ℂ)).re := by simp; linarith
      intro he
      simp [he] at hh
    exact ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).const_cpow
      (Or.inl hbase) |>.const_mul _

/-- Once the Laplace representation is identified off the integer second parameters,
continuity supplies every integer parameter as well. -/
theorem kummerU_laplace_of_eqOn_integerComplement {a b z : ℂ}
    (ha : 0 < a.re) (hz : 0 < z.re)
    (h : ∀ c ∈ integerComplement, kummerU a c z =
      1 / Gamma a * ∫ t : ℝ in Set.Ioi 0, exp (-z * t) * (t : ℂ) ^ (a - 1) *
        (1 + (t : ℂ)) ^ (c - a - 1)) :
    kummerU a b z = 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) := by
  have hzN : z ≠ 0 := by intro he; simp [he] at hz
  exact eq_of_continuousAt_of_integerComplement
    (continuousAt_kummerU_comp continuousAt_const continuousAt_id hzN)
    ((continuous_kummerU_laplace_integral ha hz).continuousAt) h

/-- Bernoulli's inequality compares rational approximations to the exponential. -/
private lemma rpow_one_add_div_neg_le {u B T : ℝ} (hu : 0 ≤ u) (hB : 0 < B) (hBT : B ≤ T) :
    (1 + u / T) ^ (-T) ≤ (1 + u / B) ^ (-B) := by
  have hT : 0 < T := hB.trans_le hBT
  have hp := one_add_mul_self_le_rpow_one_add (s := u / T)
    (by have hh : 0 ≤ u / T := div_nonneg hu hT.le; linarith)
    ((le_div_iff₀ hB).mpr (by simpa using hBT) : 1 ≤ T / B)
  rw [show 1 + T / B * (u / T) = 1 + u / B by field_simp] at hp
  have hpow := Real.rpow_le_rpow (by positivity) hp hB.le
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hB.ne'] at hpow
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow

/-- The rational Euler kernels tend to Tricomi's Laplace kernel on a sufficiently
large positive real ray. The Tau Ceti contributors' second Beta integrability
theorem supplies the fixed majorant. -/
private lemma tendsto_tricomi_rational_integral {a b : ℂ} (ha : 0 < a.re) {x : ℝ}
    (hx : max 0 b.re < x) :
    Tendsto (fun T : ℝ => 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      (1 + (x : ℂ) * t / T) ^ (-(T : ℂ)) * (t : ℂ) ^ (a - 1) *
        (1 + (t : ℂ)) ^ (b - a - 1)) atTop
      (𝓝 (1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
        exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))) := by
  let B : ℝ := (max 0 b.re + x) / 2
  have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
  have hB : 0 < B := by dsimp [B]; linarith [le_max_left 0 b.re]
  have hBx : B ≤ x := by dsimp [B]; linarith
  have hBb : b.re < B := by dsimp [B]; linarith [le_max_right 0 b.re]
  let F (T t : ℝ) : ℂ := (1 + (x : ℂ) * t / T) ^ (-(T : ℂ)) * (t : ℂ) ^ (a - 1) *
    (1 + (t : ℂ)) ^ (b - a - 1)
  let G (t : ℝ) : ℝ := t ^ (a.re - 1) * (1 + t) ^ (-(a.re + (B - b.re + 1)))
  have hG : IntegrableOn G (Set.Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow ha (by linarith)
  have hmeas (T : ℝ) : AEStronglyMeasurable (F T) (volume.restrict (Set.Ioi 0)) :=
    Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖F T t‖ ≤ G t := by
    filter_upwards [eventually_ge_atTop B] with T hBT
    have hT : 0 < T := hB.trans_le hBT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hrat : (1 + x * t / T) ^ (-T) ≤ (1 + t) ^ (-B) := by
      apply (rpow_one_add_div_neg_le (mul_nonneg hx0.le ht.le) hB hBT).trans
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have hxt : t ≤ x * t / B := (le_div_iff₀ hB).mpr (by nlinarith)
      linarith
    dsimp only [F, G]
    rw [norm_mul, norm_mul,
      show 1 + (x : ℂ) * t / T = ((1 + x * t / T : ℝ) : ℂ) by push_cast; rfl,
      show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 + x * t / T),
      norm_cpow_eq_rpow_re_of_pos ht,
      norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 + t)]
    simp only [neg_re, ofReal_re, sub_re, one_re]
    calc
      _ ≤ (1 + t) ^ (-B) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1) := by gcongr
      _ = _ := by
        rw [show -(a.re + (B - b.re + 1)) = -B + (b.re - a.re - 1) by ring]
        rw [Real.rpow_add (by positivity)]
        ring
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), Tendsto (fun T => F T t) atTop
      (𝓝 (exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))) := by
    filter_upwards with t
    have hh := (Complex.tendsto_one_add_div_cpow_exp ((x : ℂ) * t)).inv₀ (exp_ne_zero _)
    rw [← Complex.exp_neg] at hh
    simpa only [F, cpow_neg, neg_mul] using (hh.mul_const ((t : ℂ) ^ (a - 1))).mul_const
      ((1 + (t : ℂ)) ^ (b - a - 1))
  exact (tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall hmeas) hbound hG hlim).const_mul _

/-- Cancel only the two regular Gamma factors in the Gauss connection formula. -/
private lemma gauss_connection_cancel (C D A B E H K P Q : ℂ) (hC : C ≠ 0) (hD : D ≠ 0) :
    D / C * (C * A / (D * B) * P + C * E / (H * K) * Q) =
      A / B * P + D / K * (E / H) * Q := by
  rw [mul_add]
  congr 1
  · calc
      _ = (C * C⁻¹) * (D * D⁻¹) * (A / B * P) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = _ := by rw [mul_inv_cancel₀ hC, mul_inv_cancel₀ hD]; ring
  · calc
      _ = (C * C⁻¹) * (D / K * (E / H) * Q) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = _ := by rw [mul_inv_cancel₀ hC]; ring

/-- The normalized Gauss connection formula converges to the defining Tricomi connection. -/
private lemma tendsto_gauss_tricomi_connection {a b : ℂ} (ha : 0 < a.re)
    (hb : ∀ j : ℤ, b ≠ j) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => Gamma (T + 1 - b) / Gamma (T + a + 1 - b) *
      ₂F₁ a (T : ℂ) (T + a + 1 - b) (1 - (x : ℂ) / T)) atTop
      (𝓝 (kummerU a b x)) := by
  have hM := tendsto_ordinaryHypergeometric_add_div_atTop a b 0 (x : ℂ)
  simp only [zero_add] at hM
  have hM₂ := tendsto_ordinaryHypergeometric_add_div_atTop (a - b + 1) (2 - b) (1 - b) (x : ℂ)
  have hQ := DLMF.Gamma.Gamma_ratio_power (a := 1 - b) (b := 0)
  simp only [add_zero, sub_zero] at hQ
  simp_rw [show ∀ T : ℝ, (T : ℂ) + (1 - b) = (T : ℂ) + 1 - b from fun T => by ring] at hQ
  have hsum := (hM.const_mul (Gamma (1 - b) / Gamma (a - b + 1))).add
    (((hQ.mul_const ((x : ℂ) ^ (1 - b))).mul hM₂).const_mul (Gamma (b - 1) / Gamma a))
  simp only [one_mul] at hsum
  rw [kummerU_eq_connection a b x hb, kummerUConnection]
  simp only [mul_assoc] at hsum ⊢
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (max x (max 0 b.re) + 1)] with T hT
  have hTx : x < T := by linarith [le_max_left x (max 0 b.re)]
  have hT0 : 0 < T := hx.trans hTx
  have hTb : b.re < T := by
    linarith [le_max_right x (max 0 b.re), le_max_right 0 b.re]
  have hTc : 0 < (T + a + 1 - b : ℂ).re := by simp; linarith
  have hTd : 0 < (T + 1 - b : ℂ).re := by simp; linarith
  have hC := Gamma_ne_zero_of_re_pos hTc
  have hD := Gamma_ne_zero_of_re_pos hTd
  have he : ∀ j : ℤ, (T + a + 1 - b : ℂ) - a - T ≠ j := by
    intro j hj
    apply hb (1 - j)
    push_cast
    linear_combination -hj
  have hxt : 0 < x / T := div_pos hx hT0
  have hxT : x / T < 1 := (div_lt_one hT0).mpr hTx
  have hz : ‖1 - (x : ℂ) / T‖ < 1 := by
    rw [show 1 - (x : ℂ) / T = ((1 - x / T : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw : ‖1 - (1 - (x : ℂ) / T)‖ < 1 := by
    rw [sub_sub_cancel, show (x : ℂ) / T = ((x / T : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg hxt.le]
    exact hxT
  have hc := DLMF.Hypergeometric.zero_first_connection_one_of_not_neg_nat
    (a := a) (b := (T : ℂ)) (Complex.ne_neg_natCast_of_re_pos hTc) he hz hw
  simp only [DLMF.Hypergeometric.oneFirst, DLMF.Hypergeometric.oneSecond, sub_sub_cancel] at hc
  rw [show (T + a + 1 - b : ℂ) - a - T + 1 = 2 - b by ring,
    show a + T - (T + a + 1 - b : ℂ) + 1 = b by ring,
    show (T + a + 1 - b : ℂ) - a - T = 1 - b by ring,
    show (T + a + 1 - b : ℂ) - a = T + 1 - b by ring,
    show (T + a + 1 - b : ℂ) - T = a - b + 1 by ring,
    show a + T - (T + a + 1 - b : ℂ) = b - 1 by ring] at hc
  rw [hc, gauss_connection_cancel _ _ _ _ _ _ _ _ _ hC hD,
    DLMF.Hypergeometric.ordinaryHypergeometric_symm (T + 1 - b) (a - b + 1)]
  have hp : ((x : ℂ) / T) ^ (1 - b) = (x : ℂ) ^ (1 - b) / (T : ℂ) ^ (1 - b) := by
    exact div_cpow_ofReal_nonneg hx.le hT0.le _
  rw [hp, show 1 - b + (T : ℂ) = T + 1 - b by ring]
  ring

/-- Euler's half-line representation supplies the same normalized Gauss limit. -/
private lemma gauss_tricomi_rational_integral {a b : ℂ} (ha : 0 < a.re) {x T : ℝ}
    (hx : 0 < x) (hTx : x < T) (hTb : b.re < T) :
    Gamma (T + 1 - b) / Gamma (T + a + 1 - b) *
      ₂F₁ a (T : ℂ) (T + a + 1 - b) (1 - (x : ℂ) / T) =
        1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
          (1 + (x : ℂ) * t / T) ^ (-(T : ℂ)) * (t : ℂ) ^ (a - 1) *
            (1 + (t : ℂ)) ^ (b - a - 1) := by
  have hT : 0 < T := hx.trans hTx
  have hca : 0 < ((T + a + 1 - b : ℂ) - a).re := by simp; linarith
  have hc : 0 < (T + a + 1 - b : ℂ).re := by simp; linarith
  have hD : Gamma (T + 1 - b) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hC := Gamma_ne_zero_of_re_pos hc
  have hz : ‖1 - (x : ℂ) / T‖ < 1 := by
    rw [show 1 - (x : ℂ) / T = ((1 - x / T : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hT]; exact hTx.le)]
    linarith [div_pos hx hT]
  have he := DLMF.Hypergeometric.integral_Ioi (a := (T : ℂ)) (b := a)
    (c := T + a + 1 - b) ha hca hz
  rw [DLMF.Hypergeometric.regularizedGaussHypergeometricFun_eq_div_Gamma
      (Complex.ne_neg_natCast_of_re_pos hc),
    DLMF.Hypergeometric.ordinaryHypergeometric_symm (T : ℂ) a,
    show (T + a + 1 - b : ℂ) - a = T + 1 - b by ring,
    show (T : ℂ) - (T + a + 1 - b) = b - a - 1 by ring] at he
  have hn : Gamma (T + 1 - b) / Gamma (T + a + 1 - b) *
      ₂F₁ a (T : ℂ) (T + a + 1 - b) (1 - (x : ℂ) / T) =
      1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (a - 1) * (t + 1 : ℂ) ^ (b - a - 1) /
          ((t : ℂ) - (1 - (x : ℂ) / T) * t + 1) ^ (T : ℂ) := by
    have hcancel (A D I : ℂ) (hD : D ≠ 0) : D * (1 / (A * D) * I) = 1 / A * I := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        _ = (D * D⁻¹) * (A⁻¹ * I) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hD]; ring
    calc
      _ = Gamma (T + 1 - b) *
          (₂F₁ a (T : ℂ) (T + a + 1 - b) (1 - (x : ℂ) / T) /
            Gamma (T + a + 1 - b)) := by ring
      _ = _ := by
        rw [he]
        exact hcancel _ _ _ hD
  rw [hn]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [show (t : ℂ) - (1 - (x : ℂ) / T) * t + 1 = 1 + (x : ℂ) * t / T by ring,
    show (t + 1 : ℂ) = 1 + t by ring, cpow_neg]
  ring

/-- Tricomi's Laplace representation on a nonempty real ray follows by comparing
the Euler and connection limits of the same Gauss function. -/
private lemma kummerU_laplace_of_real_large {a b : ℂ} (ha : 0 < a.re)
    (hb : ∀ j : ℤ, b ≠ j) {x : ℝ} (hx : max 0 b.re < x) :
    kummerU a b x = 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) := by
  have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
  apply tendsto_nhds_unique (tendsto_gauss_tricomi_connection ha hb hx0)
  apply (tendsto_tricomi_rational_integral ha hx).congr'
  filter_upwards [eventually_gt_atTop (max x b.re)] with T hT
  exact (gauss_tricomi_rational_integral ha hx0
    ((le_max_left _ _).trans_lt hT) ((le_max_right _ _).trans_lt hT)).symm

/-- Holomorphic dependence of Tricomi's normalized Laplace integral on the argument. -/
theorem differentiableOn_kummerU_laplace_integral {a b : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun z : ℂ => 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  change 0 < z₀.re at hz₀
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hre (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) : δ < z.re := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hh := (abs_lt.mp ((abs_re_le_norm (z - z₀)).trans_lt hz)).1
    simp only [sub_re] at hh
    dsimp [δ] at *
    linarith
  let F (z : ℂ) (t : ℝ) := exp (-z * t) * (t : ℂ) ^ (a - 1) *
    (1 + (t : ℂ)) ^ (b - a - 1)
  let G (t : ℝ) := ‖exp (-(δ : ℂ) * t) * (t : ℂ) ^ a *
    (1 + (t : ℂ)) ^ (b - a - 1)‖
  have hG : IntegrableOn G (Set.Ioi 0) := by
    change Integrable G (volume.restrict (Set.Ioi 0))
    have h := (integrable_kummerU_laplace (a := a + 1) (b := b + 1) (z := (δ : ℂ))
      (by simp; linarith) (by simpa using hδ)).norm
    simpa only [G, add_sub_cancel_right, show (b + 1) - (a + 1) - 1 = b - a - 1 by ring] using h
  have hmeas (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := fun z t => -(t : ℂ) * F z t)
    (bound := G) (Metric.ball_mem_nhds _ hδ) (Eventually.of_forall hmeas)
    (integrable_kummerU_laplace ha hz₀)
    (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)) ?_ hG ?_
  · exact (hd.2.const_mul (1 / Gamma a)).differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    change 0 < t at ht
    have he : Real.exp (-z.re * t) ≤ Real.exp (-δ * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hre z hz]
    have hp : t ^ (a.re - 1) * t = t ^ a.re := by
      have hh := Real.rpow_add_one ht.ne' (a.re - 1)
      simpa only [sub_add_cancel] using hh.symm
    dsimp only [F, G]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]
    simp only [norm_mul, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    calc
      _ = Real.exp (-z.re * t) * (t ^ (a.re - 1) * t) *
          ‖(1 + (t : ℂ)) ^ (b - a - 1)‖ := by ring
      _ = Real.exp (-z.re * t) * t ^ a.re * ‖(1 + (t : ℂ)) ^ (b - a - 1)‖ := by rw [hp]
      _ ≤ _ := by gcongr
  · filter_upwards with t z _
    have hh := (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.mul_const
      ((t : ℂ) ^ (a - 1))).mul_const ((1 + (t : ℂ)) ^ (b - a - 1))
    simp only [Pi.neg_apply, id_eq] at hh
    convert hh using 1
    dsimp only [F]
    ring

/-- The real-ray identity extends holomorphically to the full right half-plane. -/
private lemma kummerU_laplace_of_not_int {a b z : ℂ} (ha : 0 < a.re)
    (hb : ∀ j : ℤ, b ≠ j) (hz : 0 < z.re) :
    kummerU a b z = 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
      exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) := by
  let V : Set ℂ := {z | 0 < z.re}
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_re
  let J (z : ℂ) := 1 / Gamma a * ∫ t : ℝ in Set.Ioi 0,
    exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)
  have hU : AnalyticOnNhd ℂ (kummerU a b) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro w hw
    exact (differentiableAt_kummerU a b (Or.inl hw)).differentiableWithinAt
  have hJ : AnalyticOnNhd ℂ J V := (differentiableOn_kummerU_laplace_integral ha).analyticOnNhd hVo
  let x₀ : ℝ := max 0 b.re + 1
  have hx₀ : max 0 b.re < x₀ := by dsimp [x₀]; linarith
  have hx₀0 : 0 < x₀ := (le_max_left _ _).trans_lt hx₀
  have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), kummerU a b w = J w := by
    have ht := Complex.tendsto_ofReal_nhdsNE x₀
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₀)] with r hr
    exact kummerU_laplace_of_real_large ha hb hr
  exact hU.eqOn_of_preconnected_of_frequently_eq hJ (convex_halfSpace_re_gt 0).isPreconnected
    (by change 0 < (x₀ : ℂ).re; simpa using hx₀0) hfreq hz

/-- The Laplace integral (DLMF 13.4.4): for `Re a > 0` and `Re z > 0`,
`U(a,b,z) = (1/Γ(a)) ∫₀^∞ e^{-zt} t^{a-1} (1+t)^{b-a-1} dt`. -/
@[dlmf 13.4.E4]
theorem kummerU_laplace {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    kummerU a b z =
      1 / Gamma a *
        ∫ t : ℝ in Set.Ioi 0,
          exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) := by
  exact kummerU_laplace_of_eqOn_integerComplement ha hz
    (fun c hc => kummerU_laplace_of_not_int ha (forall_of_mem_integerComplement hc) hz)

end DLMF.Confluent
end
end
