/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Elliptic.Basic.ThetaPeriodicity
public import DLMF.Theta.Basic.Definitions
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Periodicity
import DLMF.Theta.Basic.Series
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMFMathlib.Analysis.Fourier.GaussianSeries
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Watson's theta expansion

After translating the argument by a half period, the expansion becomes a
Gaussian-weighted cosecant series. Gaussian decay gives normal convergence
away from the poles. The residue and reflection identities make the divided
difference removable at every pole, and elliptic Liouville gives the equality.
-/

noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology

namespace DLMF.Theta.Watson

/-- Watson summand at integer index n in the rescaled variable t. -/
private def term (τ : ℂ) (n : ℤ) (t : ℂ) : ℂ :=
  cexp (π * I * τ * n ^ 2 + 2 * π * I * n * t) / sin (π * (t + n * τ))

/-- Bilateral series of Watson summands. -/
private def series (τ t : ℂ) : ℂ := ∑' n : ℤ, term τ n t

/-- Watson summand with the central term replaced by zero. -/
private def regularTerm (τ : ℂ) (n : ℤ) (t : ℂ) : ℂ :=
  if n = 0 then 0 else term τ n t

/-- Sum of the noncentral terms of Watson’s series. -/
private def regularPart (τ t : ℂ) : ℂ := ∑' n : ℤ, regularTerm τ n t

/-- Horizontal strip of heights less than three quarters of Im τ in absolute value. -/
private def centralStrip (τ : ℂ) : Set ℂ := {t | |t.im| < 3 / 4 * τ.im}

/-- The central strip is open. -/
private lemma isOpen_centralStrip (τ : ℂ) : IsOpen (centralStrip τ) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- Hyperbolic sine bound for noncentral sine denominators in the strip. -/
private def sineLowerBound (τ : ℂ) : ℝ := Real.sinh (π * τ.im / 4)

/-- The sine lower bound is positive for τ in the upper half-plane. -/
private lemma sineLowerBound_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < sineLowerBound τ := by
  have h : 0 < π * τ.im / 4 := by positivity
  rw [sineLowerBound, Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

/-- The sine lower bound controls all noncentral denominators in the strip. -/
private lemma sineLowerBound_le {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : |t.im| ≤ 3 / 4 * τ.im) {n : ℤ} (hn : n ≠ 0) :
    sineLowerBound τ ≤ ‖sin (π * (t + n * τ))‖ := by
  have h : (π * (t + n * τ)).im = π * (t.im + n * τ.im) := by simp
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hdiff := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-t.im)
  rw [abs_mul, abs_of_pos hτ, abs_neg, sub_neg_eq_add, add_comm] at hdiff
  have hmin : π * τ.im / 4 ≤ |(π * (t + n * τ)).im| := by
    rw [h, abs_mul, abs_of_pos Real.pi_pos]
    have hnτ := mul_le_mul_of_nonneg_right hn' hτ.le
    have := mul_le_mul_of_nonneg_left (show τ.im / 4 ≤ |t.im + n * τ.im| by linarith)
      Real.pi_pos.le
    linarith
  refine le_trans ?_ (Complex.sinh_abs_im_le_norm_sin _)
  rw [sineLowerBound, Real.sinh_eq, Real.sinh_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub (Real.exp_le_exp.mpr hmin)
    (Real.exp_le_exp.mpr (neg_le_neg hmin))) (by norm_num)

/-- Summable bound for the regular terms uniform throughout the central strip. -/
private def majorant (τ : ℂ) (n : ℤ) : ℝ :=
  Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 + (3 / 2 * π * τ.im) * |(n : ℝ)|) / sineLowerBound τ

/-- Summability of the uniform majorant. -/
private lemma summable_majorant {τ : ℂ} (hτ : 0 < τ.im) : Summable (majorant τ) := by
  let a := -(π * τ.im)
  let b := 3 / 2 * π * τ.im
  have ha : a < 0 := neg_lt_zero.mpr (mul_pos Real.pi_pos hτ)
  have hs₁ : Summable (fun n : ℤ => Real.exp (a * (n : ℝ) ^ 2 + b * n)) := by
    have hs := (Complex.summable_exp_quadratic
      (a := (a : ℂ)) (by simpa using ha) (b : ℂ) 0).norm
    simpa [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.norm_exp_ofReal] using hs
  have hs₂ : Summable (fun n : ℤ => Real.exp (a * (n : ℝ) ^ 2 - b * n)) := by
    have hs := (Equiv.neg ℤ).summable_iff.mpr hs₁
    simpa [Function.comp_def, sub_eq_add_neg, neg_sq, mul_neg] using hs
  have hm : Summable (fun n : ℤ => Real.exp (a * (n : ℝ) ^ 2 + b * |(n : ℝ)|)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ (hs₁.add hs₂)
    intro n
    rcases abs_cases (n : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [h, mul_neg, ← sub_eq_add_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact hm.div_const _

/-- Uniform bound for each noncentral Watson term. -/
private lemma norm_regularTerm_le {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : |t.im| ≤ 3 / 4 * τ.im) (n : ℤ) : ‖regularTerm τ n t‖ ≤ majorant τ n := by
  by_cases hn : n = 0
  · simp only [regularTerm, hn, ite_true, norm_zero]
    exact div_nonneg (Real.exp_pos _).le (sineLowerBound_pos hτ).le
  simp only [regularTerm, hn, ite_false, term, majorant, norm_div, Complex.norm_exp]
  have him : (π * I * τ * (n : ℂ) ^ 2 + 2 * π * I * n * t).re =
      -(π * τ.im) * (n : ℝ) ^ 2 - 2 * π * (n : ℝ) * t.im := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hprod : -(n : ℝ) * t.im ≤ |(n : ℝ)| * (3 / 4 * τ.im) := by
    calc
      _ ≤ |-(n : ℝ) * t.im| := le_abs_self _
      _ = |(n : ℝ)| * |t.im| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hup := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * π by positivity)
  have hden := sineLowerBound_le hτ ht hn
  refine div_le_div₀ (Real.exp_pos _).le ?_ (sineLowerBound_pos hτ) hden
  rw [Real.exp_le_exp, him]
  linarith

/-- Summability of the noncentral terms in the strip. -/
private lemma summable_regularTerm {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : |t.im| ≤ 3 / 4 * τ.im) : Summable (fun n => regularTerm τ n t) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_regularTerm_le hτ ht n)
    (summable_majorant hτ)).of_norm

/-- Separate the central term from the series in the strip. -/
private lemma hasSum_term_of_strip {τ t : ℂ} (hτ : 0 < τ.im) (ht : |t.im| ≤ 3 / 4 * τ.im) :
    HasSum (fun n => term τ n t) (1 / sin (π * t) + regularPart τ t) := by
  have h := (hasSum_ite_eq (0 : ℤ) (term τ 0 t)).add (summable_regularTerm hτ ht).hasSum
  convert h using 1
  · funext n
    by_cases hn : n = 0 <;> simp [regularTerm, hn]
  · simp [term, regularPart]

/-- Holomorphy of the regular part on the central strip. -/
private lemma differentiableOn_regularPart {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (regularPart τ) (centralStrip τ) := by
  refine differentiableOn_tsum_of_summable_norm (F := regularTerm τ) (summable_majorant hτ)
    (fun n => ?_)
    (isOpen_centralStrip τ) (fun n t ht => norm_regularTerm_le hτ (le_of_lt ht) n)
  change DifferentiableOn ℂ (fun t => if n = 0 then 0 else term τ n t) (centralStrip τ)
  by_cases hn : n = 0
  · simpa only [hn, ite_true] using
      (differentiableOn_const (0 : ℂ) :
        DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) (centralStrip τ))
  · simp only [hn, ite_false, term]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have h := (sineLowerBound_pos hτ).trans_le (sineLowerBound_le hτ (le_of_lt ht) hn)
    exact norm_pos_iff.mp h

/-- Translate any point within half a period of the real axis. -/
private theorem exists_central_translate {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have he : (t - (round (t.im / τ.im) : ℂ) * τ).im =
      τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp
    field_simp
  rw [he, abs_mul, abs_of_pos hτ]
  nlinarith

open DLMF.Elliptic

/-- Exponential multiplier for translation by j periods. -/
private def multiplier (τ : ℂ) (j : ℤ) (t : ℂ) : ℂ :=
  cexp (-(π * I * τ * j ^ 2) - 2 * π * I * j * t)

/-- The exponential translation multiplier never vanishes. -/
private lemma multiplier_ne_zero (τ : ℂ) (j : ℤ) (t : ℂ) : multiplier τ j t ≠ 0 :=
  Complex.exp_ne_zero _

/-- The square of each integer sign factor is one. -/
private lemma sign_sq (m : ℤ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rcases Int.even_or_odd m with hm | hm <;> simp [hm.neg_one_zpow]

/-- Each integer sign factor is its own inverse. -/
private lemma sign_inv (m : ℤ) : (((-1 : ℂ) ^ m)⁻¹) = (-1 : ℂ) ^ m :=
  inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using sign_sq m)

/-- Passing to the natural absolute value preserves the parity sign. -/
private lemma sign_natAbs (m : ℤ) : (-1 : ℂ) ^ m.natAbs = (-1 : ℂ) ^ m := by
  cases m with
  | ofNat m => simp
  | negSucc m =>
    rw [Int.natAbs_negSucc, zpow_negSucc, ← inv_pow, inv_neg, inv_one]

/-- Transformation of a summand under a lattice translation. -/
private lemma term_add_lattice (τ : ℂ) (m j n : ℤ) (t : ℂ) :
    term τ n (t + (m + j * τ)) =
      (-1 : ℂ) ^ m * multiplier τ j t * term τ (n + j) t := by
  have hd : π * (t + ((m : ℂ) + j * τ) + n * τ) =
      π * (t + ((n + j : ℤ) : ℂ) * τ) + m * π := by push_cast; ring
  have hn : cexp (π * I * τ * (n : ℂ) ^ 2 + 2 * π * I * n * (t + (m + j * τ))) =
      multiplier τ j t * cexp (π * I * τ * ((n + j : ℤ) : ℂ) ^ 2 +
        2 * π * I * ((n + j : ℤ) : ℂ) * t) := by
    rw [multiplier, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨n * m, ?_⟩
    push_cast
    ring
  have hs := Complex.sin_antiperiodic.add_int_mul_eq
    (x := π * (t + ((n + j : ℤ) : ℂ) * τ)) m
  rw [Int.coe_negOnePow, sign_natAbs] at hs
  rw [term, term, hd, hn, hs]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  ring

/-- Reflection negates the summand with opposite index. -/
private lemma term_neg (τ : ℂ) (n : ℤ) (t : ℂ) : term τ n (-t) = -term τ (-n) t := by
  rw [term, term, ← div_neg]
  congr 1
  · push_cast
    rw [neg_sq]
    congr 1
    ring
  · rw [← Complex.sin_neg]
    congr 1
    push_cast
    ring

/-- Transformation of the full series under lattice translation. -/
private lemma series_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    series τ (t + (m + j * τ)) = (-1 : ℂ) ^ m * multiplier τ j t * series τ t := by
  simp only [series, term_add_lattice, tsum_mul_left]
  congr 1
  exact (Equiv.addRight j).tsum_eq fun n => term τ n t

/-- Summability of Watson’s bilateral series. -/
private lemma summable_term {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    Summable fun n : ℤ => term τ n t := by
  obtain ⟨j, hj⟩ := exists_central_translate hτ t
  have h := (hasSum_term_of_strip hτ (t := t - j * τ) (by linarith)).summable
  have ht (n : ℤ) : term τ n t = multiplier τ j (t - j * τ) * term τ (n + j) (t - j * τ) := by
    simpa using term_add_lattice τ 0 j n (t - j * τ)
  simp_rw [ht]
  exact ((Equiv.addRight j).summable_iff.mpr h).mul_left _

/-- Cancellation of the noncentral terms at zero. -/
private lemma regularPart_zero (τ : ℂ) : regularPart τ 0 = 0 := by
  have ht (n : ℤ) : regularTerm τ n 0 = -regularTerm τ (-n) 0 := by
    by_cases hn : n = 0
    · simp [regularTerm, hn]
    · have h := term_neg τ n 0
      simpa [regularTerm, hn] using h
  have h := calc
    regularPart τ 0 = ∑' n, -regularTerm τ (-n) 0 := tsum_congr ht
    _ = -(∑' n, regularTerm τ (-n) 0) := tsum_neg
    _ = -regularPart τ 0 := congrArg Neg.neg
      ((Equiv.neg ℤ).tsum_eq (fun n => regularTerm τ n 0))
  linear_combination h / 2

/-- First theta function evaluated at πt. -/
private def thetaDenominator (τ t : ℂ) : ℂ := jacobiThetaOneTau (π * t) τ

/-- Product of the second theta constant and the third and fourth theta values at πt. -/
private def thetaNumerator (τ t : ℂ) : ℂ :=
  jacobiThetaTwoNullTau τ * jacobiThetaThreeTau (π * t) τ * jacobiThetaFourTau (π * t) τ

/-- Theta quotient in Watson’s expansion. -/
private def quotient (τ t : ℂ) : ℂ := thetaNumerator τ t / thetaDenominator τ t

/-- Difference of the series and the quotient divided by the first theta function. -/
private def comparison (τ t : ℂ) : ℂ := (series τ t - quotient τ t) / thetaDenominator τ t

/-- The first theta denominator vanishes precisely on the period lattice. -/
private lemma thetaDenominator_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    thetaDenominator τ t = 0 ↔ ∃ m j : ℤ, t = m + j * τ := by
  rw [thetaDenominator, (jacobiThetaTau_eq_zero_iff hτ _).1]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨m, j, h⟩
    exact ⟨m, j, mul_left_cancel₀ hπ (by linear_combination h)⟩
  · rintro ⟨m, j, rfl⟩
    exact ⟨m, j, mul_comm _ _⟩

/-- Lattice translation formula for the first theta denominator. -/
private lemma thetaDenominator_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    thetaDenominator τ (t + (m + j * τ)) =
      (-1 : ℂ) ^ (m + j) * multiplier τ j t * thetaDenominator τ t := by
  have hm : multiplier τ j t = cexp (-(π * I * τ * (j : ℂ) ^ 2)) *
      cexp (-2 * I * (j : ℂ) * (π * t)) := by
    rw [multiplier, ← exp_add]
    congr 1
    ring
  simp only [thetaDenominator, show (π : ℂ) * (t + (m + j * τ)) =
    π * t + (m + j * τ) * π by ring, jacobiThetaOneTau_add_lattice, hm, mul_assoc]

/-- Lattice translation formula for the product in the numerator. -/
private lemma thetaNumerator_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    thetaNumerator τ (t + (m + j * τ)) =
      (-1 : ℂ) ^ j * multiplier τ j t ^ 2 * thetaNumerator τ t := by
  have hm : multiplier τ j t = cexp (-(π * I * τ * (j : ℂ) ^ 2)) *
      cexp (-2 * I * (j : ℂ) * (π * t)) := by
    rw [multiplier, ← exp_add]
    congr 1
    ring
  simp only [thetaNumerator, show (π : ℂ) * (t + (m + j * τ)) =
    π * t + (m + j * τ) * π by ring, jacobiThetaThreeTau_add_lattice,
    jacobiThetaFourTau_add_lattice, hm]
  ring

/-- Lattice translation formula for Watson’s theta quotient. -/
private lemma quotient_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    quotient τ (t + (m + j * τ)) = (-1 : ℂ) ^ m * multiplier τ j t * quotient τ t := by
  rw [quotient, thetaNumerator_add_lattice, thetaDenominator_add_lattice, quotient,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  have hm₁ := mul_inv_cancel₀ (multiplier_ne_zero τ j t)
  have hm₂ := sign_sq j
  calc
    _ = ((-1 : ℂ) ^ m * multiplier τ j t *
          (thetaNumerator τ t * (thetaDenominator τ t)⁻¹)) *
        (((-1 : ℂ) ^ j) ^ 2 * (multiplier τ j t * (multiplier τ j t)⁻¹)) := by ring
    _ = _ := by rw [hm₁, hm₂, mul_one, mul_one]

/-- The comparison function transforms by a sign under lattice translations. -/
private lemma comparison_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    comparison τ (t + (m + j * τ)) = (-1 : ℂ) ^ j * comparison τ t := by
  rw [comparison, series_add_lattice, quotient_add_lattice, ← mul_sub,
    thetaDenominator_add_lattice, comparison, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  have hm₁ := mul_inv_cancel₀ (multiplier_ne_zero τ j t)
  have hm₂ := sign_sq m
  calc
    _ = ((-1 : ℂ) ^ j * ((series τ t - quotient τ t) * (thetaDenominator τ t)⁻¹)) *
        (((-1 : ℂ) ^ m) ^ 2 * (multiplier τ j t * (multiplier τ j t)⁻¹)) := by ring
    _ = _ := by rw [hm₁, hm₂, mul_one, mul_one]

/-- Central sine denominator sin(πt). -/
private def sineDenominator (t : ℂ) : ℂ := sin (π * t)

/-- Analyticity of the first theta denominator. -/
private lemma analyticAt_thetaDenominator {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    AnalyticAt ℂ (thetaDenominator τ) t :=
  ((differentiable_jacobiThetaTau 1 hτ).comp
    (differentiable_id.const_mul (π : ℂ))).analyticAt t

/-- Analyticity of the product in the numerator. -/
private lemma analyticAt_thetaNumerator {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    AnalyticAt ℂ (thetaNumerator τ) t := by
  have h₃ := ((differentiable_jacobiThetaTau 3 hτ).comp
    (differentiable_id.const_mul (π : ℂ))).analyticAt t
  have h₄ := ((differentiable_jacobiThetaTau 4 hτ).comp
    (differentiable_id.const_mul (π : ℂ))).analyticAt t
  exact (analyticAt_const.mul h₃).mul h₄

/-- Analyticity of the regular part inside the strip. -/
private lemma analyticAt_regularPart {τ t : ℂ} (hτ : 0 < τ.im) (ht : t ∈ centralStrip τ) :
    AnalyticAt ℂ (regularPart τ) t :=
  (differentiableOn_regularPart hτ).analyticAt ((isOpen_centralStrip τ).mem_nhds ht)

/-- Nonvanishing of the theta denominator implies nonvanishing of the sine denominator. -/
private lemma sineDenominator_ne_zero_of_theta {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : sineDenominator t ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h
  apply ht
  apply (thetaDenominator_eq_zero_iff hτ t).mpr
  refine ⟨m, 0, ?_⟩
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero : (π : ℂ) ≠ 0)
  push_cast
  linear_combination hm

/-- Analyticity of the series away from the lattice. -/
private lemma analyticAt_series {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : AnalyticAt ℂ (series τ) t := by
  obtain ⟨j, hj⟩ := exists_central_translate hτ t
  let v (s : ℂ) := s - j * τ
  have hv : v t ∈ centralStrip τ := by
    change |(t - j * τ).im| < 3 / 4 * τ.im
    linarith
  have hθ : thetaDenominator τ (v t) ≠ 0 := by
    intro hz
    apply ht
    simpa [v, hz] using thetaDenominator_add_lattice τ 0 j (v t)
  have hS : AnalyticAt ℂ (fun s => 1 / sineDenominator s + regularPart τ s) (v t) :=
    (analyticAt_const.div (by unfold sineDenominator; fun_prop)
      (sineDenominator_ne_zero_of_theta hτ hθ)).add (analyticAt_regularPart hτ hv)
  have hM : AnalyticAt ℂ (fun s => multiplier τ j (v s)) t := by
    unfold multiplier v
    fun_prop
  refine (hM.mul (hS.comp_of_eq (by unfold v; fun_prop) rfl)).congr ?_
  have hV : v ⁻¹' centralStrip τ ∈ 𝓝 t :=
    (show Continuous v by unfold v; fun_prop).continuousAt.preimage_mem_nhds
      ((isOpen_centralStrip τ).mem_nhds hv)
  filter_upwards [hV] with s hs
  have hstrip := (hasSum_term_of_strip hτ (t := v s) (le_of_lt hs)).tsum_eq
  have e := series_add_lattice τ 0 j (v s)
  simp only [v, Int.cast_zero, zero_add, sub_add_cancel, zpow_zero, one_mul] at e
  rw [e]
  exact congrArg (multiplier τ j (v s) * ·) hstrip.symm

/-- Analyticity of the comparison function away from the lattice. -/
private lemma analyticAt_comparison {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : AnalyticAt ℂ (comparison τ) t :=
  ((analyticAt_series hτ ht).sub
    ((analyticAt_thetaNumerator hτ t).div (analyticAt_thetaDenominator hτ t) ht)).div
      (analyticAt_thetaDenominator hτ t) ht

/-- Factor a function vanishing at zero using its divided difference. -/
private lemma factor_dslope_zero {f : ℂ → ℂ} (hf : f 0 = 0) (t : ℂ) :
    f t = t * dslope f 0 t := by
  simpa only [sub_zero, hf, smul_eq_mul] using (sub_smul_dslope f 0 t).symm

/-- The divided difference at zero of an odd function is even. -/
private lemma dslope_even_of_odd {f : ℂ → ℂ} (hf : Function.Odd f) :
    Function.Even (dslope f 0) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have h0 : f 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using hf 0)
  rw [dslope_of_ne _ (neg_ne_zero.mpr ht), dslope_of_ne _ ht, slope_def_field, slope_def_field,
    h0, hf t]
  simp

/-- The central sine denominator has derivative π at zero. -/
private lemma sineDenominator_hasDerivAt_zero :
    HasDerivAt sineDenominator (π : ℂ) 0 := by
  change HasDerivAt (fun t : ℂ => sin (π * t)) (π : ℂ) 0
  simpa only [Function.comp_def, cos_zero, one_mul] using
    (Complex.hasDerivAt_sin 0).comp_of_eq 0 (hasDerivAt_const_mul (x := (0 : ℂ)) π)
      (by simp)

/-- Derivative of the first theta denominator at zero. -/
private lemma thetaDenominator_hasDerivAt_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (thetaDenominator τ) (π * thetaNumerator τ 0) 0 := by
  have hd := ((differentiable_jacobiThetaTau 1 hτ) 0).hasDerivAt
  have he := hd.comp_of_eq 0 (hasDerivAt_const_mul (x := (0 : ℂ)) π) (by simp)
  have hc : deriv (fun z => jacobiThetaTau 1 z τ) 0 = thetaNumerator τ 0 := by
    change jacobiThetaOneDerivNullTau τ = _
    simpa [thetaNumerator] using jacobiThetaOneDerivNullTau_eq_mul hτ
  rw [hc] at he
  change HasDerivAt (fun t : ℂ => jacobiThetaTau 1 (π * t) τ) (π * thetaNumerator τ 0) 0
  simpa only [Function.comp_def, mul_comm (thetaNumerator τ 0) (π : ℂ)] using he

/-- The theta numerator does not vanish at zero. -/
private lemma thetaNumerator_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaNumerator τ 0 ≠ 0 := by
  obtain ⟨h₂, h₃, h₄⟩ := jacobiThetaNullTau_ne_zero hτ
  simpa [thetaNumerator] using mul_ne_zero (mul_ne_zero h₂ h₃) h₄

/-- The derivative of an even function vanishes at zero. -/
private lemma deriv_zero_of_even {f : ℂ → ℂ} (hf : Function.Even f) : deriv f 0 = 0 := by
  have h := iteratedDeriv_comp_neg 1 f 0
  have he : (fun x => f (-x)) = f := funext hf
  simp only [iteratedDeriv_one, he, neg_zero, pow_one, smul_eq_mul, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- Construct an analytic germ representing the comparison on a punctured neighborhood. -/
private lemma exists_analyticAt_comparison_germ {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ comparison τ =ᶠ[𝓝[≠] 0] G := by
  let a := dslope sineDenominator 0
  let b := dslope (thetaDenominator τ) 0
  let F (t : ℂ) := b t - thetaNumerator τ t * a t
  have ha : AnalyticAt ℂ a 0 :=
    (show AnalyticAt ℂ sineDenominator 0 by unfold sineDenominator; fun_prop).dslope 0
  have hb : AnalyticAt ℂ b 0 := (analyticAt_thetaDenominator hτ 0).dslope 0
  have ha₀ : a 0 = π := by
    change dslope sineDenominator 0 0 = _
    rw [dslope_same, sineDenominator_hasDerivAt_zero.deriv]
  have hb₀ : b 0 = π * thetaNumerator τ 0 := by
    change dslope (thetaDenominator τ) 0 0 = _
    rw [dslope_same, (thetaDenominator_hasDerivAt_zero hτ).deriv]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_ne : a 0 ≠ 0 := ha₀ ▸ hπ
  have hb_ne : b 0 ≠ 0 := hb₀ ▸ mul_ne_zero hπ (thetaNumerator_zero_ne_zero hτ)
  have hF : AnalyticAt ℂ F 0 := hb.sub ((analyticAt_thetaNumerator hτ 0).mul ha)
  have hF₀ : F 0 = 0 := by simp [F, ha₀, hb₀, mul_comm]
  have hAe : Function.Even a := dslope_even_of_odd (by intro t; simp [sineDenominator])
  have hBe : Function.Even b :=
    dslope_even_of_odd (by intro t; simp [thetaDenominator, jacobiThetaOneTau_neg])
  have hFe : Function.Even F := by
    intro t
    change b (-t) - thetaNumerator τ (-t) * a (-t) = b t - thetaNumerator τ t * a t
    rw [hBe t, hAe t]
    simp [thetaNumerator, jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg]
  have hcentral : (0 : ℂ) ∈ centralStrip τ := by
    change |(0 : ℂ).im| < 3 / 4 * τ.im
    simp [hτ]
  let R (t : ℂ) := dslope F 0 t / (a t * b t) + regularPart τ t
  have hR : AnalyticAt ℂ R 0 :=
    ((hF.dslope 0).div (ha.mul hb) (mul_ne_zero ha_ne hb_ne)).add
      (analyticAt_regularPart hτ hcentral)
  have hR₀ : R 0 = 0 := by
    simp [R, dslope_same, deriv_zero_of_even hFe, regularPart_zero]
  refine ⟨fun t => dslope R 0 t / b t, (hR.dslope 0).div hb hb_ne, ?_⟩
  have hθ₀ : thetaDenominator τ 0 = 0 := by
    simp [thetaDenominator, DLMF.JacobiElliptic.jacobiThetaOneTau_zero]
  have hs₀ : sineDenominator 0 = 0 := by simp [sineDenominator]
  filter_upwards [nhdsWithin_le_nhds ((isOpen_centralStrip τ).mem_nhds hcentral),
    nhdsWithin_le_nhds (ha.continuousAt.eventually_ne ha_ne),
    nhdsWithin_le_nhds (hb.continuousAt.eventually_ne hb_ne), self_mem_nhdsWithin]
    with t ht hat hbt hnt
  have ht₀ : t ≠ 0 := hnt
  have hseries := (hasSum_term_of_strip hτ (t := t) (le_of_lt ht)).tsum_eq
  change series τ t = 1 / sineDenominator t + regularPart τ t at hseries
  have ha_t : sineDenominator t = t * a t := factor_dslope_zero hs₀ t
  have hb_t : thetaDenominator τ t = t * b t := factor_dslope_zero hθ₀ t
  have hF_t : b t - thetaNumerator τ t * a t = t * dslope F 0 t := factor_dslope_zero hF₀ t
  have hR_t := factor_dslope_zero hR₀ t
  change comparison τ t = dslope R 0 t / b t
  rw [comparison, quotient, hseries, ha_t, hb_t]
  have hsub : 1 / (t * a t) - thetaNumerator τ t / (t * b t) =
      dslope F 0 t / (a t * b t) := by
    field_simp [ht₀, hat, hbt]
    linear_combination hF_t
  rw [show 1 / (t * a t) + regularPart τ t - thetaNumerator τ t / (t * b t) =
    (1 / (t * a t) - thetaNumerator τ t / (t * b t)) + regularPart τ t by ring, hsub]
  change R t / (t * b t) = _
  rw [hR_t, mul_div_mul_left _ _ ht₀]

/-- Meromorphicity and order bound for the comparison function. -/
private lemma meromorphicAt_and_order_comparison {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    MeromorphicAt (comparison τ) t ∧ 0 ≤ meromorphicOrderAt (comparison τ) t := by
  by_cases ht : thetaDenominator τ t = 0
  · obtain ⟨m, j, hT⟩ := (thetaDenominator_eq_zero_iff hτ t).mp ht
    obtain ⟨G, hG, hcomp⟩ := exists_analyticAt_comparison_germ hτ
    have hsub : AnalyticAt ℂ (fun u : ℂ => u - t) t := by fun_prop
    have hlimit : Tendsto (fun u : ℂ => u - t) (𝓝[≠] t) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Tendsto (fun u : ℂ => u - t) (𝓝[≠] t) (𝓝 (t - t)) :=
          hsub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_self] using hcont
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_ne_zero.mpr hu
    have hg : AnalyticAt ℂ (fun u => (-1 : ℂ) ^ j * G (u - t)) t :=
      analyticAt_const.mul (hG.comp_of_eq hsub (sub_self t))
    have he : comparison τ =ᶠ[𝓝[≠] t] fun u => (-1 : ℂ) ^ j * G (u - t) := by
      filter_upwards [hcomp.comp_tendsto hlimit] with u hu
      change comparison τ (u - t) = G (u - t) at hu
      have hh := comparison_add_lattice τ m j (u - t)
      simpa only [← hT, sub_add_cancel, hu] using hh
    exact ⟨hg.meromorphicAt.congr he.symm, by
      rw [meromorphicOrderAt_congr he]
      exact hg.meromorphicOrderAt_nonneg⟩
  · have h := analyticAt_comparison hτ ht
    exact ⟨h.meromorphicAt, h.meromorphicOrderAt_nonneg⟩

/-- The comparison function vanishes identically. -/
private lemma comparison_eq_zero {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : comparison τ t = 0 := by
  have hind : LinearIndependent ℝ ![(1 : ℂ), 2 * τ] := by
    refine LinearIndependent.pair_iff.mpr fun x y h => ?_
    have hy : y = 0 := by simpa [hτ.ne'] using congrArg Complex.im h
    subst y
    have hx : x = 0 := by simpa using congrArg Complex.re h
    exact ⟨hx, rfl⟩
  let L : PeriodPair := ⟨1, 2 * τ, hind⟩
  have hper (s l : ℂ) (hl : l ∈ L.lattice) : comparison τ (s + l) = comparison τ s := by
    obtain ⟨m, j, rfl⟩ := PeriodPair.mem_lattice.mp hl
    have hh := comparison_add_lattice τ m (2 * j) s
    have hsign : (-1 : ℂ) ^ (2 * j : ℤ) = 1 :=
      (show Even (2 * j) from even_two.mul_right j).neg_one_zpow
    rw [hsign, one_mul] at hh
    convert hh using 2; simp [L]; ring
  obtain ⟨c, hc⟩ := DLMF.Weierstrass.exists_eq_const_of_periodic_of_order_nonneg L
    (fun s => (meromorphicAt_and_order_comparison hτ s).1) hper
    (fun s => (meromorphicAt_and_order_comparison hτ s).2)
  have ht' : thetaDenominator τ (t + τ) ≠ 0 := by
    have h := thetaDenominator_add_lattice τ 0 1 t
    rw [Int.cast_zero, Int.cast_one, zero_add, one_mul, zero_add, zpow_one] at h
    exact h.symm ▸ mul_ne_zero (mul_ne_zero (by norm_num) (multiplier_ne_zero τ 1 t)) ht
  have hc₁ := hc t (analyticAt_comparison hτ ht)
  have hc₂ := hc (t + τ) (analyticAt_comparison hτ ht')
  have hs := comparison_add_lattice τ 0 1 t
  simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, zpow_one, neg_one_mul] at hs
  rw [hc₂, hc₁] at hs
  exact hc₁.trans (CharZero.eq_neg_self_iff.mp hs)

/-- Watson’s bilateral series sums to the theta quotient. -/
private lemma hasSum_term {τ t : ℂ} (hτ : 0 < τ.im) (ht : thetaDenominator τ t ≠ 0) :
    HasSum (fun n => term τ n t) (quotient τ t) := by
  have he : series τ t = quotient τ t := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp (comparison_eq_zero hτ ht)).resolve_right ht
  exact he ▸ (summable_term hτ t).hasSum

/-- Identify the original summand after reversing the integer index. -/
private lemma original_term_eq_neg (τ t : ℂ) (n : ℤ) :
    let z := π * t + π / 2
    let q := cexp (π * I * τ)
    2 * ((-1 : ℂ) ^ n * q ^ (n ^ 2) * cexp (2 * I * n * z) /
        (q ^ (-n) * cexp (-(I * z)) + q ^ n * cexp (I * z))) =
      -term τ n t := by
  let z := (π : ℂ) * t + π / 2
  let q := cexp (π * I * τ)
  change 2 * ((-1 : ℂ) ^ n * q ^ (n ^ 2) * cexp (2 * I * n * z) /
      (q ^ (-n) * cexp (-(I * z)) + q ^ n * cexp (I * z))) = _
  have hn : (-1 : ℂ) ^ n * q ^ (n ^ 2) * cexp (2 * I * n * z) =
      cexp (π * I * τ * (n : ℂ) ^ 2 + 2 * π * I * n * t) := by
    dsimp only [q]
    rw [neg_one_zpow_eq_exp, ← Complex.exp_int_mul, ← exp_add, ← exp_add,
      exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    simp only [z, Int.cast_pow]
    ring
  have hd : q ^ (-n) * cexp (-(I * z)) + q ^ n * cexp (I * z) =
      -2 * sin (π * (t + n * τ)) := by
    let w : ℂ := π * (t + n * τ)
    have h₁ : Complex.cos (w + π / 2) = -sin w := Complex.cos_add_pi_div_two w
    have h₂ : cexp (-(w + π / 2) * I) + cexp ((w + π / 2) * I) =
        2 * Complex.cos (w + π / 2) := by
      rw [Complex.cos]
      ring
    dsimp only [q]
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← exp_add, ← exp_add]
    calc
      _ = cexp (-(w + π / 2) * I) + cexp ((w + π / 2) * I) := by
        congr 2 <;> simp only [Int.cast_neg, z, w] <;> ring
      _ = _ := by rw [h₂, h₁]; ring
  rw [hn, hd, term]
  by_cases h : sin (π * (t + n * τ)) = 0
  · simp [h]
  · field_simp [h]

end DLMF.Theta.Watson

namespace DLMF.Theta

open DLMF.Elliptic Watson

/-- DLMF 20.8.1:
`θ₂(0)θ₃(z)θ₄(z)/θ₂(z) = 2 ∑_{n∈ℤ} (-1)ⁿ q^{n²} e^{2inz}/(q^{-n} e^{-iz} + qⁿ e^{iz})`,
where `θ₂(z|τ) ≠ 0`. Corrected from the printed DLMF formula: the hypothesis `θ₂(z|τ) ≠ 0` is
added, since with Lean's `x / 0 = 0` the left side is false at the zeros of `θ₂`. -/
@[dlmf 20.8.E1]
public theorem jacobiTheta_watson_expansion {z τ : ℂ} (hτ : 0 < τ.im) (hz : jacobiThetaTwoTau
  z τ ≠ 0) :
    HasSum (fun n : ℤ => 2 * ((-1 : ℂ) ^ n * cexp (π * I * τ) ^ (n ^ 2) * cexp (2 * I * n * z) /
        (cexp (π * I * τ) ^ (-n) * cexp (-(I * z)) + cexp (π * I * τ) ^ n * cexp (I * z))))
      (jacobiThetaTwoNullTau τ * jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ /
        jacobiThetaTwoTau z τ) := by
  let t := z / (π : ℂ) - 1 / 2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hZ : (π : ℂ) * t + π / 2 = z := by dsimp [t]; field_simp; ring
  have h₂ : jacobiThetaTwoTau z τ = -thetaDenominator τ t := by
    have := (jacobiThetaOneTau_half_periods (π * t) τ).1
    rw [hZ] at this
    change jacobiThetaTwoTau z τ = -jacobiThetaOneTau (π * t) τ
    linear_combination this
  have h₃ : jacobiThetaThreeTau z τ = jacobiThetaFourTau (π * t) τ := by
    rw [← hZ]
    exact (jacobiThetaFourTau_half_periods (π * t) τ).1.symm
  have h₄ : jacobiThetaFourTau z τ = jacobiThetaThreeTau (π * t) τ := by
    rw [← hZ]
    exact (jacobiThetaThreeTau_half_periods (π * t) τ).1.symm
  have ht : thetaDenominator τ t ≠ 0 := by simpa [h₂] using hz
  have h := (hasSum_term hτ ht).neg
  convert h using 1
  · funext n
    simpa only [hZ] using original_term_eq_neg τ t n
  · rw [h₂, h₃, h₄, quotient, thetaNumerator, div_neg]
    ring

end DLMF.Theta
