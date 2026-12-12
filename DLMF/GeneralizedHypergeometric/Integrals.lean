/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.SeparatingContour
import DLMFMathlib.Analysis.Complex.IndentedContours
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.InverseLaplace
public import DLMF.GeneralizedHypergeometric.BarnesVerticalKernel
import Mathlib.Analysis.Complex.TaylorSeries
import DLMF.GeneralizedHypergeometric.BarnesRightKernel
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.Hypergeometric.Basic.GeneralizedIntegral
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

import DLMF.Confluent.Growth
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.GeneralizedCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Integral representations of `ₚF_q` (DLMF §16.5)

## Main definitions

* `GeneralizedBarnesSeparates`: separation of the upper-parameter poles from the nonnegative
  integers.
* `GeneralizedVerticalBarnesContour`, `GeneralizedRightBarnesContour`: vertical and right-loop
  Barnes contours.
* `generalizedZeroLogSector`: approach to zero on a closed sector of the logarithmic cover.

## Main results

* `intervalIntegrable_and_integral_regularized0F1_beta`: beta integration raises the lower
  parameter of regularized `₀F₁`.
* `hasSum_regularized0F1_add`: Taylor expansion of regularized `₀F₁` at any center.
* `intervalIntegrable_and_integral_regularized0F1_product_beta`: beta convolution of
  two regularized `₀F₁` kernels.
* `generalizedBarnesContours_exist`: separating Barnes contours exist for nonsingular upper
  parameters.
* `generalizedHypergeometric_barnes_right`, `generalizedHypergeometric_barnes_vertical`,
  `generalizedHypergeometric_barnes_formal_asymptotic`: Barnes integrals, DLMF 16.5.1.
* `generalizedHypergeometric_euler_integral`: the Euler integral, DLMF 16.5.2 (stronger form
  `generalizedHypergeometric_euler_integral'`).
* `generalizedHypergeometric_laplace_integral`: the Laplace integral, DLMF 16.5.3.
* `generalizedHypergeometric_inverse_laplace`: the inverse Laplace integral, DLMF 16.5.4.

## Implementation notes

Barnes contours are specified by absolute continuity on finite pieces, their exact oriented
tails, and separation of the two pole families into distinct components of the contour
complement. This permits finite indentations for arbitrary upper parameters; positive real
parts of the upper parameters are not imposed. The logarithm sheet of `-z` is explicit. Inverse
Laplace integrals assert convergence of both oscillatory tails, not absolute Bochner
integrability where that would be false.
-/

public section
open Complex Filter Set Finset MeasureTheory
open scoped Topology Real
noncomputable section
namespace DLMF.Hypergeometric

/-- Integrating regularized `₀F₁` against a beta weight raises its lower parameter.
The argument is arbitrary complex; the beta exponents have positive real parts. -/
theorem intervalIntegrable_and_integral_regularized0F1_beta {b c u : ℂ}
    (hc : 0 < c.re) (hbc : 0 < (b - c).re) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (b - c - 1) *
      regularizedHGFun (∅ : Multiset ℂ) {c} (u * t)) volume 0 1 ∧
    (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (b - c - 1) *
      regularizedHGFun (∅ : Multiset ℂ) {c} (u * t)) =
      Gamma (b - c) * regularizedHGFun (∅ : Multiset ℂ) {b} u := by
  have hF : Continuous (fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {c} (u * t)) :=
    (continuous_iff_continuousAt.mpr (fun z => (analyticAt_regularizedHGFun_of_card_le
        (a := ∅) (b := {c}) (by simp) z).continuousAt)).comp
      (by fun_prop)
  refine ⟨(betaIntegral_convergent hc hbc).mul_continuousOn hF.continuousOn,?_⟩
  have he := DLMF.Hypergeometric.regularizedHGFun_cons_eq_integral hc hbc
    (∅ : Multiset ℂ) {c} (z := u) (by
      rw [radius_regularizedHGFunSeries_eq_top (by simp)]
      simp)
  have hswap : b ::ₘ ({c} : Multiset ℂ) = c ::ₘ {b} := Multiset.cons_swap _ _ _
  rw [hswap,DLMF.Hypergeometric.regularizedHGFun_cons_cons] at he
  have hΓc : Gamma c ≠ 0 := Gamma_ne_zero_of_re_pos hc
  have hΓbc : Gamma (b - c) ≠ 0 := Gamma_ne_zero_of_re_pos hbc
  field_simp [hΓc,hΓbc] at he
  simpa only [mul_comm] using he.symm


/-- Taylor expansion of regularized `₀F₁` at any center, with its parameter raised by
the summation index. The parameter and both arguments are arbitrary complex numbers. -/
theorem hasSum_regularized0F1_add (c u v : ℂ) :
    HasSum (fun n : ℕ => u ^ n / n.factorial *
      regularizedHGFun (∅ : Multiset ℂ) {c + n} v)
        (regularizedHGFun (∅ : Multiset ℂ) {c} (u + v)) := by
  have hderiv (a z : ℂ) : deriv (regularizedHGFun (∅ : Multiset ℂ) {a}) z =
      regularizedHGFun (∅ : Multiset ℂ) {a + 1} z := by
    have hr : (regularizedHGFunSeries (∅ : Multiset ℂ) {a}).radius = ⊤ :=
      radius_regularizedHGFunSeries_eq_top (by simp)
    have h := deriv_regularizedHGFun (a := ∅) (b := {a}) (z := z)
      (by rw [hr]; simp) (by rw [hr]; simp)
    simpa [shiftParams] using h
  have hiter (n : ℕ) : ∀ a z : ℂ,
      iteratedDeriv n (regularizedHGFun (∅ : Multiset ℂ) {a}) z =
        regularizedHGFun (∅ : Multiset ℂ) {a + n} z := by
    induction n with
    | zero => intro a z; simp
    | succ n ih =>
      intro a z
      rw [iteratedDeriv_succ, funext (fun w => ih a w), hderiv]
      simp [Nat.cast_add, Nat.cast_one, add_assoc]
  have hd : Differentiable ℂ (regularizedHGFun (∅ : Multiset ℂ) {c}) :=
    fun z => (analyticAt_regularizedHGFun_of_card_le (by simp) z).differentiableAt
  have h := hasSum_taylorSeries_of_entire hd v (u + v)
  simp only [add_sub_cancel_right, smul_eq_mul, hiter] at h
  convert h using 1
  funext n
  ring

/-- The beta convolution of two regularized `₀F₁` kernels is a single regularized `₀F₁`
with added parameter and argument. Both beta parameters have positive real parts; the
arguments are arbitrary complex numbers. Absolute integrability is part of the conclusion. -/
theorem intervalIntegrable_and_integral_regularized0F1_product_beta {c d u v : ℂ}
    (hc : 0 < c.re) (hd : 0 < d.re) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (d - 1) *
      regularizedHGFun (∅ : Multiset ℂ) {c} (u * t) *
      regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))) volume 0 1 ∧
    (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (d - 1) *
      regularizedHGFun (∅ : Multiset ℂ) {c} (u * t) *
      regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))) =
      regularizedHGFun (∅ : Multiset ℂ) {c + d} (u + v) := by
  have hbeta := @intervalIntegrable_and_integral_regularized0F1_beta
  let H : ℝ → ℂ := fun t => (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (d - 1) *
    regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))
  let A : ℕ → ℂ := fun n => regularizedHGFunCoeff (∅ : Multiset ℂ) {c} n * u ^ n
  let F : ℕ → ℝ → ℂ := fun n t => A n * (H t * (t : ℂ) ^ n)
  have hcont (a w : ℂ) : Continuous (fun t : ℝ =>
      regularizedHGFun (∅ : Multiset ℂ) {a} (w * t)) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (analyticAt_regularizedHGFun_of_card_le (a := ∅) (b := {a}) (by simp) z).continuousAt)).comp
      (by fun_prop)
  have hiH : IntervalIntegrable H volume 0 1 :=
    (betaIntegral_convergent hc hd).mul_continuousOn
      (by
        simpa only [Function.comp_def, ofReal_sub, ofReal_one] using
          ((hcont d v).comp (by fun_prop : Continuous (fun t : ℝ => 1 - t))).continuousOn)
  have hi : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (c - 1) *
      (1 - (t : ℂ)) ^ (d - 1) * regularizedHGFun (∅ : Multiset ℂ) {c} (u * t) *
        regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))) volume 0 1 := by
    apply (hiH.mul_continuousOn (hcont c u).continuousOn).congr
    intro t _
    dsimp only [H]
    ring
  have hFi (n : ℕ) : IntervalIntegrable (F n) volume 0 1 :=
    (hiH.mul_continuousOn (by fun_prop)).const_mul (A n)
  have hseries : HasSum A (regularizedHGFun (∅ : Multiset ℂ) {c} u) := by
    have hr : (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).radius = ⊤ :=
      radius_regularizedHGFunSeries_eq_top (by simp)
    have hp := (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).hasFPowerSeriesOnBall
      (by rw [hr]; simp)
    exact hp.hasSum_mul_pow (by rw [hr]; simp)
  have hbound (n : ℕ) :
      (∫ t : ℝ in Ioc (0 : ℝ) 1, ‖F n t‖) ≤
        ‖A n‖ * ∫ t : ℝ in Ioc (0 : ℝ) 1, ‖H t‖ := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hFi n).1.norm) (hiH.1.norm.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [F]
    have hnorm (a b : ℂ) : ‖a * (b * (t : ℂ) ^ n)‖ = ‖a‖ * (‖b‖ * t ^ n) := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    rw [hnorm]
    calc
      _ = (‖A n‖ * ‖H t‖) * t ^ n := by ring
      _ ≤ (‖A n‖ * ‖H t‖) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := mul_one _
  have hsum : Summable (fun n => ∫ t : ℝ in Ioc (0 : ℝ) 1, ‖F n t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hbound
      (hseries.summable.norm.mul_right _)
  have hsumIntegral := hasSum_integral_of_summable_integral_norm
    (fun n => (hFi n).1) hsum
  have hpoint (t : ℝ) : HasSum (fun n => F n t)
      ((t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (d - 1) *
        regularizedHGFun (∅ : Multiset ℂ) {c} (u * t) *
          regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))) := by
    have hr : (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).radius = ⊤ :=
      radius_regularizedHGFunSeries_eq_top (by simp)
    have hp := (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).hasFPowerSeriesOnBall
      (by rw [hr]; simp)
    have hs := (hp.hasSum_mul_pow (z := u * t) (by rw [hr]; simp)).mul_right (H t)
    convert hs using 1
    · funext n
      dsimp only [F, A]
      rw [mul_pow]
      ring
    · dsimp only [H, regularizedHGFun]
      ring
  have hterm (n : ℕ) : (∫ t : ℝ in (0 : ℝ)..1, F n t) =
      u ^ n / n.factorial * regularizedHGFun (∅ : Multiset ℂ) {c + d + n} v := by
    let B : ℝ → ℂ := fun t => (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c + n - 1) *
      regularizedHGFun (∅ : Multiset ℂ) {d} (v * t)
    have hcN : 0 < (c + n).re := by simp only [add_re, natCast_re]; positivity
    have hb := hbeta (c := d) (b := c + d + n) (u := v) hd (by
      have he : c + d + n - d = c + n := by ring
      rw [he]
      exact hcN)
    have hval : (∫ t : ℝ in (0 : ℝ)..1, B t) =
        Gamma (c + n) * regularizedHGFun (∅ : Multiset ℂ) {c + d + n} v := by
      simpa only [B, show c + d + n - d = c + n by ring] using hb.2
    have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : F n t = A n * B (1 - t) := by
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      dsimp only [F, H, B]
      rw [ofReal_sub, ofReal_one, sub_sub_cancel]
      rw [show c + n - 1 = (c - 1) + n by ring, cpow_add _ _ ht0, cpow_natCast]
      ring
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hpt,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
    simp only [sub_self, sub_zero]
    rw [hval]
    dsimp only [A]
    simp only [regularizedHGFunCoeff, Multiset.empty_eq_zero, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton]
    have hΓ : Gamma (c + n) ≠ 0 := Gamma_ne_zero_of_re_pos hcN
    field_simp [hΓ]
  refine ⟨hi, ?_⟩
  have hL : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (c - 1) *
      (1 - (t : ℂ)) ^ (d - 1) * regularizedHGFun (∅ : Multiset ℂ) {c} (u * t) *
        regularizedHGFun (∅ : Multiset ℂ) {d} (v * (1 - t))) =
      ∫ t : ℝ in Ioc (0 : ℝ) 1, ∑' n, F n t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => (hpoint t).tsum_eq.symm)
  rw [hL]
  have hs := hasSum_regularized0F1_add (c + d) u v
  have hterm' (n : ℕ) : (∫ t : ℝ in Ioc (0 : ℝ) 1, F n t) =
      u ^ n / n.factorial * regularizedHGFun (∅ : Multiset ℂ) {c + d + n} v := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact hterm n
  exact (hsumIntegral.congr_fun (fun n => (hterm' n).symm)).unique hs

/-- Separating Barnes contours exist for every nonsingular upper parameter family. -/
theorem generalizedBarnesContours_exist (a : Multiset ℂ) (ha : LowerParametersRegular a) :
    (∃ L : ℝ → ℂ, GeneralizedVerticalBarnesContour a L) ∧
    (∃ L : ℝ → ℂ, GeneralizedRightBarnesContour a L) := by
  classical
  let P : Set ℂ := {s | ∃ x ∈ a, ∃ n : ℕ, s = -x - n}
  let R : ℝ := 1 + ∑ x ∈ a.toFinset, |x.re|
  have hRe (z : ℂ) (hz : z ∈ P) : z.re < R := by
    obtain ⟨x, hx, n, rfl⟩ := hz
    have hAbs : |x.re| ≤ ∑ y ∈ a.toFinset, |y.re| :=
      Finset.single_le_sum (f := fun y : ℂ => |y.re|)
        (fun y _ => abs_nonneg y.re) (by simpa using hx)
    simp only [sub_re, neg_re, Complex.natCast_re, R]
    linarith [neg_le_abs x.re, Nat.cast_nonneg (α := ℝ) n]
  have hRows : (Complex.im '' P).Finite := by
    apply (a.toFinset.image (fun z => -z.im)).finite_toSet.subset
    rintro _ ⟨z, ⟨x, hx, n, rfl⟩, rfl⟩
    simpa only [Finset.mem_coe, sub_im, neg_im, Complex.natCast_im, sub_zero] using
      (Finset.mem_image_of_mem (fun z => -z.im) (show x ∈ a.toFinset by simpa using hx))
  have hReal : {t : ℝ | -1 ≤ t ∧ (t : ℂ) ∈ P}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
    let candidates := (a.toFinset.product (Finset.range N)).image
      (fun (x, n) => -x.re - (n : ℝ))
    apply candidates.finite_toSet.subset
    rintro t ⟨ht, x, hx, n, he⟩
    have hEq : t = -x.re - n := by
      simpa only [ofReal_re, sub_re, neg_re, Complex.natCast_re] using congrArg Complex.re he
    have hh := hRe (-x) (show -x ∈ P from ⟨x, hx, 0, by simp⟩)
    have hnn : n < N := by
      exact_mod_cast (show (n : ℝ) < N by rw [neg_re] at hh; linarith)
    exact Finset.mem_image.mpr
      ⟨(x, n), Finset.mem_product.mpr ⟨by simpa using hx, Finset.mem_range.mpr hnn⟩, hEq.symm⟩
  have hNat (n : ℕ) : (n : ℂ) ∉ P := by
    rintro ⟨x, hx, j, he⟩
    apply ha x hx (n + j)
    push_cast
    linear_combination he
  obtain ⟨hUp, L, hAC, hSep, hTail, left, right, hL, hR, hW⟩ :=
    Complex.IndentedContours.exists_upward_and_right_loop_separating_natCast
      P ⟨R, hRe⟩ hRows hReal hNat
  refine ⟨hUp, L, hAC, hSep, hTail, left, right, hL, hR, hW.mono (fun _ hw => ?_)⟩
  exact ⟨hw.1, hw.2.1, hw.2.2.1, fun x hx n => hw.2.2.2 _ ⟨x, hx, n, rfl⟩⟩

/-- The right-loop integral in the entire case and the full open disk in the balanced case. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_right (a b : Multiset ℂ) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (L : ℝ → ℂ) (hL : GeneralizedRightBarnesContour a L) (w : ℂ)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0)) :
    HasBarnesValueLog a b L w (generalizedHypergeometric a b (-Complex.exp w)) := by
  classical
  rcases hL with ⟨hAC, hSep, hTails, left, right, hLeft, hRight, hW⟩
  rcases hSep with ⟨u, v, -, -, -, hU, hV⟩
  have hAvoidUpper (t : ℝ) (x : ℂ) (hx : x ∈ a) (n : ℕ) : L t ≠ -x - n := by
    intro he
    exact (connectedComponentIn_subset (Set.range L)ᶜ u (hU ⟨x, hx, n, he⟩)) ⟨t, rfl⟩
  have hAvoidLower (t : ℝ) (n : ℕ) : L t ≠ n := by
    intro he
    exact (connectedComponentIn_subset (Set.range L)ᶜ v (hV ⟨n, he⟩)) ⟨t, rfl⟩
  obtain ⟨x₀, x₁, h₀, h₁, -, hLower, hUpper⟩ := hTails
  have hLower' : ∀ᶠ t : ℝ in atBot, L t = ((x₀ : ℂ) + (h₀ : ℂ) * I) + (-t : ℝ) :=
    hLower.mono fun t ht => by rw [ht, ofReal_neg]; ring
  have hUpper' : ∀ᶠ t : ℝ in atTop, L t = ((x₁ : ℂ) + (h₁ : ℂ) * I) + (t : ℂ) :=
    hUpper.mono fun t ht => by rw [ht]; ring
  have hI := BarnesKernel.integrable_of_horizontal_tails a b w L hAC hAvoidUpper hAvoidLower h
    hLower' hUpper'
  have hClose := BarnesKernel.tendsto_segmentIntegral_right_halfIntegers a b w ha h h₁ h₀
  refine BarnesKernel.hasBarnesValueLog_of_limit a b w L hb h hI hLeft hRight
    (hClose.congr' ?_) ?_
  · filter_upwards [hW, hLeft.eventually hLower, hRight.eventually hUpper] with N hN hLo hHi
    have hl : L (left N) = (↑((N : ℝ) + 1 / 2) + (h₀ : ℂ) * I) := by
      exact Complex.ext (by simpa using hN.1)
        (by rw [hLo]; simp)
    have hr : L (right N) = (↑((N : ℝ) + 1 / 2) + (h₁ : ℂ) * I) := by
      exact Complex.ext (by simpa using hN.2.1)
        (by rw [hHi]; simp)
    rw [hl, hr]
  · let B : ℝ := 1 + ∑ x ∈ a.toFinset, |x.re|
    have hFar : ∀ᶠ N : ℕ in atTop, B < (N : ℝ) + 1 / 2 :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)).mono
        fun N hN => by linarith
    filter_upwards [hW, hFar, hLeft.eventually (eventually_le_atBot (0 : ℝ)),
      hRight.eventually (eventually_ge_atTop (0 : ℝ))] with N hN hB hl hr
    have hlr : left N ≤ right N := hl.trans hr
    let T := 1 + max |left N| |right N|
    have hT : 0 < T := by dsimp [T]; positivity
    have hSub : Set.uIcc (left N) (right N) ⊆ Set.uIcc (-T) T := by
      rw [Set.uIcc_of_le hlr, Set.uIcc_of_le (by linarith)]
      apply Set.Icc_subset_Icc
      · have hb := le_max_left |left N| |right N|
        dsimp only [T]
        linarith [neg_abs_le (left N)]
      · have hb := le_max_right |left N| |right N|
        dsimp only [T]
        linarith [le_abs_self (right N)]
    have hFarx (x : ℂ) (hx : x ∈ a) : -x.re < (N : ℝ) + 1 / 2 := by
      have hAbs : |x.re| ≤ ∑ y ∈ a.toFinset, |y.re| :=
        Finset.single_le_sum (f := fun y : ℂ => |y.re|)
          (fun y _ => abs_nonneg y.re) (by simpa using hx)
      dsimp only [B] at hB
      linarith [neg_le_abs x.re]
    exact BarnesKernel.integral_and_closingSegment_eq_residue_sum a b w ha hb L hlr
      ((hAC T hT).mono hSub) N hN.1 hN.2.1 hFarx hAvoidUpper hAvoidLower hN.2.2.1 hN.2.2.2

/-- Off the balanced case the regularized function is the native series. -/
private lemma regularizedGeneralizedHypergeometric_eq_of_card_ne {a b : Multiset ℂ}
    (h : a.card ≠ b.card + 1) :
    regularizedGeneralizedHypergeometric a b = Complex.regularizedHGFun a b := by
  funext w
  unfold regularizedGeneralizedHypergeometric
  simp only [h, ↓reduceIte]

/-- The regularized function with an added Euler pair is the Euler transform. -/
private lemma regularizedGeneralizedHypergeometric_cons_eq_eulerTransform
    {a b : Multiset ℂ} {a₀ b₀ : ℂ}
    (ha₀ : 0 < a₀.re) (hab : 0 < (b₀ - a₀).re) {z : ℂ}
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ z ∈ cutPlane)) :
    regularizedGeneralizedHypergeometric (a₀ ::ₘ a) (b₀ ::ₘ b) z =
        eulerTransform a₀ b₀ (regularizedGeneralizedHypergeometric a b) z := by
  rcases h with h | ⟨h, hz⟩
  · rw [regularizedGeneralizedHypergeometric_eq_of_card_ne (a := a) (b := b) (by omega),
      regularizedGeneralizedHypergeometric_eq_of_card_ne (a := a₀ ::ₘ a) (b := b₀ ::ₘ b)
          (by simp; omega),
      regularizedHGFun_cons_eq_integral ha₀ hab a b
      (by rw [Complex.radius_regularizedHGFunSeries_eq_top h]; simp), eulerTransform]
    rfl
  · have hc : (a₀ ::ₘ a).card = (b₀ ::ₘ b).card + 1 := by simp [h]
    have hf := analyticOnNhd_regularizedGeneralizedHypergeometric hc
    have hg : AnalyticOnNhd ℂ
        (eulerTransform a₀ b₀ (regularizedGeneralizedHypergeometric a b)) cutPlane :=
      (differentiableOn_eulerTransform ha₀ hab
        (analyticOnNhd_regularizedGeneralizedHypergeometric h).differentiableOn).analyticOnNhd
            isOpen_cutPlane
    have h0 : (0 : ℂ) ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by simp)
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_cutPlane h0 ?_ hz
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [mem_ball_zero_iff] at hw
    rw [regularizedGeneralizedHypergeometric_eq_series hw,
        eulerTransform_eq_regularizedHGFun ha₀ hab h
      (fun z hz => regularizedGeneralizedHypergeometric_eq_series hz) hw]

/-- Euler integral on the entire domain or the full continued principal slit, with convergence.
Stronger than DLMF, which assumes regular lower parameters `b`. -/
@[dlmf 16.5.E2]
theorem generalizedHypergeometric_euler_integral' (a b : Multiset ℂ) (a₀ b₀ : ℂ)
    (ha₀ : 0 < a₀.re) (hb₀ : a₀.re < b₀.re) {z : ℂ}
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ z ∈ cutPlane)) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (a₀ - 1) *
      (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) * generalizedHypergeometric a b (z * t)) volume 0 1 ∧
    generalizedHypergeometric (a₀ ::ₘ a) (b₀ ::ₘ b) z = Gamma b₀ / (Gamma a₀ * Gamma (b₀ - a₀)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a₀ - 1) *
        (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) * generalizedHypergeometric a b (z * t) := by
  have hab : 0 < (b₀ - a₀).re := by simp; linarith
  have hcont : ContinuousOn (fun t : ℝ => generalizedHypergeometric a b (z * t)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul ?_
    rcases h with h | ⟨h, hz⟩
    · rw [regularizedGeneralizedHypergeometric_eq_of_card_ne (by omega)]
      exact ((Complex.analyticOnNhd_regularizedHGFun_of_card_le h).continuous).comp_continuousOn
        (by fun_prop)
    · exact (analyticOnNhd_regularizedGeneralizedHypergeometric h).continuousOn.comp (by fun_prop)
        fun t ht => mul_ofReal_mem_cutPlane hz ht
  refine ⟨(intervalIntegrable_eulerWeight ha₀ hab).mul_continuousOn hcont, ?_⟩
  unfold generalizedHypergeometric
  rw [regularizedGeneralizedHypergeometric_cons_eq_eulerTransform ha₀ hab h, eulerTransform]
  simp only [gammaProduct, Multiset.map_cons, Multiset.prod_cons, eulerWeight]
  have e : ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a₀ - 1) * (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) *
      ((b.map Gamma).prod * regularizedGeneralizedHypergeometric a b (z * t)) = (b.map Gamma).prod *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a₀ - 1) * (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) *
        regularizedGeneralizedHypergeometric a b (z * t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  rw [e]
  ring

/-- Euler integral on the entire domain or the full continued principal slit, with convergence. -/
@[dlmf 16.5.E2]
theorem generalizedHypergeometric_euler_integral (a b : Multiset ℂ) (a₀ b₀ : ℂ)
    (_hb : LowerParametersRegular b)
    (ha₀ : 0 < a₀.re) (hb₀ : a₀.re < b₀.re) {z : ℂ}
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ z ∈ cutPlane)) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (a₀ - 1) *
      (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) * generalizedHypergeometric a b (z * t)) volume 0 1 ∧
    generalizedHypergeometric (a₀ ::ₘ a) (b₀ ::ₘ b) z = Gamma b₀ / (Gamma a₀ * Gamma (b₀ - a₀)) *
      ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a₀ - 1) *
        (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) * generalizedHypergeometric a b (z * t) :=
  generalizedHypergeometric_euler_integral' a b a₀ b₀ ha₀ hb₀ h

/-! ### Laplace transform

A balanced entire series has exponential growth bounded by the positive real part of its
argument, up to a polynomial factor. With more lower parameters than upper parameters the
exponential rate can be taken arbitrarily small. Euler insertion gives these bounds for
positive real parameter gaps. Contiguous relations and Cauchy's estimate extend the bounds
to arbitrary parameters. The resulting Gamma majorants permit dominated differentiation
of the integral, extending the termwise evaluation from the unit disk.
-/

section GeneralizedLaplace

open scoped Nat ENNReal

/-- The nonnegative growth exponent on each complex ray. -/
private def hgExponent (r ε : ℝ) (z : ℂ) : ℝ := r * max 0 z.re + ε * ‖z‖

/-- Allow a polynomial factor in addition to the radial exponential bound. -/
private def HasHGExpBound (r ε : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z)

/-- Multiplication by a scalar preserves the growth bound. -/
private theorem HasHGExpBound.const_mul {r ε : ℝ} {f : ℂ → ℂ} (h : HasHGExpBound r ε f) (c : ℂ) :
    HasHGExpBound r ε (fun z => c * f z) := by
  obtain ⟨C, hC, N, h⟩ := h
  refine ⟨‖c‖ * C, by positivity, N, fun z => ?_⟩
  rw [norm_mul, mul_assoc ‖c‖ C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)

/-- A factor of the independent variable increases only the polynomial growth. -/
private theorem HasHGExpBound.id_mul {r ε : ℝ} {f : ℂ → ℂ} (h : HasHGExpBound r ε f) :
    HasHGExpBound r ε (fun z => z * f z) := by
  obtain ⟨C, hC, N, h⟩ := h
  refine ⟨C, hC, N+1, fun z => ?_⟩
  calc
    ‖z * f z‖ ≤ ‖z‖ * (C * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z)) := by
      rw [norm_mul]
      gcongr
      exact h z
    _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z)) := by
      gcongr
      linarith
    _ = _ := by rw [pow_succ]; ring

/-- Finite addition preserves such bounds with the larger polynomial degree. -/
private theorem HasHGExpBound.add {r ε : ℝ} {f g : ℂ → ℂ} (hf : HasHGExpBound r ε f)
    (hg : HasHGExpBound r ε g) : HasHGExpBound r ε (fun z => f z + g z) := by
  obtain ⟨C, hC, N, hf⟩ := hf
  obtain ⟨D, hD, M, hg⟩ := hg
  refine ⟨C + D, by positivity, max N M, fun z => (norm_add_le _ _).trans ?_⟩
  have he (k : ℕ) (hk : k ≤ max N M) : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ max N M :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk
  calc
    _ ≤ C * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z) +
        D * (1 + ‖z‖)^M * Real.exp (hgExponent r ε z) := add_le_add (hf z) (hg z)
    _ ≤ C * (1 + ‖z‖)^max N M * Real.exp (hgExponent r ε z) +
        D * (1 + ‖z‖)^max N M * Real.exp (hgExponent r ε z) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (he N (le_max_left _ _)) hC) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (he M (le_max_right _ _)) hD) (Real.exp_pos _).le)
    _ = _ := by ring

/-- Cauchy's estimate for an entire derivative retains the original exponential growth rate. -/
private theorem HasHGExpBound.deriv {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : HasHGExpBound r ε f) :
    HasHGExpBound r ε (deriv f) := by
  obtain ⟨C, hC, N, h⟩ := h
  refine ⟨C * (2:ℝ)^N * Real.exp (r + ε), by positivity, N, fun z => ?_⟩
  have hB (w : ℂ) (hw : w ∈ Metric.sphere z 1) :
      ‖f w‖ ≤ (C * (2:ℝ)^N * Real.exp (r + ε)) * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z) := by
    have hw' : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have hnorm : ‖w‖ ≤ ‖z‖ + 1 := by
      calc ‖w‖ = ‖z + (w - z)‖ := congrArg norm (by abel)
           _ ≤ _ := by simpa only [hw'] using norm_add_le z (w - z)
    have hre : w.re ≤ z.re + 1 := by
      have := re_le_norm (w - z)
      rw [sub_re, hw'] at this
      linarith
    have hE : hgExponent r ε w ≤ hgExponent r ε z + (r + ε) := by
      unfold hgExponent
      have h := mul_le_mul_of_nonneg_left
        (max_le (by linarith [le_max_left 0 z.re]) (by linarith [le_max_right 0 z.re]) :
          max 0 w.re ≤ max 0 z.re + 1) hr
      linarith [mul_le_mul_of_nonneg_left hnorm hε]
    calc
      _ ≤ C * (1 + ‖w‖)^N * Real.exp (hgExponent r ε w) := h w
      _ ≤ C * (2 * (1 + ‖z‖))^N * Real.exp (hgExponent r ε z + (r + ε)) := by
        gcongr; linarith [norm_nonneg z]
      _ = _ := by rw [mul_pow, Real.exp_add]; ring
  simpa only [div_one] using
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1) one_pos
      hf.differentiableOn.diffContOnCl hB

/-- Euler insertion preserves the bound because it only contracts each ray. -/
private theorem regularizedHGFun_expBound_euler {a b : Multiset ℂ} (hc : a.card ≤ b.card)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) {α β : ℂ} (ha : 0 < α.re) (hβ : 0 < (β - α).re)
    (h : HasHGExpBound r ε (regularizedHGFun a b)) :
    HasHGExpBound r ε (regularizedHGFun (α ::ₘ a) (β ::ₘ b)) := by
  let w (t : ℝ) : ℂ := (t : ℂ)^(α - 1) * (1 - (t : ℂ))^(β - α - 1)
  obtain ⟨C, hC, N, h⟩ := h
  have hw : IntervalIntegrable w volume 0 1 := betaIntegral_convergent ha hβ
  let W := ∫ t : ℝ in 0..1, ‖w t‖
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  refine ⟨‖(Gamma α * Gamma (β - α))⁻¹‖ * (W * C), by positivity, N, fun z => ?_⟩
  have hz : (‖z‖₊ : ENNReal) < (regularizedHGFunSeries a b).radius := by
    simp [radius_regularizedHGFunSeries_eq_top hc]
  rw [regularizedHGFun_cons_eq_integral ha hβ a b hz, norm_mul]
  let K := C * (1 + ‖z‖)^N * Real.exp (hgExponent r ε z)
  have hk (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
      ‖w t * regularizedHGFun a b (z * t)‖ ≤ ‖w t‖ * K := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hn : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) ht.2
    have hR : max 0 (z * (t : ℂ)).re ≤ max 0 z.re := by
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      apply max_le (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 z.re) ht.1.le).trans
        (mul_le_of_le_one_right (le_max_left _ _) ht.2)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((h _).trans ?_) (norm_nonneg _)
    dsimp [K, hgExponent]
    gcongr
  have hbound : ‖∫ t in (0 : ℝ)..1, w t * regularizedHGFun a b (z * t)‖ ≤ W * K := by
    have h' := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun t ht => hk t (by rwa [Set.uIoc_of_le zero_le_one])) (hw.norm.mul_const K)
    simpa only [intervalIntegral.integral_mul_const] using h'
  calc
    _ ≤ ‖(Gamma α * Gamma (β - α))⁻¹‖ * (W * K) := by gcongr
    _ = _ := by dsimp [K]; ring

/-- The order-one Euler operator restores a lower parameter that was shifted by one. -/
private theorem regularizedHGFun_lower_one {a b : Multiset ℂ} (β : ℂ)
    (hc : a.card ≤ b.card + 1) (z : ℂ) :
    regularizedHGFun a (β ::ₘ b) z =
      β * regularizedHGFun a ((β + 1) ::ₘ b) z +
        z * deriv (regularizedHGFun a ((β + 1) ::ₘ b)) z := by
  have hcard : ∀ γ : ℂ, a.card ≤ (γ ::ₘ b).card := fun γ => by simpa using hc
  have hβ := (hasSum_regularizedHGFun (hcard (β + 1)) z).mul_left β
  have hd := (hasSum_deriv_regularizedHGFun (hcard (β + 1)) z).mul_left z
  have hd' : HasSum (fun n : ℕ => (n : ℂ) * regularizedHGFunCoeff a ((β + 1) ::ₘ b) n * z^n)
      (z * deriv (regularizedHGFun a ((β + 1) ::ₘ b)) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    exact hd.congr_fun fun n => by rw [Nat.cast_add_one, pow_succ]; ring
  refine (hasSum_regularizedHGFun (hcard β) z).unique ((hβ.add hd').congr_fun fun n => ?_)
  have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (β + n)
  have hcoeff : regularizedHGFunCoeff a (β ::ₘ b) n =
      (β + n) * regularizedHGFunCoeff a ((β + 1) ::ₘ b) n := by
    simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons,
      div_eq_mul_inv, mul_inv]
    rw [show β + 1 + (n : ℂ) = β + n + 1 by ring, hΓ]
    ring
  rw [hcoeff]
  ring

/-- Lowering a single denominator parameter preserves the growth bound for the entire series. -/
private theorem regularizedHGFun_expBound_lower_one {a b : Multiset ℂ} {β : ℂ}
    (hc : a.card ≤ b.card + 1) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : HasHGExpBound r ε (regularizedHGFun a ((β + 1) ::ₘ b))) :
    HasHGExpBound r ε (regularizedHGFun a (β ::ₘ b)) := by
  have hdiff : Differentiable ℂ (regularizedHGFun a ((β + 1) ::ₘ b)) :=
    fun z => (analyticOnNhd_regularizedHGFun_of_card_le (by simpa using hc) z
      (Set.mem_univ _)).differentiableAt
  rw [show regularizedHGFun a (β ::ₘ b) = fun z =>
    β * regularizedHGFun a ((β + 1) ::ₘ b) z + z * deriv (regularizedHGFun a ((β + 1) ::ₘ b)) z
    from funext (regularizedHGFun_lower_one β hc)]
  exact (h.const_mul β).add ((HasHGExpBound.deriv hr hε hdiff h).id_mul)

/-- The numerator shift for entire series, by the coefficient relation at consecutive indices. -/
private theorem regularizedHGFun_raise_upper_entire {a b : Multiset ℂ} (α : ℂ)
    (hc : a.card + 1 ≤ b.card) (z : ℂ) :
    regularizedHGFun (α ::ₘ a) b z = regularizedHGFun ((α + 1) ::ₘ a) b z -
      z * a.prod * regularizedHGFun ((α + 1) ::ₘ shiftParams a) (shiftParams b) z := by
  have hcard : ∀ γ : ℂ, (γ ::ₘ a).card ≤ b.card := fun γ => by simpa using hc
  have hcard' : ((α + 1) ::ₘ shiftParams a).card ≤ (shiftParams b).card := by simpa using hc
  have hd := (hasSum_regularizedHGFun (hcard α) z).sub (hasSum_regularizedHGFun (hcard (α + 1)) z)
  let f (n : ℕ) := regularizedHGFunCoeff (α ::ₘ a) b n * z^n -
    regularizedHGFunCoeff ((α + 1) ::ₘ a) b n * z^n
  have h0 : f 0 = 0 := by simp [f, regularizedHGFunCoeff_cons_left, pochhammer_zero]
  have hshift := (hasSum_nat_add_iff' 1).mpr hd
  change HasSum (fun n => f (n + 1)) _ at hshift
  simp only [Finset.range_one, Finset.sum_singleton, show
    regularizedHGFunCoeff (α ::ₘ a) b 0 * z^0 - regularizedHGFunCoeff ((α + 1) ::ₘ a) b 0 * z^0 =
      0 from h0, sub_zero] at hshift
  have hh := (hasSum_regularizedHGFun hcard' z).mul_left (-(z * a.prod))
  have hterms (n : ℕ) : f (n + 1) =
      -(z * a.prod) *
        (regularizedHGFunCoeff ((α + 1) ::ₘ shiftParams a) (shiftParams b) n * z^n) := by
    simp only [f, regularizedHGFunCoeff_cons_left]
    have h₁ := regularizedHGFunCoeff_succ_deriv a b n
    rw [pochhammer_succ_left α n, pochhammer_succ (α + 1) n, pow_succ]
    linear_combination (-(pochhammer (α + 1) n) * z^n * z) * h₁
  have H := hshift.unique (hh.congr_fun hterms)
  linear_combination H

/-- Reciprocal Gamma along an integer shift is bounded by every positive geometric rate. -/
private theorem invGamma_add_nat_geometric_bound (β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(Gamma (β + n))⁻¹‖ ≤ C * ε^n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (‖β‖ + 1 / ε)
  let U (n : ℕ) := ‖(Gamma (β + n))⁻¹‖
  let V (n : ℕ) := U n / ε^n
  let C := ∑ m ∈ Finset.range (K + 1), V m
  have hV (n : ℕ) : 0 ≤ V n := by dsimp [V, U]; positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ => hV n
  have hsmall {n : ℕ} (hn : n ≤ K) : V n ≤ C :=
    Finset.single_le_sum (fun n _ => hV n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hstep {n : ℕ} (hn : K ≤ n) : V (n + 1) ≤ V n := by
    have hb : (n : ℝ) - ‖β‖ ≤ ‖β + n‖ := by
      simpa only [norm_natCast, add_comm] using norm_sub_le_norm_add (n : ℂ) β
    have hne : 1 / ε ≤ ‖β + n‖ := by
      linarith [show (K : ℝ) ≤ n by exact_mod_cast hn]
    have h := (div_le_iff₀ hε).mp hne
    have hΓ := congrArg norm (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (β + n))
    have hU : U n = ‖β + n‖ * U (n + 1) := by
      simpa only [U, norm_mul, Nat.cast_add_one, ← add_assoc] using hΓ
    have hle : U (n + 1) ≤ ε * U n := by
      rw [hU, ← mul_assoc, mul_comm ε]
      exact le_mul_of_one_le_left (norm_nonneg _) h
    dsimp only [V]
    rw [pow_succ]
    calc
      _ ≤ (ε * U n) / (ε^n * ε) := div_le_div_of_nonneg_right hle (by positivity)
      _ = _ := by rw [mul_comm (ε^n), mul_div_mul_left _ _ hε.ne']
  have hVle (n : ℕ) : V n ≤ C := by
    induction n with
    | zero => exact hsmall (Nat.zero_le _)
    | succ n ih =>
      by_cases hn : n + 1 ≤ K
      · exact hsmall hn
      · exact (hstep (by omega)).trans ih
  exact ⟨C, hC, fun n => (div_le_iff₀ (pow_pos hε n)).mp (hVle n)⟩

/-- Products of shifted Gamma factors have uniformly bounded reciprocals. -/
private theorem invGamma_prod_add_nat_bounded (b : Multiset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖((b.map fun x => Gamma (x + n)).prod)⁻¹‖ ≤ C := by
  induction b using Multiset.induction with
  | empty => exact ⟨1, zero_le_one, by simp⟩
  | cons β b ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    obtain ⟨D, hD, hD'⟩ := invGamma_add_nat_geometric_bound β (ε := 1) one_pos
    refine ⟨D * C, by positivity, fun n => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, norm_mul]
    exact mul_le_mul (by simpa using hD' n) (hC' n) (norm_nonneg _) hD

/-- A nonempty lower list supplies arbitrarily small exponential growth for `₀F_q`. -/
private theorem regularizedHGFun_zero_cons_expBound (β : ℂ) (b : Multiset ℂ)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : HasHGExpBound r ε (regularizedHGFun 0 (β ::ₘ b)) := by
  obtain ⟨C, hC, hC'⟩ := invGamma_prod_add_nat_bounded b
  obtain ⟨D, hD, hD'⟩ := invGamma_add_nat_geometric_bound β hε
  refine ⟨D * C, by positivity, 0, fun z => ?_⟩
  let V (n : ℕ) := ‖regularizedHGFunCoeff 0 (β ::ₘ b) n * z^n‖
  have hcoeff (n : ℕ) : V n ≤ (D * C) * ((ε * ‖z‖)^n / (n.factorial : ℝ)) := by
    have hB := mul_le_mul (hD' n) (hC' n) (norm_nonneg _) (by positivity)
    simp only [V, regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_pow, one_div]
    rw [mul_inv, mul_inv]
    simp only [norm_mul, norm_inv, norm_natCast]
    have he : ‖Gamma (β + n)‖⁻¹ * ‖(b.map fun x => Gamma (x + n)).prod‖⁻¹ ≤ D * ε^n * C := by
      simpa only [norm_inv] using hB
    calc
      _ = ((‖Gamma (β + n)‖⁻¹ * ‖(b.map fun x => Gamma (x + n)).prod‖⁻¹) * ‖z‖^n) /
          (n.factorial : ℝ) := by ring
      _ ≤ ((D * ε^n * C) * ‖z‖^n) / (n.factorial : ℝ) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hsum : Summable V := summable_norm_regularizedHGFun (by simp) z
  have hexp : HasSum (fun n : ℕ => (D * C) * ((ε * ‖z‖)^n / (n.factorial : ℝ)))
      (D * C * Real.exp (ε * ‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    apply HasSum.mul_left
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ε * ‖z‖)
  rw [← (hasSum_regularizedHGFun (a := 0) (b := β ::ₘ b) (by simp) z).tsum_eq]
  calc
    _ ≤ ∑' n, V n := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := hsum.tsum_le_tsum hcoeff hexp.summable
    _ = D * C * Real.exp (ε * ‖z‖) := hexp.tsum_eq
    _ ≤ _ := by
      simp only [pow_zero, mul_one, hgExponent]
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg hr (le_max_left _ _))

/-- The empty parameter lists give the exponential. -/
private theorem regularizedHGFun_zero_zero_expBound {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) :
    HasHGExpBound r ε (regularizedHGFun 0 0) := by
  refine ⟨1, zero_le_one, 0, fun z => ?_⟩
  have hexp : HasSum (fun n : ℕ => regularizedHGFunCoeff 0 0 n * z^n) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [regularizedHGFunCoeff, smul_eq_mul, div_eq_mul_inv] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
  rw [(hasSum_regularizedHGFun (a := 0) (b := 0) le_rfl z).unique hexp, norm_exp]
  simp only [pow_zero, one_mul, hgExponent]
  apply Real.exp_le_exp.mpr
  calc
    z.re ≤ max 0 z.re := le_max_right _ _
    _ ≤ r * max 0 z.re := le_mul_of_one_le_left (le_max_left _ _) hr
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Entire hypergeometric series have polynomial-exponential growth of rate one when balanced,
and arbitrarily small exponential type when there are strictly more lower parameters. -/
private theorem regularizedHGFun_expBound {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (a b : Multiset ℂ) (hc : a.card ≤ b.card) (heq : a.card = b.card → 1 ≤ r)
    (hlt : a.card < b.card → 0 < ε) : HasHGExpBound r ε (regularizedHGFun a b) := by
  induction hn : a.card using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    cases a using Multiset.induction with
    | empty =>
      cases b using Multiset.induction with
      | empty => exact regularizedHGFun_zero_zero_expBound (heq rfl) hε
      | cons β b _ => exact regularizedHGFun_zero_cons_expBound β b hr (hlt (by simp))
    | cons α a _ =>
      cases b using Multiset.induction with
      | empty => simp at hc
      | cons β b _ =>
        have htail : a.card ≤ b.card := by simpa using hc
        have hs (A B : Multiset ℂ) (hA : A.card = a.card) (hB : B.card = b.card) :
            HasHGExpBound r ε (regularizedHGFun A B) := by
          have ha : A.card < n := by rw [← hn, hA]; simp
          apply ih A.card ha A B (by rw [hA, hB]; exact htail)
          · intro he
            apply heq
            simp only [Multiset.card_cons]
            omega
          · intro he
            apply hlt
            simp only [Multiset.card_cons]
            omega
          · rfl
        have hpositive (A B : Multiset ℂ) (hA : A.card = a.card) (hB : B.card = b.card)
            (u : ℂ) (hu : 0 < u.re) (v : ℂ) :
            HasHGExpBound r ε (regularizedHGFun (u ::ₘ A) (v ::ₘ B)) := by
          have hbase : A.card ≤ B.card := by rw [hA, hB]; exact htail
          have hd (m : ℕ) (v : ℂ) (h : 0 < (v - u).re + m) :
              HasHGExpBound r ε (regularizedHGFun (u ::ₘ A) (v ::ₘ B)) := by
            induction m generalizing v with
            | zero =>
              exact regularizedHGFun_expBound_euler hbase hr hε hu (by simpa using h) (hs A B hA hB)
            | succ m ih =>
              apply regularizedHGFun_expBound_lower_one (by simpa using hbase) hr hε
              apply ih (v + 1)
              simp only [sub_re, add_re, one_re, Nat.cast_add_one] at h ⊢
              linarith
          obtain ⟨m, hm⟩ := exists_nat_gt (-(v - u).re)
          exact hd m v (by linarith)
        have hupper (m : ℕ) (A B : Multiset ℂ) (hA : A.card = a.card) (hB : B.card = b.card)
            (u v : ℂ) (hu : 0 < u.re + m) :
            HasHGExpBound r ε (regularizedHGFun (u ::ₘ A) (v ::ₘ B)) := by
          induction m generalizing A B u v with
          | zero => exact hpositive A B hA hB u (by simpa using hu) v
          | succ m ih =>
            have hu' : 0 < (u + 1).re + m := by
              simp only [add_re, one_re, Nat.cast_add_one] at hu ⊢
              linarith
            have h₁ := ih A B hA hB (u + 1) v hu'
            have h₂ := ih (shiftParams A) (shiftParams B) (by simpa using hA) (by simpa using hB)
              (u + 1) (v + 1) hu'
            have he : regularizedHGFun (u ::ₘ A) (v ::ₘ B) =
                fun z => regularizedHGFun ((u + 1) ::ₘ A) (v ::ₘ B) z +
                  z * (-A.prod * regularizedHGFun ((u + 1) ::ₘ shiftParams A)
                    ((v + 1) ::ₘ shiftParams B) z) := by
              funext z
              rw [regularizedHGFun_raise_upper_entire u (by simpa [hA, hB] using htail)]
              simp only [Multiset.map_cons]
              ring
            rw [he]
            exact h₁.add ((h₂.const_mul (-A.prod)).id_mul)
        obtain ⟨m, hm⟩ := exists_nat_gt (-α.re)
        exact hupper m a b rfl rfl α β (by linarith)

/-- The Laplace transform kernel with the normalized exponential weight. -/
private def hgLaplaceKernel (f : ℂ → ℂ) (β z : ℂ) (t : ℝ) : ℂ :=
  exp (-t) * (t : ℂ)^(β - 1) * f (z * t)

/-- The growth exponent is homogeneous along nonnegative real scalings. -/
private theorem hgExponent_mul_real (r ε : ℝ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    hgExponent r ε (z * (t : ℂ)) = hgExponent r ε z * t := by
  have hre : max 0 (z.re * t) = max 0 z.re * t := by
    rcases le_or_gt 0 z.re with hz | hz
    · rw [max_eq_right hz, max_eq_right (mul_nonneg hz ht)]
    · rw [max_eq_left hz.le, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hz.le ht), zero_mul]
  simp only [hgExponent, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hre,
    norm_mul, norm_real, Real.norm_of_nonneg ht]
  ring

/-- A rate strictly below one yields an integrable Gamma majorant for the Laplace kernel. -/
private theorem norm_hgLaplaceKernel_le {r ε : ℝ} {β z : ℂ} {f : ℂ → ℂ} {C M δ : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hM : ‖z‖ ≤ M) (hδ : hgExponent r ε z ≤ 1 - δ)
    (hf : ∀ w, ‖f w‖ ≤ C * (1 + ‖w‖)^N * Real.exp (hgExponent r ε w))
    {t : ℝ} (ht : 0 < t) : ‖hgLaplaceKernel f β z t‖ ≤
      (C * (1 + M)^N) * (t^(β.re - 1) * (1 + t)^N * Real.exp (-δ * t)) := by
  have hM' := (norm_nonneg z).trans hM
  have hN : 1 + ‖z * (t : ℂ)‖ ≤ (1 + M) * (1 + t) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    nlinarith [mul_le_mul_of_nonneg_right hM ht.le]
  simp only [hgLaplaceKernel, norm_mul, norm_exp, neg_re, ofReal_re,
    norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  calc
    _ ≤ Real.exp (-t) * t^(β.re - 1) *
        (C * (1 + ‖z * (t : ℂ)‖)^N * Real.exp (hgExponent r ε (z * t))) := by
      gcongr
      exact hf _
    _ ≤ Real.exp (-t) * t^(β.re - 1) *
        (C * ((1 + M) * (1 + t))^N * Real.exp ((1 - δ) * t)) := by
      rw [hgExponent_mul_real _ _ _ ht.le]
      gcongr
    _ = _ := by
      rw [mul_pow, show -δ * t = -t + (1 - δ) * t by ring, Real.exp_add]
      ring

/-- Integrability of the kernel at a strict growth-rate point. -/
private theorem integrableOn_hgLaplaceKernel {r ε : ℝ} {β z : ℂ} {f : ℂ → ℂ}
    (hf : Continuous f) (hF : HasHGExpBound r ε f) (hβ : 0 < β.re)
    (hz : hgExponent r ε z < 1) : IntegrableOn (hgLaplaceKernel f β z) (Ioi 0) := by
  obtain ⟨C, hC, N, h⟩ := hF
  let δ := 1 - hgExponent r ε z
  have hδ : 0 < δ := sub_pos.mpr hz
  refine Integrable.mono'
    ((DLMF.Confluent.integrableOn_rpow_mul_one_add_pow_mul_exp (s := β.re - 1)
      (by linarith) hδ N).const_mul (C * (1 + ‖z‖)^N))
    (Measurable.aestronglyMeasurable (by unfold hgLaplaceKernel; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_hgLaplaceKernel_le hC le_rfl (by dsimp [δ]; linarith) h ht

/-- Under the same bound, dominated differentiation makes the Laplace integral holomorphic. -/
private theorem analyticOnNhd_hgLaplace {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    {β : ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hF : HasHGExpBound r ε f) (hβ : 0 < β.re) :
    AnalyticOnNhd ℂ (fun z => ∫ t : ℝ in Ioi 0, hgLaplaceKernel f β z t)
      {z | hgExponent r ε z < 1} := by
  have hE : Continuous (hgExponent r ε) := by unfold hgExponent; fun_prop
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt hE continuous_const)
  intro z₀ hz₀
  let δ := (1 - hgExponent r ε z₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [show hgExponent r ε z₀ < 1 from hz₀]
  let M := ‖z₀‖ + 1
  let U := {z : ℂ | ‖z‖ < M ∧ hgExponent r ε z < 1 - δ}
  have hU : U ∈ 𝓝 z₀ := by
    have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt hE continuous_const)
    apply ho.mem_nhds
    exact ⟨by dsimp [M]; linarith, by dsimp [δ]; linarith [show hgExponent r ε z₀ < 1 from hz₀]⟩
  have hfc := hf.continuous
  have hf' : Continuous (deriv f) := continuous_iff_continuousAt.mpr
    (fun z => (hf.analyticAt z).deriv.continuousAt)
  obtain ⟨C, hC, N, hDf⟩ := HasHGExpBound.deriv hr hε hf hF
  let kernelDeriv (z : ℂ) (t : ℝ) := hgLaplaceKernel (deriv f) β z t * t
  have hmeas (z : ℂ) : AEStronglyMeasurable (hgLaplaceKernel f β z) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable (by unfold hgLaplaceKernel; fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := hgLaplaceKernel f β) (F' := kernelDeriv)
    (bound := fun t : ℝ => (C * (1 + M)^N) * (t^β.re * (1 + t)^N * Real.exp (-δ * t)))
    hU (Eventually.of_forall hmeas) (integrableOn_hgLaplaceKernel hf.continuous hF hβ hz₀)
    (Measurable.aestronglyMeasurable (by unfold kernelDeriv hgLaplaceKernel; fun_prop)) ?_
    ((DLMF.Confluent.integrableOn_rpow_mul_one_add_pow_mul_exp (s := β.re)
      (by linarith) hδ N).const_mul _) ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    change 0 < t at ht
    dsimp only [kernelDeriv]
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have hb := norm_hgLaplaceKernel_le (β := β) hC hz.1.le hz.2.le hDf ht
    calc
      _ ≤ ((C * (1 + M)^N) * (t^(β.re - 1) * (1 + t)^N * Real.exp (-δ * t))) * t := by
        gcongr
      _ = _ := by
        have he := Real.rpow_add_one ht.ne' (β.re - 1)
        rw [show β.re - 1 + 1 = β.re by ring] at he
        rw [he]
        ring
  · filter_upwards with t z _
    have h := ((hf (z * t)).hasDerivAt.comp z ((hasDerivAt_id z).mul_const (t : ℂ))).const_mul
      (exp (-t) * (t : ℂ)^(β - 1))
    simpa only [kernelDeriv, hgLaplaceKernel, Function.comp_def, id_eq, one_mul, mul_assoc] using h

/-- The Euler Gamma moments evaluate the transform on the unit disk by termwise integration. -/
private theorem regularizedHGFun_laplace_on_disk {a b : Multiset ℂ} (hc : a.card ≤ b.card)
    {β z : ℂ} (hβ : 0 < β.re) (hz : ‖z‖ < 1) :
    (∫ t : ℝ in Ioi 0, hgLaplaceKernel (regularizedHGFun a b) β z t) =
      Gamma β * regularizedGeneralizedHypergeometric (β ::ₘ a) b z := by
  let e (n : ℕ) := regularizedHGFunCoeff a b n * z^n
  let F (n : ℕ) (t : ℝ) := e n * (exp (-t) * (t : ℂ)^(β + n - 1))
  have hβn (n : ℕ) : 0 < (β + n).re := by simp only [add_re, natCast_re]; positivity
  have hnorm (n : ℕ) (t : ℝ) (ht : 0 < t) :
      ‖F n t‖ = ‖e n‖ * (Real.exp (-t) * t^(β.re + n - 1)) := by
    simp only [F, norm_mul, norm_exp, neg_re, ofReal_re, norm_cpow_eq_rpow_re_of_pos ht,
      sub_re, add_re, natCast_re, one_re]
  have hFi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    have hb : HasHGExpBound 0 0 (fun _ => e n) := ⟨‖e n‖, norm_nonneg _, 0, by simp [hgExponent]⟩
    have h := integrableOn_hgLaplaceKernel (β := β + n) (z := 0) continuous_const hb (hβn n)
      (by simp [hgExponent])
    convert h using 1
    funext t
    dsimp only [F, hgLaplaceKernel]
    ring
  have hInorm (n : ℕ) : (∫ t : ℝ in Ioi 0, ‖F n t‖) = ‖e n‖ * Real.Gamma (β.re + n) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : t ∈ Ioi (0 : ℝ)) => hnorm n t ht),
      integral_const_mul, ← Real.Gamma_eq_integral (by positivity : 0 < β.re + n)]
  have hGnorm (n : ℕ) : Real.Gamma (β.re + n) =
      ‖pochhammer (β.re : ℂ) n‖ * Real.Gamma β.re := by
    have hG := Gamma_add_nat_eq_pochhammer_mul_Gamma
      (α := (β.re : ℂ)) (by simpa using hβ) n
    have h := congrArg norm hG
    rw [norm_mul, show (β.re : ℂ) + n = ((β.re + n : ℝ) : ℂ) by push_cast; rfl,
      Gamma_ofReal, Gamma_ofReal, norm_real, norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ).le] at h
    exact h
  have hsum : Summable (fun n => ∫ t : ℝ in Ioi 0, ‖F n t‖) := by
    have hc' : (((β.re : ℂ) ::ₘ a)).card ≤ b.card + 1 := by simpa using hc
    have hr : (1 : ENNReal) ≤ (regularizedHGFunSeries ((β.re : ℂ) ::ₘ a) b).radius := by
      by_cases h : ((β.re : ℂ) ::ₘ a).card = b.card + 1
      · exact Complex.radius_regularizedHGFunSeries_ge_one h
      · have h' : ((β.re : ℂ) ::ₘ a).card ≤ b.card := by omega
        simp [radius_regularizedHGFunSeries_eq_top h']
    have hzr : (‖z‖₊ : ENNReal) < (regularizedHGFunSeries ((β.re : ℂ) ::ₘ a) b).radius :=
      lt_of_lt_of_le (by exact_mod_cast hz) hr
    have h := (regularizedHGFunSeries ((β.re : ℂ) ::ₘ a) b).summable_norm_mul_pow hzr
    refine (h.mul_left (Real.Gamma β.re)).congr fun n => ?_
    rw [hInorm, hGnorm]
    simp only [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm,
      regularizedHGFunCoeff_cons_left, e, norm_mul, norm_pow, coe_nnNorm]
    ring
  have hI (n : ℕ) : (∫ t : ℝ in Ioi 0, F n t) =
      Gamma β * (regularizedHGFunCoeff (β ::ₘ a) b n * z^n) := by
    have hg := Gamma_add_nat_eq_pochhammer_mul_Gamma hβ n
    rw [show (∫ t : ℝ in Ioi 0, F n t) = e n * Gamma (β + n) by
        rw [Gamma_eq_integral (hβn n), GammaIntegral, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        simp [F, Complex.ofReal_exp], hg, regularizedHGFunCoeff_cons_left]
    dsimp only [e]
    ring
  have ht (t : ℝ) (ht : 0 < t) : (∑' n, F n t) = hgLaplaceKernel (regularizedHGFun a b) β z t := by
    rw [hgLaplaceKernel, regularizedHGFun_eq_tsum', ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [F, e]
    rw [show β + n - 1 = (β - 1) + n by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_natCast, mul_pow]
    ring
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  rw [regularizedGeneralizedHypergeometric_eq_series hz, regularizedHGFun_eq_tsum']
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑' n, F n t := setIntegral_congr_fun measurableSet_Ioi
      (fun t ht' => (ht t ht').symm)
    _ = ∑' n, ∫ t : ℝ in Ioi 0, F n t := h.tsum_eq.symm
    _ = _ := by simp_rw [hI, tsum_mul_left]

/-- In the entire case the principal function is the native series everywhere. -/
private theorem regularizedGeneralized_eq_series_of_card_le {a b : Multiset ℂ}
    (hc : a.card ≤ b.card) : regularizedGeneralizedHypergeometric a b = regularizedHGFun a b := by
  funext z
  have h : ¬ a.card = b.card + 1 := by omega
  simp [regularizedGeneralizedHypergeometric, h]

/-- The convergence domain allows a growth majorant whose exponential rate is strictly below one. -/
private theorem exists_hgLaplace_growth {a b : Multiset ℂ} (hc : a.card ≤ b.card) {z : ℂ}
    (hz : a.card < b.card ∨ z.re < 1) :
    ∃ r ε : ℝ, 0 ≤ r ∧ 0 ≤ ε ∧ HasHGExpBound r ε (regularizedHGFun a b) ∧
      hgExponent r ε z < 1 := by
  by_cases hlt : a.card < b.card
  · let ε := (2 * (1 + ‖z‖))⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    refine ⟨0, ε, le_rfl, hε.le, regularizedHGFun_expBound le_rfl hε.le a b hc
      (fun hh => (hlt.ne hh).elim) (fun _ => hε), ?_⟩
    have hpos : 0 < 2 * (1 + ‖z‖) := by positivity
    simp only [hgExponent, zero_mul, zero_add, ε, inv_mul_lt_iff₀ hpos]
    linarith [norm_nonneg z]
  · have hre := hz.resolve_left hlt
    refine ⟨1, 0, zero_le_one, le_rfl, regularizedHGFun_expBound zero_le_one le_rfl a b hc
      (fun _ => le_rfl) (fun hh => (hlt hh).elim), ?_⟩
    simpa only [hgExponent, one_mul, zero_mul, add_zero, max_lt_iff] using And.intro zero_lt_one hre

/-- The regularized Laplace identity and absolute convergence on the full domain. -/
private theorem regularizedHGFun_laplace_full {a b : Multiset ℂ} (hc : a.card ≤ b.card)
    {β z : ℂ} (hβ : 0 < β.re) (hz : a.card < b.card ∨ z.re < 1) :
    IntegrableOn (hgLaplaceKernel (regularizedHGFun a b) β z) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, hgLaplaceKernel (regularizedHGFun a b) β z t) =
        Gamma β * regularizedGeneralizedHypergeometric (β ::ₘ a) b z := by
  let S := {z : ℂ | a.card < b.card ∨ z.re < 1}
  let L (w : ℂ) := ∫ t : ℝ in Ioi 0, hgLaplaceKernel (regularizedHGFun a b) β w t
  let R (w : ℂ) := Gamma β * regularizedGeneralizedHypergeometric (β ::ₘ a) b w
  have hf : Differentiable ℂ (regularizedHGFun a b) := fun w =>
    (analyticOnNhd_regularizedHGFun_of_card_le hc w (mem_univ w)).differentiableAt
  obtain ⟨r, ε, hr, hε, hb, hzr⟩ := exists_hgLaplace_growth hc hz
  refine ⟨integrableOn_hgLaplaceKernel hf.continuous hb hβ hzr, ?_⟩
  have hL : AnalyticOnNhd ℂ L S := by
    intro w hw
    obtain ⟨u, v, hu, hv, hB, hw'⟩ := exists_hgLaplace_growth hc hw
    exact analyticOnNhd_hgLaplace hu hv hf hB hβ w hw'
  have hnear : L =ᶠ[𝓝 (0 : ℂ)] R := by
    have ho : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
    filter_upwards [ho.mem_nhds (by simp : (0 : ℂ) ∈ {w : ℂ | ‖w‖ < 1})] with w hw
    exact regularizedHGFun_laplace_on_disk hc hβ hw
  have h0 : (0 : ℂ) ∈ S := by simp [S]
  have hR : AnalyticOnNhd ℂ R S := by
    apply analyticOnNhd_const.mul
    by_cases hlt : a.card < b.card
    · have hle : (β ::ₘ a).card ≤ b.card := by simp only [Multiset.card_cons]; omega
      rw [regularizedGeneralized_eq_series_of_card_le hle]
      exact (analyticOnNhd_regularizedHGFun_of_card_le hle).mono (subset_univ _)
    · have heq : (β ::ₘ a).card = b.card + 1 := by simp only [Multiset.card_cons]; omega
      apply (analyticOnNhd_regularizedGeneralizedHypergeometric heq).mono
      intro w hw
      have hw' : w.re < 1 := (show a.card < b.card ∨ w.re < 1 from hw).resolve_left hlt
      exact Or.inl (by simp only [sub_re, one_re]; linarith)
  have hS : IsPreconnected S := by
    by_cases hlt : a.card < b.card
    · simpa only [S, hlt, true_or, Set.ofPred_true] using isPreconnected_univ (α := ℂ)
    · have hhalf : IsPreconnected {w : ℂ | w.re < 1} :=
        (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 1).isPreconnected
      simpa only [S, hlt, false_or] using hhalf
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hS h0 hnear hz

/-- The Laplace integral for the totalized hypergeometric function holds when
`p ≤ q` and either `p < q` or `Re z < 1`. This is stronger than DLMF, which assumes
regular lower parameters. The fixed Gamma product also permits exceptional parameters. -/
@[dlmf 16.5.E3 "stronger than DLMF: all lower parameters under totalization"]
theorem generalizedHypergeometric_laplace_integral' (a b : Multiset ℂ) (a₀ : ℂ)
    (ha₀ : 0 < a₀.re) (hpq : a.card ≤ b.card) {z : ℂ}
    (hz : a.card < b.card ∨ z.re < 1) :
    IntegrableOn (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) *
        generalizedHypergeometric a b (z * t)) (Ioi 0) ∧
    DLMF.Core.HasIntegralAtTop
      (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) * generalizedHypergeometric a b (z * t)) 0
      (Gamma a₀ * generalizedHypergeometric (a₀ ::ₘ a) b z) := by
  obtain ⟨hi, hI⟩ := regularizedHGFun_laplace_full hpq ha₀ hz
  have he : (fun t : ℝ => exp (-t) * (t : ℂ) ^ (a₀ - 1) *
      generalizedHypergeometric a b (z * t)) =
        fun t : ℝ => gammaProduct b * hgLaplaceKernel (regularizedHGFun a b) a₀ z t := by
    funext t
    rw [generalizedHypergeometric, regularizedGeneralized_eq_series_of_card_le hpq,
      hgLaplaceKernel]
    ring
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  have h := DLMF.Core.hasIntegralAtTop_of_integrableOn (hi.const_mul (gammaProduct b))
  rw [integral_const_mul, hI] at h
  simpa only [generalizedHypergeometric, mul_left_comm] using h

/-- Laplace integral with the z restriction removed whenever p<q. -/
@[dlmf 16.5.E3]
theorem generalizedHypergeometric_laplace_integral (a b : Multiset ℂ) (a₀ : ℂ)
    (_hb : LowerParametersRegular b)
    (ha₀ : 0 < a₀.re) (hpq : a.card ≤ b.card) {z : ℂ}
    (hz : a.card < b.card ∨ z.re < 1) :
    IntegrableOn (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) *
        generalizedHypergeometric a b (z * t)) (Ioi 0) ∧
    DLMF.Core.HasIntegralAtTop
      (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) * generalizedHypergeometric a b (z * t)) 0
      (Gamma a₀ * generalizedHypergeometric (a₀ ::ₘ a) b z) := by
  exact generalizedHypergeometric_laplace_integral' a b a₀ ha₀ hpq hz

end GeneralizedLaplace

end DLMF.Hypergeometric
