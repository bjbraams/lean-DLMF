/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.SeparatingContour
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import Mathlib.Analysis.Complex.TaylorSeries
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.Hypergeometric.Basic.GeneralizedIntegral
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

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

/-- Topological separation of the upper-parameter poles from the nonnegative integers. -/
@[expose]
def GeneralizedBarnesSeparates (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  Complex.SeparatesPoleSets L {s | ∃ x ∈ a, ∃ n : ℕ, s = -x - n}
    {s | ∃ n : ℕ, s = n}

/-- An upward Barnes contour with finite indentations and two vertical tails. -/
@[expose]
def GeneralizedVerticalBarnesContour (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
  GeneralizedBarnesSeparates a L ∧ Complex.HasVerticalTails L

/-- A negatively oriented right-infinite Barnes loop, with horizontal tails. -/
@[expose]
def GeneralizedRightBarnesContour (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
  GeneralizedBarnesSeparates a L ∧ Complex.HasHorizontalRightTails L

/-- Approach to zero on a closed sector of the logarithmic cover. -/
@[expose]
def generalizedZeroLogSector (θ : ℝ) : Filter ℂ :=
  comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ θ}

/-- Separating Barnes contours exist for every nonsingular upper parameter family. -/
theorem generalizedBarnesContours_exist (a : Multiset ℂ) (ha : LowerParametersRegular a) :
    (∃ L : ℝ → ℂ, GeneralizedVerticalBarnesContour a L) ∧
    (∃ L : ℝ → ℂ, GeneralizedRightBarnesContour a L) := by
  sorry

/-- The right-loop integral in the entire case and the full open disk in the balanced case. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_right (a b : Multiset ℂ) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (L : ℝ → ℂ) (hL : GeneralizedRightBarnesContour a L) (w : ℂ)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0)) :
    HasBarnesValueLog a b L w (generalizedHypergeometric a b (-Complex.exp w)) := by
  sorry

/-- The full vertical convergence sector; for p=q or p=q+1 it gives the principal continued
function. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_vertical (a b : Multiset ℂ) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (L : ℝ → ℂ) (hL : GeneralizedVerticalBarnesContour a L) (w : ℂ)
    (hpq : b.card < a.card + 1)
    (harg : |w.im| < (a.card + 1 - b.card : ℝ) * Real.pi / 2) :
    HasBarnesValueLog a b L w (barnesHypergeometricLog a b L w) ∧
    (a.card ≤ b.card + 1 → barnesHypergeometricLog a b L w =
        generalizedHypergeometric a b (-Complex.exp w)) := by
  sorry

/-- For p>q+1 the divergent formal series is the Barnes value asymptotic on every closed proper
logarithmic sector. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_formal_asymptotic (a b : Multiset ℂ)
    (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (hpq : b.card + 1 < a.card) (L : ℝ → ℂ) (hL : GeneralizedVerticalBarnesContour a L)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδpq : δ < a.card + 1 - b.card) :
    Asymptotics.IsBigO (generalizedZeroLogSector ((a.card + 1 - b.card - δ) * Real.pi / 2))
      (fun w => barnesHypergeometricLog a b L w -
        ∑ n ∈ range N, generalizedHypergeometricCoeff a b n * (-Complex.exp w) ^ n)
      (fun w : ℂ => Real.exp (N * w.re)) := by
  sorry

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

/-- Laplace integral with the z restriction removed whenever p<q. -/
@[dlmf 16.5.E3]
theorem generalizedHypergeometric_laplace_integral (a b : Multiset ℂ) (a₀ : ℂ)
    (hb : LowerParametersRegular b)
    (ha₀ : 0 < a₀.re) (hpq : a.card ≤ b.card) {z : ℂ}
    (hz : a.card < b.card ∨ z.re < 1) :
    IntegrableOn (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) *
        generalizedHypergeometric a b (z * t)) (Ioi 0) ∧
    DLMF.Core.HasIntegralAtTop
      (fun t : ℝ => Complex.exp (-t) * (t : ℂ) ^ (a₀ - 1) * generalizedHypergeometric a b (z * t)) 0
      (Gamma a₀ * generalizedHypergeometric (a₀ ::ₘ a) b z) := by
  sorry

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
  sorry

end DLMF.Hypergeometric
