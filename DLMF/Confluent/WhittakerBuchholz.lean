/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Buchholz
public import DLMF.Confluent.Basic.Whittaker
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Confluent.Continuation
import DLMF.Bessel.NeumannSeries
import Mathlib.Analysis.Complex.TaylorSeries
import DLMFMathlib.Analysis.Complex.TaylorParameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Confluent.Regularized
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ExponentialBounds
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.Confluent.WhittakerBesselGenerating

/-!
# The Whittaker–Buchholz expansion

This file proves the expansion of Whittaker's `M_{κ,μ}` in Bessel functions of consecutive
orders (DLMF §13.24). The Buchholz generating function defines the coefficients; Cauchy bounds
control the coefficient series, and a differential recurrence relates the coefficients to the
normalized Whittaker equation.

## Main results

* `whittakerBesselCoeff_hasSum`: the generating-function identity DLMF 13.24.3.
* `exists_norm_whittakerBesselCoeff_le`: an exponential bound on the coefficients.
* `summable_whittakerM_besselJ_series`: the Bessel series of DLMF 13.24.2 converges absolutely.
* `whittakerM_besselJ_series`: the Whittaker–Buchholz expansion (DLMF 13.24.2).

-/

public noncomputable section

open Complex Filter
open scoped Real Topology Nat
open DLMF.Hypergeometric DLMF.Bessel

namespace DLMF.Confluent

/-- The Buchholz coefficient `(-1/2)^s z^s D₀(s)`. -/
private noncomputable def buchholzC (μ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  (-1/2:ℂ)^s*z^s*whittakerBesselTaylorCoeffDerivZ μ 0 z s

/-- The `z`-derivative of the Buchholz coefficient `buchholzC`. -/
private noncomputable def buchholzC1 (μ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  (-1/2:ℂ)^s*((s:ℂ)*z^(s-1)*whittakerBesselTaylorCoeffDerivZ μ 0 z
      s+z^s*whittakerBesselTaylorCoeffDerivZ μ 1 z s)

/-- The second `z`-derivative of the Buchholz coefficient `buchholzC`. -/
private noncomputable def buchholzC2 (μ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  (-1/2:ℂ)^s*((s:ℂ)*(s-1:ℕ)*z^(s-2)*whittakerBesselTaylorCoeffDerivZ μ 0 z s+
    2*s*z^(s-1)*whittakerBesselTaylorCoeffDerivZ μ 1 z s+z^s*whittakerBesselTaylorCoeffDerivZ μ 2 z
        s)

/-- `buchholzC μ s` has `z`-derivative `buchholzC1 μ s`. -/
private lemma buchholzC_hasDerivAt (μ : ℂ) (s : ℕ) (z : ℂ) :
    HasDerivAt (buchholzC μ s) (buchholzC1 μ s z) z := by
  convert (((hasDerivAt_id' z).pow s).mul (whittakerBesselTaylorCoeffDerivZ_hasDerivAt μ 0 s
      z)).const_mul
    ((-1/2:ℂ)^s) using 1
  · funext w
    simp only [buchholzC,Pi.mul_apply,Pi.pow_apply]
    ring
  · simp only [buchholzC1,Pi.pow_apply,Nat.zero_add,mul_one]

/-- `buchholzC1 μ s` has `z`-derivative `buchholzC2 μ s`. -/
private lemma buchholzC1_hasDerivAt (μ : ℂ) (s : ℕ) (z : ℂ) :
    HasDerivAt (buchholzC1 μ s) (buchholzC2 μ s z) z := by
  have h := (((((hasDerivAt_id' z).pow (s-1)).const_mul (s:ℂ)).mul
    (whittakerBesselTaylorCoeffDerivZ_hasDerivAt μ 0 s z)).add
    (((hasDerivAt_id' z).pow s).mul (whittakerBesselTaylorCoeffDerivZ_hasDerivAt μ 1 s
        z))).const_mul
      ((-1/2:ℂ)^s)
  convert h using 1
  · rfl
  · simp only [buchholzC2,Nat.sub_sub,Pi.pow_apply,Nat.zero_add,Nat.reduceAdd,mul_one]
    ring

/-- `z C'_s(z) = (-1/2)^s z^s (s D₀(s) + z D₁(s))`. -/
private lemma buchholzC_weighted_deriv (μ : ℂ) (s : ℕ) (z : ℂ) :
    z*buchholzC1 μ s z=(-1/2:ℂ)^s*z^s*((s:ℂ)*whittakerBesselTaylorCoeffDerivZ μ 0 z s+
      z*whittakerBesselTaylorCoeffDerivZ μ 1 z s) := by
  cases s with
  | zero => simp [buchholzC1]
  | succ s => simp only [buchholzC1,Nat.add_sub_cancel,pow_succ];ring

/-- `z² C''_s(z) = (-1/2)^s z^s (s(s-1) D₀(s) + 2sz D₁(s) + z² D₂(s))`. -/
private lemma buchholzC_weighted_second (μ : ℂ) (s : ℕ) (z : ℂ) :
    z^2*buchholzC2 μ s z=(-1/2:ℂ)^s*z^s*((s:ℂ)*(s-1)*whittakerBesselTaylorCoeffDerivZ μ 0 z s+
      2*s*z*whittakerBesselTaylorCoeffDerivZ μ 1 z s+z^2*whittakerBesselTaylorCoeffDerivZ μ 2 z s)
          := by
  cases s with
  | zero => simp [buchholzC2]
  | succ s => cases s with
    | zero => simp [buchholzC2];ring
    | succ s =>
      simp only [buchholzC2,show s+1+1-2=s by omega,show s+1+1-1=s+1 by omega,
        Nat.cast_add,Nat.cast_one,pow_succ]
      ring

/-- The auxiliary combination `(-1/2)^s z^s (s D₀(s) + 2z D₁(s))`. -/
private noncomputable def buchholzA (μ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  (-1/2:ℂ)^s*z^s*((s:ℂ)*whittakerBesselTaylorCoeffDerivZ μ 0 z
      s+2*z*whittakerBesselTaylorCoeffDerivZ μ 1 z s)

/-- `A_s = 2z C'_s - s C_s`. -/
private lemma buchholzA_eq (μ : ℂ) (s : ℕ) (z : ℂ) :
    buchholzA μ s z=2*z*buchholzC1 μ s z-(s:ℂ)*buchholzC μ s z := by
  rw [show 2*z*buchholzC1 μ s z=2*(z*buchholzC1 μ s z) by ring,buchholzC_weighted_deriv]
  simp only [buchholzA,buchholzC]
  ring

/-- The differential recurrence `A_{s+1} = -z² C''_s + (2s+2μ-1) z C'_s - s(s+2μ) C_s + (z²/4) C_s`
for the Buchholz coefficients. -/
private lemma buchholzC_recurrence (μ : ℂ) (s : ℕ) (z : ℂ) :
    buchholzA μ (s+1) z = -z^2*buchholzC2 μ s z+(2*s+2*μ-1)*z*buchholzC1 μ s z-
      (s:ℂ)*(s+2*μ)*buchholzC μ s z+z^2/4*buchholzC μ s z := by
  rw [show -z^2*buchholzC2 μ s z= -(z^2*buchholzC2 μ s z) by ring,
    show (2*s+2*μ-1)*z*buchholzC1 μ s z=(2*s+2*μ-1)*(z*buchholzC1 μ s z) by ring,
    buchholzC_weighted_second,buchholzC_weighted_deriv]
  simp only [buchholzA,buchholzC,pow_succ,Nat.cast_add,Nat.cast_one]
  have h := whittakerBesselTaylorCoeffDerivZ_recurrence μ z s
  linear_combination ((-1/2:ℂ)^s*z^(s+1)*(-1/2))*h

/-- The generating function of the coefficients `pₛ^{(μ)}(z)` of DLMF 13.24.3: for `z ≠ 0` and
`0 < |t| < 1`, `∑ₛ pₛ^{(μ)}(z) (-z)^s (-t/z)^s = e^{-(z/2)(coth t - 1/t)} (t/sinh t)^{1-2μ}`. -/
@[dlmf 13.24.E3]
theorem whittakerBesselCoeff_hasSum {μ z t : ℂ} (ht : t ≠ 0) (hz : z ≠ 0)
    (hsmall : ‖t‖ < 1) :
    HasSum (fun s : ℕ => whittakerBesselCoeff μ z s * (-t / z) ^ s)
      (exp (-z / 2 * (cosh t / sinh t - 1 / t)) * (t / sinh t) ^ (1 - 2 * μ)) := by
  have hGd := whittakerBesselGenerating_differentiableOn μ z
  have hT := Complex.hasSum_taylorSeries_on_ball hGd (z := t) (by simpa using hsmall)
  convert hT using 1
  · funext s
    simp only [whittakerBesselCoeff, sub_zero, smul_eq_mul]
    rw [div_pow, mul_div_assoc', mul_assoc, ← mul_pow, show -z * -t = z * t by ring, mul_pow]
    have hf : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · simp only [whittakerBesselGenerating, ht, ↓reduceIte, one_div]

/-- Exponential coefficient bound from the generating function inside its disk. -/
theorem exists_norm_whittakerBesselCoeff_le (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, ‖whittakerBesselCoeff μ z s‖ ≤ C*(2*‖z‖)^s := by
  have hs := (whittakerBesselCoeff_hasSum (μ := μ) (z := z) (t := 1/2)
    (by norm_num) hz (by norm_num)).summable.norm
  let C := ∑' s : ℕ, ‖whittakerBesselCoeff μ z s * (-(1/2:ℂ)/z)^s‖
  refine ⟨C, tsum_nonneg fun _ => norm_nonneg _, fun s => ?_⟩
  have h := hs.le_tsum s (fun _ _ => norm_nonneg _)
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : 0 < (2*‖z‖)^s := pow_pos (by positivity) s
  have he : ‖whittakerBesselCoeff μ z s * (-(1/2:ℂ)/z)^s‖ =
      ‖whittakerBesselCoeff μ z s‖ / (2*‖z‖)^s := by
    simp only [norm_mul, norm_pow, norm_div, norm_neg]
    norm_num
    rw [div_div, div_pow, one_pow, ← mul_div_assoc, mul_one]
  rw [he] at h
  exact (div_le_iff₀ hpow).mp h

/-- Absolute convergence of the regularized form of the Buchholz series. -/
theorem summable_whittakerBessel_regularized (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Summable fun s : ℕ => whittakerBesselCoeff μ z s / (2:ℂ)^s *
      regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z)) := by
  obtain ⟨C, hC, hcoef⟩ := exists_norm_whittakerBesselCoeff_le μ hz
  have hs : Summable fun s : ℕ => ‖whittakerBesselCoeff μ z s‖ / s ! := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun s => ?_)
      ((Real.summable_pow_div_factorial (2*‖z‖)).mul_left C)
    exact (div_le_div_of_nonneg_right (hcoef s) (by positivity)).trans_eq (by ring)
  have ha : Summable fun s : ℕ => ‖whittakerBesselCoeff μ z s / (2:ℂ)^s‖ *
      ‖(1:ℂ)‖ ^ (0:ℕ) * ((2:ℝ)^s/s !) := by
    convert hs using 1
    funext s
    simp only [norm_div, norm_pow, norm_ofNat, pow_zero, mul_one]
    field_simp
  simpa using (hasSum_neumann (2*μ) (-(κ*z)) 1
    (fun s => whittakerBesselCoeff μ z s / (2:ℂ)^s) id (fun _ => 0) ha).summable

/-- Cancellation of principal powers in each Buchholz Bessel term. -/
theorem whittakerBessel_term_eq_regularized {κ z : ℂ} (hκ : κ ≠ 0) (hz : z ≠ 0)
    (μ : ℂ) (s : ℕ) :
    (2:ℂ)^(2*μ) * (2*(κ*z)^(1/2:ℂ))^(-(2*μ+s)) *
      besselJ (2*μ+s) (2*(κ*z)^(1/2:ℂ)) =
    1/(2:ℂ)^s * regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z)) := by
  set x := 2*(κ*z)^(1/2:ℂ)
  have hx0 : x ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero hκ hz)))
  have hx2 : x^2/4 = κ*z := by
    dsimp only [x]
    rw [mul_pow, one_div, cpow_ofNat_inv_pow]
    ring
  rw [besselJ_eq_regularized, hx2]
  have hp : (x/2)^(2*μ+s) = x^(2*μ+s)/(2:ℂ)^(2*μ+s) := by
    simpa using div_ofReal_cpow (r := 2) (by norm_num) hx0 (2*μ+s)
  rw [hp, cpow_add _ _ two_ne_zero, cpow_natCast, cpow_neg]
  have hxpow : x^(2*μ+s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hx0)
  have h2pow : (2:ℂ)^(2*μ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h2s : (2:ℂ)^s ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- The Buchholz sum has no residual principal-branch factors after normalization. -/
theorem whittakerBessel_series_eq_regularized {κ z : ℂ} (hκ : κ ≠ 0) (hz : z ≠ 0)
    (μ : ℂ) :
    (2:ℂ)^(2*μ) * (∑' s : ℕ, whittakerBesselCoeff μ z s *
      (2*(κ*z)^(1/2:ℂ))^(-(2*μ+s)) *
      besselJ (2*μ+s) (2*(κ*z)^(1/2:ℂ))) =
    ∑' s : ℕ, whittakerBesselCoeff μ z s / (2:ℂ)^s *
      regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun s => ?_
  have h := whittakerBessel_term_eq_regularized hκ hz μ s
  linear_combination whittakerBesselCoeff μ z s * h

/-- The Bessel series in DLMF 13.24.2 is absolutely convergent. -/
theorem summable_whittakerM_besselJ_series {κ z : ℂ} (hκ : κ ≠ 0) (hz : z ≠ 0)
    (μ : ℂ) :
    Summable fun s : ℕ => ‖whittakerBesselCoeff μ z s *
      (2*(κ*z)^(1/2:ℂ))^(-(2*μ+s)) *
      besselJ (2*μ+s) (2*(κ*z)^(1/2:ℂ))‖ := by
  have h2pow : (2:ℂ)^(2*μ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hs := (summable_whittakerBessel_regularized κ μ hz).mul_left ((2:ℂ)^(2*μ))⁻¹
  apply Summable.norm
  refine hs.congr fun s => ?_
  have h := whittakerBessel_term_eq_regularized hκ hz μ s
  field_simp at h ⊢
  linear_combination -(whittakerBesselCoeff μ z s)*h
/-- The normalized Buchholz coefficient is the original coefficient divided by `2^s`. -/
private lemma buchholzC_eq (μ z : ℂ) (s : ℕ) :
    buchholzC μ s z = whittakerBesselCoeff μ z s / (2:ℂ)^s := by
  simp only
      [buchholzC,whittakerBesselTaylorCoeffDerivZ,whittakerBesselGeneratingDerivZ_zero,
       whittakerBesselCoeff]
  have hp : (-1/2:ℂ)^s*z^s=(-z)^s/(2:ℂ)^s := by
    rw [← mul_pow,← div_pow]
    congr 1
    ring
  rw [hp]
  ring

/-- The shifted regularized `₀F₁` functions have a factorial bound on each closed disc. -/
private lemma BuchholzExpansion.uniform_bound_0F1 (κ ν : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖regularizedHGFun (∅ : Multiset ℂ) {ν+s+1} (-(κ*z))‖ ≤ M*(2^s/s !) := by
  obtain ⟨C,hC,hcoef⟩ := exists_norm_regularized0F1Coeff_le ν
  let T : ℝ := ∑' m : ℕ, (2*(‖κ‖*R))^m/(m ! : ℝ)
  have hT := Real.summable_pow_div_factorial (2*(‖κ‖*R))
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => by positivity
  refine ⟨C*T,mul_nonneg hC hT0,fun s z hz => ?_⟩
  have hs := (hasFPowerSeriesOnBall_regularized0F1 (ν+s+1)).hasSum_mul_pow
    (z:= -(κ*z)) (by simp)
  calc ‖regularizedHGFun (∅ : Multiset ℂ) {ν+s+1} (-(κ*z))‖
      ≤ C*(2^s/s !)*T := by
        refine hs.norm_le_of_bounded (hT.hasSum.mul_left (C*(2^s/s !))) fun m => ?_
        simp only [norm_mul,norm_pow,norm_neg]
        calc ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {ν+s+1} m‖*(‖κ‖*‖z‖)^m
            ≤ C*(2^s/s !)*(2^m/m !)*(‖κ‖*R)^m := by gcongr; exact hcoef s m
          _ = C*(2^s/s !)*((2*(‖κ‖*R))^m/(m ! : ℝ)) := by rw [mul_pow]; ring
    _ = _ := by ring

/-- The factors `z^s` cancel the Cauchy growth of the Taylor coefficients. -/
private lemma buchholzC_uniform_bound (μ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖buchholzC μ s z‖ ≤ M*R^s := by
  obtain ⟨M,hM,hcoef⟩ := whittakerBesselTaylorCoeffDerivZ_uniform_bound μ 0 R
  refine ⟨M,hM,fun s z hz => ?_⟩
  have ht := hcoef z (by simpa using hz) s
  simp only [buchholzC,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_ofNat]
  calc (1/2:ℝ)^s*‖z‖^s*‖whittakerBesselTaylorCoeffDerivZ μ 0 z s‖
      ≤ (1/2:ℝ)^s*R^s*(M*2^s) := by gcongr
    _ = M*R^s := by rw [show (1/2:ℝ)^s*R^s*(M*2^s)=
        M*R^s*((1/2:ℝ)*2)^s by rw [mul_pow]; ring]; norm_num

/-- An exponential bound also absorbs the factor `s` in the telescoping coefficient. -/
private lemma buchholzA_uniform_bound (μ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖buchholzA μ s z‖ ≤ M*(2*R)^s := by
  obtain ⟨M₀,hM₀,h₀⟩ := whittakerBesselTaylorCoeffDerivZ_uniform_bound μ 0 R
  obtain ⟨M₁,hM₁,h₁⟩ := whittakerBesselTaylorCoeffDerivZ_uniform_bound μ 1 R
  have hn : ∀ s : ℕ, (s:ℝ) ≤ 2^s := by
    intro s
    induction s with
    | zero => norm_num
    | succ s ih =>
      have hp : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_succ,pow_succ]
      linarith
  refine ⟨M₀+2*R*M₁,by positivity,fun s z hz => ?_⟩
  have hz' : z ∈ Metric.closedBall (0:ℂ) R := by simpa using hz
  calc ‖buchholzA μ s z‖
      ≤ (1/2:ℝ)^s*R^s*((s:ℝ)*(M₀*2^s)+2*R*(M₁*2^s)) := by
        simp only [buchholzA,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_ofNat]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add
          (by simp only [norm_mul,Complex.norm_natCast]; gcongr; exact h₀ z hz' s)
          (by simp only [norm_mul,norm_ofNat]; gcongr; exact h₁ z hz' s))
    _ ≤ (1/2:ℝ)^s*R^s*(2^s*(M₀*2^s)+2^s*(2*R*(M₁*2^s))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hn s) (by positivity)
        · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    _ = (M₀+2*R*M₁)*(2*R)^s := by
        rw [mul_pow]
        have hp : (1/2:ℝ)^s*2^s=1 := by rw [← mul_pow]; norm_num
        calc _ = (M₀+2*R*M₁)*(2^s*R^s)*((1/2:ℝ)^s*2^s) := by ring
             _ = _ := by rw [hp,mul_one]

/-- The `s`-th summand of the branch-free Buchholz expansion. -/
private noncomputable def buchholzTerm (κ μ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  buchholzC μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z))

/-- Every Buchholz summand is entire in its argument. -/
private lemma buchholzTerm_differentiable (κ μ : ℂ) (s : ℕ) :
    Differentiable ℂ (buchholzTerm κ μ s) := by
  intro z
  exact ((buchholzC_hasDerivAt μ s z).differentiableAt.mul
    ((analyticAt_regularized0F1 _ _).differentiableAt.comp z
      (((hasDerivAt_id z).const_mul κ).neg.differentiableAt)))

/-- On every disc the Buchholz summands admit a common summable majorant. -/
private lemma buchholzTerm_uniform_bound (κ μ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ s : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖buchholzTerm κ μ s z‖ ≤ u s := by
  obtain ⟨M,hM,hC⟩ := buchholzC_uniform_bound μ hR
  obtain ⟨N,hN,hF⟩ := BuchholzExpansion.uniform_bound_0F1 κ (2*μ) hR
  refine ⟨fun s => M*N*((2*R)^s/s !),
    (Real.summable_pow_div_factorial (2*R)).mul_left _,fun s z hz => ?_⟩
  calc ‖buchholzTerm κ μ s z‖ = ‖buchholzC μ s z‖*
        ‖regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z))‖ := norm_mul _ _
    _ ≤ M*R^s*(N*(2^s/s !)) := by gcongr; exact hC s z hz; exact hF s z hz
    _ = _ := by
        change M*R^s*(N*(2^s/(s ! : ℝ)))=M*N*((2*R)^s/(s ! : ℝ))
        rw [mul_pow]
        ring

/-- The boundary term of the Buchholz telescoping relation tends to zero. -/
private lemma BuchholzExpansion.boundary_tendsto (κ μ z : ℂ) :
    Tendsto (fun s : ℕ => buchholzA μ s z*
      regularizedHGFun (∅ : Multiset ℂ) {2*μ+s} (-(κ*z))) atTop (𝓝 0) := by
  let R := ‖z‖
  obtain ⟨M,hM,hA⟩ := buchholzA_uniform_bound μ (norm_nonneg z)
  obtain ⟨N,hN,hF⟩ := BuchholzExpansion.uniform_bound_0F1 κ (2*μ-1) (norm_nonneg z)
  apply Summable.tendsto_atTop_zero
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (4*R)).mul_left (M*N)) fun s => ?_
  calc ‖buchholzA μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s} (-(κ*z))‖
      ≤ M*(2*R)^s*(N*(2^s/s !)) := by
        rw [norm_mul]
        gcongr
        · exact hA s z le_rfl
        · simpa only [show 2*μ-1+s+1=2*μ+s by ring] using hF s z le_rfl
    _ = M*N*((4*R)^s/s !) := by
        simp only [show 4*R=(2*R)*2 by ring,mul_pow]
        ring

/-- Differentiating a normalized Buchholz summand raises the `₀F₁` order by one. -/
private lemma buchholzTerm_deriv (κ μ : ℂ) (s : ℕ) (z : ℂ) :
    deriv (buchholzTerm κ μ s) z =
      buchholzC1 μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z))-
      κ*buchholzC μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1+1} (-(κ*z)) := by
  have hd := (buchholzC_hasDerivAt μ s z).mul
    ((hasDerivAt_regularized0F1 (2*μ+s+1) (-(κ*z))).comp z
      (((hasDerivAt_id z).const_mul κ).neg))
  convert hd.deriv using 1
  · congr 1
  · simp only [Pi.neg_apply,Function.comp_apply,id_eq,mul_one]
    ring

/-- The second derivative of a Buchholz summand involves only three adjacent `₀F₁` orders. -/
private lemma buchholzTerm_second (κ μ : ℂ) (s : ℕ) (z : ℂ) :
    deriv (deriv (buchholzTerm κ μ s)) z =
      buchholzC2 μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z))-
      2*κ*buchholzC1 μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1+1} (-(κ*z))+
      κ^2*buchholzC μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1+1+1} (-(κ*z)) := by
  have hφ (c : ℂ) := (hasDerivAt_regularized0F1 c (-(κ*z))).comp z
    (((hasDerivAt_id z).const_mul κ).neg)
  have hd := ((buchholzC1_hasDerivAt μ s z).mul (hφ (2*μ+s+1))).sub
    (((buchholzC_hasDerivAt μ s z).const_mul κ).mul (hφ (2*μ+s+1+1)))
  have he : deriv (buchholzTerm κ μ s) = fun w =>
      buchholzC1 μ s w*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*w))-
      κ*buchholzC μ s w*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1+1} (-(κ*w)) :=
    funext (buchholzTerm_deriv κ μ s)
  rw [he]
  convert hd.deriv using 1
  · congr 1
  · simp only [Pi.neg_apply,Function.comp_apply,id_eq,mul_one]
    ring

/-- Applying the normalized Whittaker operator to one Buchholz term gives a telescoping
 difference of adjacent orders. -/
private lemma buchholzTerm_ode (κ μ : ℂ) (s : ℕ) (z : ℂ) :
    z*(z*deriv (deriv (buchholzTerm κ μ s)) z+(2*μ+1)*deriv (buchholzTerm κ μ s) z+
      (κ-z/4)*buchholzTerm κ μ s z) =
      buchholzA μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s} (-(κ*z))-
      buchholzA μ (s+1) z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+((s+1:ℕ):ℂ)} (-(κ*z)) := by
  rw [buchholzTerm_deriv,buchholzTerm_second,buchholzTerm]
  have hc := regularized0F1_contiguous (2*μ+s) (-(κ*z))
  have hd := regularized0F1_contiguous (2*μ+s+1) (-(κ*z))
  have ha := buchholzA_eq μ s z
  have hr := buchholzC_recurrence μ s z
  have he : 2*μ+((s+1:ℕ):ℂ)=2*μ+s+1 := by push_cast; ring
  rw [he]
  linear_combination -(buchholzA μ s z)*hc+
    (κ*z*buchholzC μ s z)*hd+
    (regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z)))*hr+
    (-(2*μ+s)*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z))+
      κ*z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1+1} (-(κ*z)))*ha

/-- The initial coefficient in the Buchholz telescoping difference vanishes. -/
private lemma buchholzA_zero (μ z : ℂ) : buchholzA μ 0 z=0 := by
  simp [buchholzA,whittakerBesselTaylorCoeffDerivZ,whittakerBesselGeneratingDerivZ,
      whittakerBesselGenerating]

/-- The partial sums satisfy the normalized Whittaker equation up to a single boundary term. -/
private lemma BuchholzExpansion.partial_ode (κ μ : ℂ) (N : ℕ) (z : ℂ) :
    z*(z*deriv (deriv (fun w => ∑ s ∈ Finset.range N, buchholzTerm κ μ s w)) z+
      (2*μ+1)*deriv (fun w => ∑ s ∈ Finset.range N, buchholzTerm κ μ s w) z+
      (κ-z/4)*(∑ s ∈ Finset.range N, buchholzTerm κ μ s z)) =
      -(buchholzA μ N z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+N} (-(κ*z))) := by
  have hder : deriv (fun w => ∑ s ∈ Finset.range N, buchholzTerm κ μ s w) =
      fun w => ∑ s ∈ Finset.range N, deriv (buchholzTerm κ μ s) w := by
    funext w
    exact deriv_fun_sum fun s _ => buchholzTerm_differentiable κ μ s w
  rw [hder,deriv_fun_sum (fun s _ => (buchholzTerm_differentiable κ μ s).deriv z)]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  calc (∑ s ∈ Finset.range N,
      z*(z*deriv (deriv (buchholzTerm κ μ s)) z+(2*μ+1)*deriv (buchholzTerm κ μ s) z+
        (κ-z/4)*buchholzTerm κ μ s z)) =
      ∑ s ∈ Finset.range N,
        (buchholzA μ s z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+s} (-(κ*z))-
          buchholzA μ (s+1) z*regularizedHGFun (∅ : Multiset ℂ) {2*μ+((s+1:ℕ):ℂ)} (-(κ*z))) := by
        exact Finset.sum_congr rfl fun s _ => buchholzTerm_ode κ μ s z
    _ = _ := by rw [Finset.sum_range_sub']; simp [buchholzA_zero]

/-- The Buchholz series defines an entire function. -/
private lemma BuchholzExpansion.sum_differentiable (κ μ : ℂ) :
    Differentiable ℂ (fun z => ∑' s, buchholzTerm κ μ s z) := by
  intro z
  obtain ⟨u,hu,hb⟩ := buchholzTerm_uniform_bound κ μ (show 0 ≤ ‖z‖+1 by positivity)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun s => (buchholzTerm_differentiable κ μ s).differentiableOn) Metric.isOpen_ball
    (fun s w hw => hb s w (by simpa using (mem_ball_zero_iff.mp hw).le))
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp : z ∈ Metric.ball (0:ℂ) (‖z‖+1)))

/-- Uniform convergence on a disc is preserved through two complex differentiations, so the
 telescoping differential equation passes to the full Buchholz sum. -/
private lemma BuchholzExpansion.sum_weighted_ode (κ μ z : ℂ) :
    z*(z*deriv (deriv (fun w => ∑' s, buchholzTerm κ μ s w)) z+
      (2*μ+1)*deriv (fun w => ∑' s, buchholzTerm κ μ s w) z+
      (κ-z/4)*(∑' s, buchholzTerm κ μ s z))=0 := by
  let R := ‖z‖+1
  let P : ℕ → ℂ → ℂ := fun N w => ∑ s ∈ Finset.range N, buchholzTerm κ μ s w
  let S : ℂ → ℂ := fun w => ∑' s, buchholzTerm κ μ s w
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  obtain ⟨u,hu,hb⟩ := buchholzTerm_uniform_bound κ μ (show 0 ≤ R by positivity)
  have hconv : TendstoLocallyUniformlyOn P S atTop (Metric.ball (0:ℂ) R) := by
    have hf := (tendstoUniformlyOn_tsum hu (fun s w hw =>
      hb s w (mem_ball_zero_iff.mp hw).le)).tendstoLocallyUniformlyOn
    intro V hV w hw
    obtain ⟨t,ht,het⟩ := hf V hV w hw
    exact ⟨t,ht,tendsto_finset_range.eventually het⟩
  have hP (N : ℕ) : Differentiable ℂ (P N) :=
    Differentiable.fun_sum fun s _ => buchholzTerm_differentiable κ μ s
  have hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (P N) (Metric.ball (0:ℂ) R) :=
    Eventually.of_forall fun N => (hP N).differentiableOn
  have hdiff' : ∀ᶠ N in atTop, DifferentiableOn ℂ (deriv (P N)) (Metric.ball (0:ℂ) R) :=
    Eventually.of_forall fun N => (hP N).deriv.differentiableOn
  have hconv' := hconv.deriv hdiff Metric.isOpen_ball
  have hconv'' := hconv'.deriv hdiff' Metric.isOpen_ball
  have ht : Tendsto (fun N => z*(z*deriv (deriv (P N)) z+
      (2*μ+1)*deriv (P N) z+(κ-z/4)*P N z)) atTop
      (𝓝 (z*(z*deriv (deriv S) z+(2*μ+1)*deriv S z+(κ-z/4)*S z))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hconv''.tendsto_at hz)).add
    (tendsto_const_nhds.mul (hconv'.tendsto_at hz)) |>.add
    (tendsto_const_nhds.mul (hconv.tendsto_at hz))))
  have ht' := (BuchholzExpansion.boundary_tendsto κ μ z).neg
  have he := tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun N =>
    BuchholzExpansion.partial_ode κ μ N z)) ht'
  simpa using he

/-- The removable equation at the origin follows by continuity from the punctured plane. -/
private lemma BuchholzExpansion.sum_ode (κ μ z : ℂ) :
    z*deriv (deriv (fun w => ∑' s, buchholzTerm κ μ s w)) z+
      (2*μ+1)*deriv (fun w => ∑' s, buchholzTerm κ μ s w) z+
      (κ-z/4)*(∑' s, buchholzTerm κ μ s z)=0 := by
  let S : ℂ → ℂ := fun w => ∑' s, buchholzTerm κ μ s w
  have hs := BuchholzExpansion.sum_differentiable κ μ
  have hc : Continuous (fun w : ℂ =>
      w*deriv (deriv S) w+(2*μ+1)*deriv S w+(κ-w/4)*S w) := by
    exact ((continuous_id.mul hs.deriv.deriv.continuous).add
      (continuous_const.mul hs.deriv.continuous)).add
      ((continuous_const.sub (continuous_id.div_const 4)).mul hs.continuous)
  have he := Continuous.ext_on (dense_compl_singleton (0:ℂ)) hc continuous_const (fun w hw =>
    (mul_eq_zero.mp (BuchholzExpansion.sum_weighted_ode κ μ w)).resolve_left (by simpa using hw))
  exact congrFun he z

/-- Taylor coefficients of an entire solution satisfy a two-step recurrence at the origin. -/
private lemma BuchholzExpansion.normalized_ode_jet {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b κ : ℂ)
    (hode : ∀ z, z*deriv (deriv f) z+b*deriv f z+κ*f z-(1/4:ℂ)*(z*f z)=0)
    (n : ℕ) :
    (n+1+b)*iteratedDeriv (n+2) f 0+κ*iteratedDeriv (n+1) f 0-
      (n+1)/4*iteratedDeriv n f 0=0 := by
  have he : (fun z : ℂ => z*deriv (deriv f) z+b*deriv f z+κ*f z-(1/4:ℂ)*(z*f z)) =
      fun _ => 0 := funext hode
  have h := congrArg (fun g : ℂ → ℂ => iteratedDeriv (n+1) g 0) he
  have hfa : AnalyticAt ℂ f 0 := hf.analyticAt 0
  have hda : AnalyticAt ℂ (deriv f) 0 := hfa.deriv
  have hdda : AnalyticAt ℂ (deriv (deriv f)) 0 := hda.deriv
  have hs := iteratedDeriv_fun_sub (n := n+1)
    (((analyticAt_id.fun_mul hdda).fun_add ((analyticAt_const (v := b)).fun_mul hda)).fun_add
      ((analyticAt_const (v := κ)).fun_mul hfa)).contDiffAt
    ((analyticAt_const (v := (1/4:ℂ))).fun_mul (analyticAt_id.fun_mul hfa)).contDiffAt
  have ha := iteratedDeriv_fun_add (n := n+1)
    ((analyticAt_id.fun_mul hdda).fun_add ((analyticAt_const (v := b)).fun_mul hda)).contDiffAt
    ((analyticAt_const (v := κ)).fun_mul hfa).contDiffAt
  have ha' := iteratedDeriv_fun_add (n := n+1) (analyticAt_id.fun_mul hdda).contDiffAt
    ((analyticAt_const (v := b)).fun_mul hda).contDiffAt
  simp only [id_eq] at hs ha ha'
  rw [hs,ha,ha'] at h
  simp only [iteratedDeriv_const_mul_field, BuchholzExpansion.iteratedDeriv_id_mul_zero hdda,
      BuchholzExpansion.iteratedDeriv_id_mul_zero hfa,
    iteratedDeriv_const,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,
    ← iteratedDeriv_succ',show n+1+1=n+2 by omega] at h
  linear_combination h

/-- An entire solution of the normalized Whittaker equation vanishes when its initial value
 vanishes and the indicial parameter avoids the nonpositive integers. -/
private lemma BuchholzExpansion.normalized_ode_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b κ : ℂ}
    (hb : ∀ n : ℕ, b ≠ -(n:ℂ))
    (hode : ∀ z, z*deriv (deriv f) z+b*deriv f z+κ*f z-(1/4:ℂ)*(z*f z)=0)
    (h0 : f 0=0) : f=0 := by
  have hjet : ∀ n, iteratedDeriv n f 0=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simpa using h0
      · have hz := hode 0
        have hb0 : b ≠ 0 := by simpa using hb 0
        simpa [h0,hb0] using hz
      · have hz := BuchholzExpansion.normalized_ode_jet hf b κ hode n
        rw [ih n (by omega), ih (n+1) (by omega)] at hz
        have hne : (n:ℂ)+1+b ≠ 0 := by
          intro hh
          exact hb (n+1) (by push_cast; linear_combination hh)
        simpa [hne] using hz
  funext z
  have hs := Complex.hasSum_taylorSeries_of_entire hf 0 z
  simp_rw [hjet, smul_zero] at hs
  exact hs.unique hasSum_zero

/-- Removing the elementary power prefactor from Whittaker M gives the normalized equation. -/
private lemma BuchholzExpansion.normalized_confluent_ode (κ μ z : ℂ) :
    let H : ℂ → ℂ := fun w => exp (-w/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} w
    z*deriv (deriv H) z+(2*μ+1)*deriv H z+(κ-z/4)*H z=0 := by
  let a := μ-κ+1/2
  let b := 2*μ+1
  let y : ℂ → ℂ := regularizedHGFun {a} {b}
  let H : ℂ → ℂ := fun w => exp (-w/2)*y w
  change z*deriv (deriv H) z+b*deriv H z+(κ-z/4)*H z=0
  have hy : Differentiable ℂ y := fun w => differentiableAt_regularizedConfluent a b w
  have hφ (w : ℂ) : HasDerivAt (fun t : ℂ => exp (-t/2)) (-(exp (-w/2)/2)) w := by
    apply (((hasDerivAt_id' w).neg.div_const 2).cexp).congr_deriv
    simp only [Pi.neg_apply]
    ring
  have hM : z*deriv (deriv y) z+(b-z)*deriv y z-a*y z=0 := by
    have he := regularizedConfluent_ode_contiguous a b z
    have hd : deriv (deriv y) z=a*((a+1)*regularizedHGFun {a+1+1} {b+1+1} z) := by
      have hfun : deriv y=fun w => a*regularizedHGFun {a+1} {b+1} w :=
        funext (deriv_regularizedConfluent a b)
      rw [hfun,deriv_const_mul_field,deriv_regularizedConfluent]
    rw [hd,show deriv y z=a*regularizedHGFun {a+1} {b+1} z from deriv_regularizedConfluent a b z]
    change z*(a*((a+1)*regularizedHGFun {a+1+1} {b+1+1} z))+
      (b-z)*(a*regularizedHGFun {a+1} {b+1} z)-a*regularizedHGFun {a} {b} z=0
    rw [show a+1+1=a+2 by ring,show b+1+1=b+2 by ring]
    linear_combination a*he
  have hfirst (w : ℂ) : deriv H w=exp (-w/2)*(deriv y w-y w/2) := by
    have hd := (hφ w).fun_mul (hy w).hasDerivAt
    convert hd.deriv using 1
    ring
  have hsecond : deriv (deriv H) z=exp (-z/2)*(deriv (deriv y) z-deriv y z+y z/4) := by
    rw [show deriv H=fun w=>exp (-w/2)*(deriv y w-y w/2) from funext hfirst]
    have hd := (hφ z).fun_mul ((hy.deriv z).hasDerivAt.fun_sub ((hy z).hasDerivAt.div_const 2))
    convert hd.deriv using 1
    ring
  rw [hsecond,hfirst]
  dsimp only [H]
  dsimp only [a,b] at hM ⊢
  linear_combination exp (-z/2)*hM

/-- The entire Buchholz sum and normalized Whittaker M have the same initial value and satisfy
 the same differential equation, so their Taylor series agree. -/
private lemma BuchholzExpansion.sum_eq_normalized (κ μ z : ℂ)
    (hμ : ∀ k : ℕ, 1+2*μ ≠ -(k:ℂ)) :
    (∑' s, buchholzTerm κ μ s z)=
      exp (-z/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} z := by
  let S : ℂ → ℂ := fun w => ∑' s, buchholzTerm κ μ s w
  let H : ℂ → ℂ := fun w => exp (-w/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} w
  let d : ℂ → ℂ := fun w => S w-H w
  have hs := BuchholzExpansion.sum_differentiable κ μ
  have hh : Differentiable ℂ H := by
    exact ((differentiable_id.neg.div_const 2).cexp).mul
      (fun w => differentiableAt_regularizedConfluent _ _ w)
  have hS0 : S 0=(Gamma (2*μ+1))⁻¹ := by
    dsimp only [S]
    rw [tsum_eq_single 0]
    · simp
        [buchholzTerm,buchholzC,whittakerBesselTaylorCoeffDerivZ,
         whittakerBesselGeneratingDerivZ_zero,
        whittakerBesselGenerating,regularizedHGFunCoeff]
    · intro s hs0
      simp [buchholzTerm,buchholzC,zero_pow hs0]
  have hH0 : H 0=(Gamma (2*μ+1))⁻¹ := by
    simp [H,regularizedHGFunCoeff_singleton,pochhammer]
  have hd : deriv d=fun w => deriv S w-deriv H w := by
    funext w
    exact deriv_fun_sub (hs w) (hh w)
  have hdd : deriv (deriv d)=fun w => deriv (deriv S) w-deriv (deriv H) w := by
    rw [hd]
    funext w
    exact deriv_fun_sub (hs.deriv w) (hh.deriv w)
  have hode : ∀ w, w*deriv (deriv d) w+(2*μ+1)*deriv d w+κ*d w-
      (1/4:ℂ)*(w*d w)=0 := by
    intro w
    rw [hdd,hd]
    dsimp only [d]
    have heS := BuchholzExpansion.sum_ode κ μ w
    have heH := BuchholzExpansion.normalized_confluent_ode κ μ w
    change w*deriv (deriv H) w+(2*μ+1)*deriv H w+(κ-w/4)*H w=0 at heH
    change w*deriv (deriv S) w+(2*μ+1)*deriv S w+(κ-w/4)*S w=0 at heS
    linear_combination heS-heH
  have hd0 : d 0=0 := by dsimp only [d]; rw [hS0,hH0,sub_self]
  have he := BuchholzExpansion.normalized_ode_zero (hs.fun_sub hh)
    (b:=2*μ+1) (κ:=κ) (fun n => by simpa only [add_comm] using hμ n) hode hd0
  have hz := congrFun he z
  exact sub_eq_zero.mp hz

/-- The Whittaker–Buchholz expansion of `M_{κ,μ}` in Bessel functions of consecutive orders
(DLMF 13.24.2). The generating-function recurrence determines the sum through the normalized
Whittaker equation, and the principal powers cancel term by term. -/
@[dlmf 13.24.E2]
theorem whittakerM_besselJ_series {κ μ z : ℂ} (hz : z ∈ slitPlane)
    (hκ : 0 < κ.re) (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) :
    whittakerM κ μ z / Gamma (1 + 2 * μ) =
      (2 : ℂ) ^ (2 * μ) * z ^ (μ + 1 / 2) *
        ∑' s : ℕ, whittakerBesselCoeff μ z s *
          (2 * (κ * z) ^ (1 / 2 : ℂ)) ^ (-(2 * μ + s)) *
          besselJ (2 * μ + s) (2 * (κ * z) ^ (1 / 2 : ℂ)) := by
  have hz0 := slitPlane_ne_zero hz
  have hκ0 : κ ≠ 0 := by intro h; simp [h] at hκ
  have hb := whittakerBessel_series_eq_regularized hκ0 hz0 μ
  have hs := BuchholzExpansion.sum_eq_normalized κ μ z hμ
  have hs' : exp (-z/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} z =
      ∑' s : ℕ, whittakerBesselCoeff μ z s/(2:ℂ)^s*
        regularizedHGFun (∅ : Multiset ℂ) {2*μ+s+1} (-(κ*z)) := by
    simpa only [buchholzTerm,buchholzC_eq] using hs.symm
  rw [← regularizedWhittakerM_eq_div_Gamma hμ]
  unfold regularizedWhittakerM
  rw [show 1+2*μ=2*μ+1 by ring]
  calc exp (-z/2)*z^(μ+1/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} z =
      z^(μ+1/2)*(exp (-z/2)*regularizedHGFun {μ-κ+1/2} {2*μ+1} z) := by ring
    _ = _ := by rw [hs',← hb]; ring

end DLMF.Confluent
