/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.LogarithmicLift
public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.AssociatedSchlafliContours.Geometry
public import DLMF.AlgebraicAnalytic.Complex.Basic

import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Basic.Properties

/-!
# Arbitrary-order Schläfli loops with their full infinite tails

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorems 13.1–13.2,
pp. 174–175 and 177–178. An infinite based P-loop
is represented by a finite positively oriented simple loop and its two positive
real tails. Their difference includes the actual monodromy multiplier. The Q-loop
traverses the positive right lobe before the negative left lobe, as in Olver.
Gamma-pole values use limits of the complete normalized expression.
-/

public noncomputable section

open Asymptotics Complex Set Filter MeasureTheory
open DLMF.AlgebraicAnalytic DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Legendre

/-- The first principal positive-ray integrand of the infinite P-loop. -/
@[expose]
def schlafliPFirstTail (ν μ z : ℂ) (t : ℝ) : ℂ :=
  exp (ν * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) -
    (ν + μ + 1) * log ((t : ℂ) - z))

/-- The second principal positive-ray integrand of the infinite P-loop. -/
@[expose]
def schlafliPSecondTail (ν μ z : ℂ) (t : ℝ) : ℂ :=
  exp ((ν - μ) * log ((t : ℂ) - z) -
    (ν + 1) * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)))

/-- The complete first infinite based-loop integral, including both oriented real tails.
The return-tail branch has multiplier `exp(-2*pi*i*mu)`. -/
@[expose]
def schlafliPFirstLoopIntegral (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) : ℂ :=
  (∫ t : ℝ in 0..1,
    exp (ν * (C.logarithmOne t + log (C.curve t + 1)) -
      (ν + μ + 1) * C.logarithmArgument t) * deriv C.curve t) +
    (exp (-2 * π * I * μ) - 1) * ∫ t : ℝ in Ioi C.base, schlafliPFirstTail ν μ z t

/-- The complete second infinite based-loop integral, with the same return-tail multiplier. -/
@[expose]
def schlafliPSecondLoopIntegral (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) : ℂ :=
  (∫ t : ℝ in 0..1,
    exp ((ν - μ) * C.logarithmArgument t -
      (ν + 1) * (C.logarithmOne t + log (C.curve t + 1))) * deriv C.curve t) +
    (exp (-2 * π * I * μ) - 1) * ∫ t : ℝ in Ioi C.base, schlafliPSecondTail ν μ z t

/-- The whole first Gamma-normalized Schläfli expression before taking any pole limit.
Olver, Chapter 5, Theorem 13.1, first formula. -/
@[expose]
def schlafliPFirstExpression (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) : ℂ :=
  exp (μ * π * I) * Gamma (-ν) / ((2 : ℂ) ^ (ν + 1) * π * I * Gamma (μ - ν)) *
    legendreBranchPower μ z * schlafliPFirstLoopIntegral ν μ C

/-- The whole second Gamma-normalized Schläfli expression before its pole limits.
Olver, Chapter 5, Theorem 13.1, second formula. -/
@[expose]
def schlafliPSecondExpression (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) : ℂ :=
  (2 : ℂ) ^ ν * exp (μ * π * I) * Gamma (ν + 1) / (π * I * Gamma (ν + μ + 1)) *
    legendreBranchPower μ z * schlafliPSecondLoopIntegral ν μ C

/-- The explicit first ray integrand. -/
theorem schlafliPFirstTail_def (ν μ z : ℂ) (t : ℝ) : schlafliPFirstTail ν μ z t =
    exp (ν * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) -
      (ν + μ + 1) * log ((t : ℂ) - z)) := rfl

/-- The explicit second ray integrand. -/
theorem schlafliPSecondTail_def (ν μ z : ℂ) (t : ℝ) : schlafliPSecondTail ν μ z t =
    exp ((ν - μ) * log ((t : ℂ) - z) -
      (ν + 1) * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1))) := rfl

/-- The finite middle and two oriented tails of the first loop. -/
theorem schlafliPFirstLoopIntegral_def (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) :
    schlafliPFirstLoopIntegral ν μ C =
      (∫ t : ℝ in 0..1,
        exp (ν * (C.logarithmOne t + log (C.curve t + 1)) -
          (ν + μ + 1) * C.logarithmArgument t) * deriv C.curve t) +
      (exp (-2 * π * I * μ) - 1) * ∫ t : ℝ in Ioi C.base, schlafliPFirstTail ν μ z t := rfl

/-- The finite middle and two oriented tails of the second loop. -/
theorem schlafliPSecondLoopIntegral_def (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) :
    schlafliPSecondLoopIntegral ν μ C =
      (∫ t : ℝ in 0..1,
        exp ((ν - μ) * C.logarithmArgument t -
          (ν + 1) * (C.logarithmOne t + log (C.curve t + 1))) * deriv C.curve t) +
      (exp (-2 * π * I * μ) - 1) * ∫ t : ℝ in Ioi C.base, schlafliPSecondTail ν μ z t := rfl

/-- The first whole normalized expression. -/
theorem schlafliPFirstExpression_def (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) :
    schlafliPFirstExpression ν μ C =
      exp (μ * π * I) * Gamma (-ν) / ((2 : ℂ) ^ (ν + 1) * π * I * Gamma (μ - ν)) *
        legendreBranchPower μ z * schlafliPFirstLoopIntegral ν μ C := rfl

/-- The second whole normalized expression. -/
theorem schlafliPSecondExpression_def (ν μ : ℂ) {z : ℂ} (C : SchlafliPBasedLoop z) :
    schlafliPSecondExpression ν μ C =
      (2 : ℂ) ^ ν * exp (μ * π * I) * Gamma (ν + 1) / (π * I * Gamma (ν + μ + 1)) *
        legendreBranchPower μ z * schlafliPSecondLoopIntegral ν μ C := rfl

/-- A fixed shift changes the principal logarithm by a term tending to zero at infinity. -/
private theorem tendsto_schlafli_log_shift (c : ℂ) :
    Tendsto (fun t : ℝ => log ((t : ℂ) - c) - log (t : ℂ)) atTop (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have he : Tendsto (fun t : ℝ => (1 : ℂ) - c * (t : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa only [ofReal_inv, ofReal_zero, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).sub (hv.const_mul c)
  have hc : ContinuousAt log (1 : ℂ) := continuousAt_clog (Or.inl (by norm_num))
  have hl := hc.tendsto.comp he
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (max ‖c‖ 0)] with t ht
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht
  have ht1 : c.re < t := (re_le_norm c).trans_lt ((le_max_left _ _).trans_lt ht)
  have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  have hfac : (t : ℂ) * (1 - c * (t : ℂ)⁻¹) = (t : ℂ) - c := by
    field_simp
  have hne : (1 : ℂ) - c * (t : ℂ)⁻¹ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfac
    have H := congrArg Complex.re hfac
    simp only [zero_re, sub_re, ofReal_re] at H
    linarith
  have H := log_ofReal_mul ht0 hne
  rw [hfac, ofReal_log ht0.le] at H
  change log (1 - c * (t : ℂ)⁻¹) = log ((t : ℂ) - c) - log (t : ℂ)
  rw [H]
  ring

/-- Power asymptotics of the Schläfli integrand along the positive ray. -/
private theorem schlafli_ray_isEquivalent (a b z : ℂ) :
    (fun t : ℝ => exp (a * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) +
      b * log ((t : ℂ) - z))) ~[atTop] fun t : ℝ => (t : ℂ) ^ (2 * a + b) := by
  let correction (t : ℝ) :=
    a * ((log ((t : ℂ) - 1) - log (t : ℂ)) + (log ((t : ℂ) + 1) - log (t : ℂ))) +
      b * (log ((t : ℂ) - z) - log (t : ℂ))
  have hplus := tendsto_schlafli_log_shift (-1)
  simp only [sub_neg_eq_add] at hplus
  have hc : Tendsto correction atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_schlafli_log_shift 1).add hplus).const_mul a).add
        ((tendsto_schlafli_log_shift z).const_mul b)
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun t => exp (correction t), ?_, ?_⟩
  · simpa only [Function.comp_def, exp_zero] using
      (continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hc
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.mul_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),
      ← Complex.exp_add]
    congr 1
    unfold correction
    ring

/-- Ray integrability when the real part of the combined exponent is below minus one. -/
private theorem integrable_schlafli_ray {a b z : ℂ} {base : ℝ} (hb : ‖z‖ + 2 < base)
    (hpow : (2 * a + b).re < -1) :
    IntegrableOn (fun t : ℝ => exp (a * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) +
      b * log ((t : ℂ) - z))) (Ioi base) := by
  have hb0 : 0 < base := by linarith [norm_nonneg z]
  have hc : ContinuousOn (fun t : ℝ => exp
      (a * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) + b * log ((t : ℂ) - z))) (Ici base) := by
    intro t ht
    have ht' : base ≤ t := ht
    have hz : z.re ≤ ‖z‖ := re_le_norm z
    have h₁ : (t : ℂ) - 1 ∈ slitPlane := Or.inl (by simp; linarith [norm_nonneg z])
    have h₂ : (t : ℂ) + 1 ∈ slitPlane := Or.inl (by simp; linarith)
    have h₃ : (t : ℂ) - z ∈ slitPlane := Or.inl (by simp; linarith)
    have ht₁ : ContinuousAt (fun s : ℝ => (s : ℂ) - 1) t := by fun_prop
    have ht₂ : ContinuousAt (fun s : ℝ => (s : ℂ) + 1) t := by fun_prop
    have ht₃ : ContinuousAt (fun s : ℝ => (s : ℂ) - z) t := by fun_prop
    have hc₁ : ContinuousAt (fun s : ℝ => log ((s : ℂ) - 1)) t :=
      ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ) - 1) (x := t)
        (continuousAt_clog h₁) ht₁
    have hc₂ : ContinuousAt (fun s : ℝ => log ((s : ℂ) + 1)) t :=
      ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ) + 1) (x := t)
        (continuousAt_clog h₂) ht₂
    have hc₃ : ContinuousAt (fun s : ℝ => log ((s : ℂ) - z)) t :=
      ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ) - z) (x := t)
        (continuousAt_clog h₃) ht₃
    have he := ((hc₁.add hc₂).const_mul a).add (hc₃.const_mul b)
    exact (continuous_exp.continuousAt.comp' he).continuousWithinAt
  exact (hc.integrableOn_Ici_of_isBigO_cpow hb0 hpow
    (schlafli_ray_isEquivalent a b z).isBigO).mono_set Ioi_subset_Ici_self

/-- Absolute convergence of the first improper P-loop tail under its precise source
parameter inequality. Olver, Chapter 5, Theorem 13.1. -/
theorem integrableOn_schlafliPFirstTail {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hμ : ν.re < μ.re) : IntegrableOn (schlafliPFirstTail ν μ z) (Ioi C.base) := by
  have hpow : (2 * ν + -(ν + μ + 1)).re < -1 := by
    norm_num [add_re, mul_re, neg_re]
    linarith
  have hs := integrable_schlafli_ray (a := ν) (b := -(ν + μ + 1)) C.base_large hpow
  refine hs.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [schlafliPFirstTail_def, neg_mul, sub_eq_add_neg]

/-- Absolute convergence of the second improper P-loop tail under its different source
inequality. Olver, Chapter 5, Theorem 13.1. -/
theorem integrableOn_schlafliPSecondTail {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hμ : -1 < ν.re + μ.re) : IntegrableOn (schlafliPSecondTail ν μ z) (Ioi C.base) := by
  have hpow : (2 * -(ν + 1) + (ν - μ)).re < -1 := by
    norm_num [add_re, sub_re, mul_re, neg_re]
    linarith
  have he : schlafliPSecondTail ν μ z = fun t : ℝ =>
      exp (-(ν + 1) * (log ((t : ℂ) - 1) + log ((t : ℂ) + 1)) +
        (ν - μ) * log ((t : ℂ) - z)) := by
    funext t
    rw [schlafliPSecondTail_def, neg_mul, sub_eq_neg_add]
  rw [he]
  exact integrable_schlafli_ray C.base_large hpow

/-- For `z ∉ (-∞, -1]`, the associated Legendre function `P^μ_ν(z)` is continuous in the
degree `ν`. -/
theorem continuous_associatedP_degree (μ : ℂ) {z : ℂ} (hz : z + 1 ∈ slitPlane) :
    Continuous fun v : ℂ => associatedP v μ z := by
  have hw := mem_cutPlane_of_one_add (by rwa [add_comm] : 1 + z ∈ slitPlane)
  have hF := (differentiable_regularizedGaussHypergeometric_comp (A := fun v : ℂ => v + 1)
    (B := fun v : ℂ => -v) (C := fun _ : ℂ => 1 - μ) (by fun_prop) (by fun_prop)
    (by fun_prop) hw).continuous
  exact continuous_const.mul hF

/-- The argument of a based P-loop lies off the cut `(-∞, -1]`. -/
theorem SchlafliPBasedLoop.add_one_mem_slitPlane {z : ℂ} (C : SchlafliPBasedLoop z) :
    z + 1 ∈ slitPlane :=
  C.branch (Or.inr C.argument_inside)

/-- First arbitrary-order infinite Schläfli P-loop formula on its literal Gamma-regular
locus. The singular point `z=1` is treated by endpoint limits.
Olver, Chapter 5, Theorem 13.1, pp. 174–175. -/
theorem associatedP_eq_schlafliPFirstExpression {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hz : z ≠ 1) (hμ : ν.re < μ.re) (hν : ∀ n : ℕ, ν ≠ (n : ℂ)) :
    associatedP ν (-μ) z = schlafliPFirstExpression ν μ C := by
  sorry

/-- Second arbitrary-order infinite Schläfli P-loop formula.
Olver, Chapter 5, Theorem 13.1, pp. 174–175. -/
theorem associatedP_eq_schlafliPSecondExpression {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hz : z ≠ 1) (hμ : -1 < ν.re + μ.re) (hν : ∀ n : ℕ, ν ≠ -(n + 1 : ℂ)) :
    associatedP ν (-μ) z = schlafliPSecondExpression ν μ C := by
  sorry

/-- Gamma-pole cancellation is the limit of the entire first normalized expression.
Olver, Chapter 5, Theorem 13.1. -/
theorem tendsto_schlafliPFirstExpression {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hz : z ≠ 1) (hμ : ν.re < μ.re) :
    Tendsto (fun v => schlafliPFirstExpression v μ C)
      (𝓝[{v : ℂ | ∀ n : ℕ, v ≠ (n : ℂ)}] ν) (𝓝 (associatedP ν (-μ) z)) := by
  have hc := ((continuous_associatedP_degree (-μ) C.add_one_mem_slitPlane).tendsto ν).mono_left
    (nhdsWithin_le_nhds (s := {v : ℂ | ∀ n : ℕ, v ≠ (n : ℂ)}))
  refine hc.congr' ?_
  have hre : ∀ᶠ v in 𝓝 ν, v.re < μ.re :=
    (continuous_re.tendsto ν).eventually (gt_mem_nhds hμ)
  filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with v hv hvS
  exact associatedP_eq_schlafliPFirstExpression C hz hv hvS

/-- Gamma-pole cancellation is the limit of the entire second normalized expression.
Olver, Chapter 5, Theorem 13.1. -/
theorem tendsto_schlafliPSecondExpression {ν μ z : ℂ} (C : SchlafliPBasedLoop z)
    (hz : z ≠ 1) (hμ : -1 < ν.re + μ.re) :
    Tendsto (fun v => schlafliPSecondExpression v μ C)
      (𝓝[{v : ℂ | ∀ n : ℕ, v ≠ -(n + 1 : ℂ)}] ν) (𝓝 (associatedP ν (-μ) z)) := by
  have hc := ((continuous_associatedP_degree (-μ) C.add_one_mem_slitPlane).tendsto ν).mono_left
    (nhdsWithin_le_nhds (s := {v : ℂ | ∀ n : ℕ, v ≠ -(n + 1 : ℂ)}))
  refine hc.congr' ?_
  have hre : ∀ᶠ v in 𝓝 ν, -1 < v.re + μ.re :=
    ((continuous_re.add continuous_const).tendsto ν).eventually (lt_mem_nhds hμ)
  filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with v hv hvS
  exact associatedP_eq_schlafliPSecondExpression C hz hv hvS

/-- The complete arbitrary-order normalized Olver Q-loop expression.
Olver, Chapter 5, Theorem 13.2. -/
@[expose]
def schlafliQExpression (ν μ : ℂ) {z : ℂ} (C : SchlafliQOppositeLobes z) : ℂ :=
  exp (-ν * π * I) * Gamma (-ν) / ((2 : ℂ) ^ (ν + 2) * π * I) *
    legendreBranchPower μ z * ∫ t : ℝ in 0..1,
      exp (ν * (C.logarithmRight t + C.logarithmLeft t) -
        (ν + μ + 1) * C.logarithmArgument t) * deriv C.curve t

/-- The complete Q-loop prefactor and continued integrand. -/
theorem schlafliQExpression_def (ν μ : ℂ) {z : ℂ} (C : SchlafliQOppositeLobes z) :
    schlafliQExpression ν μ C =
      exp (-ν * π * I) * Gamma (-ν) / ((2 : ℂ) ^ (ν + 2) * π * I) *
        legendreBranchPower μ z * ∫ t : ℝ in 0..1,
          exp (ν * (C.logarithmRight t + C.logarithmLeft t) -
            (ν + μ + 1) * C.logarithmArgument t) * deriv C.curve t := rfl

/-- The arbitrary-order Q-loop formula with Olver's orientation and normalization.
Only the nonnegative integer degree Gamma poles are excluded from the literal form.
Olver, Chapter 5, Theorem 13.2, pp. 177–178. -/
theorem olverQ_eq_schlafliQExpression {ν μ z : ℂ} (C : SchlafliQOppositeLobes z)
    (hz : z - 1 ∈ slitPlane) (hν : ∀ n : ℕ, ν ≠ (n : ℂ)) :
    olverQ ν μ z = schlafliQExpression ν μ C := by
  sorry

/-- The normalized whole Q-loop expression has the required degree-pole cancellations.
Olver, Chapter 5, Theorem 13.2. -/
theorem tendsto_schlafliQExpression {ν μ z : ℂ} (C : SchlafliQOppositeLobes z)
    (hz : z - 1 ∈ slitPlane) :
    Tendsto (fun v => schlafliQExpression v μ C)
      (𝓝[{v : ℂ | ∀ n : ℕ, v ≠ (n : ℂ)}] ν) (𝓝 (olverQ ν μ z)) := by
  have hc := ((differentiable_olverQ_degree μ z hz).continuous.tendsto ν).mono_left
    (nhdsWithin_le_nhds (s := {v : ℂ | ∀ n : ℕ, v ≠ (n : ℂ)}))
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hvS
  exact olverQ_eq_schlafliQExpression C hz hvS

end DLMF.Legendre
