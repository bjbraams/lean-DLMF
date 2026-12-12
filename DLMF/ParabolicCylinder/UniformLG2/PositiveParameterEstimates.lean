/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG2.NegativeParameterEstimates
import DLMF.ParabolicCylinder.WronskiansAndConnections
import DLMF.ParabolicCylinder.Basic.WeberEquation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DLMF.ParabolicCylinder.UniformLG2.BarPolynomials

/-!
# Uniform estimates for parabolic cylinder functions with positive parameter

For positive parameter `a = μ²/2` the equation `w'' = μ⁴(t² + 1)w` has no turning points. This
file proves the behavior of `U(μ²/2, μt√2)` at `±∞` and a whole-line comparison result with
constants uniform on every half-line. The barred coefficients `Ā_s` of DLMF 12.10.27, their
Liouville–Green recursion and their bounds live in
`DLMF.ParabolicCylinder.UniformLG2.BarPolynomials`.

## Main definitions

* `CylinderUniformExpansion.barLimitCoeff`: the limits `c̄_s` of the barred coefficients at `+∞`.

## Main results

* `CylinderUniformExpansion.tendsto_posU_div`, `CylinderUniformExpansion.tendsto_posU_div_atBot`:
  the behavior of `U(μ²/2, μt√2)` at `±∞` (from DLMF 12.2.15 and 12.9.1–12.9.2).
* `CylinderUniformExpansion.pos_core`: the whole-line Liouville–Green core for positive parameter.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open Polynomial

/-- Parity of `Ā_s`. -/
lemma CylinderUniformExpansion.posCoeff_neg (s : ℕ) (t : ℝ) : CylinderUniformExpansion.posCoeff s
    (-t) = (-1)^s * CylinderUniformExpansion.posCoeff s t := by
  rw [CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.posCoeff,
      CylinderUniformExpansion.eval_neg
      (CylinderUniformExpansion.hasParityDegreeSupport_qPolynomial s), neg_sq]; ring

/-- `Ā_s(t) → (-1)^s c̄_s` as `t → -∞`. -/
lemma CylinderUniformExpansion.tendsto_posCoeff_atBot (s : ℕ) :
    Tendsto (CylinderUniformExpansion.posCoeff s) atBot
        (𝓝 ((-1)^s * (CylinderUniformExpansion.qPolynomial s).coeff (3*s))) := by
  have := ((CylinderUniformExpansion.tendsto_posCoeff s).const_mul ((-1:ℝ)^s)).comp
      tendsto_neg_atBot_atTop
  refine this.congr fun t => ?_
  simp only [Function.comp, CylinderUniformExpansion.posCoeff_neg]
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- `c̄_s = (-1)^s c_s`. -/
lemma CylinderUniformExpansion.qPolynomial_coeff (s : ℕ) : (CylinderUniformExpansion.qPolynomial
    s).coeff (3*s) =
    (-1)^s * CylinderLiouvilleGreen.limitCoeff s := by
  rw [CylinderUniformExpansion.qPolynomial, CylinderUniformExpansion.barPoly_coeff,
      CylinderLiouvilleGreen.limitCoeff, parabolicCylinderOlverU]
  have : I^s * (-I)^(3*s) = (((-1)^s : ℝ) : ℂ) := by
    have h3 : (-I)^3 = I := by rw [show (-I)^3 = -(I^2*I) by ring, I_sq]; ring
    rw [pow_mul, h3, ← mul_pow, I_mul_I]
    push_cast; ring
  rw [this, Complex.ofReal_re]; ring

/-- `U(μ²/2, μt√2)` as a function of `t`: first derivative. -/
lemma CylinderUniformExpansion.hasDerivAt_posU (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2))
      ((μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (μ^2/2) (μ*t*Real.sqrt 2)) t := by
  have h1 : HasDerivAt (fun w : ℂ => (μ:ℂ) * w * Real.sqrt 2) ((μ:ℂ) * Real.sqrt 2) (t:ℂ) := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul (μ:ℂ)).mul_const ((Real.sqrt 2 : ℝ) : ℂ)
  have := ((hasDerivAt_parabolicCylinderU ((μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2)).comp (t:ℂ)
      h1).comp_ofReal
  exact this.congr_deriv (by ring)

/-- `U(μ²/2, μt√2)` as a function of `t`: Weber's equation `w'' = μ⁴(t²+1) w`. -/
lemma CylinderUniformExpansion.hasDerivAt_posU' (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => (μ:ℂ) * Real.sqrt 2 *
        parabolicCylinderUDeriv (μ^2/2) (μ*t*Real.sqrt 2))
      (((μ^4*(t^2+1) : ℝ) : ℂ) * parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2)) t := by
  have h1 : HasDerivAt (fun w : ℂ => (μ:ℂ) * w * Real.sqrt 2) ((μ:ℂ) * Real.sqrt 2) (t:ℂ) := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul (μ:ℂ)).mul_const ((Real.sqrt 2 : ℝ) : ℂ)
  have := (((hasDerivAt_parabolicCylinderUDeriv ((μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2)).comp (t:ℂ)
    h1).comp_ofReal).const_mul ((μ:ℂ) * Real.sqrt 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine this.congr_deriv ?_
  push_cast
  linear_combination (((μ:ℂ)^4*(t:ℂ)^2/4) * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) + (μ:ℂ)^4/2) *
    parabolicCylinderU ((μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2) * hs2

/-- `√(t²+1)/t → 1`. -/
lemma CylinderUniformExpansion.tendsto_sqrt_div : Tendsto (fun t : ℝ => Real.sqrt (t^2+1) / t)
    atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => Real.sqrt (1 + (t^2)⁻¹)) atTop (𝓝 (Real.sqrt (1 + 0))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)).sqrt
  rw [add_zero, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht0
  rw [show 1 + (t^2)⁻¹ = (t^2+1)/t^2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq ht0.le]

/-- `(t²+1)/t² → 1`. -/
lemma CylinderUniformExpansion.tendsto_sq_div' : Tendsto (fun t : ℝ => (t^2+1)/t^2)
    atTop (𝓝 1) := by
  have := CylinderUniformExpansion.tendsto_sq_div.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp

/-- **The normalization at `+∞` for positive parameter**: with `z = μ t √2`, `a = μ²/2`,
`e^{z²/4} z^{a+1/2} A(t) e^{-μ²ξ̄(t)} → μ√2 h(μ)` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_posNormalization {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => Real.exp ((μ*t*Real.sqrt 2)^2/4) * (μ*t*Real.sqrt 2) ^ (1/2+μ^2/2) *
      CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t))) atTop
      (𝓝 (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)) := by
  set p : ℝ := 1/2+μ^2/2
  set C₀ : ℝ := p * Real.log μ + p/2 * Real.log 2
  set r : ℝ → ℝ := fun t => Real.sqrt (t^2+1)
  set E : ℝ → ℝ := fun t => C₀ - 1/4 * Real.log ((t^2+1)/t^2) - μ^2/2 * (1 / (1 + r t / t)) -
    μ^2/2 * Real.log (1 + r t / t)
  have hlim : Tendsto E atTop (𝓝 (C₀ - 1/4 * Real.log 1 - μ^2/2 * (1/(1+1)) -
      μ^2/2 * Real.log (1+1))) := by
    have hq := CylinderUniformExpansion.tendsto_sqrt_div
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (CylinderUniformExpansion.tendsto_sq_div'.log one_ne_zero))).sub (tendsto_const_nhds.mul
      (tendsto_const_nhds.div (tendsto_const_nhds.add hq) (by norm_num)))).sub
      (tendsto_const_nhds.mul ((tendsto_const_nhds.add hq).log (by norm_num)))
  have hval : C₀ - 1/4 * Real.log 1 - μ^2/2 * (1/(1+1)) - μ^2/2 * Real.log (1+1) =
      Real.log (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ) := by
    rw [CylinderLiouvilleGreen.normalizer, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow hμ, Real.log_exp, Real.log_sqrt (by norm_num)]
    simp only [C₀, p]; norm_num; ring
  rw [hval] at hlim
  have := (Real.continuous_exp.tendsto _).comp hlim
  rw [Real.exp_log (by have := CylinderLiouvilleGreen.normalizer_pos hμ; positivity)] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht0
  have hy : 0 < t^2+1 := by positivity
  have hr0 : 0 < r t := Real.sqrt_pos.2 hy
  have hr2 : r t ^ 2 = t^2+1 := Real.sq_sqrt hy.le
  have hz : 0 < μ*t*Real.sqrt 2 := by positivity
  simp only [Function.comp, CylinderUniformExpansion.posAmplitude]
  rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  simp only [E, C₀, parabolicCylinderXiBar]
  have e1 : 1 / (1 + r t / t) = t * r t - t^2 := by
    have : r t + t ≠ 0 := by positivity
    field_simp
    nlinarith [hr2]
  have e2 : Real.log (1 + r t / t) = Real.log (t + r t) - Real.log t := by
    rw [show 1 + r t / t = (t + r t)/t by field_simp, Real.log_div (by positivity) ht0.ne']
  have e3 : Real.log ((t^2+1)/t^2) = Real.log (t^2+1) - 2 * Real.log t := by
    rw [Real.log_div hy.ne' (by positivity), Real.log_pow]; push_cast; ring
  obtain ⟨e4, e5⟩ := CylinderLiouvilleGreen.log_mul_mul_sqrt_two hμ ht0
  rw [e1, e2, e3, e4, e5]
  simp only [r]
  ring

/-- **The normalization of `U` at `+∞` for positive parameter** (from DLMF 12.9.1):
`U(μ²/2, μ t √2) / (A(t) e^{-μ² ξ̄(t)}) → 1/(μ√2 h(μ))` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_posU_div {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2) /
      ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ)
          : ℂ)) atTop
      (𝓝 (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ)) := by
  set a : ℂ := (μ:ℂ)^2/2
  have hO := parabolicCylinderU_sector_asymptotic a (δ := π/4) (by positivity) 1
  have hz2 : Tendsto (fun z : ℂ => z ^ (-(2*(1:ℕ):ℤ))) (sector (3*π/4-π/4)) (𝓝 0) :=
    CylinderLiouvilleGreen.tendsto_zpow_neg_two_sector _
  have hE := (hO.trans_tendsto hz2).add_const 1
  simp only [zero_add, Finset.sum_range_one] at hE
  have hE' : Tendsto (fun z : ℂ => cexp (z^2/4) * z^(a+1/2) * parabolicCylinderU a z)
      (sector (3*π/4-π/4))
      (𝓝 1) := by
    refine hE.congr fun z => ?_
    simp [parabolicCylinderUTerm, pochhammer_zero]
  have hT := hE'.comp (CylinderLiouvilleGreen.tendsto_sector (α := 3*π/4-π/4)
      (by linarith [Real.pi_pos]) hμ)
  have hR := (Complex.continuous_ofReal.tendsto _).comp
      (CylinderUniformExpansion.tendsto_posNormalization hμ)
  have hRne : (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ : ℝ) ≠ 0 := by
    have := CylinderLiouvilleGreen.normalizer_pos hμ; positivity
  have := hT.div hR (by exact_mod_cast hRne)
  rw [show (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) =
    1 / ((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ : ℝ) : ℂ) by push_cast; field_simp]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hx : 0 < μ*t*Real.sqrt 2 := by positivity
  have hcp : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) = (((μ*t*Real.sqrt 2)^(1/2+μ^2/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; congr 1; simp only [a]; push_cast; ring
  have hp : 0 < (μ*t*Real.sqrt 2)^(1/2+μ^2/2) := Real.rpow_pos_of_pos hx _
  have hA : 0 < CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar
      t)) :=
    mul_pos (CylinderUniformExpansion.posAmplitude_pos t) (Real.exp_pos _)
  have hden : ((Real.exp ((μ*t*Real.sqrt 2)^2/4) * (μ*t*Real.sqrt 2)^(1/2+μ^2/2) *
      CylinderUniformExpansion.posAmplitude t *
      Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) = cexp (((μ*t*Real.sqrt 2 : ℝ) :
          ℂ)^2/4) *
      ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) *
      ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ)
          : ℂ) := by
    rw [hcp]; push_cast; ring
  have hp' : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) ≠ 0 := by rw [hcp]; exact_mod_cast hp.ne'
  have hA' : ((CylinderUniformExpansion.posAmplitude t *
      Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hA.ne'
  have he : cexp (((μ*t*Real.sqrt 2 : ℝ) : ℂ)^2/4) ≠ 0 := Complex.exp_ne_zero _
  simp only [Function.comp, Pi.div_apply]
  rw [hden, mul_div_mul_left _ _ (mul_ne_zero he hp')]
  push_cast; ring

/-- `ξ̄` is odd. -/
lemma CylinderUniformExpansion.xiBar_neg (s : ℝ) : parabolicCylinderXiBar (-s) =
    -parabolicCylinderXiBar s := by
  have hy : 0 < s^2+1 := by positivity
  set r := Real.sqrt (s^2+1) with hr
  have hr2 : r^2 = s^2+1 := Real.sq_sqrt hy.le
  have h1 : |s| < r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hp : 0 < s + r := by linarith [neg_abs_le s]
  have hm : 0 < -s + r := by linarith [le_abs_self s]
  have e : -s + r = (s + r)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by nlinarith [hr2])
  unfold parabolicCylinderXiBar
  rw [neg_sq, ← hr, e, Real.log_inv]; ring

/-- `A` is even. -/
lemma CylinderUniformExpansion.posAmplitude_neg (s : ℝ) : CylinderUniformExpansion.posAmplitude (-s)
    = CylinderUniformExpansion.posAmplitude s := by simp [CylinderUniformExpansion.posAmplitude]

/-- `ξ̄(t) → ∞`. -/
lemma CylinderUniformExpansion.tendsto_xiBar : Tendsto parabolicCylinderXiBar atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop two_ne_zero).atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hy : 0 < s^2+1 := by positivity
  have h1 : s ≤ Real.sqrt (s^2+1) := by
    have := Real.sqrt_le_sqrt (show s^2 ≤ s^2+1 by linarith); rwa [Real.sqrt_sq hs] at this
  have h2 : 0 ≤ Real.log (s + Real.sqrt (s^2+1)) := by
    apply Real.log_nonneg
    have : 1 ≤ Real.sqrt (s^2+1) := by
      have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ s^2+1 by nlinarith); rwa [Real.sqrt_one] at this
    linarith
  unfold parabolicCylinderXiBar
  nlinarith

/-- With `z = μ s √2`, `a = μ²/2`: `e^{-z²/4} z^{1/2-a} A(s) e^{μ²ξ̄(s)} → 1/h(μ)` as `s → ∞`. -/
lemma CylinderUniformExpansion.tendsto_posNormalizationV {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => Real.exp (-((μ*t*Real.sqrt 2)^2/4)) * (μ*t*Real.sqrt 2) ^ (1/2-μ^2/2) *
      CylinderUniformExpansion.posAmplitude t *
          Real.exp (μ^2 * parabolicCylinderXiBar t)) atTop (𝓝 (CylinderLiouvilleGreen.normalizer
              μ)⁻¹) := by
  set p : ℝ := 1/2-μ^2/2
  set C₀ : ℝ := p * Real.log μ + p/2 * Real.log 2
  set r : ℝ → ℝ := fun t => Real.sqrt (t^2+1)
  set E : ℝ → ℝ := fun t => C₀ - 1/4 * Real.log ((t^2+1)/t^2) + μ^2/2 * (1 / (1 + r t / t)) +
    μ^2/2 * Real.log (1 + r t / t)
  have hlim : Tendsto E atTop (𝓝 (C₀ - 1/4 * Real.log 1 + μ^2/2 * (1/(1+1)) +
      μ^2/2 * Real.log (1+1))) := by
    have hq := CylinderUniformExpansion.tendsto_sqrt_div
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (CylinderUniformExpansion.tendsto_sq_div'.log one_ne_zero))).add (tendsto_const_nhds.mul
      (tendsto_const_nhds.div (tendsto_const_nhds.add hq) (by norm_num)))).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.add hq).log (by norm_num)))
  have hval : C₀ - 1/4 * Real.log 1 + μ^2/2 * (1/(1+1)) + μ^2/2 * Real.log (1+1) =
      Real.log (CylinderLiouvilleGreen.normalizer μ)⁻¹ := by
    rw [Real.log_inv, CylinderLiouvilleGreen.normalizer,
        Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow hμ, Real.log_exp]
    simp only [C₀, p]; norm_num; ring
  rw [hval] at hlim
  have := (Real.continuous_exp.tendsto _).comp hlim
  rw [Real.exp_log (inv_pos.2 (CylinderLiouvilleGreen.normalizer_pos hμ))] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht0
  have hy : 0 < t^2+1 := by positivity
  have hr0 : 0 < r t := Real.sqrt_pos.2 hy
  have hr2 : r t ^ 2 = t^2+1 := Real.sq_sqrt hy.le
  have hz : 0 < μ*t*Real.sqrt 2 := by positivity
  simp only [Function.comp, CylinderUniformExpansion.posAmplitude]
  rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  simp only [E, C₀, parabolicCylinderXiBar]
  have e1 : 1 / (1 + r t / t) = t * r t - t^2 := by
    have : r t + t ≠ 0 := by positivity
    field_simp
    nlinarith [hr2]
  have e2 : Real.log (1 + r t / t) = Real.log (t + r t) - Real.log t := by
    rw [show 1 + r t / t = (t + r t)/t by field_simp, Real.log_div (by positivity) ht0.ne']
  have e3 : Real.log ((t^2+1)/t^2) = Real.log (t^2+1) - 2 * Real.log t := by
    rw [Real.log_div hy.ne' (by positivity), Real.log_pow]; push_cast; ring
  obtain ⟨e4, e5⟩ := CylinderLiouvilleGreen.log_mul_mul_sqrt_two hμ ht0
  rw [e1, e2, e3, e4, e5]
  simp only [r]
  ring

/-- `V(μ²/2, μ s √2) / (A(s) e^{μ²ξ̄(s)}) → h(μ)/√(π/2)` as `s → ∞` (from DLMF 12.9.2). -/
lemma CylinderUniformExpansion.tendsto_posV_div {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => parabolicCylinderV (μ^2/2) (μ*t*Real.sqrt 2) /
      ((CylinderUniformExpansion.posAmplitude t * Real.exp (μ^2 * parabolicCylinderXiBar t)) : ℝ))
          atTop
      (𝓝 ((CylinderLiouvilleGreen.normalizer μ / Real.sqrt (π/2) : ℝ) : ℂ)) := by
  set a : ℂ := (μ:ℂ)^2/2
  have hO := parabolicCylinderV_sector_asymptotic a (δ := π/8) (by positivity)
      (by linarith [Real.pi_pos]) 1
  have hz2 : Tendsto (fun z : ℂ => z ^ (-(2*(1:ℕ):ℤ))) (sector (π/4-π/8)) (𝓝 0) :=
    CylinderLiouvilleGreen.tendsto_zpow_neg_two_sector _
  have hE := (hO.trans_tendsto hz2).add_const 1
  simp only [zero_add, Finset.sum_range_one] at hE
  have hE' : Tendsto (fun z : ℂ => (Real.sqrt (π/2):ℂ) * cexp (-z^2/4) * z^(-a+1/2) *
      parabolicCylinderV a z)
      (sector (π/4-π/8)) (𝓝 1) := by
    refine hE.congr fun z => ?_
    simp [parabolicCylinderVTerm, pochhammer_zero]
  have hT := hE'.comp (CylinderLiouvilleGreen.tendsto_sector (α := π/4-π/8)
      (by linarith [Real.pi_pos]) hμ)
  have hR := (Complex.continuous_ofReal.tendsto _).comp
    ((CylinderUniformExpansion.tendsto_posNormalizationV hμ).const_mul (Real.sqrt (π/2)))
  have hs : 0 < Real.sqrt (π/2) := Real.sqrt_pos.2 (by positivity)
  have hRne : (Real.sqrt (π/2) * (CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) ≠ 0 := by
    have := CylinderLiouvilleGreen.normalizer_pos hμ; positivity
  have := hT.div hR (by exact_mod_cast hRne)
  rw [show ((CylinderLiouvilleGreen.normalizer μ / Real.sqrt (π/2) : ℝ) : ℂ) =
    1 / ((Real.sqrt (π/2) * (CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) by
      have := (CylinderLiouvilleGreen.normalizer_pos hμ).ne'
      push_cast; field_simp]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hx : 0 < μ*t*Real.sqrt 2 := by positivity
  have hcp : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(-a+1/2) = (((μ*t*Real.sqrt 2)^(1/2-μ^2/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; congr 1; simp only [a]; push_cast; ring
  have hp : 0 < (μ*t*Real.sqrt 2)^(1/2-μ^2/2) := Real.rpow_pos_of_pos hx _
  have hA : 0 < CylinderUniformExpansion.posAmplitude t * Real.exp (μ^2 * parabolicCylinderXiBar t)
      :=
    mul_pos (CylinderUniformExpansion.posAmplitude_pos t) (Real.exp_pos _)
  have hden : ((Real.sqrt (π/2) * (Real.exp (-((μ*t*Real.sqrt 2)^2/4)) *
      (μ*t*Real.sqrt 2)^(1/2-μ^2/2) * CylinderUniformExpansion.posAmplitude t *
          Real.exp (μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) =
      (Real.sqrt (π/2):ℂ) * cexp (-((μ*t*Real.sqrt 2 : ℝ) : ℂ)^2/4) *
      ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(-a+1/2) *
      ((CylinderUniformExpansion.posAmplitude t * Real.exp (μ^2 * parabolicCylinderXiBar t) : ℝ) :
          ℂ) := by
    rw [hcp]; push_cast; ring_nf
  have hp' : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(-a+1/2) ≠ 0 := by rw [hcp]; exact_mod_cast hp.ne'
  have he : cexp (-((μ*t*Real.sqrt 2 : ℝ) : ℂ)^2/4) ≠ 0 := Complex.exp_ne_zero _
  have hs' : (Real.sqrt (π/2):ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [Function.comp, Pi.div_apply]
  rw [hden, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hs' he) hp')]
  push_cast; ring

/-- **The behaviour of `U(μ²/2, μt√2)` at `-∞`** (from DLMF 12.2.15 and 12.9.1–12.9.2):
`U / (A e^{-μ²ξ̄}) → √(2π) h(μ)/Γ(1/2+μ²/2)` as `t → -∞`. -/
lemma CylinderUniformExpansion.tendsto_posU_div_atBot {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2) /
      ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ)
          : ℂ)) atBot
      (𝓝 (((Real.sqrt (2*π) * CylinderLiouvilleGreen.normalizer μ : ℝ) : ℂ) /
          Gamma (1/2 + (μ:ℂ)^2/2))) := by
  set a : ℂ := (μ:ℂ)^2/2 with ha
  have hU := CylinderUniformExpansion.tendsto_posU_div hμ
  have hV := CylinderUniformExpansion.tendsto_posV_div hμ
  have he : Tendsto (fun s => ((Real.exp (-(2*μ^2 * parabolicCylinderXiBar s)) : ℝ) : ℂ)) atTop (𝓝
      0) := by
    have h1 : Tendsto (fun s => -(2*μ^2 * parabolicCylinderXiBar s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
          (CylinderUniformExpansion.tendsto_xiBar.const_mul_atTop (by positivity))
    have h2 := (Real.tendsto_exp_atBot.comp h1).ofReal
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hsum := ((hU.mul he).const_mul (-Complex.sin (π*a))).add (hV.const_mul (π / Gamma (1/2+a)))
  have hval : -Complex.sin (π*a) *
      ((((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) * 0) +
      π / Gamma (1/2+a) * ((CylinderLiouvilleGreen.normalizer μ / Real.sqrt (π/2) : ℝ) : ℂ) =
      ((Real.sqrt (2*π) * CylinderLiouvilleGreen.normalizer μ : ℝ) : ℂ) /
          Gamma (1/2 + (μ:ℂ)^2/2) := by
    have hs : Real.sqrt (π/2) * Real.sqrt (2*π) = π := by
      rw [← Real.sqrt_mul (by positivity), show π/2*(2*π) = π^2 by ring,
        Real.sqrt_sq Real.pi_pos.le]
    have hs0 : Real.sqrt (π/2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hs' : (Real.sqrt (π/2) : ℂ) * (Real.sqrt (2*π) : ℂ) = (π : ℂ) := by exact_mod_cast hs
    have hs0' : (Real.sqrt (π/2) : ℂ) ≠ 0 := by exact_mod_cast hs0
    rw [mul_zero, mul_zero, zero_add, ← hs', ha]
    push_cast
    field_simp
  rw [hval] at hsum
  have key : Tendsto (fun s : ℝ => parabolicCylinderU a (-((μ*s*Real.sqrt 2 : ℝ) : ℂ)) /
      ((CylinderUniformExpansion.posAmplitude s * Real.exp (μ^2 * parabolicCylinderXiBar s) : ℝ) :
          ℂ)) atTop
      (𝓝 (((Real.sqrt (2*π) * CylinderLiouvilleGreen.normalizer μ : ℝ) : ℂ) /
          Gamma (1/2 + (μ:ℂ)^2/2))) := by
    refine hsum.congr' (Eventually.of_forall fun s => ?_)
    have hA1 : ((CylinderUniformExpansion.posAmplitude s *
        Real.exp (μ^2 * parabolicCylinderXiBar s) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (CylinderUniformExpansion.posAmplitude_pos s) (Real.exp_pos _)).ne'
    have hA2 : ((CylinderUniformExpansion.posAmplitude s *
        Real.exp (-(μ^2 * parabolicCylinderXiBar s)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (CylinderUniformExpansion.posAmplitude_pos s) (Real.exp_pos _)).ne'
    beta_reduce
    rw [parabolicCylinderU_neg_eq]
    have hx : ((μ*s*Real.sqrt 2 : ℝ) : ℂ) = (μ:ℂ) * s * Real.sqrt 2 := by push_cast; ring
    rw [hx]
    have hexp : Real.exp (-(2*μ^2 * parabolicCylinderXiBar s)) =
        Real.exp (-(μ^2 * parabolicCylinderXiBar s)) / Real.exp (μ^2 * parabolicCylinderXiBar s) :=
            by
      rw [← Real.exp_sub]; ring_nf
    rw [hexp]
    have h1 : (Real.exp (μ^2 * parabolicCylinderXiBar s) : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.exp_pos _).ne'
    have h2 : (Real.exp (-(μ^2 * parabolicCylinderXiBar s)) : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.exp_pos _).ne'
    have h3 : (CylinderUniformExpansion.posAmplitude s : ℂ) ≠ 0 := by
        exact_mod_cast (CylinderUniformExpansion.posAmplitude_pos s).ne'
    push_cast
    field_simp
    ring
  refine (key.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  simp only [Function.comp, CylinderUniformExpansion.posAmplitude_neg,
      CylinderUniformExpansion.xiBar_neg]
  have : -(((μ*(-t)*Real.sqrt 2 : ℝ)) : ℂ) = (μ:ℂ) * t * Real.sqrt 2 := by push_cast; ring
  rw [this, ha]
  congr 2
  ring_nf

/-- The limits `c̄_s` of the barred coefficients at `+∞`. -/
@[expose]
noncomputable def CylinderUniformExpansion.barLimitCoeff (s : ℕ) : ℝ :=
    (CylinderUniformExpansion.qPolynomial s).coeff (3*s)

/-- **Whole-line Liouville–Green core for positive parameter**: for `μ ≥ μ₀` and every real `t`,
`U(μ²/2, μt√2) = H₊/L₊ · A e^{-μ²ξ̄}(S + e)` with `|e| ≤ C μ^{-2N}`, and the corresponding
formula for the derivative. -/
lemma CylinderUniformExpansion.pos_core {N : ℕ} (hN : 1 ≤ N) : ∃ C μ₀ : ℝ, 0 ≤ C ∧ 1 ≤
    μ₀ ∧ ∀ μ, μ₀ ≤ μ →
    |CylinderUniformExpansion.truncSeries (fun s _ => CylinderUniformExpansion.barLimitCoeff s) N
        (μ^2) 0 - 1| ≤ 1/2 ∧ ∀ t : ℝ,
      |CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff N (μ^2) t - 1| ≤
          1/2 ∧ ∃ e e' : ℝ,
      |e| ≤ C / (μ^2)^N ∧ |CylinderUniformExpansion.posAmplitude t ^ 2 * e'| ≤ 2 * C / (μ^2)^(N-1) ∧
      parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2) =
          (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) /
        (CylinderUniformExpansion.truncSeries (fun s _ => CylinderUniformExpansion.barLimitCoeff s)
            N (μ^2) 0 : ℂ) *
        ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) *
            (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff N (μ^2) t
                + e) : ℝ) : ℂ) ∧
      (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (μ^2/2) (μ*t*Real.sqrt 2) =
        (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) /
        (CylinderUniformExpansion.truncSeries (fun s _ => CylinderUniformExpansion.barLimitCoeff s)
            N (μ^2) 0 : ℂ) *
        ((Real.exp (-(μ^2 * parabolicCylinderXiBar t)) *
            ((CylinderUniformExpansion.posAmplitudeDeriv t - μ^2 *
            (CylinderUniformExpansion.posAmplitude t)⁻¹) *
          (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff N (μ^2) t + e) +
          CylinderUniformExpansion.posAmplitude t *
              (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv N (μ^2) t
              + e')) : ℝ) : ℂ) := by
  set K : ℕ → ℝ := fun s => ∑ i ∈ Finset.range (3*s+1), |(CylinderUniformExpansion.qPolynomial
    s).coeff i|
  have hK0 : ∀ s, 0 ≤ K s := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨Kd, hKd⟩ := CylinderUniformExpansion.abs_posCoeffDeriv_le N
  have hcPad : Continuous (CylinderUniformExpansion.posCoeffDeriv N) :=
      continuous_iff_continuousAt.2 fun t =>
    (CylinderUniformExpansion.hasDerivAt_posCoeff N
        t).continuousAt |> fun _ =>
                           (CylinderUniformExpansion.hasDerivAt_posCoeffDeriv N t).continuousAt
  set I := Kd * π
  set V0 := 3/4 * π
  set C := I * Real.exp (V0/2) with hCdef
  set KS := ∑ s ∈ Finset.range N, K s
  have hKS : 0 ≤ KS := Finset.sum_nonneg fun s _ => hK0 s
  have hKd0 : 0 ≤ Kd := by
    have := (abs_nonneg _).trans (hKd 0)
    have h1 : 0 < (1 + (0:ℝ)^2)⁻¹ := by norm_num
    nlinarith
  have hC0 : 0 ≤ C := by positivity
  set μ₀ := max 1 (2*(KS+C)+1)
  have hμ₀ : 1 ≤ μ₀ := le_max_left _ _
  have hμ₀C : 2*((∑ s ∈ Finset.range N, K s) + C) ≤ μ₀^2 := by
    have := le_max_right 1 (2*(KS+C)+1); nlinarith
  refine ⟨C, μ₀, hC0, hμ₀, fun μ hμ => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hcore : ∀ b : ℝ, _ := fun b =>
      CylinderUniformExpansion.core (b := b) (A := CylinderUniformExpansion.posAmplitude)
      (A1 := CylinderUniformExpansion.posAmplitudeDeriv)
    (A2 := CylinderUniformExpansion.posAmplitudeDeriv2) (ξ := parabolicCylinderXiBar)
        (fun t _ => CylinderUniformExpansion.posAmplitude_pos t)
    (fun t _ => CylinderUniformExpansion.hasDerivAt_posAmplitude t)
        (fun t _ => CylinderUniformExpansion.hasDerivAt_posAmplitudeDeriv t)
    (continuous_iff_continuousAt.2 fun t =>
        (CylinderUniformExpansion.hasDerivAt_posAmplitudeDeriv t).continuousAt |>
      fun _ => by
        unfold CylinderUniformExpansion.posAmplitudeDeriv2
        exact (Continuous.mul (by fun_prop)
          (Continuous.rpow_const (by fun_prop) fun t =>
              Or.inl (by positivity))).continuousAt).continuousOn
    (fun t _ => by rw [CylinderUniformExpansion.posAmplitude_sq_recip];
                   exact CylinderUniformExpansion.hasDerivAt_xiBar t)
    (fun c _ => (CylinderUniformExpansion.integrable_of_le CylinderUniformExpansion.continuous_V
        CylinderUniformExpansion.abs_V_le).integrableOn)
    (fun t _ => CylinderUniformExpansion.tail_le CylinderUniformExpansion.continuous_V
        CylinderUniformExpansion.abs_V_le t)
    CylinderUniformExpansion.tendsto_posAmplitude hN (a := CylinderUniformExpansion.posCoeff)
        (ad := CylinderUniformExpansion.posCoeffDeriv)
        (ad2 := CylinderUniformExpansion.posCoeffDeriv2)
    (l := CylinderUniformExpansion.barLimitCoeff)
    (fun s _ t _ => CylinderUniformExpansion.hasDerivAt_posCoeff s t)
    (fun s _ t _ => CylinderUniformExpansion.hasDerivAt_posCoeffDeriv s t)
    (fun s _ => (CylinderUniformExpansion.continuous_posCoeffDeriv2 s).continuousOn)
    (fun t => by simp [CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.qPolynomial,
                   CylinderUniformExpansion.barPoly, parabolicCylinderOlverU,
                       parabolicCylinderOlverPair])
    (fun t _ => by simp [CylinderUniformExpansion.posCoeffDeriv,
      CylinderUniformExpansion.rPolynomial,
                     CylinderUniformExpansion.barPoly, parabolicCylinderOlverPair])
    (fun s _ t _ => CylinderUniformExpansion.P_recursion s t)
    (fun c _ => (CylinderUniformExpansion.integrable_of_le hcPad hKd).integrableOn)
    (fun t _ => CylinderUniformExpansion.tail_le hcPad hKd t) (K := K)
    (fun s _ t _ => CylinderUniformExpansion.abs_posCoeff_le s t)
    (fun s _ => CylinderUniformExpansion.tendsto_posCoeff s)
    (U := fun μ t => parabolicCylinderU (μ^2/2) (μ*t*Real.sqrt 2))
    (U' := fun μ t => (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (μ^2/2) (μ*t*Real.sqrt 2))
    (H := fun μ => (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ))
        (fun μ t _ => CylinderUniformExpansion.hasDerivAt_posU μ t)
    (fun μ t _ => (CylinderUniformExpansion.hasDerivAt_posU' μ t).congr_deriv
        (by rw [CylinderUniformExpansion.posAmplitude_pow_four_recip]))
    (fun μ hμ => CylinderUniformExpansion.tendsto_posU_div (by linarith)) le_rfl hμ₀ hμ₀C
  refine ⟨((hcore 0) μ hμ).1, fun t => ?_⟩
  obtain ⟨-, ε, ε', hε⟩ := (hcore (t-1)) μ hμ
  obtain ⟨h1, h2, h3, h4⟩ := hε t (by linarith)
  refine ⟨?_, ε t, ε' t, h1, h2, h3, h4⟩
  have hu1 : 1 ≤ μ^2 := by nlinarith
  have hser := CylinderUniformExpansion.abs_sum_sub_one_le hN
      (f := fun s => CylinderUniformExpansion.posCoeff s t)
    (by simp [CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.qPolynomial,
          CylinderUniformExpansion.barPoly, parabolicCylinderOlverU, parabolicCylinderOlverPair])
    (fun s _ => CylinderUniformExpansion.abs_posCoeff_le s t) hu1
  refine hser.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : μ₀^2 ≤ μ^2 := by nlinarith
  nlinarith

end DLMF.Confluent
end
