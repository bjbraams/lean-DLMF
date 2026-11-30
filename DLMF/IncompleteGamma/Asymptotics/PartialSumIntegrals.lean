/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Asymptotics.LargeArgument
public import DLMF.Elementary.LogExpIntegrals
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Calculus.InverseSeries
import DLMFMathlib.Analysis.Asymptotics.LaplaceSaddle
import ToMathlib.Analysis.Integral.Laplace
import DLMF.IncompleteGamma.SpecialValues
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
import DLMFMathlib.Analysis.Asymptotics.Watson
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Integral forms of the exponential partial sums

The even integrand and its Laplace limit for the exponential partial sums.

## Main definitions

* `expPartialSumRemainderS`: the remainder `S_n` of the exponential partial sum, DLMF 8.11.15.

## Main results

* `expPartialSum_poisson_limit`: the limit of `e_n(nx)/e^{nx}`, DLMF 8.11.13.
* `expPartialSumRemainderS_identity`: DLMF 8.11.14.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Confluent.IncompleteGammaAsymptotics

namespace DLMF.Confluent

open DLMF.Statistical

namespace IncompleteGammaAsymptotics

/-- The identity 8.11.14 with `S_n` unfolded. -/
theorem exp_identity (n : ℕ) (x : ℝ) :
    exp (n*x : ℂ)=Elementary.expPartialSum n (n*x)+(n*x : ℂ)^n/n.factorial*
      (lowerIncompleteGamma (n+1) (n*x)/((n*x : ℂ)^n*exp (-n*x : ℂ))) := by
  rw [show (-n*x : ℂ) = -(n*x : ℂ) by ring]
  set z : ℂ := (n*x : ℂ)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  by_cases hz : z = 0
  · have h0 : lowerIncompleteGamma (n+1) z = 0 := by
      rw [lowerIncompleteGamma_eq_regularized (natCast_add_one_ne_neg_nat n), hz,
        zero_cpow (by exact_mod_cast n.succ_ne_zero), mul_zero, zero_mul]
    rw [h0, zero_div, mul_zero, add_zero, hz, Complex.exp_zero, Elementary.expPartialSum,
      Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · rw [lowerIncompleteGamma_nat_succ_expPartialSum n hz, Complex.exp_neg]
    have he : exp z ≠ 0 := Complex.exp_ne_zero z
    have hzn : z^n ≠ 0 := pow_ne_zero _ hz
    field_simp
    ring

/-- `q(u) = -(log(1-u)+u)/u²`, extended by `1/2` at `0`. -/
@[expose]
noncomputable def logQuotient (u : ℝ) : ℝ := if u = 0 then 1/2 else -(Real.log (1-u) + u)/u^2

/-- `|q(u) - 1/2| ≤ 2u` on `[0, 1/8]`. -/
theorem logQuotient_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/8) : |logQuotient u -
    1/2| ≤ 2*u := by
  unfold logQuotient
  split_ifs with h
  · simp [h]
  have hu' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h)
  have habs : |u| < 1 := by rw [abs_of_pos hu']; linarith
  have hl := Real.abs_log_sub_add_sum_range_le habs 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos hu'] at hl
  norm_num at hl
  have h1 : u^3/(1-u) ≤ 2*u^3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hu' 3]
  have heq : -(Real.log (1-u) + u)/u^2 - 1/2 = -((u + u^2/2 + Real.log (1-u))/u^2) := by
    field_simp; ring
  rw [heq, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < u^2), div_le_iff₀ (by positivity)]
  nlinarith

/-- The even integrand `(1-|t|)^k e^{k|t|}`. -/
@[expose]
noncomputable def evenIntegrand (k : ℕ) (t : ℝ) : ℝ := (1-|t|)^k * Real.exp (k*|t|)

/-- The Gaussian form `e^{-k t² q(|t|)} = (1-|t|)^k e^{k|t|}`. -/
theorem exp_logQuotient_eq (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    exp (-((k:ℝ):ℂ) * (t:ℂ)^2 * ((logQuotient |t| : ℝ) : ℂ)) = (evenIntegrand k t : ℂ) := by
  unfold evenIntegrand logQuotient
  split_ifs with h
  · have : t = 0 := abs_eq_zero.mp h
    subst this; simp
  · have hpos : 0 < 1 - |t| := by linarith
    have hr : t^2 * (-(Real.log (1-|t|) + |t|)/|t|^2) = -(Real.log (1-|t|) + |t|) := by
      have : |t|^2 ≠ 0 := by positivity
      rw [← sq_abs t]; field_simp
    have ht2 : -((k:ℝ):ℂ) * (t:ℂ)^2 * ((-(Real.log (1-|t|) + |t|)/|t|^2 : ℝ) : ℂ) =
        ((k * Real.log (1-|t|) + k*|t| : ℝ) : ℂ) := by
      rw [mul_assoc, show (t:ℂ)^2 = ((t^2:ℝ):ℂ) by push_cast; ring, ← ofReal_mul, hr]
      push_cast; ring
    rw [ht2, ← ofReal_exp]
    congr 1
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos]

/-- Laplace's method at the endpoint maximum: `√k ∫_{-1/8}^{1/8} E_k → √(2π)`. -/
theorem tendsto_sqrt_mul_integral_evenIntegrand :
    Tendsto (fun k : ℕ => Real.sqrt k * ∫ t in Icc (-(1/8:ℝ)) (1/8), evenIntegrand k t) atTop
      (𝓝 (Real.sqrt (2*π))) := by
  have hqm : Measurable logQuotient := by
    unfold logQuotient
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have H := (Complex.tendstoUniformlyOn_sqrt_mul_integral_laplace_Icc (S := (univ : Set Unit))
    (A := fun _ _ => (1:ℂ)) (q := fun _ t => ((logQuotient |t| : ℝ) : ℂ)) (c := 1/4)
        (L := 0) (M := 1)
    (B := 2) (δ := 1/8) (by norm_num) (by norm_num) (fun _ _ => measurable_const)
    (fun _ _ => (Complex.measurable_ofReal.comp (hqm.comp continuous_abs.measurable)))
    (fun _ _ t ht => ?_) (fun _ _ => by simp) (fun _ _ t _ => by simp)
    (fun _ _ t ht => ?_)).tendsto_at (mem_univ ())
  rotate_left
  · have h := logQuotient_sub_half (abs_nonneg t) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    simp only [ofReal_re]
    have := (abs_le.mp h).1
    have : |t| ≤ 1/8 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    linarith
  · have h := logQuotient_sub_half (abs_nonneg t) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [abs_zero, show logQuotient 0 = 1/2 by simp [logQuotient], ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact h
  have hq0 : logQuotient |0| = 1/2 := by simp [logQuotient]
  simp only [hq0, one_mul] at H
  have hC : ((Real.pi : ℂ) / ((1/2 : ℝ) : ℂ)) ^ (1/2 : ℂ) = (Real.sqrt (2*π) : ℂ) := by
    rw [show ((Real.pi : ℂ) / ((1/2 : ℝ) : ℂ)) = ((2*π : ℝ) : ℂ) by push_cast; ring,
      show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow]
  rw [hC] at H
  have H2 := H.comp tendsto_natCast_atTop_atTop
  have hE : ∀ k : ℕ, ((Real.sqrt k * ∫ t in Icc (-(1/8:ℝ)) (1/8), evenIntegrand k t : ℝ) : ℂ) =
      (Real.sqrt k : ℂ) * ∫ t in Icc (-(1/8:ℝ)) (1/8),
        exp (-((k:ℝ):ℂ) * (t:ℂ)^2 * ((logQuotient |t| : ℝ) : ℂ)) := by
    intro k
    rw [ofReal_mul, ← integral_complex_ofReal]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [exp_logQuotient_eq k (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])]
  have H3 : Tendsto (fun k : ℕ =>
      ((Real.sqrt k * ∫ t in Icc (-(1/8:ℝ)) (1/8), evenIntegrand k t : ℝ) : ℂ))
      atTop (𝓝 (Real.sqrt (2*π) : ℂ)) := by
    simp only [hE]; exact H2
  have H4 := (Complex.continuous_re.tendsto _).comp H3
  simp only [Function.comp_def, ofReal_re] at H4
  exact H4

/-- Folding the even integrand: `∫_{-1/8}^{1/8} E_{m+1} = 2 ∫_{7/8}^1 s^{m+1} e^{(m+1)(1-s)} ds`. -/
theorem integral_evenIntegrand_eq (m : ℕ) :
    ∫ t in Icc (-(1/8:ℝ)) (1/8), evenIntegrand (m+1) t = 2 * ∫ s in (7/8:ℝ)..1,
        laplaceIntegrand m 1 s := by
  have hc : Continuous (evenIntegrand (m+1)) := by unfold evenIntegrand; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (-(1/8:ℝ))..0, evenIntegrand (m+1) t = ∫ t in (0:ℝ)..(1/8),
      evenIntegrand (m+1) t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1/8) (evenIntegrand (m+1))
    rw [neg_zero] at this
    rw [← this]
    congr 1; funext t; simp [evenIntegrand]
  have h2 : ∫ t in (0:ℝ)..(1/8), evenIntegrand (m+1) t = ∫ s in (7/8:ℝ)..1,
      laplaceIntegrand m 1 s := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/8) (laplaceIntegrand m 1) 1
    rw [show (1:ℝ) - 1/8 = 7/8 by norm_num, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [evenIntegrand, laplaceIntegrand, abs_of_nonneg ht.1]
    push_cast
    ring_nf
  rw [h1, h2]; ring

/-- `s^n e^{n(1-s)} ≤ e^{-n(1-s)²/2}` on `[0,1]`. -/
theorem laplaceIntegrand_one_le (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    laplaceIntegrand m 1 s ≤ Real.exp (-((m+1)*(1-s)^2/2)) := by
  rcases hs0.eq_or_lt with h | h
  · subst h; simp [laplaceIntegrand]; positivity
  have hu : |1-s| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one hu
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by
    have : 0 ≤ 1-s := by linarith
    positivity) hS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_sub_cancel] at hle
  norm_num at hle
  unfold laplaceIntegrand
  rw [← Real.exp_log (pow_pos h (m+1)), ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  push_cast
  nlinarith [show (0:ℝ) ≤ (m:ℝ)+1 by positivity]

/-- The tail `√n ∫₀^{7/8} s^n e^{n(1-s)} ds → 0`. -/
theorem tendsto_tail :
    Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)+1) * ∫ s in (0:ℝ)..(7/8), laplaceIntegrand m 1 s)
        atTop (𝓝 0) := by
  have hb : ∀ m : ℕ, ∫ s in (0:ℝ)..(7/8), laplaceIntegrand m 1 s ≤ 7/8 *
      Real.exp (-(((m:ℝ)+1)/128)) := by
    intro m
    have := intervalIntegral.integral_mono_on (g := fun _ => Real.exp (-(((m:ℝ)+1)/128)))
      (by norm_num : (0:ℝ) ≤ 7/8)
      ((by unfold laplaceIntegrand;
           fun_prop : Continuous (laplaceIntegrand m 1)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) (fun s hs => by
        refine (laplaceIntegrand_one_le m hs.1 (by linarith [hs.2])).trans ?_
        rw [Real.exp_le_exp]
        have : 1/64 ≤ (1-s)^2 := by nlinarith [hs.2]
        nlinarith [show (0:ℝ) ≤ (m:ℝ)+1 by positivity])
    simpa using this
  have hnn : ∀ m : ℕ, 0 ≤ ∫ s in (0:ℝ)..(7/8), laplaceIntegrand m 1 s := fun m =>
    intervalIntegral.integral_nonneg (by norm_num) fun s hs => laplaceIntegrand_nonneg m 1 hs.1
  have hlim : Tendsto (fun m : ℕ => 7/8 * 128 * ((((m:ℝ)+1)/128)^1 * Real.exp (-(((m:ℝ)+1)/128))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m:ℝ)+1)/128) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).const_mul (7/8*128)
    simpa using this
  refine squeeze_zero (fun m => mul_nonneg (Real.sqrt_nonneg _) (hnn m)) (fun m => ?_) hlim
  have hm : (1:ℝ) ≤ (m:ℝ)+1 := by simp
  have hs : Real.sqrt ((m:ℝ)+1) ≤ (m:ℝ)+1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  calc Real.sqrt ((m:ℝ)+1) * ∫ s in (0:ℝ)..(7/8), laplaceIntegrand m 1 s
      ≤ ((m:ℝ)+1) * (7/8 * Real.exp (-(((m:ℝ)+1)/128))) :=
        mul_le_mul hs (hb m) (hnn m) (by positivity)
    _ = 7/8 * 128 * ((((m:ℝ)+1)/128)^1 * Real.exp (-(((m:ℝ)+1)/128))) := by ring

/-- `√n ∫₀¹ s^n e^{n(1-s)} ds → √(π/2)`, written as `√(2π)/2`. -/
theorem tendsto_sqrt_J :
    Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)+1) * ∫ s in (0:ℝ)..1, laplaceIntegrand m 1 s) atTop
      (𝓝 (Real.sqrt (2*π)/2)) := by
  have hE := (tendsto_sqrt_mul_integral_evenIntegrand.comp (tendsto_add_atTop_nat 1)).div_const 2
  have hc : Continuous (laplaceIntegrand 0 1) := by unfold laplaceIntegrand; fun_prop
  have H := tendsto_tail.add hE
  rw [zero_add] at H
  refine H.congr fun m => ?_
  have hcF : Continuous (laplaceIntegrand m 1) := by unfold laplaceIntegrand; fun_prop
  have hsplit : ∫ s in (0:ℝ)..1, laplaceIntegrand m 1 s =
      (∫ s in (0:ℝ)..(7/8), laplaceIntegrand m 1 s) + ∫ s in (7/8:ℝ)..1, laplaceIntegrand m 1 s :=
    (intervalIntegral.integral_add_adjacent_intervals (hcF.intervalIntegrable _ _)
      (hcF.intervalIntegrable _ _)).symm
  simp only [Function.comp_apply, integral_evenIntegrand_eq]
  rw [hsplit]
  push_cast
  ring

/-- `e_n(nx)/e^{nx} = 1 - (nx)^n/n! · S_n(x)/e^{nx}` with the integral form of `S_n`. -/
theorem ratio_eq (m : ℕ) (x : ℝ) :
    Elementary.expPartialSum (m+1) (((m+1:ℕ):ℂ)*x)/exp (((m+1:ℕ):ℂ)*x) =
      ((1 - ((m+1)*x)^(m+1)/((m+1).factorial) * ((m+1)*x*∫ s in (0:ℝ)..1, laplaceIntegrand m x s) /
        Real.exp ((m+1)*x) : ℝ) : ℂ) := by
  have hI := exp_identity (m+1) x
  rw [lowerIncompleteGamma_ratio_eq] at hI
  have he : exp (((m+1:ℕ):ℂ)*x) ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff he]
  push_cast at hI ⊢
  have he' : exp (((m:ℂ)+1)*x) ≠ 0 := Complex.exp_ne_zero _
  rw [sub_mul, one_mul, div_mul_cancel₀ _ he']
  linear_combination -hI

/-- `x e^{1-x} < 1` for `x ≠ 1`. -/
theorem mul_exp_lt_one {x : ℝ} (hx1 : x ≠ 1) : x * Real.exp (1-x) < 1 := by
  have h := Real.add_one_lt_exp (sub_ne_zero.mpr hx1)
  have he : Real.exp (x-1) * Real.exp (1-x) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (1-x)
  nlinarith

/-- `(nx)^n/(n! e^{nx}) ≤ (x e^{1-x})^n` for `x ≥ 0`. -/
theorem pow_div_factorial_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) :
    ((n:ℝ)*x)^n/n.factorial/Real.exp (n*x) ≤ (x*Real.exp (1-x))^n := by
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (n.cast_nonneg) n
  rw [div_le_iff₀ (Real.exp_pos _), mul_pow, mul_pow, ← Real.exp_nat_mul]
  have he : Real.exp (n*(1-x)) * Real.exp (n*x) = Real.exp n := by rw [← Real.exp_add]; ring_nf
  calc (n:ℝ)^n * x^n / n.factorial = x^n * ((n:ℝ)^n/n.factorial) := by ring
    _ ≤ x^n * Real.exp n := by gcongr
    _ = x^n * Real.exp (n*(1-x)) * Real.exp (n*x) := by rw [mul_assoc, he]

/-- 8.11.13 for `0 ≤ x < 1`. -/
theorem poisson_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun m : ℕ => ((m+1)*x)^(m+1)/((m+1).factorial) *
        ((m+1)*x*∫ s in (0:ℝ)..1, laplaceIntegrand m x s) /
        Real.exp ((m+1)*x)) atTop (𝓝 0) := by
  set r := x*Real.exp (1-x)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := mul_exp_lt_one hx1.ne
  have hlim : Tendsto (fun m : ℕ => r^(m+1) * (x/(1-x))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).mul_const
      (x/(1-x))
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hlim
  · have := intervalIntegral.integral_nonneg (μ := volume) (zero_le_one' ℝ) fun s hs =>
        laplaceIntegrand_nonneg m x hs.1
    positivity
  · have hJ := integral_laplaceIntegrand_le m hx1
    have hJ0 := intervalIntegral.integral_nonneg (μ := volume) (zero_le_one' ℝ) fun s hs =>
        laplaceIntegrand_nonneg m x hs.1
    have hP := pow_div_factorial_le (m+1) hx0
    push_cast at hP
    have h1 : (m+1)*x*∫ s in (0:ℝ)..1, laplaceIntegrand m x s ≤ x/(1-x) := by
      have hm : (0:ℝ) < m+1 := by positivity
      have hx' : 0 < 1-x := by linarith
      calc (m+1)*x*∫ s in (0:ℝ)..1, laplaceIntegrand m x s ≤ (m+1)*x*(1/((m+1)*(1-x))) := by gcongr
        _ = x/(1-x) := by field_simp
    rw [mul_div_right_comm]
    exact mul_le_mul hP h1 (by positivity) (by positivity)

/-- 8.11.13 at `x = 1`. -/
theorem poisson_one :
    Tendsto (fun m : ℕ => ((m+1)*1)^(m+1)/((m+1).factorial) *
        ((m+1)*1*∫ s in (0:ℝ)..1, laplaceIntegrand m 1 s) /
        Real.exp ((m+1)*1)) atTop (𝓝 (1/2)) := by
  have hst := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).inv₀
    (by positivity : Real.sqrt π ≠ 0)
  have H := (hst.mul tendsto_sqrt_J).div_const (Real.sqrt 2)
  have hval : (Real.sqrt π)⁻¹ * (Real.sqrt (2*π)/2) / Real.sqrt 2 = 1/2 := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt π ≠ 0 := by positivity
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  rw [hval] at H
  refine H.congr fun m => ?_
  simp only [Function.comp_apply, Stirling.stirlingSeq]
  push_cast
  have hm : (0:ℝ) < m+1 := by positivity
  have hs : Real.sqrt ((m:ℝ)+1) * Real.sqrt ((m:ℝ)+1) = (m:ℝ)+1 := Real.mul_self_sqrt hm.le
  rw [Real.sqrt_mul (by norm_num), div_pow, ← Real.exp_nat_mul]
  have hf : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  have : Real.sqrt 2 ≠ 0 := by positivity
  have : Real.sqrt ((m:ℝ)+1) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [Real.sq_sqrt hm.le]

/-- Exponential-series terms increase up to index `n` when `n ≤ y`. -/
theorem term_le {k : ℕ} {y : ℝ} : ∀ n, k ≤ n → (n:ℝ) ≤ y →
    y^k/k.factorial ≤ y^n/n.factorial := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hkn ih =>
    intro hy
    have hy' : (n:ℝ) ≤ y := by push_cast at hy; linarith
    refine (ih hy').trans ?_
    have hn : (0:ℝ) < n+1 := by positivity
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg n) hy'
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hy
    have : 0 ≤ y^n * (n.factorial : ℝ) := by positivity
    nlinarith

/-- 8.11.13 for `x > 1`. -/
theorem poisson_gt {x : ℝ} (hx : 1 < x) :
    Tendsto (fun m : ℕ => Elementary.expPartialSum (m+1) (((m+1:ℕ):ℂ)*x)/exp (((m+1:ℕ):ℂ)*x))
        atTop (𝓝 0) := by
  set r := x*Real.exp (1-x)
  have hr0 : 0 ≤ r := by have : 0 ≤ x := by linarith
                         positivity
  have hr1 : r < 1 := mul_exp_lt_one hx.ne'
  have heq : ∀ m : ℕ, Elementary.expPartialSum (m+1) (((m+1:ℕ):ℂ)*x)/exp (((m+1:ℕ):ℂ)*x) =
      (((∑ k ∈ Finset.range (m+1+1), ((m+1:ℕ)*x)^k/k.factorial)/Real.exp ((m+1:ℕ)*x) : ℝ) : ℂ) := by
    intro m; simp only [Elementary.expPartialSum]; push_cast; rfl
  simp only [heq]
  rw [show (0:ℂ) = ((0:ℝ):ℂ) by simp]
  refine (continuous_ofReal.tendsto _).comp ?_
  have hlim : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)*r^(m+1) + r^(m+1)) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h1.add h2
  refine squeeze_zero (fun m => by positivity) (fun m => ?_) hlim
  set n := m+1
  have hy : (n:ℝ) ≤ n*x := by nlinarith [show (0:ℝ) ≤ n by positivity]
  have hsum : ∑ k ∈ Finset.range (n+1), ((n:ℝ)*x)^k/k.factorial ≤ (n+1) *
      (((n:ℝ)*x)^n/n.factorial) := by
    have := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun k => ((n:ℝ)*x)^k/k.factorial)
      (((n:ℝ)*x)^n/n.factorial) (fun k hk => term_le n
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hy)
    simpa using this
  have hP := pow_div_factorial_le n (by linarith : 0 ≤ x)
  calc (∑ k ∈ Finset.range (n+1), ((n:ℝ)*x)^k/k.factorial)/Real.exp (n*x)
      ≤ (n+1) * (((n:ℝ)*x)^n/n.factorial) / Real.exp (n*x) := by gcongr
    _ = (n+1) * (((n:ℝ)*x)^n/n.factorial/Real.exp (n*x)) := by ring
    _ ≤ (n+1) * r^n := by gcongr
    _ = (n:ℝ)*r^n + r^n := by ring

end IncompleteGammaAsymptotics

/-- The map `(fun n : ℕ => Elementary.expPartialSum n (n*x)/exp (n*x : ℂ))` tends to
`(𝓝 (if 1 < x then 0 else if x=1 then 1/2 else 1))` along `atTop`. -/
@[dlmf 8.11.E13]
theorem expPartialSum_poisson_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => Elementary.expPartialSum n (n*x)/exp (n*x : ℂ)) atTop
        (𝓝 (if 1 < x then 0 else if x=1 then 1/2 else 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  split_ifs with h1 h2
  · exact poisson_gt h1
  · subst h2
    simp only [ratio_eq]
    have := (continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds (x := (1:ℝ)) |>.sub poisson_one)
    rw [show (1/2:ℂ) = ((1 - 1/2 : ℝ) : ℂ) by push_cast; norm_num]
    exact this
  · have hx1 : x < 1 := by
      rcases lt_trichotomy x 1 with h | h | h
      · exact h
      · exact absurd h h2
      · exact absurd h h1
    simp only [ratio_eq]
    have := (continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds (x := (1:ℝ)) |>.sub (poisson_lt hx hx1))
    rw [show (1:ℂ) = ((1 - 0 : ℝ) : ℂ) by push_cast; norm_num]
    exact this

/-- The exponential partial-sum remainder S_n. -/
@[expose,
  dlmf 8.11.E15]
def expPartialSumRemainderS (n : ℕ) (x : ℝ) : ℂ :=
  lowerIncompleteGamma (n+1) (n*x)/((n*x : ℂ)^n*exp (-n*x : ℂ))

/-- Identity under the stated parameter and domain assumptions:
`exp (n*x : ℂ)=Elementary.expPartialSum n (n*x)+(n*x : ℂ)^n/n.factorial*expPartialSumRemainderS n
x`. -/
@[dlmf 8.11.E14]
theorem expPartialSumRemainderS_identity (n : ℕ) (x : ℝ) :
    exp (n*x : ℂ)=Elementary.expPartialSum n
        (n*x)+(n*x : ℂ)^n/n.factorial*expPartialSumRemainderS n x := by
  rw [expPartialSumRemainderS]
  exact exp_identity n x

namespace IncompleteGammaAsymptotics

/-- `S_n(x) = n x ∫₀¹ s^n e^{n x (1-s)} ds`. -/
theorem expPartialSumRemainderS_eq (m : ℕ) (x : ℝ) :
    expPartialSumRemainderS (m+1) x =
        (((m+1)*x * ∫ s in (0:ℝ)..1, laplaceIntegrand m x s : ℝ) : ℂ) := by
  unfold expPartialSumRemainderS
  exact lowerIncompleteGamma_ratio_eq m x

/-- The real coefficients `d_k(x) = (-1)^k x h_k(x)/(1-x)` of 8.11.18. -/
@[expose]
noncomputable def remainderCoeff (k : ℕ) (x : ℝ) : ℝ := (-1)^k * (x * ibpRational k x/(1-x))

/-- The exact remainder of 8.11.18. -/
theorem expPartialSumRemainderS_sub_sum (m N : ℕ) {x : ℝ} (hx : x < 1) :
    expPartialSumRemainderS (m+1) x - ∑ k ∈ Finset.range N, (remainderCoeff k x : ℂ)/((m:ℂ)+1)^k =
      (((m+1)*x*((-1)^N/((m:ℝ)+1)^N * ∫ s in (0:ℝ)..1, laplaceIntegrand m x s *
          ibpRational N (x*s)) : ℝ) : ℂ) := by
  rw [expPartialSumRemainderS_eq, ibp_iterate m hx N]
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  have hcast : ∀ k : ℕ, ((m:ℂ)+1)^k = (((m:ℝ)+1)^k : ℝ) := fun k => by push_cast; ring
  simp only [remainderCoeff, hcast, ← ofReal_div, ← ofReal_sum, ← ofReal_sub]
  congr 1
  rw [mul_add, Finset.mul_sum, add_sub_right_comm]
  rw [show ∑ i ∈ Finset.range N, ((m:ℝ)+1)*x*((-1)^i/((m:ℝ)+1)^(i+1)*(ibpRational i x/(1-x))) -
      ∑ k ∈ Finset.range N, (-1)^k*(x*ibpRational k x/(1-x))/((m:ℝ)+1)^k = 0 by
    rw [sub_eq_zero]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; field_simp]
  ring

/-- The remainder bound behind 8.11.18. -/
theorem expPartialSumRemainderS_sub_sum_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ m : ℕ, ∀ x : ℝ, x ≤ 1-δ →
      ‖expPartialSumRemainderS (m+1) x - ∑ k ∈ Finset.range N, (remainderCoeff k x : ℂ)/((m:ℂ)+1)^k‖
        ≤ C * (1/((m:ℝ)+1)^N) := by
  obtain ⟨K, hK0, hK⟩ := ibpRational_bound N hδ
  refine ⟨K * max 1 (1/δ), fun m x hxδ => ?_⟩
  have hx : x < 1 := by linarith
  have hx1 : 0 < 1 - x := by linarith
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [expPartialSumRemainderS_sub_sum m N hx, Complex.norm_real, Real.norm_eq_abs]
  set I := ∫ s in (0:ℝ)..1, laplaceIntegrand m x s * ibpRational N (x*s)
  have hFc : Continuous (laplaceIntegrand m x) := by unfold laplaceIntegrand; fun_prop
  have hI : |I| ≤ K * (1/((m+1)*(1-x))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_laplaceIntegrand_le m hx) hK0)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      ((hFc.const_smul K).intervalIntegrable _ _) ?_
    · exact ((hFc.continuousOn.mul (continuousOn_ibpRational N hx)).abs).intervalIntegrable
    · intro s hs
      have hy : x*s ≤ max 0 (1-δ) := by
        rcases le_or_gt x 0 with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg h hs.1).trans (le_max_left _ _)
        · exact (le_trans (by nlinarith [hs.2]) hxδ).trans (le_max_right _ _)
      rw [abs_mul, abs_of_nonneg (laplaceIntegrand_nonneg m x hs.1), mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK _ hy) (laplaceIntegrand_nonneg m x hs.1)
  have hxr : |x|/(1-x) ≤ max 1 (1/δ) := by
    rw [div_le_iff₀ hx1]
    rcases le_or_gt x 0 with h | h
    · rw [abs_of_nonpos h]; nlinarith [le_max_left 1 (1/δ)]
    · rw [abs_of_pos h]
      have h1 : 1/δ ≤ max 1 (1/δ) := le_max_right _ _
      have h2 : δ ≤ 1-x := by linarith
      have h3 : 1 ≤ (1/δ)*(1-x) := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]; linarith
      nlinarith
  have hpos : 0 < ((m:ℝ)+1)^N := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hm,
      abs_of_pos hpos]
  calc ((m:ℝ)+1)*|x| * (1/((m:ℝ)+1)^N*|I|) ≤ ((m:ℝ)+1)*|x| *
         (1/((m:ℝ)+1)^N*(K*(1/((m+1)*(1-x))))) := by
        gcongr
    _ = K*(|x|/(1-x))*(1/((m:ℝ)+1)^N) := by field_simp
    _ ≤ K*max 1 (1/δ)*(1/((m:ℝ)+1)^N) := by gcongr

/-- The phase `φ(u) = u - log(1+u)`, with `(1+u)^n e^{-nu} = e^{-n φ(u)}`. -/
@[expose]
noncomputable def phi (u : ℝ) : ℝ := u - Real.log (1+u)

/-- The quotient `φ(u)/u²`, extended analytically to `u = 0`. -/
@[expose]
noncomputable def phiQuotient : ℝ → ℝ := dslope (dslope phi 0) 0

/-- `φ` is analytic at `0`. -/
theorem analyticAt_phi : AnalyticAt ℝ phi 0 := by
  unfold phi
  exact analyticAt_id.sub ((analyticAt_const.add analyticAt_id).log (by norm_num))

/-- `Q` is analytic at `0`. -/
theorem analyticAt_phiQuotient : AnalyticAt ℝ phiQuotient 0 :=
  (analyticAt_phi.dslope 0).dslope 0

/-- `φ(u) = u² Q(u)`. -/
theorem phi_eq (u : ℝ) : phi u = u^2 * phiQuotient u := by
  have h := DoubleZeroSqrt.eq_sq_mul_dslope (g := phi) (x₀ := 0) (by simp [phi]) ?_ u
  · simpa [phiQuotient] using h
  · have : HasDerivAt phi (1 - 1/(1+0)) 0 :=
      (hasDerivAt_id 0).sub (((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num))
    rw [this.deriv]; norm_num

/-- `|φ(u) - u²/2| ≤ 2|u|³` for `|u| ≤ 1/2`. -/
theorem phi_sub_le {u : ℝ} (hu : |u| ≤ 1/2) : |phi u - u^2/2| ≤ 2*|u|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have h1 : |phi u - u^2/2| = |(0 + (-u)^(0+1)/((0:ℕ)+1) + (-u)^(1+1)/((1:ℕ)+1))
      + Real.log (1+u)| := by
    rw [← abs_neg]; unfold phi; congr 1; push_cast; ring
  rw [h1]
  refine h.trans ?_
  show |u|^3/(1-|u|) ≤ 2*|u|^3
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ |u|^3 := by positivity
  nlinarith [abs_nonneg u]

/-- `Q(0) = 1/2`. -/
theorem phiQuotient_zero : phiQuotient 0 = 1/2 := by
  have hc : Tendsto (fun u => |phiQuotient u - 1/2|) (𝓝[≠] 0) (𝓝 |phiQuotient 0 - 1/2|) :=
    ((analyticAt_phiQuotient.continuousAt.sub continuousAt_const).abs).tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => 2*|u|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => 2*|u|) (𝓝 0) (𝓝 (2*|0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ u in 𝓝[≠] (0:ℝ), |phiQuotient u - 1/2| ≤ 2*|u| := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ)
      (by norm_num : (0:ℝ) < 1/2))] with u hu hb
    have hu0 : u ≠ 0 := hu
    have hb' : |u| ≤ 1/2 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hb).le
    have h := phi_sub_le hb'
    rw [phi_eq, show u^2 * phiQuotient u - u^2/2 = u^2 * (phiQuotient u - 1/2) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg u), ← sq_abs, show 2*|u|^3 = |u|^2 * (2*|u|) by ring] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have := le_of_tendsto_of_tendsto hc h2 hle
  have h0 : |phiQuotient 0 - 1/2| = 0 := le_antisymm this (abs_nonneg _)
  linarith [abs_eq_zero.1 h0]

/-- The signed square root `u √(2 Q(u))` of `2φ(u)`. -/
@[expose]
noncomputable def sqrtPhi (u : ℝ) : ℝ := (u - 0) * Real.sqrt (2 * phiQuotient u)

/-- The signed square root vanishes at `0`. -/
theorem sqrtPhi_zero : sqrtPhi 0 = 0 := by simp [sqrtPhi]

/-- The signed square root is analytic at `0` with derivative `1`, and `φ = V²/2` near `0`. -/
theorem sqrtPhi_props : AnalyticAt ℝ sqrtPhi 0 ∧ HasDerivAt sqrtPhi 1 0 ∧
    ∀ᶠ x in 𝓝 0, phi x = sqrtPhi x ^ 2 / 2 := by
  have hQ0 : 0 < phiQuotient 0 := by rw [phiQuotient_zero]; norm_num
  have hg : ∀ᶠ x in 𝓝 (0 : ℝ), phi x = (x - 0) ^ 2 * phiQuotient x :=
    Eventually.of_forall fun x => by rw [phi_eq]; ring
  have h1 := DoubleZeroSqrt.analyticAt_signedSqrt analyticAt_phiQuotient hQ0
  have h2 := DoubleZeroSqrt.hasDerivAt_signedSqrt analyticAt_phiQuotient hQ0
  have h3 := DoubleZeroSqrt.eventually_eq_sq_signedSqrt analyticAt_phiQuotient hQ0 hg
  have : Real.sqrt (2 * phiQuotient 0) = 1 := by rw [phiQuotient_zero]; norm_num
  rw [this] at h2
  exact ⟨h1, h2, h3⟩

/-- Taylor coefficients of the inverse of `u ↦ u √(2Q(u))` up to degree `8`. -/
@[expose]
noncomputable def inverseCoeff : ℕ → ℝ
  | 1 => 1 | 2 => 1/3 | 3 => 1/36 | 4 => -1/270 | 5 => 1/4320 | 6 => 1/17010
  | 7 => -139/5443200 | 8 => 1/204120 | _ => 0

/-- The degree-`8` polynomial `P(v) = ∑_{k<9} P_k v^k` divided by `v`. -/
@[expose]
noncomputable def inversePolyDivX (v : ℝ) : ℝ :=
  1 + v/3 + v^2/36 - v^3/270 + v^4/4320 + v^5/17010 - 139*v^6/5443200 + v^7/204120

/-- Formula under the stated hypotheses:
`∑ k ∈ Finset.range 9, inverseCoeff k * v^k = v * inversePolyDivX v`. -/
theorem sum_inverseCoeff (v : ℝ) : ∑ k ∈ Finset.range 9, inverseCoeff k * v^k = v *
    inversePolyDivX v := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, inverseCoeff, inversePolyDivX]
  ring

/-- The residual polynomial of the inverse-series verification. -/
@[expose]
noncomputable def residualPoly (v : ℝ) : ℝ :=
    -v^62/2768104942150133660519356040269823606784000000000 +
    139*v^61/8201792421185581216353647526725403279360000000000 -
    64363*v^60/164035848423711624327072950534508065587200000000000 +
    8414711*v^59/1458096430432992216240648449195627249664000000000000 -
    39398720783*v^58/699886286607836263795511255613901079838720000000000000 +
    800844031091*v^57/2666233472791757195411471449957718399385600000000000000 +
    203207581524653*v^56/319948016735010863449376573994926207926272000000000000000 -
    589903790773392367*v^55/19907876596845120392405653493017630715412480000000000000000 +
    1812135294676417436239*v^54/6370520510990438525569809117765641828931993600000000000000000 -
    61536180983488037268223*v^53/56626848986581675782842747713472371812728832000000000000000000 -
    3200028968192764058201*v^52/530876709249203210464150759813803485744332800000000000000000 +
    311443135429997527330939*v^51/2831342449329083789142137385673618590636441600000000000000000 -
    44454799605418997643991*v^50/75839529892743315780592965687686212249190400000000000000000 -
    559676526517695375461*v^49/674129154602162806938604139446099664437248000000000000000 +
    198376372993988324996513*v^48/5898630102768924560712786220153372063825920000000000000000 -
    128833516499331115639963*v^47/655403344752102728968087357794819118202880000000000000000 -
    3667317918596362552760177*v^46/15729680274050465495234096587075658836869120000000000000000 +
    324230753132416786833013*v^45/32770167237605136448404367889740955910144000000000000000 -
    14952974654565356951124521*v^44/294931505138446228035639311007668603191296000000000000000 -
    13252544188014095919239*v^43/130040346180972763684144317022781571072000000000000000 +
    27771663040102917607741*v^42/10403227694477821094731545361822525685760000000000000 -
    11954991339734226940007*v^41/1083669551508106364034535975189846425600000000000000 -
    36449936144571194043961*v^40/722446367672070909356357316793230950400000000000000 +
    75166882097473144608997*v^39/120407727945345151559392886132205158400000000000000 -
    22315566379032504120787*v^38/16054363726046020207919051484294021120000000000000 -
    120052626821536535467*v^37/7963474070459335420594767601336320000000000000 +
    6103713633575949013303*v^36/47780844422756012523568605608017920000000000000 -
    29626459559588237*v^35/530898271363955694706317840089088000000000 -
    517463897990836994347*v^34/106179654272791138941263568017817600000000000 +
    121286984931364029473*v^33/8848304522732594911771964001484800000000000 +
    17223711251174594586739*v^32/309690658295640821912018740051968000000000000 -
    25997842511592509407*v^31/35112319534653154411793507942400000000000 +
    252464389076981274511*v^30/140449278138612617647174031769600000000000 +
    58750710510092643809*v^29/2926026627887762867649458995200000000000 -
    11171106973961039807*v^28/65022813953061397058876866560000000000 -
    522621430896224857*v^27/602063092157975898693304320000000000 +
    6291240544991059709*v^26/6095888808099505974269706240000000000 -
    181301900023966397*v^25/20158362460646514465177600000000000 -
    17454651767210771*v^24/368610056423250550220390400000000 +
    696576869128085983*v^23/1075112664567814104809472000000000 -
    200522812574221273*v^22/179185444094635684134912000000000 -
    35470128327336733*v^21/597284813648785613783040000000 -
    132577309851169703*v^20/398189875765857075855360000000 -
    510374274227141*v^19/493787048320755302400000000 -
    2858145000327557*v^18/967419523240663449600000000 +
    517628494375877*v^17/131676546218868080640000000 +
    2490219288582629*v^16/65838273109434040320000000 -
    14261288811003299*v^15/10973045518239006720000000 -
    7688700092268269*v^14/438921820729560268800000 - 469646448720269*v^13/4354383142158336000000 -
    1797913715932633*v^12/4354383142158336000000 - 713769681139453*v^11/725730523693056000000 -
    7696763934359*v^10/7679688081408000000 - 16218691291337*v^9/1343945414246400000 -
    408540701317127*v^8/1511938591027200000 - 8497883956229*v^7/3199870033920000 -
    1823729366989*v^6/114281072640000 - 17479190864627*v^5/266655836160000 -
    16977567694037*v^4/88885278720000 - 58412710933*v^3/148142131200 - 15240966109*v^2/27433728000 -
    158347621*v/326592000 - 235145669/1175731200

end IncompleteGammaAsymptotics

end DLMF.Confluent

end
