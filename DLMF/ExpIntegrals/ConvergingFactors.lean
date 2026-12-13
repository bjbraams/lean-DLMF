/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Algebra.Polynomial.DerivativeResolvent
public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.StieltjesExponentialIntegral
import DLMF.Confluent.ExpIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Growing-index converging factors for E1

Olver, *Asymptotics and Special Functions*, Chapter 14, §3,
pp. 523–526. The value is the exact remainder divided
by its nonzero first omitted term; the index-growing uniform expansion is a
separate theorem from the exact differential equation. The exact rotated remainder
integral follows from the Stieltjes representation by positive real rescaling,
with the principal argument factor converted to the modulus.
-/

public noncomputable section
open Complex Polynomial MeasureTheory Set Filter
open scoped Topology Real Interval
namespace DLMF.Confluent.ExponentialConvergingFactor

/-- The first omitted E1 term after n terms. Olver, Chapter 14, §3. -/
@[expose]
def omittedTerm (n : ℕ) (z : ℂ) : ℂ := (-1 : ℂ) ^ n * n.factorial / z ^ (n + 1)

/-- The exact E1 converging factor, intended for z in the principal slit plane.
Olver, Chapter 14, §3, pp. 523–526. -/
@[expose]
def value (n : ℕ) (z : ℂ) : ℂ :=
  (exp z * expIntegralE 1 z - ∑ s ∈ Finset.range n, omittedTerm s z) / omittedTerm n z

/-- The effective polynomial recursion for every growing-index coefficient.
Olver, Chapter 14, §3, pp. 523–526. The parameter q is exp(i*theta). -/
@[expose]
def coefficient (q : ℂ) : ℕ → ℂ[X]
  | 0 => C (q / (1 + q))
  | n + 1 => derivativeResolvent (1 + q)
      ((if n = 0 then C q * X else 0) -
        (1 + C q * X) * coefficient q n + X * (coefficient q n).derivative)

/-- The defining omitted term. -/
theorem omittedTerm_def (n : ℕ) (z : ℂ) :
    omittedTerm n z = (-1 : ℂ) ^ n * n.factorial / z ^ (n + 1) := rfl

/-- The exact quotient defining the E1 converging factor. -/
theorem value_def (n : ℕ) (z : ℂ) : value n z =
    (exp z * expIntegralE 1 z - ∑ s ∈ Finset.range n, omittedTerm s z) / omittedTerm n z :=
  rfl

/-- The constant polynomial coefficient. -/
theorem coefficient_zero (q : ℂ) : coefficient q 0 = C (q / (1 + q)) := rfl

/-- The finite differential-resolvent recursion. -/
theorem coefficient_succ (q : ℂ) (n : ℕ) : coefficient q (n + 1) =
    derivativeResolvent (1 + q) ((if n = 0 then C q * X else 0) -
      (1 + C q * X) * coefficient q n + X * (coefficient q n).derivative) := rfl

/-- The normalized remainder is a scaled generalized exponential integral. -/
theorem value_eq_expIntegralE (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    value n z = z * exp z * expIntegralE (n + 1) z := by
  have hsum : (∑ s ∈ Finset.range n, omittedTerm s z) =
      1 / z * ∑ s ∈ Finset.range n,
        (-1 : ℂ) ^ s * DLMF.Hypergeometric.pochhammer 1 s / z ^ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _hs
    rw [omittedTerm, DLMF.Hypergeometric.pochhammer_nat_one, pow_succ]
    ring
  have h := expIntegralE_exact_remainder 1 hz n
  rw [DLMF.Hypergeometric.pochhammer_nat_one] at h
  have hex : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  rw [value, hsum, h, omittedTerm]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hz, hn]
  linear_combination
    (∑ s ∈ Finset.range n,
      (-1 : ℂ) ^ s * DLMF.Hypergeometric.pochhammer 1 s / z ^ s) * z * z ^ (n * 2) * hex

/-- Represent the converging factor as a Stieltjes integral. -/
private theorem value_eq_stieltjes (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    value n z = z / n.factorial * (∫ t in Ioi (0 : ℝ),
        exp (-t) * (t : ℂ) ^ n / (z + t)) := by
  have hp : 0 < ((n + 1 : ℕ) : ℂ).re := by simp only [natCast_re]; positivity
  have hs := (expIntegralE_eq_stieltjes_integral_slitPlane hp hz).2
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cpow_natCast,
    Gamma_nat_eq_factorial] at hs
  rw [value_eq_expIntegralE n (slitPlane_ne_zero hz), hs]
  have he : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  calc
    _ = exp z * exp (-z) *
        (z / n.factorial * (∫ t in Ioi (0 : ℝ), exp (-t) * (t : ℂ) ^ n / (z + t))) := by ring
    _ = _ := by rw [he, one_mul]


/-- The exact normalized E1 remainder integral. Olver, Chapter 14, §3.
The rotated path is parametrized by its principal argument, so it remains on
one coherent branch over the full slit plane. -/
theorem value_eq_rotated_integral (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    value n z = z ^ (n + 1) * exp (-I * arg z) ^ (n + 1) / n.factorial *
      ∫ t in Ioi (0 : ℝ), exp (-(‖z‖ * t : ℝ)) * (t : ℂ) ^ n /
        (1 + exp (-I * arg z) * t) := by
  have hz0 := slitPlane_ne_zero hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hk : z * exp (-I * arg z) = (‖z‖ : ℂ) := by
    rw [show -I * (arg z : ℂ) = -((arg z : ℂ) * I) by ring, exp_neg]
    calc
      z * (exp ((arg z : ℂ) * I))⁻¹ =
          ((‖z‖ : ℂ) * exp ((arg z : ℂ) * I)) * (exp ((arg z : ℂ) * I))⁻¹ := by
        rw [norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), mul_one]
  rw [← mul_pow, hk]
  rw [value_eq_stieltjes n hz]
  let F : ℝ → ℂ := fun t => exp (-t) * (t : ℂ) ^ n / (z + t)
  have hscale := integral_comp_mul_left_Ioi' F 0 hr
  simp only [mul_zero, Algebra.smul_def] at hscale
  rw [← hscale]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hden : z + (‖z‖ : ℂ) * t = z * (1 + exp (-I * arg z) * t) := by
    linear_combination -t * hk
  dsimp only [F]
  push_cast
  rw [mul_pow, hden, pow_succ]
  field_simp [hz0]
  rfl

/-- The exact first-order equation for every fixed truncation index.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem value_differential_equation (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (1 + (n + 1 : ℂ) / z) * value n z - deriv (value n) z = 1 := by
  have hz0 := slitPlane_ne_zero hz
  have heq : value n =ᶠ[𝓝 z] (fun w => w * exp w * expIntegralE (n + 1) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact value_eq_expIntegralE n (slitPlane_ne_zero hw)
  have hd := (((hasDerivAt_id z).mul (hasDerivAt_exp z)).mul
    (hasDerivAt_expIntegralE (n + 1) hz)).congr_of_eventuallyEq heq
  simp only [add_sub_cancel_right, id_eq, Pi.mul_apply] at hd
  rw [hd.deriv, value_eq_expIntegralE n hz0]
  have hrec := expIntegralE_add_one (n : ℂ) hz0
  have hex : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  field_simp [hz0]
  linear_combination exp z * hrec + hex

/-- The first two coefficient polynomials, with a=1/(1+q).
Olver, Chapter 14, §3, pp. 523–526. -/
theorem first_coefficients {q : ℂ} (hq : 1 + q ≠ 0) :
    coefficient q 0 = C (1 - (1 + q)⁻¹) ∧
      coefficient q 1 = C ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) *
        (X + C (-1 + (1 + q)⁻¹)) := by
  have hzero : coefficient q 0 = C (1 - (1 + q)⁻¹) := by
    rw [coefficient_zero]
    congr 1
    field_simp
    ring
  refine ⟨hzero, ?_⟩
  rw [coefficient_succ]
  symm
  apply (mul_sub_derivative_eq_iff hq _ _).mp
  rw [hzero]
  simp only [ite_true, derivative_C, mul_zero, derivative_mul,
    derivative_add, derivative_X, zero_add, zero_mul, add_zero, mul_one]
  have hlin : (1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) =
      q - q * (1 - (1 + q)⁻¹) := by field_simp; ring
  have hconst : (1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) * (-1 + (1 + q)⁻¹) -
      ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) = -(1 - (1 + q)⁻¹) := by field_simp; ring
  calc
    _ = C ((1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹))) * X +
        C ((1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) * (-1 + (1 + q)⁻¹) -
          ((1 + q)⁻¹ * (1 - (1 + q)⁻¹))) := by
      simp only [C_mul, C_sub]
      ring
    _ = C (q - q * (1 - (1 + q)⁻¹)) * X + C (-(1 - (1 + q)⁻¹)) := by
      rw [hconst, hlin]
    _ = _ := by simp only [C_sub, C_mul, C_neg]; ring

/-- The stated polynomial differential equations uniquely fix the full sequence.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem coefficient_unique {q : ℂ} (hq : 1 + q ≠ 0) {y : ℕ → ℂ[X]}
    (hzero : C (1 + q) * y 0 - (y 0).derivative = C q)
    (hnext : ∀ n : ℕ, C (1 + q) * y (n + 1) - (y (n + 1)).derivative =
      (if n = 0 then C q * X else 0) - (1 + C q * X) * y n + X * (y n).derivative) :
    y = coefficient q := by
  have hc : C (1 + q) * coefficient q 0 - (coefficient q 0).derivative = C q := by
    rw [coefficient_zero, derivative_C, sub_zero, ← C_mul]
    congr 1
    exact mul_div_cancel₀ q hq
  funext n
  induction n with
  | zero =>
      exact ((mul_sub_derivative_eq_iff hq _ _).mp hzero).trans
        ((mul_sub_derivative_eq_iff hq _ _).mp hc).symm
  | succ n ih =>
      rw [coefficient_succ]
      apply (mul_sub_derivative_eq_iff hq _ _).mp
      simpa only [ih] using hnext n

/-- Angular separation from the negative axis bounds one plus the real part of the phase. -/
private theorem abs_one_add_re_exp_I_lower {δ θ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hθ : θ ∈ Icc (-π + δ) (π - δ)) :
    0 < 1 - Real.cos δ ∧ 1 - Real.cos δ ≤ 1 + (exp (I * θ)).re := by
  have hc : Real.cos δ < 1 := by
    have H := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
      (show δ ∈ Icc 0 π from ⟨hδ.le, hδπ.le⟩) hδ
    simpa only [Real.cos_zero] using H
  refine ⟨sub_pos.mpr hc, ?_⟩
  have ha : |θ| ≤ π - δ := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith : π - δ ≤ π) ha
  have hE : (exp (I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, exp_ofReal_mul_I_re]
  rw [Real.cos_pi_sub, Real.cos_abs] at H
  rw [hE]
  linarith

/-- Bound the norm of the sum of a unit phase and a real shift from below. -/
private theorem norm_unit_add_real_ge {q : ℂ} {d r : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hq : ‖q‖ = 1) (hqre : d ≤ 1 + q.re) (hr : 0 ≤ r) :
    d / 2 ≤ ‖q + (r : ℂ)‖ := by
  by_cases hn : r < 1 / 2
  · have H := norm_sub_norm_le q (-(r : ℂ))
    rw [norm_neg, norm_real, Real.norm_of_nonneg hr, hq, sub_neg_eq_add] at H
    linarith
  · have H : ‖q + (r : ℂ)‖ ^ 2 = (r - 1) ^ 2 + 2 * r * (1 + q.re) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_ofReal, Complex.mul_re,
        Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.normSq_eq_norm_sq, hq]
      ring
    have H' : d ≤ ‖q + (r : ℂ)‖ ^ 2 := by
      rw [H]
      have hR : d ≤ 2 * r * (1 + q.re) := by
        calc
          d = 1 * d := (one_mul d).symm
          _ ≤ (2 * r) * (1 + q.re) :=
            mul_le_mul (by linarith) hqre hd.le (by positivity)
      linarith [sq_nonneg (r - 1)]
    by_contra! h
    have hh := mul_self_lt_mul_self (norm_nonneg _) h
    have hm : (d / 2) * (d / 2) ≤ d := by nlinarith
    nlinarith

/-- The scaled argument stays uniformly separated from the negative real ray. -/
private theorem norm_scaled_argument_add_real_ge {q ζ : ℂ} {d n s t : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hq : ‖q‖ = 1) (hqre : d ≤ 1 + q.re)
    (hn : 0 < n) (hs : 0 ≤ s) (hsmall : ‖ζ‖ + s ≤ d * n / 4) (ht : 0 ≤ t) :
    d * n / 4 ≤ ‖((n : ℂ) + ζ + s) * q + t‖ := by
  have H := norm_unit_add_real_ge hd hd₁ hq hqre (div_nonneg ht hn.le)
  have he : (((n : ℂ) + ζ + s) * q + t) - ((ζ + s) * q) =
      (n : ℂ) * (q + ((t / n : ℝ) : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    ring
  have hpert : ‖(ζ + (s : ℂ)) * q‖ ≤ d * n / 4 := by
    rw [norm_mul, hq, mul_one]
    exact (norm_add_le _ _).trans
      (by simpa only [Complex.norm_real, Real.norm_of_nonneg hs] using hsmall)
  have hdist := norm_sub_le (((n : ℂ) + ζ + s) * q + t) ((ζ + s) * q)
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le] at hdist
  have Hn := mul_le_mul_of_nonneg_left H hn.le
  linarith

/-- Uniform separation from the negative ray implies membership in the slit plane. -/
private theorem mem_slitPlane_of_norm_add_real_ge {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ t : ℝ, 0 ≤ t → r ≤ ‖z + (t : ℂ)‖) :
    z ∈ slitPlane := by
  by_contra h
  rw [mem_slitPlane_iff] at h
  have hre : z.re ≤ 0 := le_of_not_gt (fun h' => h (Or.inl h'))
  have him : z.im = 0 := by by_contra hn; exact h (Or.inr hn)
  have he : z + ((-z.re : ℝ) : ℂ) = 0 := by
    apply Complex.ext <;> simp [him]
  have H := hz (-z.re) (neg_nonneg.mpr hre)
  rw [he, norm_zero] at H
  exact hr.not_ge H

/-- A lower bound on the Stieltjes denominator controls the converging factor. -/
private theorem norm_value_le_div (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) {r : ℝ}
    (hr : 0 < r) (hden : ∀ t : ℝ, 0 ≤ t → r ≤ ‖z + (t : ℂ)‖) :
    ‖value n z‖ ≤ ‖z‖ / r := by
  let f (t : ℝ) := exp (-t) * (t : ℂ) ^ n / (z + t)
  let g (t : ℝ) := Real.exp (-t) * t ^ n
  have hg : IntegrableOn g (Ioi 0) := by
    have H := Real.GammaIntegral_convergent (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm, g] using H
  have hgint : (∫ t in Ioi (0 : ℝ), g t) = n.factorial := by
    have hn : (0 : ℝ) < (n : ℕ) + 1 := by positivity
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral hn]
    simp only [add_sub_cancel_right, Real.rpow_natCast, g, mul_comm]
  have hbound : ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ (n.factorial : ℝ) / r := by
    rw [← hgint, ← integral_div]
    refine norm_integral_le_of_norm_le (hg.div_const r) ?_
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with t ht
    dsimp only [f, g]
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)) hr
      (hden t ht.le)
  rw [value_eq_stieltjes n hz]
  rw [norm_mul, norm_div, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hbound (div_nonneg (norm_nonneg _) (by positivity))).trans_eq ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- The derivative resolvent terminates at the polynomial degree bound. -/
private theorem derivativeResolvent_eq_sum_of_natDegree_le (c : ℂ) {p : ℂ[X]} {n : ℕ}
    (hn : p.natDegree ≤ n) :
    derivativeResolvent c p =
      ∑ j ∈ Finset.range (n + 1), C ((c ^ (j + 1))⁻¹) * (derivative^[j]) p := by
  rw [derivativeResolvent_def]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj'
  have hj'' : p.natDegree < j := by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj'
  rw [iterate_derivative_eq_zero hj'', mul_zero]

/-- Iterated differentiation preserves continuous dependence of each polynomial coefficient. -/
private theorem continuousOn_coeff_iterate_derivative {s : Set ℂ} {f : ℂ → ℂ[X]}
    (hf : ∀ k, ContinuousOn (fun q => (f q).coeff k) s) (j k : ℕ) :
    ContinuousOn (fun q => (derivative^[j] (f q)).coeff k) s := by
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact continuousOn_const.mul (hf (k + j))

set_option maxHeartbeats 700000 in
/-- Bound the degree and prove continuity in the parameter for every coefficient. -/
private theorem natDegree_coefficient_le_and_continuousOn_coeff (n : ℕ)
    (s : Set ℂ) (hs : ∀ q ∈ s, 1 + q ≠ 0) :
    (∀ q : ℂ, (coefficient q n).natDegree ≤ n) ∧
      ∀ k : ℕ, ContinuousOn (fun q => (coefficient q n).coeff k) s := by
  induction n with
  | zero =>
    refine ⟨fun q => by simp [coefficient_zero], fun k => ?_⟩
    cases k with
    | zero =>
      simp only [coefficient_zero, coeff_C_zero]
      have hA : ContinuousOn (fun q : ℂ => q) s := continuous_id.continuousOn
      have hB : ContinuousOn (fun q : ℂ => 1 + q) s :=
        (continuous_const.add continuous_id).continuousOn
      exact hA.div hB hs
    | succ k =>
      simp only [coefficient_zero, coeff_C_succ]
      exact continuousOn_const
  | succ n ih =>
    let P (q : ℂ) : ℂ[X] := (if n = 0 then C q * X else 0) -
      (1 + C q * X) * coefficient q n + X * (coefficient q n).derivative
    have hP (q : ℂ) : (P q).natDegree ≤ n + 1 := by
      have hlin : (1 + C q * X).natDegree ≤ 1 :=
        natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
      have hbase : (if n = 0 then C q * X else (0 : ℂ[X])).natDegree ≤ n + 1 := by
        split
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · simp
      have h₁ : ((1 + C q * X) * coefficient q n).natDegree ≤ 1 + n :=
        natDegree_mul_le.trans (add_le_add hlin (ih.1 q))
      have h₂ : (X * (coefficient q n).derivative).natDegree ≤ 1 + n :=
        natDegree_mul_le.trans (add_le_add (show (X : ℂ[X]).natDegree ≤ 1 from by simp)
          ((natDegree_derivative_le (coefficient q n)).trans ((Nat.sub_le _ _).trans (ih.1 q))))
      refine natDegree_add_le_of_degree_le ?_ (h₂.trans_eq (Nat.add_comm _ _))
      exact (natDegree_sub_le _ _).trans (max_le hbase (h₁.trans_eq (Nat.add_comm _ _)))
    have hC (k : ℕ) : ContinuousOn (fun q => (P q).coeff k) s := by
      have hbase :
          ContinuousOn (fun q : ℂ => (if n = 0 then C q * X else (0 : ℂ[X])).coeff k) s := by
        by_cases hn : n = 0
        · simp only [ite_eq_left hn, coeff_C_mul_X]
          split
          · exact continuousOn_id
          · exact continuousOn_const
        · simpa only [ite_eq_right hn, coeff_zero] using continuousOn_const
      have hmulx (f : ℂ → ℂ[X]) (hf : ∀ k, ContinuousOn (fun q => (f q).coeff k) s) :
          ContinuousOn (fun q => (X * f q).coeff k) s := by
        cases k with
        | zero => simpa only [coeff_X_mul_zero] using continuousOn_const
        | succ k => simpa only [coeff_X_mul] using hf k
      have hlin : ContinuousOn (fun q => ((1 + C q * X) * coefficient q n).coeff k) s := by
        simp only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
        exact (ih.2 k).add (continuousOn_id.mul (hmulx _ ih.2))
      have hder : ContinuousOn (fun q => (X * (coefficient q n).derivative).coeff k) s := by
        apply hmulx
        intro j
        simp only [coeff_derivative]
        exact (ih.2 (j + 1)).mul continuousOn_const
      exact (hbase.sub hlin).add hder
    refine ⟨fun q => (natDegree_derivativeResolvent_le _ _).trans (hP q), fun k => ?_⟩
    have he (q : ℂ) : coefficient q (n + 1) =
        ∑ j ∈ Finset.range (n + 2), C (((1 + q) ^ (j + 1))⁻¹) * (derivative^[j]) (P q) :=
      derivativeResolvent_eq_sum_of_natDegree_le _ (hP q)
    simp only [he, finsetSum_coeff, coeff_C_mul]
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.mul _ (continuousOn_coeff_iterate_derivative hC j k)
    apply ((continuousOn_const.add continuousOn_id).pow _).inv₀
    exact fun q hq => pow_ne_zero _ (hs q hq)

/-- Continuous coefficient families of bounded degree admit a uniform polynomial growth bound. -/
private theorem exists_uniform_norm_eval_polynomial_le {s : Set ℂ} (hs : IsCompact s)
    {f : ℂ → ℂ[X]} {d : ℕ} (hdeg : ∀ q ∈ s, (f q).natDegree ≤ d)
    (hc : ∀ k : ℕ, ContinuousOn (fun q => (f q).coeff k) s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ s, ∀ z : ℂ, ‖(f q).eval z‖ ≤ B * (1 + ‖z‖) ^ d := by
  have hb (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ s, ‖(f q).coeff k‖ ≤ B := by
    obtain ⟨T, hT⟩ := hs.bddAbove_image (hc k).norm
    exact ⟨max 0 T, le_max_left _ _,
      fun q hq => (hT (mem_image_of_mem _ hq)).trans (le_max_right _ _)⟩
  choose B hB hBound using hb
  refine ⟨∑ k ∈ Finset.range (d + 1), B k, Finset.sum_nonneg fun k _ => hB k, ?_⟩
  intro q hq z
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg q hq)), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul (hBound k q hq) ?_ (pow_nonneg (norm_nonneg _) _) (hB k)
  exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- Control the coefficient polynomial and its derivative uniformly in the parameter. -/
private theorem exists_uniform_coefficient_bound {s : Set ℂ} (hs : IsCompact s)
    (hnz : ∀ q ∈ s, 1 + q ≠ 0) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ s, ∀ z : ℂ,
      ‖(coefficient q n).eval z‖ + ‖(coefficient q n).derivative.eval z‖ ≤ B * (1 + ‖z‖) ^ n := by
  obtain ⟨hd, hc⟩ := natDegree_coefficient_le_and_continuousOn_coeff n s hnz
  obtain ⟨K, hK, hbound⟩ := exists_uniform_norm_eval_polynomial_le hs (fun q _ => hd q) hc
  obtain ⟨L, hL, hder⟩ := exists_uniform_norm_eval_polynomial_le
    (f := fun q => (coefficient q n).derivative) hs
     (fun q _ => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hd q))) (fun k => by
      simp only [coeff_derivative]
      exact (hc (k + 1)).mul continuousOn_const)
  refine ⟨K + L, add_nonneg hK hL, fun q hq z => ?_⟩
  rw [add_mul]
  exact add_le_add (hbound q hq z) (hder q hq z)

/-- The first `N` coefficient polynomials weighted by inverse powers of `n`. -/
private def truncatedPolynomial (n N : ℕ) (q : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range N, C (((n : ℂ) ^ j)⁻¹) * coefficient q j

/-- The residual polynomial left after applying the differential equation at order `k`. -/
private def residualPolynomial (q : ℂ) (k : ℕ) : ℂ[X] :=
  (1 + C q * X) * coefficient q k - X * (coefficient q k).derivative -
    (if k = 0 then C q * X else 0)

/-- The initial coefficient solves the constant inhomogeneous equation. -/
private theorem coefficient_zero_equation {q : ℂ} (hq : 1 + q ≠ 0) :
    C (1 + q) * coefficient q 0 - (coefficient q 0).derivative = C q := by
  rw [coefficient_zero, derivative_C, sub_zero, ← C_mul, mul_div_cancel₀ _ hq]

/-- The next coefficient solves the equation driven by its predecessor. -/
private theorem coefficient_succ_equation {q : ℂ} (hq : 1 + q ≠ 0) (k : ℕ) :
    C (1 + q) * coefficient q (k + 1) - (coefficient q (k + 1)).derivative =
      -residualPolynomial q k := by
  rw [coefficient_succ, mul_derivativeResolvent_sub_derivative hq, residualPolynomial]
  abel

/-- Evaluate a finite inverse-power approximation term by term. -/
private theorem truncatedPolynomial_eval (n N : ℕ) (q z : ℂ) :
    (truncatedPolynomial n N q).eval z =
      ∑ j ∈ Finset.range N, (coefficient q j).eval z / (n : ℂ) ^ j := by
  simp only [truncatedPolynomial, eval_finsetSum, eval_mul, eval_C,
    div_eq_mul_inv, mul_comm]

/-- The coefficient recurrence cancels all interior terms of the truncated residual. -/
private theorem truncatedPolynomial_residual {n : ℕ} (hn : 0 < n) {q : ℂ}
    (hq : 1 + q ≠ 0) (z : ℂ) (k : ℕ) :
    (((n : ℂ) + z) * q + (n : ℂ) + 1) * (truncatedPolynomial n (k + 1) q).eval z -
        ((n : ℂ) + z) * (truncatedPolynomial n (k + 1) q).derivative.eval z -
          ((n : ℂ) + z) * q =
      (residualPolynomial q k).eval z / (n : ℂ) ^ k := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction k with
  | zero =>
    have H := congrArg (fun p : ℂ[X] => p.eval z) (coefficient_zero_equation hq)
    simp only [eval_sub, eval_mul, eval_C] at H
    have hp : truncatedPolynomial n (0 + 1) q = coefficient q 0 := by
      simp [truncatedPolynomial]
    rw [hp]
    simp only [residualPolynomial, ite_true, eval_sub, eval_mul, eval_add, eval_one, eval_X,
      eval_C, pow_zero, div_one]
    linear_combination (n : ℂ) * H
  | succ k ih =>
    have H := congrArg (fun p : ℂ[X] => p.eval z) (coefficient_succ_equation hq k)
    simp only [eval_sub, eval_mul, eval_C, eval_neg] at H
    have HR : (residualPolynomial q (k + 1)).eval z =
        (1 + q * z) * (coefficient q (k + 1)).eval z -
          z * (coefficient q (k + 1)).derivative.eval z := by
      simp only [residualPolynomial, Nat.add_one_ne_zero, ite_false, sub_zero, eval_add,
        eval_mul, eval_C, eval_X, eval_one, eval_sub]
    have hP : truncatedPolynomial n (k + 1 + 1) q =
        truncatedPolynomial n (k + 1) q + C (((n : ℂ) ^ (k + 1))⁻¹) * coefficient q (k + 1) := by
      unfold truncatedPolynomial
      exact Finset.sum_range_succ _ _
    rw [hP, HR, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [eval_add, eval_mul, eval_C]
    rw [show (n : ℂ) ^ (k + 1) = (n : ℂ) ^ k * n from pow_succ _ _]
    field_simp [hnC]
    have H' := ih
    field_simp [hnC] at H'
    linear_combination (n : ℂ) * H' + (n : ℂ) * H

/-- The converging factor satisfies its differential equation on the slit plane. -/
private theorem hasDerivAt_value_of_slitPlane (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (value n) ((1 + (n + 1 : ℂ) / z) * value n z - 1) z := by
  have heq : value n =ᶠ[𝓝 z] (fun w => w * exp w * expIntegralE (n + 1) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact value_eq_expIntegralE n (slitPlane_ne_zero hw)
  have hd := (((hasDerivAt_id z).mul (hasDerivAt_exp z)).mul
    (hasDerivAt_expIntegralE (n + 1) hz)).congr_of_eventuallyEq heq
  have hs := value_differential_equation n hz
  have hn := hd.differentiableAt.hasDerivAt
  convert hn using 1
  linear_combination hs

/-- Control the real part of the shifted argument along the integration ray. -/
private theorem real_part_argument_ge {n d s : ℝ} {ζ : ℂ}
    (hn : 0 < n) (hd₁ : d ≤ 1) (hs : 0 ≤ s) (hsmall : ‖ζ‖ + s ≤ d * n / 8) :
    n / 2 ≤ (((n : ℂ) + ζ + s)).re := by
  have hz := Complex.abs_re_le_norm ζ
  have hd := mul_le_mul_of_nonneg_right hd₁ hn.le
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith [(abs_le.mp hz).1]

set_option maxHeartbeats 600000 in
/-- Choose an integrating factor that decays along the ray. -/
private theorem exists_decaying_integratingFactor {n d : ℝ} {q ζ : ℂ}
    (hn : 0 < n) (hd : 0 < d) (hd₁ : d ≤ 1) (hqre : d ≤ 1 + q.re)
    (hζ : 1 + ‖ζ‖ ≤ d * n / 16) :
    let L := d * n / 16
    let w (s : ℝ) := (n : ℂ) + ζ + s
    ∃ K : ℝ → ℂ, K 0 = 1 ∧
      (∀ s ∈ Icc 0 L, HasDerivAt K (-(q + ((n : ℂ) + 1) / w s) * K s) s) ∧
      (∀ s ∈ Icc 0 L, ‖K s‖ ≤ Real.exp (-(d / 2) * s)) := by
  let L := d * n / 16
  let w (s : ℝ) := (n : ℂ) + ζ + s
  let Φ (s : ℝ) := (s : ℂ) * q + ((n : ℂ) + 1) * (log (w s) - log (w 0))
  let C (s : ℝ) := q + ((n : ℂ) + 1) / w s
  have hL : 0 < L := by dsimp [L]; positivity
  have hRe (s : ℝ) (hs : s ∈ Icc 0 L) : n / 2 ≤ (w s).re := by
    have hu : s ≤ d * n / 16 := hs.2
    exact real_part_argument_ge hn hd₁ hs.1 (by linarith [hu])
  have hΦ (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivAt Φ (C s) s := by
    have hW : HasDerivAt w (1 : ℂ) s := by
      exact Complex.ofRealCLM.hasDerivAt.const_add _
    have hslit : w s ∈ slitPlane := Or.inl (lt_of_lt_of_le (by positivity) (hRe s hs))
    have hD := ((hW.clog_real hslit).sub_const (log (w 0))).const_mul ((n : ℂ) + 1)
    have hQ := Complex.ofRealCLM.hasDerivAt (x := s) |>.mul_const q
    have H := hQ.add hD
    change HasDerivAt Φ _ s at H
    simpa only [C, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, div_eq_mul_inv] using H
  have hC (s : ℝ) (hs : s ∈ Icc 0 L) : d / 2 ≤ (C s).re := by
    have hwNorm : n / 2 ≤ ‖w s‖ := (hRe s hs).trans (Complex.re_le_norm _)
    have hwn : w s ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < n / 2).trans_le hwNorm)
    have he : (((n : ℂ) + 1) / w s) - 1 = (1 - (ζ + (s : ℂ))) / w s := by
      field_simp [hwn]
      unfold w
      ring
    have hbound : ‖(((n : ℂ) + 1) / w s) - 1‖ ≤ d / 2 := by
      rw [he, norm_div]
      have htemp : ‖1 - (ζ + (s : ℂ))‖ ≤ 1 + ‖ζ‖ + s := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, add_assoc]
        apply add_le_add_right
        simpa only [Complex.norm_real, Real.norm_of_nonneg hs.1] using norm_add_le ζ (s : ℂ)
      apply (div_le_iff₀ (norm_pos_iff.mpr hwn)).mpr
      exact htemp.trans ((show 1 + ‖ζ‖ + s ≤ d / 2 * (n / 2) by
        have hu : s ≤ d * n / 16 := hs.2
        nlinarith [hu, mul_pos hd hn]).trans (mul_le_mul_of_nonneg_left hwNorm (by positivity)))
    have H := (abs_le.mp (Complex.abs_re_le_norm ((((n : ℂ) + 1) / w s) - 1))).1
    simp only [Complex.sub_re, Complex.one_re] at H
    simp only [C, Complex.add_re]
    linarith
  have hΦzero : Φ 0 = 0 := by simp [Φ]
  have hΦRe (s : ℝ) (hs : s ∈ Icc 0 L) : d / 2 * s ≤ (Φ s).re := by
    let F (t : ℝ) := (Φ t).re - d / 2 * t
    have hF (t : ℝ) (ht : t ∈ Icc 0 L) :
        HasDerivAt F ((C t).re - d / 2) t := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΦ t ht)
      have H := h.sub ((hasDerivAt_id t).const_mul (d / 2))
      change HasDerivAt F _ t at H
      simpa only [Complex.reCLM_apply, mul_one] using H
    have hmono : MonotoneOn F (Icc 0 L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht =>
        (hF t ht).continuousAt.continuousWithinAt) (fun t ht =>
          (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hF t (Ioo_subset_Icc_self ht)).deriv]
      exact sub_nonneg.mpr (hC t (Ioo_subset_Icc_self ht))
    have H := hmono (left_mem_Icc.mpr hL.le) hs hs.1
    dsimp only [F] at H
    rw [hΦzero, Complex.zero_re, mul_zero, sub_zero] at H
    exact sub_nonneg.mp H
  refine ⟨fun s => exp (-Φ s), by simp [hΦzero], ?_, ?_⟩
  · intro s hs
    have h := (Complex.hasDerivAt_exp (-Φ s)).comp s (hΦ s hs).neg
    change HasDerivAt (fun t => exp (-Φ t)) _ s at h
    convert h using 1
    ring
  · intro s hs
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [hΦRe s hs])

/-- An exponential moment bounds the integrated polynomial growth. -/
private theorem integral_exp_neg_mul_add_pow_le {a κ L : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hL : 0 ≤ L) (n : ℕ) :
    (∫ s in (0 : ℝ)..L, Real.exp (-κ * s) * (a + s) ^ n) ≤
      Real.exp (κ * a) * (∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * t ^ n) := by
  let f (t : ℝ) := Real.exp (-κ * t) * t ^ n
  have he (s : ℝ) : Real.exp (-κ * s) * (a + s) ^ n = Real.exp (κ * a) * f (s + a) := by
    simp only [f, ← mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, zero_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ L + a)]
  have hf : IntegrableOn f (Ioi 0) := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
      (show -1 < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hκ
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, mul_comm, f] using H
  refine setIntegral_mono_set hf ?_ (Eventually.of_forall fun t ht => ha.trans ht.1)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Eventually.of_forall fun t ht => mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)

/-- Bound the converging factor at the scaled argument. -/
private theorem scaled_value_bound {n : ℕ} (hn : 0 < n) {ζ q : ℂ} {d s : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hq : ‖q‖ = 1) (hqre : d ≤ 1 + q.re)
    (hs : 0 ≤ s) (hsmall : ‖ζ‖ + s ≤ d * n / 4) :
    let z := ((n : ℂ) + ζ + s) * q
    z ∈ slitPlane ∧ ‖value n z‖ ≤ 8 / d := by
  let z := ((n : ℂ) + ζ + s) * q
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : ∀ t : ℝ, 0 ≤ t → d * n / 4 ≤ ‖z + (t : ℂ)‖ :=
    fun t ht => by
      simpa only [z, Complex.ofReal_natCast] using
        norm_scaled_argument_add_real_ge hd hd₁ hq hqre hnR hs hsmall ht
  have hz : z ∈ slitPlane := mem_slitPlane_of_norm_add_real_ge (by positivity) hden
  refine ⟨hz, (norm_value_le_div n hz (by positivity) hden).trans ?_⟩
  have hzle : ‖z‖ ≤ 2 * n := by
    have H := norm_add_le ((n : ℂ) + ζ) (s : ℂ)
    have H' := norm_add_le (n : ℂ) ζ
    rw [Complex.norm_real, Real.norm_of_nonneg hs] at H
    rw [Complex.norm_natCast] at H'
    dsimp only [z]
    rw [norm_mul, hq, mul_one]
    linarith [mul_le_mul_of_nonneg_right hd₁ hnR.le]
  refine (div_le_div_of_nonneg_right hzle (by positivity)).trans_eq ?_
  field_simp [hd.ne', hnR.ne']
  norm_num

/-- Sum coefficient estimates to bound the truncated polynomial. -/
private theorem norm_truncatedPolynomial_eval_le {s : Set ℂ} {q : ℂ} (hq : q ∈ s)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hBound : ∀ j : ℕ, ∀ q ∈ s, ∀ z : ℂ,
      ‖(coefficient q j).eval z‖ + ‖(coefficient q j).derivative.eval z‖ ≤
        B j * (1 + ‖z‖) ^ j)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (z : ℂ) :
    ‖(truncatedPolynomial n (k + 1) q).eval z‖ ≤
      (∑ j ∈ Finset.range (k + 1), B j) * (1 + ‖z‖) ^ k := by
  rw [truncatedPolynomial_eval, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpow : 1 ≤ (n : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hn)
  calc
    ‖(coefficient q j).eval z‖ / (n : ℝ) ^ j ≤ ‖(coefficient q j).eval z‖ :=
      div_le_self (norm_nonneg _) hpow
    _ ≤ B j * (1 + ‖z‖) ^ j := by
      linarith [hBound j q hq z, norm_nonneg ((coefficient q j).derivative.eval z)]
    _ ≤ _ := by
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hj')
        (hB j)

/-- Bound the residual by polynomial growth uniformly in the parameter. -/
private theorem norm_residualPolynomial_eval_le {q z : ℂ} {B : ℝ} {k : ℕ} (hq : ‖q‖ = 1)
    (h : ‖(coefficient q k).eval z‖ + ‖(coefficient q k).derivative.eval z‖ ≤
        B * (1 + ‖z‖) ^ k) :
    ‖(residualPolynomial q k).eval z‖ ≤ (B + 1) * (1 + ‖z‖) ^ (k + 1) := by
  have hbase : ‖(if k = 0 then C q * X else 0 : ℂ[X]).eval z‖ ≤ 1 + ‖z‖ := by
    split
    · simp only [eval_mul, eval_C, eval_X, norm_mul, hq, one_mul]
      linarith
    · simp only [eval_zero, norm_zero]
      positivity
  have hlin : ‖1 + q * z‖ ≤ 1 + ‖z‖ := by
    simpa only [norm_one, norm_mul, hq, one_mul] using norm_add_le (1 : ℂ) (q * z)
  have hzz : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  simp only [residualPolynomial, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one]
  refine (norm_sub_le _ _).trans ?_
  calc
    ‖(1 + q * z) * (coefficient q k).eval z - z * (coefficient q k).derivative.eval z‖ +
      ‖(if k = 0 then C q * X else 0 : ℂ[X]).eval z‖
        ≤ (1 + ‖z‖) *
          (‖(coefficient q k).eval z‖ + ‖(coefficient q k).derivative.eval z‖) + (1 + ‖z‖) := by
      refine add_le_add ?_ hbase
      calc
        ‖(1 + q * z) * (coefficient q k).eval z - z * (coefficient q k).derivative.eval z‖
            ≤ ‖1 + q * z‖ * ‖(coefficient q k).eval z‖ +
                ‖z‖ * ‖(coefficient q k).derivative.eval z‖ := by
          simpa only [norm_mul] using norm_sub_le
            ((1 + q * z) * (coefficient q k).eval z) (z * (coefficient q k).derivative.eval z)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ ≤ (1 + ‖z‖) * (B * (1 + ‖z‖) ^ k) + (1 + ‖z‖) * (1 + ‖z‖) ^ k := by
      exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hzz))
    _ = _ := by rw [pow_succ]; ring

/-- Differentiate the product of the remainder and its integrating factor. -/
private theorem remainder_integratingFactor_derivative {n : ℕ} {k : ℕ} (hn : 0 < n)
    {q ζ : ℂ} (hq : q ≠ 0) (hqp : 1 + q ≠ 0)
    {s : ℝ} {K : ℝ → ℂ} :
    let w (t : ℝ) := (n : ℂ) + ζ + t
    let V (t : ℝ) := value n (w t * q)
    let P := truncatedPolynomial n (k + 1) q
    let R (t : ℝ) := V t - P.eval (ζ + t)
    let C := q + ((n : ℂ) + 1) / w s
    (w s * q ∈ slitPlane) →
    HasDerivAt K (-C * K s) s →
    HasDerivAt (fun t => K t * R t)
      (K s * ((residualPolynomial q k).eval (ζ + s) / (n : ℂ) ^ k) / w s) s := by
  intro w V P R C hz hKd
  let E := (residualPolynomial q k).eval (ζ + s) / (n : ℂ) ^ k
  have hwn : w s ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hz)
  have hW : HasDerivAt w (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt.const_add _
  have hZ : HasDerivAt (fun t => w t * q) q s := by simpa only [one_mul] using hW.mul_const q
  have hV : HasDerivAt V (C * V s - q) s := by
    refine ((hasDerivAt_value_of_slitPlane n hz).comp s hZ).congr_deriv ?_
    dsimp only [C, V]
    field_simp [hwn, hq]
  have hres := truncatedPolynomial_residual hn hqp (ζ + (s : ℂ)) k
  have hew : (n : ℂ) + (ζ + (s : ℂ)) = w s := (add_assoc _ _ _).symm
  rw [hew] at hres
  change (w s * q + (n : ℂ) + 1) * P.eval (ζ + s) -
    w s * P.derivative.eval (ζ + s) - w s * q = E at hres
  have hpEq : P.derivative.eval (ζ + s) = C * P.eval (ζ + s) - q - E / w s := by
    dsimp only [C]
    field_simp [hwn]
    linear_combination -hres
  have hp0 : HasDerivAt (fun t : ℝ => ζ + (t : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt.const_add _
  have hPd : HasDerivAt (fun t : ℝ => P.eval (ζ + t)) (P.derivative.eval (ζ + s)) s := by
    have h := (P.hasDerivAt (ζ + (s : ℂ))).comp s hp0
    change HasDerivAt (fun t : ℝ => P.eval (ζ + t)) _ s at h
    simpa only [mul_one] using h
  have hRd : HasDerivAt R (C * R s + E / w s) s := by
    have H := hV.sub hPd
    rw [hpEq] at H
    convert H using 1
    dsimp only [R]
    ring
  convert hKd.mul hRd using 1
  ring

/-- A residual integrand weighted by an exponentially decaying integrating factor has an
integral of order `n ^ (-(k + 1))` along the ray `[0, L]`, uniformly in `L`. -/
private theorem norm_integral_weighted_residual_le {n k : ℕ} (hn : 0 < n) {A κ L B : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) {q ζ : ℂ} (hq : ‖q‖ = 1) (hζ : ‖ζ‖ ≤ A) (hB : 0 ≤ B)
    (hBk : ∀ z : ℂ, ‖(coefficient q k).eval z‖ + ‖(coefficient q k).derivative.eval z‖ ≤
      B * (1 + ‖z‖) ^ k)
    {K : ℝ → ℂ} (hKnorm : ∀ t ∈ Icc 0 L, ‖K t‖ ≤ Real.exp (-κ * t))
    (hW : ∀ t ∈ Icc 0 L, (n : ℝ) / 2 ≤ ‖(n : ℂ) + ζ + t‖) :
    ‖∫ t in (0 : ℝ)..L, K t * ((residualPolynomial q k).eval (ζ + t) / (n : ℂ) ^ k) /
        ((n : ℂ) + ζ + t)‖ ≤
      2 * (B + 1) * (Real.exp (κ * (1 + A)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * t ^ (k + 1)) / (n : ℝ) ^ (k + 1) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hA : 0 ≤ A := (norm_nonneg ζ).trans hζ
  let E (t : ℝ) := (residualPolynomial q k).eval (ζ + t) / (n : ℂ) ^ k
  let cg : ℝ := 2 * (B + 1) / (n : ℝ) ^ (k + 1)
  have hE (t : ℝ) : ‖E t‖ ≤ (B + 1) * (1 + ‖ζ + (t : ℂ)‖) ^ (k + 1) / (n : ℝ) ^ k := by
    dsimp only [E]
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_residualPolynomial_eval_le hq (hBk _))
      (by positivity)
  have hGdom (t : ℝ) (ht : t ∈ Icc 0 L) :
      ‖K t * E t / ((n : ℂ) + ζ + t)‖ ≤
        cg * (Real.exp (-κ * t) * (1 + A + t) ^ (k + 1)) := by
    have heN : 1 + ‖ζ + (t : ℂ)‖ ≤ 1 + A + t := by
      have ha := norm_add_le ζ (t : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1] at ha
      linarith
    have eh := (hE t).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) heN _) (by positivity))
        (by positivity))
    dsimp only [cg]
    rw [norm_div, norm_mul]
    have htdiv := div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg (K t)) (norm_nonneg (E t)))
      (by positivity : 0 < (n : ℝ) / 2) (hW t ht)
    refine htdiv.trans ((div_le_div_of_nonneg_right
      (mul_le_mul (hKnorm t ht) eh (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity)).trans_eq ?_)
    rw [pow_succ (n : ℝ) k]
    field_simp [hnR.ne']
  have hmajor : IntervalIntegrable (fun t : ℝ => cg *
      (Real.exp (-κ * t) * (1 + A + t) ^ (k + 1))) volume 0 L := by
    apply Continuous.intervalIntegrable
    fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hL
    (Eventually.of_forall fun t ht => hGdom t (Ioc_subset_Icc_self ht)) hmajor).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have H' := integral_exp_neg_mul_add_pow_le (show 0 < 1 + A by linarith) hκ hL (k + 1)
  refine (mul_le_mul_of_nonneg_left H' (by dsimp [cg]; positivity)).trans_eq ?_
  dsimp only [cg]
  ring

/-- Exponential decay at the far endpoint absorbs the polynomial growth of the remainder:
if `‖x‖ ≤ exp (-γ n)`, `‖y‖ ≤ M n ^ k` and `n ^ (2k + 1) exp (-γ n) ≤ 1`, then
`‖x y‖ ≤ M / n ^ (k + 1)`. -/
private theorem norm_mul_le_div_pow_of_exp_decay {x y : ℂ} {n γ M : ℝ} {k : ℕ} (hn : 0 < n)
    (hM : 0 ≤ M) (hx : ‖x‖ ≤ Real.exp (-γ * n)) (hy : ‖y‖ ≤ M * n ^ k)
    (hexp : n ^ (k + 1 + k) * Real.exp (-γ * n) ≤ 1) :
    ‖x * y‖ ≤ M / n ^ (k + 1) := by
  rw [norm_mul]
  refine (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  apply (le_div_iff₀ (pow_pos hn _)).mpr
  calc
    Real.exp (-γ * n) * (M * n ^ k) * n ^ (k + 1) =
        M * (n ^ (k + 1 + k) * Real.exp (-γ * n)) := by rw [pow_add]; ring
    _ ≤ M := mul_le_of_le_one_right hM hexp

/-- For one large index `n`, one bounded `ζ` and one unit direction `q` in the sector, the
remainder after `k + 1` terms of the growing-index expansion is `O(n ^ (-(k + 1)))` with an
explicit constant: integrate the residual against a decaying integrating factor along the ray
`[0, d n / 16]` and bound the boundary term at the far endpoint. -/
private theorem norm_remainder_le_of_large_index {n k : ℕ} (hn : 0 < n) {A d : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) {q ζ : ℂ} (hq : ‖q‖ = 1) (hqre : d ≤ 1 + q.re)
    {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hBound : ∀ j : ℕ, ∀ z : ℂ,
      ‖(coefficient q j).eval z‖ + ‖(coefficient q j).derivative.eval z‖ ≤
        B j * (1 + ‖z‖) ^ j)
    (hζ : ‖ζ‖ ≤ A) (hsize : 1 + A ≤ d * n / 16)
    (hexp : (n : ℝ) ^ (k + 1 + k) * Real.exp (-(d * d / 32) * n) ≤ 1) :
    ‖value n (((n : ℂ) + ζ) * q) - (truncatedPolynomial n (k + 1) q).eval ζ‖ ≤
      (8 / d + (∑ j ∈ Finset.range (k + 1), B j) * 2 ^ k +
        2 * (B k + 1) * (Real.exp (d / 2 * (1 + A)) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(d / 2) * t) * t ^ (k + 1))) / (n : ℝ) ^ (k + 1) := by
  have hq₀ : q ≠ 0 := norm_pos_iff.mp (by simp [hq])
  have hqp : 1 + q ≠ 0 := by
    intro h
    have hc := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hc
    exact hd.not_ge (hc ▸ hqre)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnn : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hζn : 1 + ‖ζ‖ ≤ d * (n : ℝ) / 16 := by linarith
  let Bsum : ℝ := ∑ j ∈ Finset.range (k + 1), B j
  have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun j _ => hB j
  let M₀ := 8 / d + Bsum * 2 ^ k
  have hM₀ : 0 < M₀ := by positivity
  let L := d * n / 16
  let w (s : ℝ) := (n : ℂ) + ζ + s
  let V (s : ℝ) := value n (w s * q)
  let P := truncatedPolynomial n (k + 1) q
  let R (s : ℝ) := V s - P.eval (ζ + s)
  have hL : 0 < L := by positivity
  have hLmem : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  obtain ⟨K, hK₀, hKd, hKnorm⟩ := exists_decaying_integratingFactor (ζ := ζ)
    hnR hd hd₁ hqre hζn
  let G (t : ℝ) := K t * ((residualPolynomial q k).eval (ζ + t) / (n : ℂ) ^ k) / w t
  have hsmall (s : ℝ) (hs : s ∈ Icc 0 L) : ‖ζ‖ + s ≤ d * (n : ℝ) / 8 := by
    have ht : s ≤ d * (n : ℝ) / 16 := hs.2
    linarith
  have hnormW (s : ℝ) (hs : s ∈ Icc 0 L) : (n : ℝ) / 2 ≤ ‖w s‖ := by
    have hr := real_part_argument_ge hnR hd₁ hs.1 (hsmall s hs)
    exact (by simpa only [w, Complex.ofReal_natCast] using hr :
      (n : ℝ) / 2 ≤ (w s).re).trans (Complex.re_le_norm _)
  have hV (s : ℝ) (hs : s ∈ Icc 0 L) : w s * q ∈ slitPlane ∧ ‖V s‖ ≤ 8 / d :=
    scaled_value_bound hn hd hd₁ hq hqre hs.1
      (by linarith [hsmall s hs, mul_pos hd hnR])
  have hζL : 1 + ‖ζ + (L : ℂ)‖ ≤ 2 * (n : ℝ) := by
    have ha := norm_add_le ζ (L : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hL.le] at ha
    linarith [mul_le_mul_of_nonneg_right hd₁ hnR.le, hsmall L hLmem]
  have hRL : ‖R L‖ ≤ M₀ * (n : ℝ) ^ k := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    apply add_le_add
    · exact ((hV L hLmem).2).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnn))
    · refine (norm_truncatedPolynomial_eval_le (s := {q}) rfl B hB
        (fun j _ hq' z => (Set.mem_singleton_iff.mp hq') ▸ hBound j z) hn k _).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hζL _) hBsum
  have hKL : ‖K L‖ ≤ Real.exp (-(d * d / 32) * n) := by
    have he : -(d / 2) * L = -(d * d / 32) * n := by ring
    rw [← he]
    exact hKnorm L hLmem
  have hBoundary := norm_mul_le_div_pow_of_exp_decay hnR hM₀.le hKL hRL hexp
  have hGle := norm_integral_weighted_residual_le hn (by positivity : 0 < d / 2) hL.le hq hζ
    (hB k) (hBound k) hKnorm hnormW
  have hGint : IntervalIntegrable G volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
    have hKC : ContinuousOn K (Icc 0 L) :=
      fun t ht => (hKd t ht).continuousAt.continuousWithinAt
    have hEC : Continuous fun t : ℝ => (residualPolynomial q k).eval (ζ + t) / (n : ℂ) ^ k :=
      ((residualPolynomial q k).continuous.comp (by fun_prop)).div_const _
    exact ((hKC.mul hEC.continuousOn).div (Continuous.continuousOn (by fun_prop)) fun s hs =>
      norm_pos_iff.mp ((by positivity : 0 < (n : ℝ) / 2).trans_le (hnormW s hs))).integrableOn_Icc
  have hFTC : ∫ t in (0 : ℝ)..L, G t = K L * R L - R 0 := by
    have H' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      remainder_integratingFactor_derivative hn hq₀ hqp
        (hV t (by rwa [uIcc_of_le hL.le] at ht)).1 (hKd t (by rwa [uIcc_of_le hL.le] at ht)))
      hGint
    simpa only [hK₀, one_mul] using H'
  have he : R 0 = K L * R L - ∫ t in (0 : ℝ)..L, G t := by rw [hFTC]; ring
  have hFinal := (norm_sub_le _ _).trans (add_le_add hBoundary hGle)
  rw [← add_div, ← he] at hFinal
  simpa only [R, V, P, w, Complex.ofReal_zero, add_zero] using hFinal

/-- The complete growing-index expansion is uniform for bounded complex zeta
and every proper closed argument sector. Olver, Chapter 14, §3, pp. 523–526. -/
theorem exists_uniform_growing_index_remainder_le {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ ζ : ℂ, ‖ζ‖ ≤ A → ∀ θ ∈ Icc (-Real.pi + δ) (Real.pi - δ),
        ‖value n (((n : ℂ) + ζ) * exp (I * θ)) -
          ∑ s ∈ Finset.range N, (coefficient (exp (I * θ)) s).eval ζ / (n : ℂ) ^ s‖ ≤
            M / (n : ℝ) ^ N := by
  let d : ℝ := min 1 (1 - Real.cos δ)
  have hd : 0 < d := lt_min (by norm_num)
    (abs_one_add_re_exp_I_lower hδ hδπ (show (0 : ℝ) ∈ Icc (-π + δ) (π - δ) from
      ⟨by linarith, by linarith⟩)).1
  have hd₁ : d ≤ 1 := min_le_left _ _
  let S : Set ℂ := {q | ‖q‖ = 1 ∧ d ≤ 1 + q.re}
  have hS (θ : ℝ) (hθ : θ ∈ Icc (-π + δ) (π - δ)) : exp (I * θ) ∈ S := by
    refine ⟨by simp [norm_exp, mul_re], ?_⟩
    exact (min_le_right _ _).trans (abs_one_add_re_exp_I_lower hδ hδπ hθ).2
  have hN0 : ∀ᶠ n : ℕ in atTop, 1 + A ≤ d * (n : ℝ) / 16 := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16 * (1 + A) / d)
    filter_upwards [H] with n hn
    have hm := (div_le_iff₀ hd).mp hn
    linarith
  cases N with
  | zero =>
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hN0
    refine ⟨8 / d, by positivity, max 1 n₀, le_max_left _ _, ?_⟩
    intro n hn ζ hζ θ hθ
    have hn' : 0 < n := Nat.succ_le_iff.mp ((le_max_left (1 : ℕ) n₀).trans hn)
    have hsmall : ‖ζ‖ + 0 ≤ d * (n : ℝ) / 4 := by
      linarith [hn₀ n ((le_max_right 1 n₀).trans hn)]
    have hq : exp (I * (θ : ℂ)) ∈ S := hS θ hθ
    have hb := scaled_value_bound (ζ := ζ) (q := exp (I * (θ : ℂ))) (s := (0 : ℝ))
      hn' hd hd₁ hq.1 hq.2 (le_rfl : (0 : ℝ) ≤ 0) hsmall
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    simpa only [Complex.ofReal_zero, add_zero] using hb.2
  | succ k =>
    have hSc : IsCompact S := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ ?_
      · exact (isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le continuous_const (continuous_const.add continuous_re))
      · intro q hq
        exact mem_closedBall_zero_iff.mpr hq.1.le
    have hqp {q : ℂ} (hq : q ∈ S) : 1 + q ≠ 0 := by
      intro h
      have hc := congrArg Complex.re h
      simp only [add_re, one_re, zero_re] at hc
      exact hd.not_ge (hc ▸ hq.2)
    choose B hB hBound using fun j => exists_uniform_coefficient_bound hSc (fun _ h => hqp h) j
    let κ := d / 2
    let H : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * t ^ (k + 1)
    have hH : 0 ≤ H := integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)))
    let M₀ := 8 / d + (∑ j ∈ Finset.range (k + 1), B j) * 2 ^ k
    let M₁ := 2 * (B k + 1) * (Real.exp (κ * (1 + A)) * H)
    have hM₀ : 0 < M₀ := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) => hB j
      positivity
    have hBk : 0 ≤ B k := hB k
    have hM₁ : 0 ≤ M₁ := by positivity
    have hdecay : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (k + 1 + k) * Real.exp (-(d * d / 32) * n) ≤ 1 := by
      have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 + k : ℕ) : ℝ)
        (d * d / 32) (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have he := hh.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [he] with n hn
      simpa only [Function.comp_apply, Real.rpow_natCast] using hn.le
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hN0.and hdecay)
    refine ⟨M₀ + M₁, add_pos_of_pos_of_nonneg hM₀ hM₁, max 1 n₀, le_max_left _ _, ?_⟩
    intro n hn ζ hζ θ hθ
    have hn' : 0 < n := Nat.succ_le_iff.mp ((le_max_left (1 : ℕ) n₀).trans hn)
    obtain ⟨hsize, hexp⟩ := hn₀ n ((le_max_right 1 n₀).trans hn)
    have hq := hS θ hθ
    have h := norm_remainder_le_of_large_index hn' hd hd₁ hq.1 hq.2 hB
      (fun j => hBound j _ hq) hζ hsize hexp
    rwa [truncatedPolynomial_eval] at h

end DLMF.Confluent.ExponentialConvergingFactor
