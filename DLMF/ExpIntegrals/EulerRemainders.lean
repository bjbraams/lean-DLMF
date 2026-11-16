/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.ConvergingFactors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Integral.PolynomialExponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Signed once- and twice-Euler-transformed E1 remainders

Olver, *Asymptotics and Special Functions*, Chapter 14, §7,
(7.05)–(7.07), pp. 541–543, synopsis O-14.07. The second expansion
reexpands the residual denominator about t=3. Even truncation indices keep
both centered powers nonnegative, giving the exact factors two and four.
Polynomial Laplace integrability follows from the general polynomial-exponential
module; the factorial moments use pinned TauCeti's
`integral_pow_mul_exp_neg_mul_Ioi`.
-/

public noncomputable section
open MeasureTheory Set Polynomial
namespace DLMF.Confluent.ExponentialEulerRemainder

/-- Polynomial Euler numerators have convergent Laplace integrals. -/
private theorem integrable_numerator (n m l : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l)
      (Ioi 0) := by
  have h := Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi
    ((Polynomial.X ^ n * (Polynomial.X - 1) ^ m * (Polynomial.X - 3) ^ l) : ℝ[X]) hx
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [neg_mul]
  ring

/-- Dividing an Euler numerator by `1+t` preserves Laplace integrability. -/
private theorem integrable_quotient (n m l : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t)) (Ioi 0) := by
  refine (integrable_numerator n m l hx).norm.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ =>
        Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t)) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [norm_div, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith : 0 < 1 + t)]
    exact div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + t)

/-- The original signed E1 integral remainder. Olver (7.05). -/
@[expose]
def value (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n / (1 + t)

/-- A term of the first denominator expansion about t=1. Olver (7.06). -/
@[expose]
def firstTerm (n j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + j) / 2 ^ (j + 1) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ j

/-- The first transformed residual. Olver (7.07). -/
@[expose]
def firstError (n m : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + m) / 2 ^ m *
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m / (1 + t)

/-- A term of the second Euler expansion, centered at t=3.
Olver, Chapter 14, §7.3, pp. 542–543. -/
@[expose]
def secondTerm (n m j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + m + j) / 2 ^ (m + 2 * j + 2) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j

/-- The residual after two finite Euler transformations. Olver §7.3. -/
@[expose]
def secondError (n m l : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + m + l) / 2 ^ (m + 2 * l) *
    ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t)

/-- The defining original remainder integral. -/
theorem value_def (n : ℕ) (x : ℝ) : value n x =
    (-1 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n / (1 + t) := rfl

/-- The defining first transformed term. -/
theorem firstTerm_def (n j : ℕ) (x : ℝ) : firstTerm n j x =
    (-1 : ℝ) ^ (n + j) / 2 ^ (j + 1) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ j := rfl

/-- The defining first transformed residual. -/
theorem firstError_def (n m : ℕ) (x : ℝ) : firstError n m x =
    (-1 : ℝ) ^ (n + m) / 2 ^ m *
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m / (1 + t) := rfl

/-- The defining second transformed term. -/
theorem secondTerm_def (n m j : ℕ) (x : ℝ) : secondTerm n m j x =
    (-1 : ℝ) ^ (n + m + j) / 2 ^ (m + 2 * j + 2) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j := rfl

/-- The defining second transformed residual. -/
theorem secondError_def (n m l : ℕ) (x : ℝ) : secondError n m l x =
    (-1 : ℝ) ^ (n + m + l) / 2 ^ (m + 2 * l) *
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t) := rfl

/-- The exact finite first transformation. Olver, Chapter 14, (7.06)–(7.07). -/
theorem value_eq_sum_firstTerm_add_error (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    value n x = (∑ j ∈ Finset.range m, firstTerm n j x) + firstError n m x := by
  have hstep (j : ℕ) : firstError n j x = firstTerm n j x + firstError n (j + 1) x := by
    have hi := integrable_quotient n j 0 hx
    have hn := integrable_quotient n (j + 1) 0 hx
    simp only [pow_zero, mul_one] at hi hn
    have he : 2 * (∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ n * (t - 1) ^ j / (1 + t)) +
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-x * t) * t ^ n * (t - 1) ^ (j + 1) / (1 + t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ j := by
      rw [← integral_const_mul, ← integral_add (hi.const_mul 2) hn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [pow_succ]
      have ht0 : 1 + t ≠ 0 := by linarith [ht]
      field_simp
      ring
    have he' : (∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ n * (t - 1) ^ j / (1 + t)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ j) -
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-x * t) * t ^ n * (t - 1) ^ (j + 1) / (1 + t))) / 2 := by
      linarith
    dsimp only [firstError, firstTerm]
    rw [he']
    simp only [pow_succ]
    field_simp
    ring
  induction m with
  | zero => simp [value, firstError]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, ← hstep, ← ih]

/-- Each transformed term is an explicit finite binomial sum of Gamma moments.
Olver, Chapter 14, (7.06), pp. 542–543. -/
theorem firstTerm_eq_finite_factorial_sum (n j : ℕ) {x : ℝ} (hx : 0 < x) :
    firstTerm n j x = (-1 : ℝ) ^ (n + j) / 2 ^ (j + 1) *
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k) *
        (n + k).factorial / x ^ (n + k + 1) := by
  have he (t : ℝ) : Real.exp (-x * t) * t ^ n * (t - 1) ^ j =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k) *
        (t ^ (n + k) * Real.exp (-(x * t))) := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [pow_add]
    simp only [neg_mul]
    ring
  rw [firstTerm]
  congr 1
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi _ hx,
      mul_div_assoc]
  · intro k _hk
    exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + k) hx).const_mul _

/-- At an even first truncation the residual has the first omitted term's sign
and at most twice its magnitude. Olver, Chapter 14, §7.3. -/
theorem firstError_sign_and_abs_le (n : ℕ) {m : ℕ} (hm : Even m)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ (-1 : ℝ) ^ n * firstError n m x ∧
      |firstError n m x| ≤ 2 * |firstTerm n m x| := by
  have hi := integrable_quotient n m 0 hx
  have hj := integrable_numerator n m 0 hx
  simp only [pow_zero, mul_one] at hi hj
  have hp (t : ℝ) (ht : 0 < t) :
      0 ≤ Real.exp (-x * t) * t ^ n * (t - 1) ^ m :=
    mul_nonneg (by positivity) (hm.pow_nonneg _)
  have hA : 0 ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m / (1 + t) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (hp t ht) (by linarith [ht])
  have hB : 0 ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hp t ht
  have hAB : (∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m / (1 + t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m := by
    apply integral_mono_ae hi hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_le_self (hp t ht) (by linarith [ht])
  constructor
  · have hs : (-1 : ℝ) ^ n * (-1) ^ (n + m) = 1 := by
      rw [pow_add, hm.neg_one_pow, mul_one, ← mul_pow]
      norm_num
    dsimp only [firstError]
    rw [← mul_assoc, ← mul_div_assoc, hs, one_div]
    positivity
  · simp only [firstError, firstTerm, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, one_div, abs_of_nonneg hA, abs_of_nonneg hB, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [pow_succ]
    simp only [neg_mul] at hAB
    have htwo : (0 : ℝ) < 2 ^ m := by positivity
    field_simp
    nlinarith

/-- The second finite transformation of the actual first residual.
Olver, Chapter 14, §7.3, pp. 542–543. -/
theorem firstError_eq_sum_secondTerm_add_error (n m l : ℕ) {x : ℝ} (hx : 0 < x) :
    firstError n m x = (∑ j ∈ Finset.range l, secondTerm n m j x) +
      secondError n m l x := by
  have hstep (j : ℕ) : secondError n m j x =
      secondTerm n m j x + secondError n m (j + 1) x := by
    have hi := integrable_quotient n m j hx
    have hn := integrable_quotient n m (j + 1) hx
    have he : 4 * (∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j / (1 + t)) +
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ (j + 1) / (1 + t)) =
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j := by
      rw [← integral_const_mul, ← integral_add (hi.const_mul 4) hn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [pow_succ]
      have ht0 : 1 + t ≠ 0 := by linarith [ht]
      field_simp
      ring
    have he' : (∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j / (1 + t)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ j) -
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ (j + 1) / (1 + t))) / 4 := by
      linarith
    dsimp only [secondError, secondTerm]
    rw [he', show m + 2 * (j + 1) = (m + 2 * j) + 2 by omega]
    simp only [pow_add, pow_succ]
    norm_num only [neg_mul, one_mul]
    field_simp
    ring
  have hzero : secondError n m 0 x = firstError n m x := by
    simp [secondError, firstError]
  rw [← hzero]
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ, add_assoc, ← hstep, ← ih]

/-- At two even truncations the second residual has the omitted term's sign
and at most four times its magnitude. Olver, Chapter 14, §7.3, pp. 542–543. -/
theorem secondError_sign_and_abs_le (n : ℕ) {m l : ℕ} (hm : Even m) (hl : Even l)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ (-1 : ℝ) ^ n * secondError n m l x ∧
      |secondError n m l x| ≤ 4 * |secondTerm n m l x| := by
  have hi := integrable_quotient n m l hx
  have hj := integrable_numerator n m l hx
  have hp (t : ℝ) (ht : 0 < t) :
      0 ≤ Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l :=
    mul_nonneg (mul_nonneg (by positivity) (hm.pow_nonneg _)) (hl.pow_nonneg _)
  have hA : 0 ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (hp t ht) (by linarith [ht])
  have hB : 0 ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hp t ht
  have hAB : (∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l / (1 + t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ n * (t - 1) ^ m * (t - 3) ^ l := by
    apply integral_mono_ae hi hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_le_self (hp t ht) (by linarith [ht])
  constructor
  · have hs : (-1 : ℝ) ^ n * (-1) ^ (n + m + l) = 1 := by
      rw [pow_add, pow_add, hl.neg_one_pow, hm.neg_one_pow, mul_one, mul_one, ← mul_pow]
      norm_num
    dsimp only [secondError]
    rw [← mul_assoc, ← mul_div_assoc, hs, one_div]
    positivity
  · simp only [secondError, secondTerm, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, one_div, abs_of_nonneg hA, abs_of_nonneg hB, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [pow_add]
    norm_num only [pow_two]
    simp only [neg_mul] at hAB
    have htwo : (0 : ℝ) < 2 ^ (m + 2 * l) := by positivity
    field_simp
    nlinarith

end DLMF.Confluent.ExponentialEulerRemainder
