/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import DLMF.GeneralizedHypergeometric.AskeyGasperSum
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.GaussCoefficients
import DLMF.Hypergeometric.Clausen
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Askey–Gasper inequality

The Askey–Gasper polynomial is a positive linear combination of Clausen
squares. The last square is either `1` or `1-x`, so its coefficient supplies
a strictly positive lower bound that persists at the removable value `α=-1`.
DLMF 16.23.1 and Askey–Gasper, *Positive Jacobi polynomial sums II*.
-/

public noncomputable section

open Complex Filter Finset Polynomial
open scoped Real Nat Topology

namespace DLMF.Hypergeometric

/-- Cancel the removable upper/lower parameter collision before evaluating the terminating
Askey-Gasper coefficient; in particular alpha=-1 is retained. -/
@[expose]
def askeyGasperPolynomial (n : ℕ) (α x : ℝ) : ℝ :=
  1+∑ k∈Finset.range n,
    (ascPochhammer ℝ (k+1)).eval (-(n:ℝ))*
      (ascPochhammer ℝ (k+1)).eval ((n:ℝ)+α+2)/
      ((α+2*(k+1)+1)*(ascPochhammer ℝ k).eval (α+2)*((k+1)!:ℝ))*x^(k+1)

namespace AskeyGasper

local notation "P" => pochhammer
/-- Rising factorial of a real parameter. -/
private abbrev realPochhammer (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

/-- Casting the real rising factorial to ℂ. -/
private theorem ofReal_ascPochhammer (a : ℝ) (n : ℕ) : (realPochhammer a n : ℂ) = P (a : ℂ) n := by
  induction n with
  | zero => simp [realPochhammer, pochhammer_zero]
  | succ n ih =>
    rw [realPochhammer, ascPochhammer_succ_eval, ofReal_mul, ih, pochhammer_succ, ofReal_add,
      ofReal_natCast]

/-- Positivity of rising factorials at positive parameters. -/
private theorem ascPochhammer_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < realPochhammer a n := by
  induction n with
  | zero => simp [realPochhammer]
  | succ n ih =>
    rw [realPochhammer, ascPochhammer_succ_eval]
    exact mul_pos ih (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))

/-- Continuity of the rising factorial in its argument. -/
private theorem continuous_ascPochhammer (n : ℕ) : Continuous (fun x : ℝ => realPochhammer x n) :=
  (ascPochhammer ℝ n).continuous

/-- Ratio factor in the Askey–Gasper weights. -/
private def weightRatio (ℓ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * realPochhammer (2 * ℓ + 1) m / realPochhammer (ℓ + 1) m

/-- Positivity of the weight ratio. -/
private theorem weightRatio_pos {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (m : ℕ) : 0 < weightRatio ℓ m := by
  cases m with
  | zero => exact one_pos
  | succ m =>
    dsimp only [weightRatio]
    exact div_pos (mul_pos (by norm_num) (ascPochhammer_pos (by linarith) m))
      (ascPochhammer_pos (by linarith) m)

/-- Continuity of the weight ratio at admissible parameters. -/
private theorem continuousAt_weightRatio (m : ℕ) : ContinuousAt (fun ℓ => weightRatio ℓ m) 0 := by
  cases m with
  | zero => exact continuousAt_const
  | succ m =>
    dsimp only [weightRatio]
    apply ContinuousAt.div
    · exact ((continuous_ascPochhammer m).comp (by fun_prop)).continuousAt.const_mul 2
    · exact ((continuous_ascPochhammer m).comp (by fun_prop)).continuousAt
    · simpa only [zero_add] using (ascPochhammer_pos (a := 1) one_pos m).ne'

/-- Complexification of the real weight ratio. -/
private theorem ofReal_weightRatio {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (m : ℕ) :
    (weightRatio ℓ m : ℂ) = P (2 * (ℓ : ℂ)) m / P (ℓ : ℂ) m := by
  cases m with
  | zero => simp [weightRatio, pochhammer_zero]
  | succ m =>
    simp only [weightRatio, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_ascPochhammer,
      ofReal_add, ofReal_one, pochhammer_succ_left]
    have h := pochhammer_ne_zero_of_re_pos (z := (ℓ : ℂ) + 1)
      (by simp; linarith) m
    field_simp [ofReal_ne_zero.mpr h₀, h]

/-- Real coefficient weighting a square in the Askey–Gasper expansion. -/
private def weight (ℓ : ℝ) (n j : ℕ) : ℝ :=
  (realPochhammer (1 / 2) j / j.factorial) *
    (realPochhammer (ℓ + 1 / 2) (n - j) / realPochhammer (ℓ + 1) (n - j)) *
    (realPochhammer (ℓ + 1) (n - 2 * j) * weightRatio ℓ (n - 2 * j) / (n - 2 * j).factorial)

/-- Positivity of each square weight. -/
private theorem weight_pos {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (n j : ℕ) : 0 < weight ℓ n j := by
  unfold weight
  have h₁ (k : ℕ) : 0 < realPochhammer (ℓ + 1) k := ascPochhammer_pos (by linarith) k
  have h₂ (k : ℕ) : 0 < realPochhammer (ℓ + 1 / 2) k := ascPochhammer_pos (by linarith) k
  have h₃ : 0 < realPochhammer (1 / 2) j := ascPochhammer_pos (by norm_num) j
  have h₄ := weightRatio_pos hℓ (n - 2 * j)
  exact mul_pos (mul_pos (div_pos h₃ (by positivity)) (div_pos (h₂ _) (h₁ _)))
    (div_pos (mul_pos (h₁ _) h₄) (by positivity))

/-- Continuity of the square weights in the parameter. -/
private theorem continuousAt_weight (n j : ℕ) : ContinuousAt (fun ℓ => weight ℓ n j) 0 := by
  unfold weight
  have h₁ (k : ℕ) : Continuous (fun ℓ : ℝ => realPochhammer (ℓ + 1) k) :=
    (continuous_ascPochhammer k).comp (by fun_prop)
  have h₂ : Continuous (fun ℓ : ℝ => realPochhammer (ℓ + 1 / 2) (n - j)) :=
    (continuous_ascPochhammer _).comp (by fun_prop)
  have hDen : realPochhammer (0 + 1) (n - j) ≠ 0 := by
    simpa only [zero_add] using (ascPochhammer_pos (a := 1) one_pos (n - j)).ne'
  exact (continuousAt_const.mul (h₂.continuousAt.div (h₁ _).continuousAt hDen)).mul
    (((h₁ _).continuousAt.mul (continuousAt_weightRatio _)).div_const _)

/-- Complexification of the real square weights. -/
private theorem ofReal_weight {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (n j : ℕ) :
    (weight ℓ n j : ℂ) = squareWeight (ℓ : ℂ) n j := by
  simp only [weight, squareWeight, ofReal_div, ofReal_mul, ofReal_add,
    ofReal_ascPochhammer, ofReal_one, ofReal_ofNat, ofReal_natCast,
    ofReal_weightRatio hℓ h₀]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Successive coefficient relation for the Askey–Gasper polynomial. -/
private theorem coefficient_succ {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (n k : ℕ) :
    coefficient (ℓ : ℂ) n (k + 1) =
      P (-(n : ℂ)) (k + 1) * P ((n : ℂ) + 2 * ℓ + 1) (k + 1) /
        ((2 * (ℓ : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)) * P (2 * (ℓ : ℂ) + 1) k * (k + 1).factorial) := by
  have hl : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₀
  have hP₁ : P ((ℓ : ℂ) + 1) k ≠ 0 := pochhammer_ne_zero_of_re_pos (by simp; linarith) k
  have hP₂ : P (2 * (ℓ : ℂ) + 1) k ≠ 0 := pochhammer_ne_zero_of_re_pos (by simp; linarith) k
  have hk : (ℓ : ℂ) + 1 + (k : ℂ) ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    simp only [add_re, ofReal_re, natCast_re, one_re, zero_re] at H'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold coefficient
  rw [pochhammer_succ_left (ℓ : ℂ), pochhammer_succ_left (2 * (ℓ : ℂ)),
    pochhammer_succ ((ℓ : ℂ) + 1), show 2 * (ℓ : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) =
      2 * ((ℓ : ℂ) + 1 + k) by push_cast; ring]
  field_simp [hl, hP₁, hP₂, hk, hf]

/-- Evaluate the polynomial by its finite coefficient sum. -/
private theorem polynomial_eq_sum {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (n : ℕ) (x : ℝ) :
    (askeyGasperPolynomial n (2 * ℓ - 1) x : ℂ) =
      ∑ k ∈ range (n + 1), coefficient (ℓ : ℂ) n k * (x : ℂ) ^ k := by
  rw [sum_range_succ']
  simp only [askeyGasperPolynomial, ofReal_add, Complex.ofReal_sum, ofReal_one,
    pow_zero, mul_one, show coefficient (ℓ : ℂ) n 0 = 1 by simp [coefficient, pochhammer_zero]]
  rw [add_comm (1 : ℂ)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [ofReal_mul, ofReal_div, ofReal_neg, ofReal_natCast, ofReal_add, ofReal_sub,
    ofReal_one, ofReal_ofNat, ofReal_ascPochhammer, ofReal_pow, coefficient_succ hℓ h₀]
  have hA : (n : ℂ) + (2 * (ℓ : ℂ) - 1) + 2 = (n : ℂ) + 2 * ℓ + 1 := by ring
  have hB : 2 * (ℓ : ℂ) - 1 + 2 = 2 * (ℓ : ℂ) + 1 := by ring
  have hC : 2 * (ℓ : ℂ) - 1 + 2 * ((k : ℂ) + 1) + 1 =
      2 * (ℓ : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hA, hB, hC]

/-- Truncated coefficient sum representing a hypergeometric square. -/
private def squareValue (ℓ : ℝ) (n m : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), squareCoefficient (ℓ : ℂ) m k * (x : ℂ) ^ k

/-- Reduce the square sum to its degree. -/
private theorem squareValue_degree {ℓ x : ℝ} {n m : ℕ} (hm : m ≤ n) :
    squareValue ℓ n m x = squareValue ℓ m m x := by
  unfold squareValue
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro k _ hkm
  have hk : m < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hkm
  rw [squareCoefficient_eq_zero hk, zero_mul]

/-- The ordinary hypergeometric value has zero imaginary part. -/
private theorem ordinary_im_eq_zero {a b c x : ℝ} (hx : ‖(x : ℂ)‖ < 1) :
    (₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).im = 0 := by
  have h := ((hasFPowerSeriesOnBall_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ)).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hx)).mapL Complex.imCLM
  refine h.unique (hasSum_zero.congr_fun fun k => ?_)
  change (gaussHypergeometricCoeff (a : ℂ) (b : ℂ) (c : ℂ) k * (x : ℂ) ^ k).im = 0
  simp only [gaussHypergeometricCoeff, ← ofReal_ascPochhammer, ← ofReal_natCast,
    ← ofReal_mul, ← ofReal_div, ← ofReal_pow, ofReal_im]

/-- Nonnegativity of the hypergeometric square. -/
private theorem squareValue_nonneg {ℓ x : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    (hx : ‖(x : ℂ)‖ < 1) {n m : ℕ} (hm : m ≤ n) : 0 ≤ (squareValue ℓ n m x).re := by
  let a : ℝ := -(m : ℝ) / 2
  let b : ℝ := ((m : ℝ) + 2 * ℓ) / 2
  have hC : (a : ℂ) + (b : ℂ) + 1 / 2 = (ℓ : ℂ) + 1 / 2 := by
    dsimp only [a, b]
    push_cast
    ring
  have hD : 2 * (a : ℂ) + 2 * (b : ℂ) = 2 * (ℓ : ℂ) := by
    dsimp only [a, b]
    push_cast
    ring
  have hc : ∀ k : ℕ, (a : ℂ) + (b : ℂ) + 1 / 2 ≠ -k := by
    rw [hC]
    exact Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hd : ∀ k : ℕ, 2 * (a : ℂ) + 2 * (b : ℂ) ≠ -k := by
    rw [hD]
    exact (parameter_regular ℓ hℓ h₀).2
  have hCl (k : ℕ) : clausenCoeff (a : ℂ) (b : ℂ) k = squareCoefficient (ℓ : ℂ) m k := by
    unfold clausenCoeff squareCoefficient
    have ha : 2 * (a : ℂ) = -(m : ℂ) := by dsimp only [a]; push_cast; ring
    have hb : 2 * (b : ℂ) = (m : ℂ) + 2 * ℓ := by dsimp only [b]; push_cast; ring
    have hA : (a : ℂ) + (b : ℂ) = (ℓ : ℂ) := by linear_combination hC
    rw [hD, hC, hA, ha, hb]
  have hSum := (clausen_formula hc hd hx).tsum_eq
  simp only [hCl, hC] at hSum
  have hF : squareValue ℓ n m x = ₂F₁ (a : ℂ) (b : ℂ) ((ℓ : ℂ) + 1 / 2) (x : ℂ) ^ 2 := by
    rw [← hSum, squareValue]
    symm
    apply tsum_eq_sum
    intro k hk
    have hnk : n < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    rw [squareCoefficient_eq_zero (hm.trans_lt hnk), zero_mul]
  have hi : (₂F₁ (a : ℂ) (b : ℂ) ((ℓ : ℂ) + 1 / 2) (x : ℂ)).im = 0 := by
    rw [show (ℓ : ℂ) + 1 / 2 = ((ℓ + 1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact ordinary_im_eq_zero hx
  rw [hF, pow_two, Complex.mul_re, hi, zero_mul, sub_zero, ← pow_two]
  exact sq_nonneg _

/-- Last square contribution, equal to one or one minus x according to parity. -/
private def lastSquare (n : ℕ) (x : ℝ) : ℝ :=
  if n - 2 * (n / 2) = 0 then 1 else 1 - x

/-- Strict positivity of the last square. -/
private theorem lastSquare_pos (n : ℕ) {x : ℝ} (hx : x < 1) : 0 < lastSquare n x := by
  unfold lastSquare
  split_ifs
  · exact one_pos
  · exact sub_pos.mpr hx

/-- Evaluate the final square in the expansion. -/
private theorem squareValue_last {ℓ x : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (n : ℕ) :
    squareValue ℓ n (n - 2 * (n / 2)) x = (lastSquare n x : ℂ) := by
  let m := n - 2 * (n / 2)
  have hm : m ≤ n := Nat.sub_le ..
  have hm₁ : m ≤ 1 := by dsimp only [m]; omega
  change squareValue ℓ n m x = ((if m = 0 then 1 else 1 - x : ℝ) : ℂ)
  rw [squareValue_degree hm]
  have hzero (r : ℕ) : squareCoefficient (ℓ : ℂ) r 0 = 1 := by
    simp only [squareCoefficient, pochhammer_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₁ with h | h
  · rw [h, ite_eq_left rfl]
    simp only [squareValue, zero_add, sum_range_one, hzero, pow_zero, mul_one, ofReal_one]
  · have hℓ₀ : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₀
    have hℓ' : (ℓ : ℂ) + 1 / 2 ≠ 0 := by
      intro H
      have H' := congrArg Complex.re H
      simp only [add_re, ofReal_re, div_ofNat_re, one_re, zero_re] at H'
      linarith
    have h₂ : (1 : ℂ) + 2 * (ℓ : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + 2 * (ℓ : ℂ) = 2 * ((ℓ : ℂ) + 1 / 2) by ring]
      exact mul_ne_zero (by norm_num) hℓ'
    have h₁ : squareCoefficient (ℓ : ℂ) 1 1 = -1 := by
      simp only [squareCoefficient, Nat.cast_one, pochhammer_one, Nat.factorial_one, mul_one]
      rw [show (ℓ : ℂ) + 1 / 2 = (1 + 2 * (ℓ : ℂ)) / 2 by ring]
      field_simp [hℓ₀, h₂]
    rw [h, ite_eq_right one_ne_zero]
    simp only [squareValue, sum_range_succ, sum_range_zero, zero_add, h₁, pow_one,
      hzero, mul_one, pow_zero, ofReal_sub, ofReal_one]
    ring

/-- Overall rising factorial normalization of the expansion. -/
private def scale (ℓ : ℝ) (n : ℕ) : ℝ := realPochhammer (2 * ℓ + 1) n / (n.factorial : ℝ)

/-- Positivity of the normalization. -/
private theorem scale_pos {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (n : ℕ) : 0 < scale ℓ n :=
  div_pos (ascPochhammer_pos (by linarith) n) (by positivity)

/-- Continuity of the normalization. -/
private theorem continuousAt_scale (n : ℕ) : ContinuousAt (fun ℓ => scale ℓ n) 0 :=
  ((continuous_ascPochhammer n).comp (by fun_prop)).continuousAt.div_const _

/-- Expand the Askey–Gasper polynomial into weighted squares. -/
private theorem expansion {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0) (n : ℕ) (x : ℝ) :
    (scale ℓ n * askeyGasperPolynomial n (2 * ℓ - 1) x : ℝ) =
      (∑ j ∈ range (n / 2 + 1), (weight ℓ n j : ℂ) * squareValue ℓ n (n - 2 * j) x).re := by
  have hScale : (scale ℓ n : ℂ) = P (2 * (ℓ : ℂ) + 1) n / (n.factorial : ℂ) := by
    simp only [scale, ofReal_div, ofReal_ascPochhammer, ofReal_add, ofReal_mul,
      ofReal_ofNat, ofReal_one, ofReal_natCast]
  have h : ((scale ℓ n * askeyGasperPolynomial n (2 * ℓ - 1) x : ℝ) : ℂ) =
      ∑ j ∈ range (n / 2 + 1), (weight ℓ n j : ℂ) * squareValue ℓ n (n - 2 * j) x := by
    rw [ofReal_mul, hScale, polynomial_eq_sum hℓ h₀, mul_sum]
    simp_rw [ofReal_weight hℓ h₀, squareValue, mul_sum, ← mul_assoc]
    rw [sum_comm (s := range (n / 2 + 1)) (t := range (n + 1))]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_mul, sum_squareWeights_coefficient hℓ h₀ (Nat.le_of_lt_succ (mem_range.mp hk))]
  simpa only [ofReal_re] using congrArg Complex.re h

/-- Lower bound from the final square for nonzero parameter. -/
private theorem lower_bound_of_ne_zero {ℓ x : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    (hx : ‖(x : ℂ)‖ < 1) (n : ℕ) :
    weight ℓ n (n / 2) * lastSquare n x ≤ scale ℓ n * askeyGasperPolynomial n (2 * ℓ - 1) x := by
  rw [expansion hℓ h₀]
  simp only [Complex.re_sum, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have h := Finset.single_le_sum (f := fun j =>
    weight ℓ n j * (squareValue ℓ n (n - 2 * j) x).re)
    (fun j _ => mul_nonneg (weight_pos hℓ n j).le (squareValue_nonneg hℓ h₀ hx (Nat.sub_le ..)))
    (Finset.mem_range.mpr (Nat.lt_succ_self (n / 2)))
  simpa only [squareValue_last hℓ h₀, ofReal_re] using h

/-- Continuous dependence of the polynomial on the parameter. -/
private theorem continuousAt_polynomial (n : ℕ) (x : ℝ) :
    ContinuousAt (fun ℓ : ℝ => askeyGasperPolynomial n (2 * ℓ - 1) x) 0 := by
  unfold askeyGasperPolynomial
  apply ContinuousAt.add continuousAt_const
  apply tendsto_finsetSum
  intro k _
  let a (ℓ : ℝ) := realPochhammer ((n : ℝ) + (2 * ℓ - 1) + 2) (k + 1)
  let b (ℓ : ℝ) := realPochhammer (2 * ℓ - 1 + 2) k
  let c (ℓ : ℝ) := (2 * ℓ - 1 + 2 * ((k : ℝ) + 1) + 1) * b ℓ * ((k + 1).factorial : ℝ)
  have ha : Continuous a := (continuous_ascPochhammer _).comp (by fun_prop)
  have hb : Continuous b := (continuous_ascPochhammer _).comp (by fun_prop)
  have hc : Continuous c := (continuous_id.const_mul 2 |>.sub continuous_const |>.add
    continuous_const |>.add continuous_const |>.mul hb |>.mul continuous_const)
  have hbn : 0 < b 0 := by
    change 0 < realPochhammer (2 * 0 - 1 + 2) k
    rw [show (2 * 0 - 1 + 2 : ℝ) = 1 by norm_num]
    exact ascPochhammer_pos one_pos k
  have hcn : c 0 ≠ 0 := by
    dsimp only [c]
    have H : (0 : ℝ) < 2 * 0 - 1 + 2 * ((k : ℝ) + 1) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (mul_pos (mul_pos H hbn) (by positivity)).ne'
  change ContinuousAt (fun ℓ => realPochhammer (-(n : ℝ)) (k + 1) * a ℓ / c ℓ * x ^ (k + 1)) 0
  exact ((continuousAt_const.mul ha.continuousAt).div hc.continuousAt hcn).mul continuousAt_const

/-- Extend the lower bound to parameter zero. -/
private theorem lower_bound_at_zero (n : ℕ) {x : ℝ} (hx : ‖(x : ℂ)‖ < 1) :
    weight 0 n (n / 2) * lastSquare n x ≤ scale 0 n * askeyGasperPolynomial n (2 * 0 - 1) x := by
  have hL := ((continuousAt_weight n (n / 2)).mul_const (lastSquare n x)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hR := ((continuousAt_scale n).mul (continuousAt_polynomial n x)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  apply le_of_tendsto_of_tendsto hL hR
  have hN : ∀ᶠ ℓ : ℝ in 𝓝[≠] 0, -1 / 2 < ℓ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have h₀ : ∀ᶠ ℓ : ℝ in 𝓝[≠] 0, ℓ ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hN, h₀] with ℓ hℓ h₀
  exact lower_bound_of_ne_zero hℓ h₀ hx n

end AskeyGasper

/-- The analytical positivity inequality retained independently of its application discussion. -/
@[dlmf 16.23.E1]
theorem askeyGasperPolynomial_pos (n : ℕ) {α x : ℝ} (hα : -2<α) (hx : 0≤x) (hx1 : x<1) :
    0<askeyGasperPolynomial n α x := by
  let ℓ := (α + 1) / 2
  have hℓ : -1 / 2 < ℓ := by dsimp only [ℓ]; linarith
  have hx' : ‖(x : ℂ)‖ < 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hx1
  have hB : AskeyGasper.weight ℓ n (n / 2) * AskeyGasper.lastSquare n x ≤
      AskeyGasper.scale ℓ n * askeyGasperPolynomial n (2 * ℓ - 1) x := by
    rcases eq_or_ne ℓ 0 with h | h
    · rw [h]
      exact AskeyGasper.lower_bound_at_zero n hx'
    · exact AskeyGasper.lower_bound_of_ne_zero hℓ h hx' n
  have hPos := (mul_pos (AskeyGasper.weight_pos hℓ n (n / 2))
    (AskeyGasper.lastSquare_pos n hx1)).trans_le hB
  have hS := AskeyGasper.scale_pos hℓ n
  rw [show 2 * ℓ - 1 = α by dsimp only [ℓ]; ring] at hPos
  exact pos_of_mul_pos_right hPos hS.le

end DLMF.Hypergeometric
