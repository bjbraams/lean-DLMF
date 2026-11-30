/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Basic.Polynomials
import DLMF.BernoulliEuler.Properties.DifferenceAndMultiplication
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Bernoulli and Euler special values and umbral identities

The values at small rational arguments and the symbolic substitutions
`(B(x))^n = B_n(x)` and `(E(x))^n = E_n(x)` follow DLMF 24.4.25–24.4.33
and §24.4(viii).

## Main results

* `bernoulliPolyB_zero_one`.
* `eulerPolyE_zero_one`.
* `umbralBernoulli`.
* `umbralEuler`.
-/

public noncomputable section

open Polynomial (aeval X C)
open Finset
open scoped Nat Real Polynomial

namespace DLMF.BernoulliEuler

/-- **DLMF 24.4.25**: `Bₙ(0) = (-1)ⁿ Bₙ(1) = Bₙ`. -/
@[dlmf 24.4.E25]
theorem bernoulliPolyB_zero_one (n : ℕ) :
    bernoulliPolyB n 0 = (-1) ^ n * bernoulliPolyB n 1 ∧
      (-1) ^ n * bernoulliPolyB n 1 = (bernoulli n : ℂ) := by
  have h1 : bernoulliPolyB n 1 = (bernoulli' n : ℂ) := by
    have := bernoulliPolyB_ratCast n 1
    push_cast at this
    rw [this, Polynomial.bernoulli_eval_one]
  have h2 : (-1 : ℂ) ^ n * bernoulliPolyB n 1 = (bernoulli n : ℂ) := by
    rw [h1, bernoulli'_eq_bernoulli]; push_cast
    rw [← mul_assoc, ← mul_pow]; norm_num
  exact ⟨by rw [h2, bernoulliPolyB_zero_arg], h2⟩

/-- **DLMF 24.4.26**: `Eₙ(0) = -Eₙ(1) = -(2/(n+1))(2ⁿ⁺¹ - 1)Bₙ₊₁` for `n > 0`. -/
@[dlmf 24.4.E26]
theorem eulerPolyE_zero_one {n : ℕ} (hn : 0 < n) :
    eulerPolyE n 0 = -eulerPolyE n 1 ∧
      -eulerPolyE n 1 = -(2 / (n + 1)) * (2 ^ (n + 1) - 1) * (bernoulli (n + 1) : ℂ) := by
  have h01 : eulerPolyE n 1 + eulerPolyE n 0 = 0 := by
    have := Polynomial.euler_eval_one_add_eval_zero n
    rw [zero_pow hn.ne', mul_zero] at this
    rw [show (1 : ℂ) = ((1 : ℚ) : ℂ) by norm_num, show (0 : ℂ) = ((0 : ℚ) : ℂ) by norm_num,
      eulerPolyE_ratCast, eulerPolyE_ratCast]
    exact_mod_cast this
  have h0 : eulerPolyE n 0 = -(2 / (n + 1)) * (2 ^ (n + 1) - 1) * (bernoulli (n + 1) : ℂ) := by
    have h := eulerPolyE_eq_bernoulliPolyB_sub n 0
    have hhalf : bernoulliPolyB (n + 1) (1 / 2) =
        ((2 / 2 ^ (n + 1) - 1) * bernoulli (n + 1) : ℝ) := by
      rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, bernoulliPolyB_ofReal,
        bernoulliFun_eval_half]
    simp only [zero_div, zero_add, bernoulliPolyB_zero_arg] at h
    rw [h, hhalf]
    have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring
  exact ⟨by linear_combination h01, by linear_combination -h01 + h0⟩

/-- **DLMF 24.4.27**: `Bₙ(1/2) = -(1 - 2^{1-n}) Bₙ`. -/
@[dlmf 24.4.E27]
theorem bernoulliPolyB_half (n : ℕ) :
    bernoulliPolyB n (1 / 2) = -(1 - (2 : ℂ) ^ (1 - (n : ℤ))) * bernoulli n := by
  rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, bernoulliPolyB_ofReal,
    bernoulliFun_eval_half]
  push_cast
  rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast]
  ring

/-- **DLMF 24.4.28**: `Eₙ(1/2) = 2⁻ⁿ Eₙ`. -/
@[dlmf 24.4.E28]
theorem eulerPolyE_half_eq_inv_two_pow_mul (n : ℕ) :
    eulerPolyE n (1 / 2) = (2 : ℂ)⁻¹ ^ n * eulerNumber n := by
  rw [eulerPolyE_half, inv_pow]; ring

/-- **DLMF 24.4.29**: `B₂ₙ(1/3) = B₂ₙ(2/3) = -(1/2)(1 - 3^{1-2n}) B₂ₙ`. -/
@[dlmf 24.4.E29]
theorem bernoulliPolyB_third (n : ℕ) :
    bernoulliPolyB (2 * n) (1 / 3) = bernoulliPolyB (2 * n) (2 / 3) ∧
      bernoulliPolyB (2 * n) (2 / 3) =
        -(1 / 2) * (1 - (3 : ℂ) ^ (1 - 2 * (n : ℤ))) * bernoulli (2 * n) := by
  have hsym : bernoulliPolyB (2 * n) (1 / 3) = bernoulliPolyB (2 * n) (2 / 3) := by
    have := bernoulliPolyB_one_sub (2 * n) (1 / 3)
    rw [show (1 : ℂ) - 1 / 3 = 2 / 3 by norm_num, pow_mul] at this
    rw [this]; norm_num
  refine ⟨hsym, ?_⟩
  have h := bernoulliPolyB_mul (2 * n) (m := 3) (by norm_num) 0
  simp only [sum_range_succ, sum_range_zero, mul_zero, zero_add, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_div, bernoulliPolyB_zero_arg] at h
  rw [hsym] at h
  rw [zpow_sub₀ (by norm_num : (3 : ℂ) ≠ 0), zpow_one, show (2 : ℤ) * n = ((2 * n : ℕ) : ℤ) by
    push_cast; ring, zpow_natCast]
  have h3 : (3 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  field_simp at h
  linear_combination (-1 : ℂ) * h

/-- **DLMF 24.4.31**: `Bₙ(1/4) = (-1)ⁿ Bₙ(3/4) = -(1 - 2^{1-n})Bₙ/2ⁿ - n Eₙ₋₁/4ⁿ`, `n ≥ 1`. -/
@[dlmf 24.4.E31]
theorem bernoulliPolyB_quarter {n : ℕ} (hn : 1 ≤ n) :
    bernoulliPolyB n (1 / 4) = (-1) ^ n * bernoulliPolyB n (3 / 4) ∧
      (-1) ^ n * bernoulliPolyB n (3 / 4) =
        -(1 - (2 : ℂ) ^ (1 - (n : ℤ))) / 2 ^ n * bernoulli n - n / 4 ^ n * eulerNumber (n - 1) := by
  have hsym : bernoulliPolyB n (1 / 4) = (-1) ^ n * bernoulliPolyB n (3 / 4) := by
    have := bernoulliPolyB_one_sub n (1 / 4)
    rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num] at this
    rw [this, ← mul_assoc, ← mul_pow]; norm_num
  refine ⟨hsym, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← hsym, Nat.add_sub_cancel]
  have h := eulerPolyE_eq_two_div_mul_bernoulliPolyB_sub k (1 / 2)
  rw [eulerPolyE_half, show (1 : ℂ) / 2 / 2 = 1 / 4 by norm_num, bernoulliPolyB_half] at h
  have hz : (2 : ℂ) ^ (1 - ((k + 1 : ℕ) : ℤ)) = 2 / 2 ^ (k + 1) := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
  rw [hz] at h ⊢
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [show (4 : ℂ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) by rw [← mul_pow]; norm_num]
  push_cast
  field_simp at h ⊢
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h2)
  linear_combination h

/-- **DLMF 24.4.32**: `B₂ₙ(1/6) = B₂ₙ(5/6) = (1/2)(1 - 2^{1-2n})(1 - 3^{1-2n}) B₂ₙ`. -/
@[dlmf 24.4.E32]
theorem bernoulliPolyB_sixth (n : ℕ) :
    bernoulliPolyB (2 * n) (1 / 6) = bernoulliPolyB (2 * n) (5 / 6) ∧
      bernoulliPolyB (2 * n) (5 / 6) = 1 / 2 * (1 - (2 : ℂ) ^ (1 - 2 * (n : ℤ))) *
        (1 - (3 : ℂ) ^ (1 - 2 * (n : ℤ))) * bernoulli (2 * n) := by
  have hsym : bernoulliPolyB (2 * n) (1 / 6) = bernoulliPolyB (2 * n) (5 / 6) := by
    have := bernoulliPolyB_one_sub (2 * n) (1 / 6)
    rw [show (1 : ℂ) - 1 / 6 = 5 / 6 by norm_num, pow_mul] at this
    rw [this]; norm_num
  refine ⟨hsym, ?_⟩
  obtain ⟨h13, h3v⟩ := bernoulliPolyB_third n
  have h := bernoulliPolyB_eq_half (2 * n) (1 / 3)
  rw [show (1 : ℂ) / 3 / 2 = 1 / 6 by norm_num, show (1 : ℂ) / 6 + 1 / 2 = 2 / 3 by norm_num,
    hsym, h13] at h
  have hz : ∀ b : ℂ, b ≠ 0 → b ^ (1 - 2 * (n : ℤ)) = b / b ^ (2 * n) := fun b hb => by
    rw [zpow_sub₀ hb, zpow_one, show (2 : ℤ) * n = ((2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [hz 2 (by norm_num), hz 3 (by norm_num)]
  rw [h3v, hz 3 (by norm_num)] at h
  have h2 : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp at h ⊢
  linear_combination -h

/-- **DLMF 24.4.33**: `E₂ₙ(1/6) = E₂ₙ(5/6) = (1 + 3^{-2n}) E₂ₙ/2^{2n+1}`. -/
@[dlmf 24.4.E33]
theorem eulerPolyE_sixth (n : ℕ) :
    eulerPolyE (2 * n) (1 / 6) = eulerPolyE (2 * n) (5 / 6) ∧
      eulerPolyE (2 * n) (5 / 6) =
        (1 + (3 : ℂ)⁻¹ ^ (2 * n)) / 2 ^ (2 * n + 1) * eulerNumber (2 * n) := by
  have hsym : eulerPolyE (2 * n) (1 / 6) = eulerPolyE (2 * n) (5 / 6) := by
    have := eulerPolyE_one_sub (2 * n) (1 / 6)
    rw [show (1 : ℂ) - 1 / 6 = 5 / 6 by norm_num, pow_mul] at this
    rw [this]; norm_num
  refine ⟨hsym, ?_⟩
  have h := eulerPolyE_mul_of_odd (2 * n) (m := 3) (by decide) (1 / 6)
  simp only [sum_range_succ, sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  norm_num at h
  rw [hsym, eulerPolyE_half] at h
  have h2 : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [inv_pow, pow_succ]
  field_simp at h ⊢
  linear_combination -h

/-- **DLMF 24.4.30**: `E₂ₙ₋₁(1/3) = -E₂ₙ₋₁(2/3) = -(1 - 3^{1-2n})(2²ⁿ - 1)B₂ₙ/(2n)`, `n ≥ 1`. -/
@[dlmf 24.4.E30]
theorem eulerPolyE_third {n : ℕ} (hn : 1 ≤ n) :
    eulerPolyE (2 * n - 1) (1 / 3) = -eulerPolyE (2 * n - 1) (2 / 3) ∧
      -eulerPolyE (2 * n - 1) (2 / 3) =
        -(1 - (3 : ℂ) ^ (1 - 2 * (n : ℤ))) * (2 ^ (2 * n) - 1) / (2 * n) * bernoulli (2 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hsym : eulerPolyE (2 * k + 1) (1 / 3) = -eulerPolyE (2 * k + 1) (2 / 3) := by
    have := eulerPolyE_one_sub (2 * k + 1) (1 / 3)
    rw [show (1 : ℂ) - 1 / 3 = 2 / 3 by norm_num, pow_succ, pow_mul] at this
    rw [this]; norm_num
  refine ⟨hsym, ?_⟩
  rw [← hsym]
  have h := eulerPolyE_eq_two_div_mul_bernoulliPolyB_sub (2 * k + 1) (1 / 3)
  rw [show (1 : ℂ) / 3 / 2 = 1 / 6 by norm_num, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h
  obtain ⟨h13, h3v⟩ := bernoulliPolyB_third (k + 1)
  obtain ⟨h16, h6v⟩ := bernoulliPolyB_sixth (k + 1)
  rw [h13, h3v, h16, h6v] at h
  rw [h]
  have hz : ∀ b : ℂ, b ≠ 0 → b ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) = b / b ^ (2 * (k + 1)) :=
      fun b hb => by
    rw [zpow_sub₀ hb, zpow_one, show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast]
  rw [hz 2 (by norm_num), hz 3 (by norm_num)]
  have h2 : (2 : ℂ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℂ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : 2 * (k : ℂ) + 1 + 1 ≠ 0 := by
    rw [show 2 * (k : ℂ) + 1 + 1 = 2 * (k + 1) by ring]; exact mul_ne_zero two_ne_zero hk
  push_cast
  field_simp
  ring

/-! ### Helpers for §24.4(iv) -/

/-- Splitting a sum over `range (2m)` into even and odd indices. -/
private lemma sum_range_two_mul_eq_sum_even_add_odd {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- Reindexing `Icc 1 n` to `range n`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `∑_{k ≤ 2n+1} (2n+1 choose k)(1-2^k) Bₖ 2^k = (2n+1)E₂ₙ`, the core of 24.4.16–17. -/
private lemma two_mul_add_one_mul_eulerNumber_two_mul (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℂ) * eulerNumber (2 * n) = ∑ k ∈ range (2 * n + 2),
      ((2 * n + 1).choose k : ℂ) * (1 - 2 ^ k) * bernoulli k * 2 ^ k := by
  have h1 := eulerPolyE_eq_sum_bernoulli (2 * n) (1 / 2)
  rw [eulerPolyE_half] at h1
  have hn : ((2 * n : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : ∑ k ∈ range (2 * n + 2), ((2 * n + 1).choose k : ℂ) * (1 - 2 ^ k) * bernoulli k *
      (1 / 2) ^ (2 * n + 1 - k) = (1 / 2) ^ (2 * n + 1) * ∑ k ∈ range (2 * n + 2),
      ((2 * n + 1).choose k : ℂ) * (1 - 2 ^ k) * bernoulli k * 2 ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show (1 / 2 : ℂ) ^ (2 * n + 1) = (1 / 2) ^ (2 * n + 1 - k) * (1 / 2) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
    rw [show (2 : ℂ) ^ k = 1 / (1 / 2) ^ k by rw [one_div_pow, one_div_one_div]]
    field_simp
  rw [h2] at h1
  have h3 : (2 : ℂ) ^ (2 * n) * (1 / 2) ^ (2 * n) = 1 := by rw [← mul_pow]; norm_num
  generalize (∑ k ∈ range (2 * n + 2),
      ((2 * n + 1).choose k : ℂ) * (1 - 2 ^ k) * bernoulli k * 2 ^ k) = S at h1 ⊢
  field_simp at h1
  push_cast at h1 hn ⊢
  linear_combination h1 + S * h3

/-- Splitting `range (2n+2)` when the odd terms beyond the first vanish. -/
private lemma sum_range_two_mul_add_two_of_odd_eq_zero (g : ℕ → ℂ) (n : ℕ)
    (hg : ∀ j, 1 ≤ j → g (2 * j + 1) = 0) :
    ∑ k ∈ range (2 * n + 2), g k = g 0 + g 1 + ∑ j ∈ range n, g (2 * (j + 1)) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, sum_range_two_mul_eq_sum_even_add_odd, sum_range_succ',
    sum_add_distrib, sum_congr rfl fun j _ => hg (j + 1) (by omega)]
  simp only [sum_const_zero, add_zero, mul_zero, zero_add]
  ring

/-- From `B₂ₙ₊₁(1/2) = 0`: `∑_{j=1}^{n} (2n+1 choose 2j) B₂ⱼ 2^{2j} = 2n`. -/
theorem sum_choose_bernoulli_two_mul_mul_two_pow (n : ℕ) :
    ∑ j ∈ range n, ((2 * n + 1).choose (2 * (j + 1)) : ℂ) * bernoulli (2 * (j + 1)) *
      2 ^ (2 * (j + 1)) = 2 * n := by
  have h1 := bernoulliPolyB_eq_sum (2 * n + 1) (1 / 2)
  rw [bernoulliPolyB_half] at h1
  have h0 : -(1 - (2 : ℂ) ^ (1 - ((2 * n + 1 : ℕ) : ℤ))) * (bernoulli (2 * n + 1) : ℂ) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one n) (by omega)]; simp
  rw [h0] at h1
  have h2 : ∑ k ∈ range (2 * n + 1 + 1), ((2 * n + 1).choose k : ℂ) * bernoulli k *
      (1 / 2) ^ (2 * n + 1 - k) = (1 / 2) ^ (2 * n + 1) * ∑ k ∈ range (2 * n + 2),
      ((2 * n + 1).choose k : ℂ) * bernoulli k * 2 ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show (1 / 2 : ℂ) ^ (2 * n + 1) = (1 / 2) ^ (2 * n + 1 - k) * (1 / 2) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
    rw [show (2 : ℂ) ^ k = 1 / (1 / 2) ^ k by rw [one_div_pow, one_div_one_div]]
    field_simp
  rw [h2, sum_range_two_mul_add_two_of_odd_eq_zero _ n (fun j hj => by
    rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one j) (by omega)]; simp)] at h1
  have h3 : (1 / 2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 := (mul_eq_zero.mp h1.symm).resolve_left h3
  simp only [Nat.choose_zero_right, bernoulli_zero, Nat.choose_one_right, bernoulli_one] at h4
  push_cast at h4
  linear_combination h4

/-! ### §24.4(iv) Finite expansions -/

/-- **DLMF 24.4.15**: `B₂ₙ = 2n/(2²ⁿ(2²ⁿ - 1)) ∑_{k=0}^{n-1} (2n-1 choose 2k) E₂ₖ`, `n ≥ 1`. -/
@[dlmf 24.4.E15]
theorem bernoulli_two_mul_eq_sum_euler {n : ℕ} (hn : 1 ≤ n) :
    bernoulli (2 * n) = 2 * n / (2 ^ (2 * n) * (2 ^ (2 * n) - 1)) *
      ∑ k ∈ range n, ((2 * n - 1).choose (2 * k) : ℚ) * eulerNumber (2 * k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := eulerPolyE_eq_sum (2 * m + 1) 0
  rw [(eulerPolyE_zero_one (by omega : 0 < 2 * m + 1)).1,
    (eulerPolyE_zero_one (by omega : 0 < 2 * m + 1)).2,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul_eq_sum_even_add_odd] at h1
  have hodd : ∀ j ∈ range (m + 1), ((2 * m + 1).choose (2 * j) : ℂ) *
      ((eulerNumber (2 * j) : ℂ) / 2 ^ (2 * j)) * (0 - 1 / 2) ^ (2 * m + 1 - 2 * j) +
      ((2 * m + 1).choose (2 * j + 1) : ℂ) * ((eulerNumber (2 * j + 1) : ℂ) / 2 ^ (2 * j + 1)) *
        (0 - 1 / 2) ^ (2 * m + 1 - (2 * j + 1)) =
      -(((2 * m + 1).choose (2 * j) : ℂ) * eulerNumber (2 * j)) / 2 ^ (2 * m + 1) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [eulerNumber_eq_zero_of_odd (odd_two_mul_add_one j)]
    rw [show (0 : ℂ) - 1 / 2 = -1 / 2 by ring, div_pow,
      (show Odd (2 * m + 1 - 2 * j) from ⟨m - j, by omega⟩).neg_one_pow,
      show (2 : ℂ) ^ (2 * m + 1) = 2 ^ (2 * j) * 2 ^ (2 * m + 1 - 2 * j) by
        rw [← pow_add]; congr 1; omega]
    have h4 : (2 : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5 : (2 : ℂ) ^ (2 * m + 1 - 2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp
    simp
  rw [sum_congr rfl hodd, ← sum_div, sum_neg_distrib] at h1
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have h4 : (2 : ℂ) ^ (2 * (m + 1)) - 1 ≠ 0 := by
    rw [sub_ne_zero]; norm_cast
    exact (Nat.one_lt_pow (by omega) (by norm_num)).ne'
  have : ((bernoulli (2 * (m + 1)) : ℚ) : ℂ) = ((2 * (m + 1 : ℕ) / (2 ^ (2 * (m + 1)) *
      (2 ^ (2 * (m + 1)) - 1)) * ∑ k ∈ range (m + 1), ((2 * (m + 1) - 1).choose (2 * k) : ℚ) *
        eulerNumber (2 * k) : ℚ) : ℂ) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast at h1 hm ⊢
    generalize (∑ k ∈ range (m + 1), ((2 * m + 1).choose (2 * k) : ℂ) * eulerNumber (2 * k)) = S
      at h1 ⊢
    rw [show (2 : ℂ) ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]; ring] at h1 h4 ⊢
    have h5 : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize (2 : ℂ) ^ (2 * m + 1) = P at h1 h4 h5 ⊢
    have hm2 : 2 * (m : ℂ) + 1 + 1 ≠ 0 := by
      rw [show 2 * (m : ℂ) + 1 + 1 = 2 * (m + 1) by ring]; exact mul_ne_zero two_ne_zero hm
    field_simp at h1 ⊢
    linear_combination (-1 / 2 : ℂ) * h1
  exact_mod_cast this

/-- **DLMF 24.4.16**: `E₂ₙ = 1/(2n+1) - ∑_{k=1}^{n} (2n choose 2k-1) 2²ᵏ(2²ᵏ⁻¹ - 1)B₂ₖ/k`. -/
@[dlmf 24.4.E16]
theorem eulerNumber_two_mul_eq_sum_bernoulli (n : ℕ) :
    eulerNumber (2 * n) = 1 / (2 * n + 1) - ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℚ) *
      (2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * bernoulli (2 * k) / k) := by
  have h := two_mul_add_one_mul_eulerNumber_two_mul n
  rw [sum_range_two_mul_add_two_of_odd_eq_zero _ n (fun j hj => by
    rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one j) (by omega)]; simp)] at h
  simp only [Nat.choose_zero_right, bernoulli_zero, Nat.choose_one_right, bernoulli_one,
    pow_zero, sub_self, mul_zero, zero_mul, zero_add] at h
  have h2 := sum_choose_bernoulli_two_mul_mul_two_pow n
  have hn : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have key : ((2 * n + 1 : ℕ) : ℂ) * ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℂ) *
      (2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * bernoulli (2 * k) / k) =
      ∑ j ∈ range n, (-(((2 * n + 1).choose (2 * (j + 1)) : ℂ) * (1 - 2 ^ (2 * (j + 1))) *
        bernoulli (2 * (j + 1)) * 2 ^ (2 * (j + 1))) - ((2 * n + 1).choose (2 * (j + 1)) : ℂ) *
          bernoulli (2 * (j + 1)) * 2 ^ (2 * (j + 1))) := by
    rw [sum_Icc_one_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hc := Nat.add_one_mul_choose_eq (2 * n) (2 * j + 1)
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at *
    have hc' : ((2 * n + 1 : ℕ) : ℂ) * ((2 * n).choose (2 * j + 1) : ℂ) =
        ((2 * n + 1).choose (2 * (j + 1)) : ℂ) * (2 * ((j + 1 : ℕ) : ℂ)) := by exact_mod_cast hc
    have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (2 : ℂ) ^ (2 * (j + 1)) = 2 * 2 ^ (2 * j + 1) by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]; ring]
    generalize ((2 * n).choose (2 * j + 1) : ℂ) = c at hc' ⊢
    generalize ((2 * n + 1).choose (2 * (j + 1)) : ℂ) = c' at hc' ⊢
    generalize ((j + 1 : ℕ) : ℂ) = d at hc' hj ⊢
    generalize (2 : ℂ) ^ (2 * j + 1) = q
    generalize (bernoulli (2 * (j + 1)) : ℂ) = b
    calc ((2 * n + 1 : ℕ) : ℂ) * (c * (2 * q * (q - 1) * b / d))
        = (((2 * n + 1 : ℕ) : ℂ) * c) * (2 * q * (q - 1) * b) / d := by ring
      _ = c' * (2 * d) * (2 * q * (q - 1) * b) / d := by rw [hc']
      _ = _ := by field_simp; ring
  have : ((eulerNumber (2 * n) : ℚ) : ℂ) = ((1 / (2 * n + 1) - ∑ k ∈ Icc 1 n,
      ((2 * n).choose (2 * k - 1) : ℚ) *
      (2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * bernoulli (2 * k) / k) : ℚ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ hn
    rw [mul_sub, key, h, sum_sub_distrib, sum_neg_distrib, h2]
    push_cast at hn ⊢
    field_simp; ring
  exact_mod_cast this

/-- **DLMF 24.4.17**: `E₂ₙ = 1 - ∑_{k=1}^{n} (2n choose 2k-1) 2²ᵏ(2²ᵏ - 1)B₂ₖ/(2k)`. -/
@[dlmf 24.4.E17]
theorem eulerNumber_two_mul_eq_one_sub_sum_bernoulli (n : ℕ) :
    eulerNumber (2 * n) = 1 - ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℚ) *
      (2 ^ (2 * k) * (2 ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * k)) := by
  have h := two_mul_add_one_mul_eulerNumber_two_mul n
  rw [sum_range_two_mul_add_two_of_odd_eq_zero _ n (fun j hj => by
    rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one j) (by omega)]; simp)] at h
  simp only [Nat.choose_zero_right, bernoulli_zero, Nat.choose_one_right, bernoulli_one,
    pow_zero, sub_self, mul_zero, zero_mul, zero_add] at h
  have hn : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have key : ((2 * n + 1 : ℕ) : ℂ) * ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℂ) *
      (2 ^ (2 * k) * (2 ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * k)) =
      -∑ j ∈ range n, ((2 * n + 1).choose (2 * (j + 1)) : ℂ) * (1 - 2 ^ (2 * (j + 1))) *
        bernoulli (2 * (j + 1)) * 2 ^ (2 * (j + 1)) := by
    rw [sum_Icc_one_eq_sum_range, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hc := Nat.add_one_mul_choose_eq (2 * n) (2 * j + 1)
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at *
    have hc' : ((2 * n + 1 : ℕ) : ℂ) * ((2 * n).choose (2 * j + 1) : ℂ) =
        ((2 * n + 1).choose (2 * (j + 1)) : ℂ) * (2 * ((j + 1 : ℕ) : ℂ)) := by exact_mod_cast hc
    have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    generalize ((2 * n).choose (2 * j + 1) : ℂ) = c at hc' ⊢
    generalize ((2 * n + 1).choose (2 * (j + 1)) : ℂ) = c' at hc' ⊢
    generalize ((j + 1 : ℕ) : ℂ) = d at hc' hj ⊢
    generalize (2 : ℂ) ^ (2 * (j + 1)) = q
    generalize (bernoulli (2 * (j + 1)) : ℂ) = b
    calc ((2 * n + 1 : ℕ) : ℂ) * (c * (q * (q - 1) * b / (2 * d)))
        = (((2 * n + 1 : ℕ) : ℂ) * c) * (q * (q - 1) * b) / (2 * d) := by ring
      _ = c' * (2 * d) * (q * (q - 1) * b) / (2 * d) := by rw [hc']
      _ = -(c' * (1 - q) * b * q) := by field_simp; ring
  have : ((eulerNumber (2 * n) : ℚ) : ℂ) = ((1 - ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℚ) *
      (2 ^ (2 * k) * (2 ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * k)) : ℚ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ hn
    rw [mul_sub, key, h]
    push_cast; ring
  exact_mod_cast this

/-! ### §24.4(viii) Symbolic operations -/

/-- Generic umbral functional `yⁱ ↦ F i`. -/
@[expose]
def umbralFunctional (F : ℕ → ℂ) (P : ℂ[X]) : ℂ := P.sum fun i a => a * F i

/-- The umbral functional is additive. -/
private lemma umbralFunctional_add (F : ℕ → ℂ) (p q : ℂ[X]) :
    umbralFunctional F (p + q) = umbralFunctional F p + umbralFunctional F q :=
  Polynomial.sum_add_index p q _ (fun i => by simp) (fun i a b => by ring)

/-- The umbral functional sends the monomial `a Xⁿ` to `a Fₙ`. -/
private lemma umbralFunctional_monomial (F : ℕ → ℂ) (n : ℕ) (a : ℂ) :
    umbralFunctional F (Polynomial.monomial n a) = a * F n :=
  Polynomial.sum_monomial_index _ _ (by simp)

/-- Formula under the stated hypotheses:
`umbralFunctional F (∑ i ∈ s, p i) = ∑ i ∈ s, umbralFunctional F (p i)`. -/
private lemma umbralFunctional_sum (F : ℕ → ℂ) (s : Finset ℕ) (p : ℕ → ℂ[X]) :
    umbralFunctional F (∑ i ∈ s, p i) = ∑ i ∈ s, umbralFunctional F (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [umbralFunctional]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, umbralFunctional_add, ih]

/-- Formula under the stated hypotheses:
`umbralFunctional F (C a * (X + C h) ^ n) = a * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * F k * h ^ (n
- k)`. -/
private lemma umbralFunctional_C_mul_X_add_C_pow (F : ℕ → ℂ) (n : ℕ) (a h : ℂ) :
    umbralFunctional F (C a * (X + C h) ^ n) =
      a * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * F k * h ^ (n - k) := by
  rw [add_pow, mul_sum, umbralFunctional_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show C a * (X ^ k * C h ^ (n - k) * (n.choose k : ℂ[X])) =
      Polynomial.monomial k (a * h ^ (n - k) * n.choose k) by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow, map_natCast]; ring,
    umbralFunctional_monomial]
  ring

/-- The umbral substitution of DLMF §24.4(viii) for Bernoulli polynomials: expand the complex
polynomial `P` in powers of its variable and replace each power `yⁿ` by `Bₙ(x)`; this is the
meaning of `P(B(x))` with `(B(x))ⁿ = Bₙ(x)`. -/
@[expose,
  dlmf 24.4.viii]
def umbralBernoulli (x : ℂ) (P : ℂ[X]) : ℂ := umbralFunctional (fun i => bernoulliPolyB i x) P

/-- Bernoulli umbral substitution commutes with scalar multiplication. -/
lemma umbralBernoulli_C_mul (x c : ℂ) (P : ℂ[X]) :
    umbralBernoulli x (C c * P) = c * umbralBernoulli x P := by
  unfold umbralBernoulli umbralFunctional
  rw [← Polynomial.smul_eq_C_mul, Polynomial.sum_smul_index _ _ _ (fun i => by simp)]
  rw [← smul_eq_mul c, Polynomial.smul_sum]
  simp only [smul_eq_mul, mul_assoc]

/-- Bernoulli umbral substitution is additive. -/
lemma umbralBernoulli_add (x : ℂ) (P Q : ℂ[X]) :
    umbralBernoulli x (P + Q) = umbralBernoulli x P + umbralBernoulli x Q := by
  exact umbralFunctional_add _ P Q

/-- Bernoulli umbral substitution commutes with subtraction. -/
lemma umbralBernoulli_sub (x : ℂ) (P Q : ℂ[X]) :
    umbralBernoulli x (P - Q) = umbralBernoulli x P - umbralBernoulli x Q := by
  rw [sub_eq_add_neg, umbralBernoulli_add, show -Q = C (-1 : ℂ) * Q by simp,
    umbralBernoulli_C_mul]
  ring

/-- Bernoulli umbral substitution commutes with finite sums. -/
lemma umbralBernoulli_sum {ι : Type*} (x : ℂ) (s : Finset ι) (P : ι → ℂ[X]) :
    umbralBernoulli x (∑ i ∈ s, P i) = ∑ i ∈ s, umbralBernoulli x (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [umbralBernoulli, umbralFunctional]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, umbralBernoulli_add, ih]


/-- The umbral substitution `(E(x))ⁿ = Eₙ(x)` of DLMF §24.4(viii). -/
@[expose,
  dlmf 24.4.viii]
def umbralEuler (x : ℂ) (P : ℂ[X]) : ℂ := umbralFunctional (fun i => eulerPolyE i x) P

/-- **DLMF 24.4.36**: `P(B(x) + 1) - P(B(x)) = P'(x)` for every polynomial `P`. -/
@[dlmf 24.4.E36]
theorem umbralBernoulli_comp_add_one_sub (x : ℂ) (P : ℂ[X]) :
    umbralBernoulli x (P.comp (X + 1)) - umbralBernoulli x P =
      (Polynomial.derivative P).eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [umbralBernoulli, Polynomial.add_comp, umbralFunctional_add,
        Polynomial.derivative_add,
      Polynomial.eval_add] at *
    linear_combination hp + hq
  | monomial n a =>
    rw [umbralBernoulli, umbralBernoulli, Polynomial.monomial_comp,
      show (X + 1 : ℂ[X]) = X + C 1 by simp, umbralFunctional_C_mul_X_add_C_pow,
                                         umbralFunctional_monomial,
      Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have h := bernoulliPolyB_add n x 1
    rw [← h]
    linear_combination a * bernoulliPolyB_add_one_sub n x

/-- **DLMF 24.4.37**: `Bₙ(x + h) = (B(x) + h)ⁿ`. -/
@[dlmf 24.4.E37]
theorem umbralBernoulli_X_add_C_pow (n : ℕ) (x h : ℂ) :
    bernoulliPolyB n (x + h) = umbralBernoulli x ((X + Polynomial.C h) ^ n) := by
  rw [umbralBernoulli, ← one_mul ((X + Polynomial.C h) ^ n), ← map_one Polynomial.C,
    umbralFunctional_C_mul_X_add_C_pow, one_mul, bernoulliPolyB_add]

/-- **DLMF 24.4.38**: `P(E(x) + 1) + P(E(x)) = 2P(x)` for every polynomial `P`. -/
@[dlmf 24.4.E38]
theorem umbralEuler_comp_add_one_add (x : ℂ) (P : ℂ[X]) :
    umbralEuler x (P.comp (X + 1)) + umbralEuler x P = 2 * P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [umbralEuler, Polynomial.add_comp, umbralFunctional_add, Polynomial.eval_add] at *
    linear_combination hp + hq
  | monomial n a =>
    rw [umbralEuler, umbralEuler, Polynomial.monomial_comp,
      show (X + 1 : ℂ[X]) = X + C 1 by simp, umbralFunctional_C_mul_X_add_C_pow,
                                         umbralFunctional_monomial,
      Polynomial.eval_monomial]
    have h := eulerPolyE_add n x 1
    rw [← h]
    linear_combination a * eulerPolyE_add_one_add n x

/-- **DLMF 24.4.39**: `Eₙ(x + h) = (E(x) + h)ⁿ`. -/
@[dlmf 24.4.E39]
theorem umbralEuler_X_add_C_pow (n : ℕ) (x h : ℂ) :
    eulerPolyE n (x + h) = umbralEuler x ((X + Polynomial.C h) ^ n) := by
  rw [umbralEuler, ← one_mul ((X + Polynomial.C h) ^ n), ← map_one Polynomial.C,
    umbralFunctional_C_mul_X_add_C_pow, one_mul, eulerPolyE_add]

end DLMF.BernoulliEuler
