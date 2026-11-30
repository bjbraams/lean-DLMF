/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import DLMF.BernoulliEuler.Inequalities
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Elementary Bernoulli and Euler bounds

Temme, *Special Functions*, Chapter 1, (1.15), p. 6, and p. 16.
The Euler bound retains the absolute value required by the alternating signs
of the Euler numbers and includes the entire closed interval. The Bernoulli comparison
uses Mathlib's even zeta values and `ζ(2) < 2`. The Euler comparison extends the strict
interior bound continuously to the endpoints and midpoint, then uses reflection.

## Main results

* `bernoulli_two_mul_elementary_bounds`: elementary strict upper and lower bounds for the even
  Bernoulli numbers.
* `abs_eulerFun_two_mul_le`: the absolute Euler-polynomial bound on the full closed unit interval.
-/

public noncomputable section
open Set Finset Filter
open scoped Nat Real Topology

namespace DLMF.BernoulliEuler

/-- Elementary strict upper and lower bounds for the even Bernoulli numbers.
Temme, *Special Functions*, Chapter 1, (1.15), p. 6. -/
theorem bernoulli_two_mul_elementary_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 / (2 * Real.pi) ^ (2 * n) < |(bernoulli (2 * n) : ℝ)| / (2 * n).factorial ∧
      |(bernoulli (2 * n) : ℝ)| / (2 * n).factorial < 4 / (2 * Real.pi) ^ (2 * n) := by
  let Z := (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * π ^ (2 * n) *
    bernoulli (2 * n) / (2 * n)!
  have hz : HasSum (fun m : ℕ => 1 / (m : ℝ) ^ (2 * n)) Z := hasSum_zeta_nat (by omega)
  have hlo : 1 < Z := by
    have hpart := sum_le_hasSum (Finset.range 3) (fun _ _ => by positivity) hz
    norm_num [Finset.sum_range_succ, show 2 * n ≠ 0 by omega] at hpart
    have hp : 0 < (2 : ℝ) ^ (2 * n) := by positivity
    linarith [inv_pos.mpr hp]
  have hhi : Z < 2 := by
    have hle := hasSum_le (fun m => ?_) hz hasSum_zeta_two
    · have hpi : π ^ 2 < (3.15 : ℝ) ^ 2 := by gcongr; exact Real.pi_lt_d2
      linarith
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [show 2 * n ≠ 0 by omega]
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        exact one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) ^ 2)
          (pow_le_pow_right₀ hm1 (by omega))
  have hform : |(bernoulli (2 * n) : ℝ)| / (2 * n)! = 2 * Z / (2 * π) ^ (2 * n) := by
    have hab : |Z| = Z := abs_of_pos (by linarith)
    dsimp only [Z] at hab
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < (2 * n)!)] at hab
    rw [mul_pow, show (2 : ℝ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) by
      rw [← pow_succ']; congr 1; omega]
    dsimp only [Z] at *
    field_simp at hab ⊢
    nlinarith
  rw [hform]
  constructor <;> apply (div_lt_div_iff_of_pos_right (by positivity)).mpr <;> linarith

/-- The absolute Euler-polynomial bound on the full closed unit interval.
Temme, *Special Functions*, Chapter 1, p. 16.
The absolute value of the Euler number corrects the printed sign error. -/
theorem abs_eulerFun_two_mul_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |eulerFun (2 * n) x| ≤ (4 : ℝ)⁻¹ ^ n * |(eulerNumber (2 * n) : ℝ)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerFun, eulerNumber_zero]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  wlog hxhalf : x ≤ 1 / 2 generalizing x
  · have h := this (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    simpa only [eulerFun_one_sub, pow_mul, neg_one_sq, one_pow, one_mul] using h
  have hclosed : x ∈ closure (Ioo (0 : ℝ) (1 / 2)) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    exact ⟨hx.1, hxhalf⟩
  apply le_on_closure (s := Ioo (0 : ℝ) (1 / 2)) (fun y hy => ?_)
    ((continuous_eulerFun (2 * n)).abs.continuousOn) continuousOn_const hclosed
  obtain ⟨hpos, hbound⟩ := eulerFun_two_mul_bounds hn1 hy.1 hy.2
  have he : |eulerFun (2 * n) y| = (-1 : ℝ) ^ n * eulerFun (2 * n) y := by
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [he]
  exact hbound.le

end DLMF.BernoulliEuler
