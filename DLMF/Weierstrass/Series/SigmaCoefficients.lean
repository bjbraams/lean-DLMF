/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Coefficients of the Weierstrass sigma function

DLMF 23.9.8 defines the coefficients by the weight `2m + 3n`.
After dividing by the factorial, the same recursion gives the formal heat
equation and a convergent majorant for the double series.
-/

public noncomputable section

open Finset

namespace DLMF.Weierstrass

/-- The coefficients `a_{m,n}` of the power series of `σ` (DLMF 23.9.8): `a_{0,0} = 1`,
`a_{m,n} = 0` if `m < 0` or `n < 0`, and for `(m, n) ≠ (0, 0)`
`a_{m,n} = 3(m+1)a_{m+1,n-1} + (16/3)(n+1)a_{m-2,n+1} - (1/3)(2m+3n-1)(4m+6n-1)a_{m-1,n}`.
The recursion is well founded in the weight `2m + 3n`. -/
@[expose,
  dlmf 23.9.E8]
def sigmaCoeff (m n : ℕ) : ℚ :=
  if m = 0 ∧ n = 0 then 1 else
    (if hn : 1 ≤ n then 3 * (m + 1) * sigmaCoeff (m + 1) (n - 1) else 0) +
    (if hm : 2 ≤ m then 16 / 3 * (n + 1) * sigmaCoeff (m - 2) (n + 1) else 0) -
    (if hm' : 1 ≤ m then 1 / 3 * (2 * m + 3 * n - 1) * (4 * m + 6 * n - 1) *
      sigmaCoeff (m - 1) n else 0)
termination_by 2 * m + 3 * n
decreasing_by all_goals omega

namespace SigmaPowerSeries

/-- The weight of a sigma coefficient in the variable `z²`. -/
@[expose] def weight (m n : ℕ) := 2 * m + 3 * n

/-- The sigma coefficient divided by the factorial of its degree in `z`. -/
@[expose] def normalizedDoubleCoeff (m n : ℕ) : ℚ :=
  sigmaCoeff m n / ((2 * weight m n + 1).factorial : ℚ)

/-- The factorial-normalized constant term of sigma is one. -/
@[simp] theorem normalizedDoubleCoeff_zero : normalizedDoubleCoeff 0 0 = 1 := by
  rw [normalizedDoubleCoeff, sigmaCoeff.eq_def]
  norm_num [weight]

/-- The sigma recurrence after dividing by the factorial. -/
theorem normalizedDoubleCoeff_recursion (m n : ℕ) :
    let k := (weight m n : ℚ)
    (6 * (2 * k) * (2 * k + 1)) * normalizedDoubleCoeff m n =
      (if 1 ≤ n then 18 * (m + 1) * normalizedDoubleCoeff (m + 1) (n - 1) else 0) +
      (if 2 ≤ m then 32 * (n + 1) * normalizedDoubleCoeff (m - 2) (n + 1) else 0) -
      (if 1 ≤ m then normalizedDoubleCoeff (m - 1) n else 0) := by
  let k := weight m n
  by_cases hk : k = 0
  · have hm : m = 0 := by dsimp [k, weight] at hk; omega
    have hn : n = 0 := by dsimp [k, weight] at hk; omega
    simp [hm, hn, weight]
  have hk₁ : 1 ≤ k := by omega
  let d : ℚ := ((2 * k - 1).factorial : ℚ)
  have hd : d ≠ 0 := by dsimp [d]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : ((2 * k + 1).factorial : ℚ) = (2 * (k : ℚ) + 1) * (2 * k) * d := by
    conv_lhs =>
      rw [show 2 * k + 1 = ((2 * k - 1) + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)]
    dsimp only [d]
    ring
  have h₀ : (6 * (2 * (k : ℚ)) * (2 * k + 1)) * normalizedDoubleCoeff m n =
      6 * sigmaCoeff m n / d := by
    rw [normalizedDoubleCoeff]
    change _ * (sigmaCoeff m n / ((2 * k + 1).factorial : ℚ)) = _
    rw [hfac]
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hdq : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  have h₁ :
      (if 1 ≤ n then 18 * (m + 1) * normalizedDoubleCoeff (m + 1) (n - 1) else 0) =
        (if 1 ≤ n then 18 * (m + 1) * sigmaCoeff (m + 1) (n - 1) else 0) / d := by
    split_ifs with h
    · have hW : 2 * weight (m + 1) (n - 1) + 1 = 2 * k - 1 := by
        dsimp only [k, weight]
        omega
      rw [normalizedDoubleCoeff, hW]
      change _ * (_ / d) = _
      ring
    · simp
  have h₂ :
      (if 2 ≤ m then 32 * (n + 1) * normalizedDoubleCoeff (m - 2) (n + 1) else 0) =
        (if 2 ≤ m then 32 * (n + 1) * sigmaCoeff (m - 2) (n + 1) else 0) / d := by
    split_ifs with h
    · have hW : 2 * weight (m - 2) (n + 1) + 1 = 2 * k - 1 := by
        dsimp only [k, weight]
        omega
      rw [normalizedDoubleCoeff, hW]
      change _ * (_ / d) = _
      ring
    · simp
  have h₃ :
      (if 1 ≤ m then normalizedDoubleCoeff (m - 1) n else 0) =
        (if 1 ≤ m then
          2 * (2 * (m : ℚ) + 3 * n - 1) * (4 * m + 6 * n - 1) * sigmaCoeff (m - 1) n
         else 0) / d := by
    split_ifs with h
    · have hk₂ : 2 ≤ k := by dsimp only [k, weight]; omega
      have hW : 2 * weight (m - 1) n + 1 = 2 * k - 3 := by
        dsimp only [k, weight]
        omega
      have hd' : d = (2 * (k : ℚ) - 1) * (2 * k - 2) * ((2 * k - 3).factorial : ℚ) := by
        dsimp only [d]
        conv_lhs =>
          rw [show 2 * k - 1 = ((2 * k - 3) + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
        push_cast [Nat.cast_sub (show 3 ≤ 2 * k by omega)]
        ring
      rw [normalizedDoubleCoeff, hW, hd']
      have hd₁ : (2 * (k : ℚ) - 1) ≠ 0 := by
        have hK : (2 : ℚ) ≤ k := by exact_mod_cast hk₂
        linarith
      have hd₂ : (2 * (k : ℚ) - 2) ≠ 0 := by
        have hK : (2 : ℚ) ≤ k := by exact_mod_cast hk₂
        linarith
      have hd₃ : ((2 * k - 3).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnum :
          2 * (2 * (m : ℚ) + 3 * n - 1) * (4 * m + 6 * n - 1) =
            (2 * (k : ℚ) - 1) * (2 * k - 2) := by
        simp only [k, weight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hnum, mul_div_mul_left _ _ (mul_ne_zero hd₁ hd₂)]
    · simp
  dsimp only
  change (6 * (2 * (k : ℚ)) * (2 * k + 1)) * normalizedDoubleCoeff m n = _
  rw [h₀, h₁, h₂, h₃]
  have hz : ¬ (m = 0 ∧ n = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hk rfl
  have hraw := sigmaCoeff.eq_def m n
  simp only [hz, ↓reduceIte] at hraw
  split_ifs at hraw ⊢ <;> linear_combination (6 / d) * hraw


/-- The finite set of pairs of a given sigma weight. -/
@[expose] def weightIndices (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (k + 1)).filter fun p => weight p.1 p.2 = k

/-- A pair belongs to the weight slice precisely when it has that weight. -/
@[simp] theorem mem_weightIndices {k m n : ℕ} :
    (m, n) ∈ weightIndices k ↔ weight m n = k := by
  simp only [weightIndices, mem_filter, mem_product, mem_range]
  unfold weight
  omega

end SigmaPowerSeries

end DLMF.Weierstrass
