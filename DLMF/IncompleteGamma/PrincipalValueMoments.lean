/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Representations.LowerBarnes
import DLMF.IncompleteGamma.ContinuedProperties

/-!
# Adjacent natural-order indented Gamma moments

The symmetric principal values underlying DLMF 8.6.9 satisfy an adjacent-index
recurrence at every natural order and positive real Laplace parameter. The proof
uses the indented-contour formula and the logarithmic-plane Gamma recurrence, with
the upper-bank exponential signs evaluated explicitly. The simple-pole term cancels.

`upperGammaIndentPV_nat_succ` identifies the increment as the ordinary Gamma moment
`n! / x^(n+1)`. No interchange of a divergent integral and a limit is needed.
-/

public noncomputable section
open Complex
namespace DLMF.Confluent

/-- Natural-order indented moments satisfy the elementary adjacent-index relation. -/
theorem upperGammaIndentPV_nat_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    upperGammaIndentPV ((n + 1 : ℕ) : ℂ) x =
      upperGammaIndentPV (n : ℂ) x + (n.factorial : ℂ) / (x : ℂ) ^ (n + 1) := by
  have factors (k : ℕ) :
      exp (-1 * (Real.pi : ℂ) * I * k) = (-1 : ℂ) ^ k ∧
      exp (-(k : ℂ) * (log (x : ℂ) + Real.pi * I) -
        exp (log (x : ℂ) + Real.pi * I)) =
        (-1 : ℂ) ^ k / (x : ℂ) ^ k * exp (x : ℂ) := by
    have hw : exp (log (x : ℂ) + Real.pi * I) = -(x : ℂ) := by
      rw [exp_add, exp_log (by exact_mod_cast hx.ne'), exp_pi_mul_I, mul_neg_one]
    have he : exp (-(Real.pi : ℂ) * I) = (-1 : ℂ) := by
      rw [neg_mul, exp_neg, exp_pi_mul_I]
      norm_num
    constructor
    · rw [show -1 * (Real.pi : ℂ) * I * k = k * (-(Real.pi : ℂ) * I) by ring,
        exp_nat_mul, he]
    · rw [hw, sub_neg_eq_add, exp_add,
        show -(k : ℂ) * (log (x : ℂ) + Real.pi * I) =
          (k : ℂ) * (-(Real.pi : ℂ) * I) - k * log (x : ℂ) by ring,
        exp_sub, exp_nat_mul, exp_nat_mul, he,
        exp_log (by exact_mod_cast hx.ne')]
  let w := log (x : ℂ) + Real.pi * I
  have hn : -1 < (n : ℂ).re := by
    simp only [natCast_re]
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  have hn1 : -1 < ((n + 1 : ℕ) : ℂ).re := by
    simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 := upperIncompleteGamma_indented_integral_ofReal (ε := 1) hn hx (Or.inl rfl)
  have h1 := upperIncompleteGamma_indented_integral_ofReal (ε := 1) hn1 hx (Or.inl rfl)
  have hr := upperIncompleteGammaOnLog_add_one (-((n + 1 : ℕ) : ℂ)) w
  have harg : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
  rw [harg] at hr
  dsimp only [w] at hr
  simp only [ofReal_one, one_mul] at h0 h1
  rw [h0, h1, (factors (n + 1)).2] at hr
  rw [show (1 : ℂ) + n = (n : ℂ) + 1 by ring, Gamma_nat_eq_factorial,
    show (1 : ℂ) + ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by ring,
    Gamma_nat_eq_factorial, (factors n).1,
    (factors (n + 1)).1] at hr
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnz : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hp : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hxz : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    exp_neg] at hr
  field_simp [hf, hnz, hxz, exp_ne_zero, hp] at hr ⊢
  simp only [Nat.cast_add, Nat.cast_one]
  apply mul_left_cancel₀ (exp_ne_zero (x : ℂ))
  linear_combination -hr
end DLMF.Confluent
