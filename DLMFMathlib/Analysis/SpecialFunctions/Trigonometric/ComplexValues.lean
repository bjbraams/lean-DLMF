/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Special values and identities of the complex trigonometric functions

Complex-argument companions of real facts in Mathlib.

## Main results

* `Complex.cos_nat_mul_pi`: `cos (n π) = (-1)ⁿ`.
* `Complex.sin_add_one_mul_pi`: `sin ((ν + 1) π) = -sin (ν π)`.
* `Complex.sin_mul_pi_ne_zero`: `sin (ν π) ≠ 0` when `ν` is not an integer.
* `Complex.cos_add_I_mul_sin_zpow`: De Moivre's formula for integer exponents.
* `Complex.exp_pi_mul_I_div_three`: `e^{πi/3} = (1 + √3 i)/2`.
* `Complex.one_sub_exp_and_one_add_exp_polar`: the polar forms of `1 ∓ e^{iθ}`.
* `Complex.ofReal_pi_ne_zero`, `Complex.ofReal_sqrt_pi_mul_self`, `Complex.two_mul_I_ne_zero`:
  the constants `π ≠ 0`, `√π √π = π` and `2 i ≠ 0` in `ℂ`.
-/

public section
open scoped Real

namespace Complex

/-- `π ≠ 0` as a complex number. -/
theorem ofReal_pi_ne_zero : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

/-- `√π · √π = π` in `ℂ`. -/
theorem ofReal_sqrt_pi_mul_self : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = π := by
  rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

/-- `2 i ≠ 0`. -/
theorem two_mul_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero

/-- `cos (n π) = (-1)ⁿ` for natural `n`, in `ℂ`. -/
theorem cos_nat_mul_pi (n : ℕ) : cos (n * π) = (-1) ^ n := by
  rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]
  push_cast; rfl

/-- `sin ((ν + 1) π) = -sin (ν π)`. -/
theorem sin_add_one_mul_pi (ν : ℂ) : sin ((ν + 1) * π) = -sin (ν * π) := by
  rw [add_mul, one_mul, sin_add_pi]

/-- `sin (ν π) ≠ 0` when `ν` is not an integer. -/
theorem sin_mul_pi_ne_zero {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) : sin (ν * π) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hν k (mul_right_cancel₀ ofReal_pi_ne_zero hk)

/-- De Moivre's formula for integer exponents and complex `θ`:
`cos (n θ) + i sin (n θ) = (cos θ + i sin θ)ⁿ`. -/
theorem cos_add_I_mul_sin_zpow (θ : ℂ) (n : ℤ) :
    cos (n * θ) + I * sin (n * θ) = (cos θ + I * sin θ) ^ n := by
  rw [mul_comm I, mul_comm I, cos_add_sin_I, cos_add_sin_I, ← exp_int_mul, mul_assoc]

/-- `e^{πi/3} = (1 + √3 i)/2`. -/
theorem exp_pi_mul_I_div_three : exp (π * I / 3) = (1 + (Real.sqrt 3 : ℂ) * I) / 2 := by
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- Polar form of `1 ∓ e^{iθ}`: `1 - e^{iθ} = 2 sin(θ/2) e^{i(θ/2 - π/2)}` and
`1 + e^{iθ} = 2 cos(θ/2) e^{iθ/2}`. -/
theorem one_sub_exp_and_one_add_exp_polar (θ : ℝ) :
    (1 - exp ((θ : ℂ) * I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * I)) ∧
    (1 + exp ((θ : ℂ) * I) =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) * exp (((θ / 2 : ℝ) : ℂ) * I)) := by
  let E : ℂ := exp (((θ / 2 : ℝ) : ℂ) * I)
  let Em : ℂ := exp (-((θ / 2 : ℝ) : ℂ) * I)
  have hEm : Em * E = 1 := by
    dsimp only [Em, E]
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hE : E ^ 2 = exp ((θ : ℂ) * I) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) = (Em - E) * I := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_sin, Complex.two_sin]
  have hcos : ((2 * Real.cos (θ / 2) : ℝ) : ℂ) = E + Em := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.two_cos]
  have hphase : exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * I) = E * (-I) := by
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, exp_add]
    congr 1
    have he : -(((Real.pi / 2 : ℝ) : ℂ) * I) = -(Real.pi : ℂ) / 2 * I := by
      push_cast
      ring
    rw [he, exp_neg_pi_div_two_mul_I]
  constructor
  · rw [hsin, hphase]
    symm
    calc
      _ = (Em - E) * E * (I * (-I)) := by ring
      _ = (Em - E) * E := by simp only [mul_neg, I_mul_I, neg_neg, mul_one]
      _ = _ := by rw [sub_mul, hEm, ← pow_two, hE]
  · rw [hcos]
    rw [add_mul, hEm, ← pow_two, hE]
    ring

end Complex
