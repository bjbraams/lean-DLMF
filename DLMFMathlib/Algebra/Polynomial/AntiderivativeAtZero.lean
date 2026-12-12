/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The polynomial antiderivative vanishing at zero

Over a field of characteristic zero, `Polynomial.antiderivative p = ∑ₙ (aₙ / (n + 1)) X^{n+1}`
is the antiderivative of `p = ∑ₙ aₙ Xⁿ` that vanishes at `0`.

## Main definitions

* `Polynomial.antiderivative`: the antiderivative vanishing at `0`.

## Main results

* `Polynomial.eq_of_derivative_eq_of_eval_zero_eq`: polynomials with equal derivatives and equal
  values at `0` are equal.
* `Polynomial.derivative_antiderivative`, `Polynomial.eval_zero_antiderivative`,
  `Polynomial.antiderivative_eq`: the defining properties and their uniqueness.
-/

public section

open Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- Polynomials over a characteristic-zero field with equal derivatives and equal values at `0`
are equal. -/
theorem eq_of_derivative_eq_of_eval_zero_eq [CharZero K] {P Q : K[X]}
    (hd : derivative P = derivative Q) (h0 : P.eval 0 = Q.eval 0) : P = Q := by
  have h : P - Q = C ((P - Q).coeff 0) :=
    eq_C_of_derivative_eq_zero (by rw [derivative_sub, hd, sub_self])
  rw [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self, C_0] at h
  exact sub_eq_zero.mp h

/-- The antiderivative `∑ₙ (aₙ / (n + 1)) X^{n+1}` of `p = ∑ₙ aₙ Xⁿ`, vanishing at `0`. -/
@[expose]
noncomputable def antiderivative (p : K[X]) : K[X] :=
  p.sum fun n c => C (c / (n + 1)) * X ^ (n + 1)

/-- The antiderivative is additive. -/
theorem antiderivative_add (p q : K[X]) :
    antiderivative (p + q) = antiderivative p + antiderivative q := by
  unfold antiderivative
  exact Polynomial.sum_add_index _ _ _ (fun n => by simp)
    (fun n a b => by rw [add_div, C_add, add_mul])

/-- The antiderivative of a monomial. -/
theorem antiderivative_monomial (n : ℕ) (c : K) :
    antiderivative (monomial n c) = C (c / (n + 1)) * X ^ (n + 1) := by
  unfold antiderivative
  exact Polynomial.sum_monomial_index _ _ (by simp)

/-- The antiderivative has derivative `p`. -/
theorem derivative_antiderivative [CharZero K] (p : K[X]) :
    derivative (antiderivative p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [antiderivative_add, derivative_add, hp, hq]
  | monomial n c =>
    rw [antiderivative_monomial, derivative_C_mul_X_pow, ← C_mul_X_pow_eq_monomial]
    congr 1
    · congr 1
      have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      exact div_mul_cancel₀ c hn

/-- The antiderivative vanishes at `0`. -/
theorem eval_zero_antiderivative (p : K[X]) : (antiderivative p).eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [antiderivative_add, eval_add, hp, hq, add_zero]
  | monomial n c => simp [antiderivative_monomial]

/-- A polynomial with derivative `p` that vanishes at `0` is the antiderivative of `p`. -/
theorem antiderivative_eq [CharZero K] {p P : K[X]} (hd : derivative P = p)
    (h0 : P.eval 0 = 0) : antiderivative p = P :=
  eq_of_derivative_eq_of_eval_zero_eq (by rw [derivative_antiderivative, hd])
    (by rw [eval_zero_antiderivative, h0])

end Polynomial
