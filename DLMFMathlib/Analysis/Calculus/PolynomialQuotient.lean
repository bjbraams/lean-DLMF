/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Derivatives with polynomial power denominators

Where `Q` does not vanish, the derivative of `P/Qᵏ` has polynomial numerator
`P′Q - k P Q′` and denominator `Q^(k+1)`. The nontrivially normed scalar field is arbitrary;
no completeness or characteristic assumption is needed.

Over any commutative ring, the degree of `P′Q - c P Q′` is at most the sum of the degrees
of `P` and `Q` minus one, with truncated subtraction for natural degrees.

The proof refines `Polynomial.hasDerivAt_eval_div_eval` from the pinned
`TauCeti.Analysis.Calculus.Deriv.Polynomial` at the denominator `Qᵏ`.
-/

public noncomputable section

open Polynomial

/-- The derivative of a quotient with a power of a polynomial denominator has
numerator `P′Q - k P Q′` and denominator `Q^(k+1)`, wherever `Q` does not vanish. -/
theorem Polynomial.hasDerivAt_eval_div_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P Q : Polynomial 𝕜) (k : ℕ) {z : 𝕜} (hQ : Q.eval z ≠ 0) :
    HasDerivAt (fun w => P.eval w / Q.eval w ^ k)
      ((P.derivative * Q - C (k : 𝕜) * P * Q.derivative).eval z /
        Q.eval z ^ (k + 1)) z := by
  -- Refine TauCeti's quotient rule at the polynomial denominator `Q ^ k`.
  have h := Polynomial.hasDerivAt_eval_div_eval (P := P) (Q := Q ^ k)
    (by simpa only [eval_pow] using pow_ne_zero k hQ)
  convert h using 1
  · simp only [eval_pow]
  · simp only [Polynomial.wronskian, derivative_pow, eval_sub, eval_mul, eval_pow,
      eval_C]
    cases k with
    | zero => simp [hQ]
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp

/-- The numerator in the derivative of a polynomial quotient loses at least one degree. -/
theorem Polynomial.natDegree_derivative_mul_sub_C_mul_mul_derivative_le {R : Type*} [CommRing R]
    (p q : R[X]) (c : R) :
    (p.derivative * q - C c * p * q.derivative).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp, derivative_C, zero_mul, zero_sub, natDegree_neg,
      natDegree_C, zero_add, ← map_mul]
    exact (natDegree_C_mul_le _ _).trans (natDegree_derivative_le q)
  by_cases hq : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hq, derivative_C, mul_zero, sub_zero, natDegree_C, add_zero]
    exact (natDegree_mul_C_le _ _).trans (natDegree_derivative_le p)
  apply (natDegree_sub_le _ _).trans
  have h₁ := natDegree_mul_le_of_le (natDegree_derivative_le p) (le_refl q.natDegree)
  have h₂ := natDegree_mul_le_of_le (natDegree_C_mul_le c p) (natDegree_derivative_le q)
  exact max_le (h₁.trans (by omega)) (h₂.trans (by omega))
