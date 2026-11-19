/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Derivatives with polynomial power denominators

Where `Q` does not vanish, the derivative of `P/Qᵏ` has polynomial numerator
`P′Q - k P Q′` and denominator `Q^(k+1)`. The nontrivially normed scalar field is arbitrary;
no completeness or characteristic assumption is needed.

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
