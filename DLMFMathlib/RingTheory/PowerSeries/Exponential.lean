/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Module.Rat

/-!
# Formal exponentials determined by their logarithmic derivative

A formal series with constant term one and logarithmic derivative `H'`, where `H` has
zero constant term, equals the formal exponential of `H`. The coefficient ring is any
commutative rational algebra. A coefficient
recurrence gives the formal differential equation already over a commutative semiring.

The proof uses Mathlib's formal chain rule, formal exponential, and uniqueness of a
series from its derivative and constant coefficient, with an invertible integrating factor.
-/

public noncomputable section

namespace PowerSeries

/-- A coefficient recurrence for multiplication by the derivative of the exponent is
exactly the corresponding formal differential equation. -/
theorem derivative_mk_eq_mul_derivative_mk_of_recurrence
    {R : Type*} [CommSemiring R] (c h : ℕ → R)
    (hr : ∀ n : ℕ, (n + 1 : R) * c (n + 1) =
      ∑ k : Fin (n + 1), ((k.val + 1 : ℕ) : R) * h (k.val + 1) * c (n - k.val)) :
    derivative (mk c) = mk c * derivative (mk h) := by
  ext n
  rw [coeff_derivative, coeff_mk, mul_comm (mk c), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_derivative, coeff_mk]
  rw [mul_comm, hr]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ((k + 1 : ℕ) : R) * h (k + 1) * c (n - k)) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

/-- A formal series normalized to one with derivative `f * H'` is the exponential of `H`,
provided the exponent has zero constant coefficient. -/
theorem eq_exp_subst_of_derivative_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {f H : PowerSeries R} (hH : constantCoeff H = 0)
    (hf : derivative f = f * derivative H) (hc : constantCoeff f = 1) :
    f = (exp R).subst H := by
  let : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH
  let E : PowerSeries R := (exp R).subst H
  have hE0 : constantCoeff E = 1 := by
    exact (constantCoeff_subst_of_constantCoeff_zero hH (exp R)).trans (constantCoeff_exp (A := R))
  have hEd : derivative E = E * derivative H := by
    dsimp only [E]
    rw [derivative_subst hHs, derivative_exp]
  let : Invertible E := (isUnit_iff_constantCoeff.mpr (hE0 ▸ isUnit_one)).invertible
  have hEi : constantCoeff (⅟ E) = 1 := by
    have he := congrArg (constantCoeff (R := R)) (mul_invOf_self E)
    simpa only [map_mul, map_one, hE0, one_mul] using he
  have heq : f * ⅟ E = 1 := by
    apply derivative.ext
    · simp only [Derivation.leibniz, derivative_invOf, derivative_one, hf, hEd,
        smul_eq_mul]
      calc
        _ = (f * derivative H * ⅟ E) * (1 - E * ⅟ E) := by ring
        _ = 0 := by rw [mul_invOf_self, sub_self, mul_zero]
    · simp only [map_mul, map_one, hc, hEi, one_mul]
  calc
    f = f * ⅟ E * E := by rw [mul_assoc, invOf_mul_self, mul_one]
    _ = E := by rw [heq, one_mul]

end PowerSeries
