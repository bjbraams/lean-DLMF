/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Polynomial Laplace moments on the positive ray

Polynomials times `exp(-xt)` are integrable on `(0,∞)` for `x > 0`.
Polynomial induction reduces the assertion to the monomial moments proved in
TauCeti's `integrableOn_pow_mul_exp_neg_mul_Ioi`.
These moments supply finite denominator expansions of Laplace integrals.
-/

public noncomputable section

open MeasureTheory Set

namespace Polynomial

/-- A polynomial times a decaying real exponential is integrable on the positive ray. -/
theorem integrableOn_eval_mul_exp_neg_mul_Ioi (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => p.eval t * Real.exp (-(x * t))) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [IntegrableOn, eval_add, add_mul, Pi.add_def] using! hp.add hq
  | monomial n a =>
    simpa only [IntegrableOn, eval_monomial, mul_assoc] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hx).const_mul a

end Polynomial
