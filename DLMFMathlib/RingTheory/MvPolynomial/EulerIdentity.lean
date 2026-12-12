/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Evaluation of Euler's identity

`MvPolynomial.IsHomogeneous.sum_mul_eval_pderiv` evaluates Mathlib's polynomial Euler
identity at an arbitrary point over a commutative semiring.
-/

public section

namespace MvPolynomial

/-- For a homogeneous polynomial of degree `k`, the sum of the partial derivatives
weighted by their coordinates at `x` equals `k` times the value at `x`. -/
theorem IsHomogeneous.sum_mul_eval_pderiv {σ R : Type*} [Fintype σ] [CommSemiring R]
    {k : ℕ} {P : MvPolynomial σ R} (hP : P.IsHomogeneous k) (x : σ → R) :
    ∑ i, x i * eval x (pderiv i P) = k * eval x P := by
  classical
  simpa [map_sum, nsmul_eq_mul] using congrArg (eval x) hP.sum_X_mul_pderiv

end MvPolynomial
