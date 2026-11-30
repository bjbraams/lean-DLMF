/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The finite polynomial resolvent of differentiation

Olver, *Asymptotics and Special Functions*, Chapter 14, §3,
pp. 523–526. The inverse of c-D on polynomials is a finite
derivative sum; no convergence of an infinite operator series is needed.
Mathlib `Polynomial.sumIDeriv` is the unweighted c=1 case; the weighted
resolvent is needed for the general coefficient equations.
-/

public noncomputable section
namespace Polynomial
variable {K : Type*} [Field K]

/-- The finite inverse-differentiation sum for c-D, with c nonzero in applications.
Olver, Chapter 14, §3, pp. 523–526. -/
@[expose] def derivativeResolvent (c : K) (p : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C ((c ^ (j + 1))⁻¹) * (derivative^[j]) p

/-- The defining finite derivative sum. -/
theorem derivativeResolvent_def (c : K) (p : K[X]) : derivativeResolvent c p =
    ∑ j ∈ Finset.range (p.natDegree + 1), C ((c ^ (j + 1))⁻¹) * (derivative^[j]) p := rfl

/-- The finite derivative sum solves its first-order polynomial equation.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem mul_derivativeResolvent_sub_derivative {c : K} (hc : c ≠ 0) (p : K[X]) :
    C c * derivativeResolvent c p - (derivativeResolvent c p).derivative = p := by
  have hstep (j : ℕ) :
      C c * (C ((c ^ (j + 1))⁻¹) * (derivative^[j]) p) -
          derivative (C ((c ^ (j + 1))⁻¹) * (derivative^[j]) p) =
        C ((c ^ j)⁻¹) * (derivative^[j]) p -
          C ((c ^ (j + 1))⁻¹) * (derivative^[j + 1]) p := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add,
      Function.iterate_succ_apply' derivative j p, ← mul_assoc, ← C_mul]
    congr 2
    rw [pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  simp only [derivativeResolvent, Finset.mul_sum, derivative_sum,
    ← Finset.sum_sub_distrib, hstep]
  rw [Finset.sum_range_sub']
  simp [iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)]

/-- Polynomial solutions of c*y-y'=p are unique when c is nonzero.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem mul_sub_derivative_eq_iff {c : K} (hc : c ≠ 0) (p r : K[X]) :
    C c * r - r.derivative = p ↔ r = derivativeResolvent c p := by
  have hinj : Function.Injective (fun q : K[X] => C c * q - q.derivative) := by
    intro q s hqs
    have he : C c * (q - s) = (q - s).derivative := by
      rw [derivative_sub, mul_sub]
      linear_combination hqs
    by_contra hne
    have hne' : q - s ≠ 0 := sub_ne_zero.mpr hne
    have hdeg := degree_derivative_lt hne'
    rw [← he, degree_C_mul hc] at hdeg
    exact lt_irrefl _ hdeg
  constructor
  · intro hr
    apply hinj
    dsimp only
    rw [hr, mul_derivativeResolvent_sub_derivative hc]
  · rintro rfl
    exact mul_derivativeResolvent_sub_derivative hc p

/-- The differential resolvent does not increase the polynomial degree.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem natDegree_derivativeResolvent_le (c : K) (p : K[X]) :
    (derivativeResolvent c p).natDegree ≤ p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j _hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative p j).trans
    (Nat.sub_le _ _))

end Polynomial
