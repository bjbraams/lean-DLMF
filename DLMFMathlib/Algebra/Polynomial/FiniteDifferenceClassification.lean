/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# All solutions of a polynomial antidifference equation

Temme, *Special Functions*, Chapter 1, pp. 6–9.
The Bernoulli polynomial primitive is explicit; the remaining freedom is an
arbitrary function of period one, with no continuity assumption.
-/

public section

namespace Polynomial

/-- The Bernoulli polynomial `B_{n}` mapped to a `ℚ`-algebra has the forward difference
`n x^(n-1)`. -/
theorem bernoulli_eval₂_add_one_sub {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (bernoulli n).eval₂ (algebraMap ℚ K) (x + 1) - (bernoulli n).eval₂ (algebraMap ℚ K) x =
      n * x ^ (n - 1) := by
  have h := congrArg (fun p : ℚ[X] => p.eval₂ (algebraMap ℚ K) x) (bernoulli_comp_one_add_X n)
  simp only [eval₂_comp, eval₂_add, eval₂_one, eval₂_X, nsmul_eq_mul, eval₂_mul,
    eval₂_natCast, eval₂_X_pow] at h
  rw [add_comm x 1, h]
  ring

/-- The explicit Bernoulli primitive of a polynomial has forward difference the polynomial. -/
theorem sum_bernoulli_primitive_add_one_sub {K : Type*} [Field K] [CharZero K] (P : K[X])
    (x : K) :
    (∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j / (j + 1 : K) * (bernoulli (j + 1)).eval₂ (algebraMap ℚ K) (x + 1)) -
      (∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j / (j + 1 : K) * (bernoulli (j + 1)).eval₂ (algebraMap ℚ K) x) =
      P.eval x := by
  rw [← Finset.sum_sub_distrib, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, bernoulli_eval₂_add_one_sub, Nat.add_sub_cancel]
  have : (j + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast
  field_simp

/-- Every solution of a polynomial antidifference equation is its explicit Bernoulli
primitive plus a function of period one. Temme, *Special Functions*, Chapter 1,
pp. 6–9. -/
theorem forall_eval_add_one_sub_eq_iff_exists_periodic
    {K : Type*} [Field K] [CharZero K] (P : K[X]) (F : K → K) :
    (∀ x : K, F (x + 1) - F x = P.eval x) ↔
      ∃ H : K → K, Function.Periodic H 1 ∧ ∀ x : K,
        F x = (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j / (j + 1 : K) * (bernoulli (j + 1)).eval₂ (algebraMap ℚ K) x) + H x := by
  set G : K → K := fun x => ∑ j ∈ Finset.range (P.natDegree + 1),
    P.coeff j / (j + 1 : K) * (bernoulli (j + 1)).eval₂ (algebraMap ℚ K) x
  have hdiff : ∀ x, G (x + 1) - G x = P.eval x := sum_bernoulli_primitive_add_one_sub P
  constructor
  · intro hF
    refine ⟨fun x => F x - G x, fun x => ?_, fun x => by ring⟩
    have h1 := hF x
    have h2 := hdiff x
    simp only
    linear_combination h1 - h2
  · rintro ⟨H, hH, hFH⟩ x
    rw [← hdiff x, hFH (x + 1), hFH x, hH x]
    ring

end Polynomial
