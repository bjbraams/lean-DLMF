/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Polynomial parameters in derivatives of an exponential

For an analytic germ `L` and analytic amplitude `A` over a complete nontrivially
normed field, derivatives of `e (σ * L) * A` are `e (σ * L)` times polynomials in `σ`
of degree at most the derivative order, whenever `e` has derivative itself. There
is no normalization or characteristic restriction.

`AnalyticAt.exists_polynomial_iteratedDeriv_mul_of_hasDerivAt_self` retains analytic
coefficient functions on an open neighborhood. The complex exponential theorem
`AnalyticAt.exists_polynomial_iteratedDeriv_cexp_mul` is its constant-amplitude corollary.
The proof uses Mathlib's analytic derivative, product, chain and polynomial APIs.
-/

public noncomputable section

open Polynomial Finset Filter
open scoped Topology

namespace ExponentialParameter

variable {K : Type*} [NontriviallyNormedField K]
/-- Derivatives of an exponential-type composition with analytic amplitude have
analytic coefficient functions polynomial in the scalar parameter. -/
private theorem exists_iteratedDeriv_exp_mul_coefficients {U : Set K} (hU : IsOpen U)
    {L A e : K → K} (hL : AnalyticOnNhd K L U)
    (hA : AnalyticOnNhd K A U) (he : ∀ x : K, HasDerivAt e (e x) x) (n : ℕ) : ∃ c : ℕ → K → K,
    (∀ k, AnalyticOnNhd K (c k) U) ∧
    ∀ x : K, ∀ t ∈ U,
      iteratedDeriv n (fun z => e (x * L z) * A z) t =
        (∑ k ∈ range (n + 1), x ^ k * c k t) * e (x * L t) := by
  induction n with
  | zero => exact ⟨fun _ t => A t, fun _ => hA, fun x t _ => by simp [mul_comm]⟩
  | succ n ih =>
    obtain ⟨c, hc, hF⟩ := ih
    refine ⟨fun k t => (if k = n + 1 then 0 else deriv (c k) t) +
      (if k = 0 then 0 else deriv L t * c (k - 1) t), fun k => ?_, fun x t ht => ?_⟩
    · refine AnalyticOnNhd.add ?_ ?_
      · split_ifs
        · exact analyticOnNhd_const
        · exact (hc k).deriv_of_isOpen hU
      · split_ifs
        · exact analyticOnNhd_const
        · exact (hL.deriv_of_isOpen hU).mul (hc (k - 1))
    · rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n (fun z => e (x * L z) * A z) =ᶠ[𝓝 t]
          fun z => (∑ k ∈ range (n + 1), x ^ k * c k z) *
              e (x * L z) := by
        filter_upwards [hU.mem_nhds ht] with z hz using hF x z hz
      rw [hev.deriv_eq]
      have hS : HasDerivAt (fun z => ∑ k ∈ range (n + 1), x ^ k * c k z)
          (∑ k ∈ range (n + 1), x ^ k * deriv (c k) t) t := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        exact ((hc k t ht).differentiableAt).hasDerivAt.const_mul _
      have hE : HasDerivAt (fun z => e (x * L z))
          (e (x * L t) * (x * deriv L t)) t :=
        (he (x * L t)).comp t (((hL t ht).differentiableAt).hasDerivAt.const_mul x)
      rw [(hS.fun_mul hE).deriv]
      have key : ∑ k ∈ range (n + 1 + 1), x ^ k * ((if k = n + 1 then 0 else deriv (c k) t) +
          (if k = 0 then 0 else deriv L t * c (k - 1) t)) =
          ∑ k ∈ range (n + 1), x ^ k * deriv (c k) t +
            x * deriv L t * ∑ k ∈ range (n + 1), x ^ k * c k t := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · rw [sum_range_succ, ite_eq_left (rfl : n + 1 = n + 1), mul_zero, add_zero]
          exact sum_congr rfl fun k hk => by rw [ite_eq_right_iff.mpr (by simp at hk; omega)]
        · rw [sum_range_succ', mul_sum]
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, mul_zero,
            add_zero]
          exact sum_congr rfl fun k _ => by ring
      rw [key]; ring


end ExponentialParameter

/-- Derivatives of an analytic amplitude times an exponential-type function have
polynomial dependence on the scalar parameter. The scalar function has derivative
itself. The base is any complete nontrivially normed field; no normalization
or characteristic restriction is needed. -/
theorem AnalyticAt.exists_polynomial_iteratedDeriv_mul_of_hasDerivAt_self
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {L A e : K → K} {z₀ : K}
    (hL : AnalyticAt K L z₀) (hA : AnalyticAt K A z₀)
    (he : ∀ x : K, HasDerivAt e (e x) x) (n : ℕ) :
    ∃ P : Polynomial K, P.natDegree ≤ n ∧ ∀ σ : K,
      iteratedDeriv n (fun z => e (σ * L z) * A z) z₀ = P.eval σ * e (σ * L z₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hL.eventually_analyticAt.and hA.eventually_analyticAt)
  have hLa : AnalyticOnNhd K L (Metric.ball z₀ r) := fun z hz =>
    (hball (Metric.mem_ball.mp hz)).1
  have hAa : AnalyticOnNhd K A (Metric.ball z₀ r) := fun z hz =>
    (hball (Metric.mem_ball.mp hz)).2
  obtain ⟨c, _, hc⟩ := ExponentialParameter.exists_iteratedDeriv_exp_mul_coefficients
    Metric.isOpen_ball hLa hAa he n
  let P : Polynomial K := ∑ k ∈ range (n + 1), C (c k z₀) * X ^ k
  refine ⟨P, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  · intro σ
    rw [hc σ z₀ (Metric.mem_ball_self hr)]
    congr 1
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- At an analytic germ, the `n`-th derivative of `exp (σ L)` is its exponential
times a polynomial in `σ` of degree at most `n`, without a normalization condition on `L`. -/
theorem AnalyticAt.exists_polynomial_iteratedDeriv_cexp_mul {L : ℂ → ℂ} {z₀ : ℂ}
    (hL : AnalyticAt ℂ L z₀) (n : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ σ : ℂ,
      iteratedDeriv n (fun z => Complex.exp (σ * L z)) z₀ =
        P.eval σ * Complex.exp (σ * L z₀) := by
  simpa only [mul_one] using hL.exists_polynomial_iteratedDeriv_mul_of_hasDerivAt_self
    (A := fun _ => 1) analyticAt_const Complex.hasDerivAt_exp n

