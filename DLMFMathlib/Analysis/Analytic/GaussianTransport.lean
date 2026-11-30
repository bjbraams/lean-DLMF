/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Analytic Gaussian transport and central pole cancellation

Normalized odd derivatives of a differentiated divided difference shift the Gaussian
moment sequence by one. If an analytic germ has Gaussian coefficients whose alternating
convolution is the unit sequence, its transport recurrence has analytic coefficients.
Their central derivatives are exactly the values needed to cancel the next simple pole.

The scalar field is any complete nontrivially normed field of characteristic zero.
No value normalization for the original germ is needed; only its derivative is one.
The construction uses Mathlib's analytic divided differences, iterated derivative
linearity and finite convolution identities. The central derivative shift comes from
`AnalyticAt.succ_smul_iteratedDeriv_dslope_same`.

## Main results

* `AnalyticAt.iteratedDeriv_dslope_deriv_div_factorial`: the Gaussian derivative shift.
* `AnalyticAt.exists_gaussian_transport`: analytic transport coefficients with their
  defining recursion and exact central derivatives.
-/

public noncomputable section
open Finset Filter
open scoped Topology

/-- Odd Taylor derivatives of a differentiated divided difference shift the
normalized Gaussian derivative sequence by one. -/
theorem AnalyticAt.iteratedDeriv_dslope_deriv_div_factorial
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {f : K → K} (hf : AnalyticAt K f 0) (r : ℕ) :
    iteratedDeriv (2 * r + 1) (dslope (deriv f) 0) 0 / (2 ^ r * r.factorial) =
      iteratedDeriv (2 * (r + 1) + 1) f 0 / (2 ^ (r + 1) * (r + 1).factorial) := by
  have h := hf.deriv.succ_smul_iteratedDeriv_dslope_same (2 * r + 1)
  rw [nsmul_eq_mul] at h
  have hi : iteratedDeriv (2 * r + 1 + 1) (deriv f) 0 =
      iteratedDeriv (2 * (r + 1) + 1) f 0 := by
    rw [← iteratedDeriv_succ', show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by omega]
  rw [hi] at h
  rw [pow_succ, Nat.factorial_succ]
  push_cast at h ⊢
  have hr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1 : (r + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have htwo : (2 : K) ≠ 0 := by norm_num
  field_simp [hr, hr1, htwo]
  linear_combination h

/-- An analytic inverse density with reciprocal Gaussian coefficients has analytic
transport coefficients, with precisely the derivative values canceling the next pole. -/
theorem AnalyticAt.exists_gaussian_transport
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {g : K → K} (hg : AnalyticAt K g 0) (hg1 : deriv g 0 = 1)
    (γ : ℕ → K)
    (hγ : ∀ r : ℕ, γ r = iteratedDeriv (2 * r + 1) g 0 / (2 ^ r * r.factorial))
    (hconv : ∀ n : ℕ, 0 < n →
      ∑ k ∈ range (n + 1), (-1 : K) ^ k * γ k * γ (n - k) = 0) :
    ∃ F : ℕ → K → K, (∀ n, AnalyticAt K (F n) 0) ∧
      F 0 = (fun z => dslope (deriv g) 0 z - 1) ∧
      ∀ n : ℕ, (∀ z : K, F (n + 1) z = dslope (deriv (F n)) 0 z +
        (-1 : K) ^ (n + 1) * γ (n + 1) * F 0 z) ∧
        deriv (F n) 0 = (-1 : K) ^ n * γ (n + 1) := by
  let f₀ : K → K := fun z => dslope (deriv g) 0 z - 1
  let F : ℕ → K → K := Nat.rec f₀ (fun n f z => dslope (deriv f) 0 z +
    (-1 : K) ^ (n + 1) * γ (n + 1) * f₀ z)
  have hF0 : F 0 = f₀ := rfl
  have hFs (n : ℕ) : F (n + 1) = fun z => dslope (deriv (F n)) 0 z +
      (-1 : K) ^ (n + 1) * γ (n + 1) * f₀ z := rfl
  have hf₀ : AnalyticAt K f₀ 0 := (hg.deriv.dslope 0).sub analyticAt_const
  have hF : ∀ n : ℕ, AnalyticAt K (F n) 0 := by
    intro n
    induction n with
    | zero => rw [hF0]; exact hf₀
    | succ n ih =>
      rw [hFs]
      exact (ih.deriv.dslope 0).add (analyticAt_const.mul hf₀)
  have hγ0 : γ 0 = 1 := by
    rw [hγ 0, iteratedDeriv_one, hg1]
    norm_num
  have hbase (r : ℕ) :
      iteratedDeriv (2 * r + 1) f₀ 0 / (2 ^ r * r.factorial) = γ (r + 1) := by
    dsimp only [f₀]
    rw [iteratedDeriv_fun_sub (hg.deriv.dslope 0).contDiffAt contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (by omega : 2 * r + 1 ≠ 0), sub_zero]
    exact (hg.iteratedDeriv_dslope_deriv_div_factorial r).trans (hγ (r + 1)).symm
  have htrace : ∀ n r : ℕ,
      iteratedDeriv (2 * r + 1) (F n) 0 / (2 ^ r * r.factorial) =
        ∑ k ∈ range (n + 1), (-1 : K) ^ k * γ k * γ (n + r + 1 - k) := by
    intro n
    induction n with
    | zero =>
      intro r
      simpa only [hF0, sum_range_one, pow_zero, hγ0, one_mul, Nat.zero_add,
        Nat.sub_zero] using hbase r
    | succ n ih =>
      intro r
      have hT := (hF n).deriv.dslope 0
      have hC : AnalyticAt K (fun z => (-1 : K) ^ (n + 1) * γ (n + 1) * f₀ z) 0 := by
        fun_prop
      rw [hFs, iteratedDeriv_fun_add hT.contDiffAt hC.contDiffAt,
        iteratedDeriv_const_mul_field,
        add_div, mul_div_assoc, hbase, (hF n).iteratedDeriv_dslope_deriv_div_factorial,
        ih]
      rw [sum_range_succ _ (n + 1)]
      congr 1
      · apply sum_congr rfl
        intro k _
        congr 2
        omega
      · congr 2
        omega
  refine ⟨F, hF, rfl, fun n =>
    ⟨fun z => by simpa only [hF0] using congrFun (hFs n) z, ?_⟩⟩
  have ht := htrace n 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one, iteratedDeriv_one] at ht
  have hc := hconv (n + 1) (by omega)
  rw [sum_range_succ] at hc
  simp only [Nat.sub_self, hγ0, mul_one] at hc
  rw [← ht, pow_succ] at hc
  linear_combination hc

