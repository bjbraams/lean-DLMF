/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Hypergeometric.Saalschutz
import DLMFMathlib.Analysis.Complex.IntegerLattice
import DLMF.Gamma.Pochhammer
import DLMF.Hypergeometric.EulerIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Terminating summations with finite denominator conditions

The finite Chu–Vandermonde and Pfaff–Saalschütz sums permit a lower parameter
whose first vanishing Pochhammer factor occurs after termination. Sources:
Duverney, *An Introduction to Hypergeometric Functions*, (4.51) and (4.70),
and Andrews–Askey–Roy, *Special Functions*, Chapter 2.

Clearing the denominators reduces Chu–Vandermonde to its binomial sum.
Pfaff–Saalschütz follows by continuity from noninteger lower parameters, using
Mathlib's polynomial continuity and the discreteness of the complex integer lattice.

## Main results

* `sum_pochhammer_mul_neg_nat_div`: Chu–Vandermonde with exactly the finite denominator condition
* `pfaff_saalschutz_of_finite_regular`: Pfaff–Saalschütz with finite denominator regularity,
  including later lower poles
-/

public noncomputable section

open Finset Filter Complex
open scoped Topology

namespace DLMF.Hypergeometric

/-- Chu–Vandermonde with exactly the finite denominator condition.
Duverney (4.51); Andrews–Askey–Roy (2.2.3). -/
theorem sum_pochhammer_mul_neg_nat_div (N : ℕ) (a c : ℂ)
    (hc : ∀ k ≤ N, pochhammer c k ≠ 0) :
    (∑ k ∈ range (N + 1), pochhammer a k * pochhammer (-(N : ℂ)) k /
      (pochhammer c k * k.factorial)) = pochhammer (c - a) N / pochhammer c N := by
  rw [eq_div_iff (hc N le_rfl), sum_mul, ← chu_vandermonde_sum N a c]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hchoose : (N.choose k : ℂ) * k.factorial * (N - k).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hk', ← Nat.add_sub_of_le hk', pochhammer_add]
  simp only [Nat.add_sub_of_le hk'] at hchoose ⊢
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkfac : ((N - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
  field_simp [hc k hk', hkfac, hnkfac]
  linear_combination -pochhammer a k * pochhammer (c + k) (N - k) * hchoose

/-- Pfaff–Saalschütz with finite denominator regularity, including later lower poles.
Duverney (4.70); Andrews–Askey–Roy (2.2.6). -/
theorem pfaff_saalschutz_of_finite_regular (N : ℕ) (a b c : ℂ)
    (hc : ∀ k ≤ N, pochhammer c k ≠ 0)
    (hd : ∀ k ≤ N, pochhammer (1 + a + b - c - N) k ≠ 0) :
    (∑ k ∈ range (N + 1), pochhammer a k * pochhammer b k *
      pochhammer (-(N : ℂ)) k /
        (pochhammer c k * pochhammer (1 + a + b - c - N) k * k.factorial)) =
      pochhammer (c - a) N * pochhammer (c - b) N /
        (pochhammer c N * pochhammer (c - a - b) N) := by
  let L (t : ℂ) := ∑ k ∈ range (N + 1), pochhammer a k * pochhammer b k *
    pochhammer (-(N : ℂ)) k /
      (pochhammer t k * pochhammer (1 + a + b - t - N) k * k.factorial)
  let R (t : ℂ) := pochhammer (t - a) N * pochhammer (t - b) N /
    (pochhammer t N * pochhammer (t - a - b) N)
  have hP (k : ℕ) : Continuous (fun t : ℂ => pochhammer t k) :=
    (ascPochhammer ℂ k).continuous
  have hL : ContinuousAt L c := by
    apply tendsto_finsetSum
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hden : Continuous (fun t : ℂ =>
        pochhammer t k * pochhammer (1 + a + b - t - N) k * k.factorial) :=
      ((hP k).mul ((hP k).comp (by fun_prop))).mul continuous_const
    exact continuousAt_const.div hden.continuousAt
      (mul_ne_zero (mul_ne_zero (hc k hk') (hd k hk')) (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hR : ContinuousAt R c := by
    apply ContinuousAt.div
    · exact (((hP N).comp (by fun_prop : Continuous (fun t : ℂ => t - a))).mul
        ((hP N).comp (by fun_prop : Continuous (fun t : ℂ => t - b)))).continuousAt
    · exact ((hP N).mul ((hP N).comp
        (by fun_prop : Continuous (fun t : ℂ => t - a - b)))).continuousAt
    · refine mul_ne_zero (hc N le_rfl) ?_
      have H := pochhammer_eq_pochhammer_sub_mul (c - a - b) (le_refl N)
      rw [Nat.sub_self, pochhammer_zero, one_mul,
        show 1 - (c - a - b) - N = 1 + a + b - c - N by ring] at H
      exact H.trans_ne (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hd N le_rfl))
  refine tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left nhdsWithin_le_nhds : Tendsto L (𝓝[≠] c) (𝓝 (L c)))
    (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hgood : ∀ᶠ t : ℂ in 𝓝 c, pochhammer (1 + a + b - t - N) N ≠ 0 :=
    ((hP N).comp (by fun_prop : Continuous (fun t : ℂ => 1 + a + b - t - N))).continuousAt
      (isOpen_compl_singleton.mem_nhds (hd N le_rfl))
  filter_upwards [eventually_mem_integerComplement_nhdsNE c,
    hgood.filter_mono (nhdsWithin_le_nhds (s := {c}ᶜ))] with t ht hd'
  have hnon (k : ℕ) : t ≠ -(k : ℂ) := fun h =>
    (mem_integerComplement_iff.mp ht) ⟨-(k : ℤ), by simpa using h.symm⟩
  simpa only [L, R, mul_left_comm, mul_comm, mul_assoc] using
    (pfaff_saalschutz N (a := a) (b := b) hnon hd')

end DLMF.Hypergeometric
