/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Kummer's function `M`

This file defines Kummer's confluent hypergeometric function `M(a,c,z) = ₁F₁(a;c;z)`
(DLMF 13.2.2) as a totalized power series. At `c ∈ -ℕ`, where DLMF has a pole, the series
terminates (`kummerM_eq_sum_neg_nat_denom`).

## Main definitions

* `kummerMCoeff`: the coefficient of `z^n` in Kummer's series.
* `kummerM`: Kummer's function `M(a,c,z)` (DLMF 13.2.2).

## Main results

* `kummerM_def`: the defining series.
* `kummerM_eq_sum_neg_nat_denom`: the totalized value at `c = -n`, a polynomial.
* `kummerM_zero`: `M(a,c,0) = 1`.
* `kummerM_of_zero_param`: `M(0,c,z) = 1` (DLMF 13.6.3).
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric
open intervalIntegral

namespace DLMF.Confluent

/-- The coefficient of `z^n` in Kummer's confluent series. -/
abbrev kummerMCoeff (a c : ℂ) (n : ℕ) : ℂ :=
  pochhammer a n / (pochhammer c n * n !)

/-- Kummer's function `M(a,c,z) = ₁F₁(a;c;z) = ∑ₙ (a)ₙ zⁿ / ((c)ₙ n!)` (DLMF 13.2.2), for all
complex `a`, `c`, `z`, as the sum of its power series, which is entire in `z` when `c ∉ -ℕ`.

At `c = -m` with `m : ℕ` DLMF's `M` has a pole. Here the series is totalized: the terms with
`n > m` divide by `(c)ₙ = 0` and are `0`, so `kummerM a (-m) z` is the polynomial
`∑_{n ≤ m} (a)ₙ zⁿ / ((-m)ₙ n!)` (`kummerM_eq_sum_neg_nat_denom`). For example
`kummerM 1 (-1) z = 1 - z`. Use `kummerM_eq_mul_regularizedHGFun` (DLMF 13.2.4) or Olver's
regularized function for the continuation through these parameters. -/
@[expose,
  dlmf 13.2.E2]
def kummerM (a c z : ℂ) : ℂ :=
  ∑' n : ℕ, pochhammer a n / (pochhammer c n * n !) * z ^ n

/-- The defining series of `kummerM`. -/
theorem kummerM_def (a c z : ℂ) :
    kummerM a c z = ∑' n : ℕ, pochhammer a n / (pochhammer c n * n !) * z ^ n := rfl

/-- The defining series of `kummerM` in terms of `kummerMCoeff`. -/
theorem kummerM_eq_tsum_kummerMCoeff (a c z : ℂ) :
    kummerM a c z = ∑' n : ℕ, kummerMCoeff a c n * z ^ n := rfl

/-- At a nonpositive integer `c = -n`, the totalized Kummer series `M(a,-n,z)` reduces to its
terms of index `≤ n`, since the later terms divide by `(-n)_k = 0`. DLMF's `M` has a pole
there. -/
theorem kummerM_eq_sum_neg_nat_denom (n : ℕ) (a z : ℂ) :
    kummerM a (-(n : ℂ)) z =
      ∑ k ∈ Finset.range (n + 1),
        pochhammer a k / (pochhammer (-(n : ℂ)) k * k.factorial) * z ^ k := by
  unfold kummerM
  refine tsum_eq_sum fun k hk => ?_
  have hkn : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact Nat.lt_of_succ_le hk
  rw [pochhammer_neg_nat_eq_zero hkn, zero_mul, div_zero, zero_mul]

/-- `M(a,c,0) = 1`. -/
@[simp]
theorem kummerM_zero (a c : ℂ) : kummerM a c 0 = 1 := by
  unfold kummerM
  have h0 : (fun n : ℕ => pochhammer a n / (pochhammer c n * n !) * (0 : ℂ) ^ n) =
      fun n => if n = 0 then 1 else 0 := by
    ext n
    cases n with
    | zero => simp [pochhammer_zero]
    | succ n => simp [pow_succ]
  rw [h0, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- `₁F₁(0;c;z) = 1`. -/
@[dlmf 13.6.E3]
theorem kummerM_of_zero_param (c z : ℂ) : kummerM 0 c z = 1 := by
  unfold kummerM
  have h0 : (fun n : ℕ => pochhammer 0 n / (pochhammer c n * n !) * z ^ n) =
      fun n => if n = 0 then 1 else 0 := by
    ext n
    cases n with
    | zero => simp [pochhammer_zero]
    | succ n => simp
  rw [h0, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

end DLMF.Confluent
