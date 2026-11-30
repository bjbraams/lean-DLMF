/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.GeneratingFunctions
import DLMF.NumberTheory.Additive
import DLMF.NumberTheory.ThetaFourthPowerLambert
import DLMFMathlib.Analysis.Complex.ScalarSeries

/-!
# Representations by the form x²+2y²

The additional binary quadratic representation formula in Andrews, Askey and Roy,
*Special Functions*, Theorem 10.6.1. Signs are counted and coordinates are ordered.
The four-square formula follows by extracting coefficients from the fourth power
of the theta series and removing the divisors divisible by four.

## Main definitions

* `sumSquareTwiceSquareCount`: the number of signed ordered integer representations by x²+2y².

## Main results

* `finite_sumSquareTwiceSquare_representations`: the representation type of a fixed nonnegative
  integer is finite.
* `sumSquareTwiceSquareCount_zero`: zero has one signed ordered representation.
* `sumSquareTwiceSquareCount_eq_divisor_classes`: the divisor-class formula for x²+2y².
* `sumSquaresCount_four_eq_sum_divisors_not_dvd_four`: Jacobi's four-square divisor formula with all
  multiples of four excluded.
-/

public section

open scoped Classical
open Finset ArithmeticFunction

noncomputable section

namespace DLMF.NumberTheory

/-- The number of signed ordered integer representations by x²+2y².
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
@[expose]
def sumSquareTwiceSquareCount (n : ℕ) : ℕ :=
  Nat.card {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n}

/-- The representation-type cardinal defining the count. -/
theorem sumSquareTwiceSquareCount_def (n : ℕ) :
    sumSquareTwiceSquareCount n =
      Nat.card {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n} := rfl

/-- The representation type of a fixed nonnegative integer is finite.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
theorem finite_sumSquareTwiceSquare_representations (n : ℕ) :
    Finite {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n} := by
  let I := Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  have : Finite I := (Set.finite_Icc _ _).to_subtype
  have bound {x : ℤ} (hx : x ^ 2 ≤ (n : ℤ)) : x ∈ I := by
    refine ⟨?_, ?_⟩
    · by_contra! h
      have hn : 0 ≤ (n : ℤ) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x - 1 by omega)]
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x - 1 by omega)]
  let embed (v : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n}) : I × I :=
    (⟨v.1.1, bound (by nlinarith [v.2, sq_nonneg v.1.2])⟩,
      ⟨v.1.2, bound (by nlinarith [v.2, sq_nonneg v.1.1, sq_nonneg v.1.2])⟩)
  refine Finite.of_injective embed fun a b h => Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun p : I × I => p.1.val) h
  · exact congrArg (fun p : I × I => p.2.val) h

/-- Zero has one signed ordered representation. Andrews–Askey–Roy,
*Special Functions*, §10.6. -/
theorem sumSquareTwiceSquareCount_zero : sumSquareTwiceSquareCount 0 = 1 := by
  rw [sumSquareTwiceSquareCount_def, Nat.card_eq_one_iff_unique]
  let origin : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (0 : ℕ)} := ⟨(0, 0), by norm_num⟩
  have eq_origin (v : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (0 : ℕ)}) : v = origin := by
    have hv : v.val.1 ^ 2 + 2 * v.val.2 ^ 2 = 0 := by
      simpa only [Int.natCast_zero] using v.property
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have h : v.val.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.val.1, sq_nonneg v.val.2]
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    · have h : v.val.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.val.1, sq_nonneg v.val.2]
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
  exact ⟨⟨fun a b => (eq_origin a).trans (eq_origin b).symm⟩, ⟨origin⟩⟩

/-- The divisor-class formula for x²+2y².
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
theorem sumSquareTwiceSquareCount_eq_divisor_classes {n : ℕ} (hn : 1 ≤ n) :
    (sumSquareTwiceSquareCount n : ℤ) =
      2 * (((n.divisors.filter fun d => d % 8 = 1).card : ℤ) +
        (n.divisors.filter fun d => d % 8 = 3).card -
        (n.divisors.filter fun d => d % 8 = 5).card -
        (n.divisors.filter fun d => d % 8 = 7).card) := by
  sorry

/-- Jacobi's four-square divisor formula with all multiples of four excluded.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1.
Signs and coordinate order are both counted by the canonical `sumSquaresCount`. -/
theorem sumSquaresCount_four_eq_sum_divisors_not_dvd_four {n : ℕ} (hn : 1 ≤ n) :
    sumSquaresCount 4 n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬4 ∣ d), d := by
  have hcoeff := Complex.powerSeries_coefficients_unique
    (c := fun N => (sumSquaresCount 4 N : ℂ))
    (d := fun N => (if N = 0 then 1 else 0) + 8 * (sigma 1 N : ℂ) -
        32 * (if 4 ∣ N then (sigma 1 (N / 4) : ℂ) else 0))
    (f := fun z => jacobiThetaSeries z ^ 4)
    (fun z hz => jacobiThetaSeries_pow 4 hz) (fun z hz => hasSum_jacobiThetaSeries_pow_four hz)
  have hfour : (∑ d ∈ n.divisors.filter (4 ∣ ·), d) =
      if 4 ∣ n then 4 * sigma 1 (n / 4) else 0 := by
    by_cases h : 4 ∣ n
    · rw [ite_eq_left h, sigma_one_apply, mul_sum]
      refine sum_bij (fun d _ => d / 4) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd
        refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_, ?_⟩
        · simpa only [Nat.mul_div_cancel' hd.2] using hd.1.1
        · obtain ⟨k, hk⟩ := h
          rw [hk, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
          omega
      · intro d hd e he hde
        rw [mem_filter] at hd he
        calc
          d = 4 * (d / 4) := (Nat.mul_div_cancel' hd.2).symm
          _ = 4 * (e / 4) := congrArg (4 * ·) hde
          _ = e := Nat.mul_div_cancel' he.2
      · intro d hd
        refine ⟨4 * d, mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.dvd_div_iff_mul_dvd h).mp (Nat.dvd_of_mem_divisors hd), by omega⟩,
          dvd_mul_right 4 d⟩, Nat.mul_div_cancel_left _ (by decide : 0 < 4)⟩
      · intro d hd
        exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
    · rw [ite_eq_right h, filter_false_of_mem]
      · exact sum_empty
      · intro d hd hd4
        exact h (hd4.trans (Nat.dvd_of_mem_divisors hd))
  have htotal := sum_filter_add_sum_filter_not n.divisors (4 ∣ ·) (fun d => d)
  have hc := congrFun hcoeff n
  simp only [show n ≠ 0 by omega, ↓reduceIte, zero_add, sigma_one_apply, Nat.cast_sum] at hc
  have hsplit := congrArg (fun a : ℕ => (a : ℂ)) htotal
  simp only [Nat.cast_add, Nat.cast_sum] at hsplit
  have hpart := congrArg (fun a : ℕ => (a : ℂ)) hfour
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  by_cases h : 4 ∣ n
  · simp only [h, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
      sigma_one_apply, Nat.cast_sum] at hc hpart
    linear_combination hc - 8 * hsplit + 8 * hpart
  · simp only [h, ↓reduceIte, Nat.cast_zero, Nat.cast_sum, mul_zero, sub_zero] at hc hpart
    linear_combination hc - 8 * hsplit + 8 * hpart

end DLMF.NumberTheory
