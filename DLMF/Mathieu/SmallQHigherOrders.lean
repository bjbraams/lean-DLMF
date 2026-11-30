/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Spectral
import DLMF.Mathieu.SmallQSpectrum

/-!
# Expansions of `a_n(q)`, `b_n(q)` for small `q`, `n = 4, 5, 6`

The power series DLMF 28.6.8–28.6.13 of the eigenvalues `a_4, b_4, a_5, b_5, a_6, b_6`, stated
as `Asymptotics.IsBigO` statements as `q → 0` (real `q`) with the remainder of the order of the
first omitted power. The cases `n ≤ 3`, the general expansion 28.6.14 and the function expansions
of §28.6(ii) are in `DLMF.Mathieu.SmallQ`, whose implementation notes describe the method (an
explicit trial vector for the Fourier recurrence of each class).

## Main results

* `mathieuA_four_small_q`, `mathieuB_four_small_q`, `mathieuA_five_small_q`,
  `mathieuB_five_small_q`, `mathieuA_six_small_q`, `mathieuB_six_small_q`: DLMF 28.6.8–28.6.13.

## Implementation notes

The coefficients of `q⁶` in `a₆(q)` and `b₆(q)` are `6743617/92935987200000` and
`-5861633/92935987200000`, as DLMF prints them; see the check in `DLMF.Mathieu.SmallQ`.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-- **DLMF 28.6.8**: `a₄(q) = 16 + q²/30 + 433q⁴/864000 - 5701q⁶/2721600000 + O(q⁸)`. -/
@[dlmf 28.6.E8]
theorem mathieuA_four_small_q :
    (fun q : ℝ => mathieuA 4 q - (16 + 1 / 30 * q ^ 2 + 433 / 864000 * q ^ 4 -
      5701 / 2721600000 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 8) := by
  refine isBigO_of_ofReal_isBigO (mathieuA_even_sub_isBigO_of_trial 2 (N := 10) (K := 8)
    (p := fun q : ℝ => (16 : ℂ) + ((1 : ℂ) / 30) * (q : ℂ) ^ 2 + ((433 : ℂ) / 864000) * (q : ℂ) ^ 4
      - ((5701 : ℂ) / 2721600000) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 192) * (q : ℂ) ^ 2 + ((1 : ℂ) / 34560) * (q : ℂ) ^ 4
      | 1 => ((1 : ℂ) / 12) * (q : ℂ) + ((11 : ℂ) / 17280) * (q : ℂ) ^ 3
          - ((53 : ℂ) / 124416000) * (q : ℂ) ^ 5
      | 2 => (1 : ℂ)
      | 3 => -((1 : ℂ) / 20) * (q : ℂ) - ((13 : ℂ) / 96000) * (q : ℂ) ^ 3
          - ((4037 : ℂ) / 2419200000) * (q : ℂ) ^ 5
      | 4 => ((1 : ℂ) / 960) * (q : ℂ) ^ 2 + ((23 : ℂ) / 6048000) * (q : ℂ) ^ 4
      | 5 => -((1 : ℂ) / 80640) * (q : ℂ) ^ 3
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | 9 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 6) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((1991 : ℂ) / 497664000) - ((139 : ℂ) / 38707200000) * (q : ℂ) ^ 2
            + ((5701 : ℂ) / 94058496000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => -((68069 : ℂ) / 522547200000)
            + ((1164019 : ℂ) / 752467968000000) * (q : ℂ) ^ 2
            - ((302153 : ℂ) / 338610585600000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 8) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => ((6533 : ℂ) / 348364800000)
            + ((385039 : ℂ) / 696729600000000) * (q : ℂ) ^ 2
            - ((23014937 : ℂ) / 6584094720000000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((67279 : ℂ) / 29030400000) +
              ((481 : ℂ) / 1741824000000) * (q : ℂ) ^ 2
            + ((131123 : ℂ) / 16460236800000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((17 : ℂ) / 4032000) + ((433 : ℂ) / 69672960000) * (q : ℂ) ^ 2
            - ((5701 : ℂ) / 219469824000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 80640))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

/-- **DLMF 28.6.9**: `b₄(q) = 16 + q²/30 - 317q⁴/864000 + 10049q⁶/2721600000 + O(q⁸)`. -/
@[dlmf 28.6.E9]
theorem mathieuB_four_small_q :
    (fun q : ℝ => mathieuB 4 q - (16 + 1 / 30 * q ^ 2 - 317 / 864000 * q ^ 4 +
      10049 / 2721600000 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 8) := by
  refine isBigO_of_ofReal_isBigO (mathieuB_even_sub_isBigO_of_trial 1 (N := 9) (K := 8)
    (p := fun q : ℝ => (16 : ℂ) + ((1 : ℂ) / 30) * (q : ℂ) ^ 2 - ((317 : ℂ) / 864000) * (q : ℂ) ^ 4
      + ((10049 : ℂ) / 2721600000) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 12) * (q : ℂ) - ((1 : ℂ) / 4320) * (q : ℂ) ^ 3
          + ((397 : ℂ) / 124416000) * (q : ℂ) ^ 5
      | 1 => (1 : ℂ)
      | 2 => -((1 : ℂ) / 20) * (q : ℂ) - ((13 : ℂ) / 96000) * (q : ℂ) ^ 3
          + ((1213 : ℂ) / 2419200000) * (q : ℂ) ^ 5
      | 3 => ((1 : ℂ) / 960) * (q : ℂ) ^ 2 + ((23 : ℂ) / 6048000) * (q : ℂ) ^ 4
      | 4 => -((1 : ℂ) / 80640) * (q : ℂ) ^ 3
      | 5 => 0
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 5) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => -((32593 : ℂ) / 65318400000)
            + ((1524079 : ℂ) / 752467968000000) * (q : ℂ) ^ 2
            - ((3989453 : ℂ) / 338610585600000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 8) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => ((41183 : ℂ) / 348364800000)
            + ((68077 : ℂ) / 99532800000000) * (q : ℂ) ^ 2
            - ((12189437 : ℂ) / 6584094720000000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => ((21971 : ℂ) / 29030400000) - ((1423 : ℂ) / 580608000000) * (q : ℂ) ^ 2
            - ((231127 : ℂ) / 16460236800000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((17 : ℂ) / 4032000) - ((317 : ℂ) / 69672960000) * (q : ℂ) ^ 2
            + ((10049 : ℂ) / 219469824000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 80640))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

/-- **DLMF 28.6.10**: `a₅(q) = 25 + q²/48 + 11q⁴/774144 + q⁵/147456 + 37q⁶/891813888
+ O(q⁷)`. -/
@[dlmf 28.6.E10]
theorem mathieuA_five_small_q :
    (fun q : ℝ => mathieuA 5 q - (25 + 1 / 48 * q ^ 2 + 11 / 774144 * q ^ 4 +
      1 / 147456 * q ^ 5 + 37 / 891813888 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 7) := by
  refine isBigO_of_ofReal_isBigO (mathieuA_odd_sub_isBigO_of_trial 2 (N := 9) (K := 7)
    (p := fun q : ℝ => (25 : ℂ) + ((1 : ℂ) / 48) * (q : ℂ) ^ 2 + ((11 : ℂ) / 774144) * (q : ℂ) ^ 4
      + ((1 : ℂ) / 147456) * (q : ℂ) ^ 5 + ((37 : ℂ) / 891813888) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 384) * (q : ℂ) ^ 2 + ((1 : ℂ) / 9216) * (q : ℂ) ^ 3
          + ((5 : ℂ) / 884736) * (q : ℂ) ^ 4
      | 1 => ((1 : ℂ) / 16) * (q : ℂ) + ((1 : ℂ) / 12288) * (q : ℂ) ^ 3
          + ((1 : ℂ) / 147456) * (q : ℂ) ^ 4 + ((19 : ℂ) / 99090432) * (q : ℂ) ^ 5
      | 2 => (1 : ℂ)
      | 3 => -((1 : ℂ) / 24) * (q : ℂ) - ((13 : ℂ) / 193536) * (q : ℂ) ^ 3
          - ((67 : ℂ) / 445906944) * (q : ℂ) ^ 5
      | 4 => ((1 : ℂ) / 1344) * (q : ℂ) ^ 2 + ((5 : ℂ) / 3096576) * (q : ℂ) ^ 4
      | 5 => -((1 : ℂ) / 129024) * (q : ℂ) ^ 3
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 6) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((1 : ℂ) / 98304) + ((11 : ℂ) / 297271296) * (q : ℂ)
            - ((137 : ℂ) / 7134511104) * (q : ℂ) ^ 2 - ((211 : ℂ) / 228304355328) * (q : ℂ) ^ 3
            - ((11 : ℂ) / 256842399744) * (q : ℂ) ^ 4 - ((185 : ℂ) / 789019852013568) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 1769472) - ((221 : ℂ) / 28538044416) * (q : ℂ)
            - ((37 : ℂ) / 57076088832) * (q : ℂ) ^ 2 - ((37 : ℂ) / 710280216576) * (q : ℂ) ^ 3
            - ((13 : ℂ) / 8218956791808) * (q : ℂ) ^ 4
            - ((703 : ℂ) / 88370223425519616) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => ((1 : ℂ) / 3538944) + ((871 : ℂ) / 149824733184) * (q : ℂ)
            + ((13 : ℂ) / 28538044416) * (q : ℂ) ^ 2 + ((1699 : ℂ) / 345196185255936) * (q : ℂ) ^ 3
            + ((67 : ℂ) / 65751654334464) * (q : ℂ) ^ 4
            + ((2479 : ℂ) / 397666005414838272) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((607 : ℂ) / 3121348608) - ((1 : ℂ) / 198180864) * (q : ℂ)
            - ((43 : ℂ) / 799065243648) * (q : ℂ) ^ 2 - ((5 : ℂ) / 456608710656) * (q : ℂ) ^ 3
            - ((185 : ℂ) / 2761569482047488) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((11 : ℂ) / 6193152) + ((11 : ℂ) / 99883155456) * (q : ℂ) ^ 2
            + ((1 : ℂ) / 19025362944) * (q : ℂ) ^ 3 + ((37 : ℂ) / 115065395085312) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 129024))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

/-- **DLMF 28.6.11**: `b₅(q) = 25 + q²/48 + 11q⁴/774144 - q⁵/147456 + 37q⁶/891813888
+ O(q⁷)`. -/
@[dlmf 28.6.E11]
theorem mathieuB_five_small_q :
    (fun q : ℝ => mathieuB 5 q - (25 + 1 / 48 * q ^ 2 + 11 / 774144 * q ^ 4 -
      1 / 147456 * q ^ 5 + 37 / 891813888 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 7) := by
  refine isBigO_of_ofReal_isBigO (mathieuB_odd_sub_isBigO_of_trial 2 (N := 9) (K := 7)
    (p := fun q : ℝ => (25 : ℂ) + ((1 : ℂ) / 48) * (q : ℂ) ^ 2 + ((11 : ℂ) / 774144) * (q : ℂ) ^ 4
      - ((1 : ℂ) / 147456) * (q : ℂ) ^ 5 + ((37 : ℂ) / 891813888) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 384) * (q : ℂ) ^ 2 - ((1 : ℂ) / 9216) * (q : ℂ) ^ 3
          + ((5 : ℂ) / 884736) * (q : ℂ) ^ 4
      | 1 => ((1 : ℂ) / 16) * (q : ℂ) + ((1 : ℂ) / 12288) * (q : ℂ) ^ 3
          - ((1 : ℂ) / 147456) * (q : ℂ) ^ 4 + ((19 : ℂ) / 99090432) * (q : ℂ) ^ 5
      | 2 => (1 : ℂ)
      | 3 => -((1 : ℂ) / 24) * (q : ℂ) - ((13 : ℂ) / 193536) * (q : ℂ) ^ 3
          - ((67 : ℂ) / 445906944) * (q : ℂ) ^ 5
      | 4 => ((1 : ℂ) / 1344) * (q : ℂ) ^ 2 + ((5 : ℂ) / 3096576) * (q : ℂ) ^ 4
      | 5 => -((1 : ℂ) / 129024) * (q : ℂ) ^ 3
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 6) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 98304) + ((11 : ℂ) / 297271296) * (q : ℂ)
            + ((137 : ℂ) / 7134511104) * (q : ℂ) ^ 2 - ((211 : ℂ) / 228304355328) * (q : ℂ) ^ 3
            + ((11 : ℂ) / 256842399744) * (q : ℂ) ^ 4 - ((185 : ℂ) / 789019852013568) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => ((1 : ℂ) / 1769472) - ((221 : ℂ) / 28538044416) * (q : ℂ)
            + ((37 : ℂ) / 57076088832) * (q : ℂ) ^ 2 - ((37 : ℂ) / 710280216576) * (q : ℂ) ^ 3
            + ((13 : ℂ) / 8218956791808) * (q : ℂ) ^ 4
            - ((703 : ℂ) / 88370223425519616) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 3538944) + ((871 : ℂ) / 149824733184) * (q : ℂ)
            - ((13 : ℂ) / 28538044416) * (q : ℂ) ^ 2 + ((1699 : ℂ) / 345196185255936) * (q : ℂ) ^ 3
            - ((67 : ℂ) / 65751654334464) * (q : ℂ) ^ 4
            + ((2479 : ℂ) / 397666005414838272) * (q : ℂ) ^ 5)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((607 : ℂ) / 3121348608) + ((1 : ℂ) / 198180864) * (q : ℂ)
            - ((43 : ℂ) / 799065243648) * (q : ℂ) ^ 2 + ((5 : ℂ) / 456608710656) * (q : ℂ) ^ 3
            - ((185 : ℂ) / 2761569482047488) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((11 : ℂ) / 6193152) + ((11 : ℂ) / 99883155456) * (q : ℂ) ^ 2
            - ((1 : ℂ) / 19025362944) * (q : ℂ) ^ 3 + ((37 : ℂ) / 115065395085312) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 129024))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

/-- **DLMF 28.6.12**: `a₆(q) = 36 + q²/70 + 187q⁴/43904000
+ 6743617q⁶/92935987200000 + O(q⁸)`. -/
@[dlmf 28.6.E12]
theorem mathieuA_six_small_q :
    (fun q : ℝ => mathieuA 6 q - (36 + 1 / 70 * q ^ 2 + 187 / 43904000 * q ^ 4 +
      6743617 / 92935987200000 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 8) := by
  refine isBigO_of_ofReal_isBigO (mathieuA_even_sub_isBigO_of_trial 3 (N := 11) (K := 8)
    (p := fun q : ℝ => (36 : ℂ) + ((1 : ℂ) / 70) * (q : ℂ) ^ 2
      + ((187 : ℂ) / 43904000) * (q : ℂ) ^ 4 + ((6743617 : ℂ) / 92935987200000) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 23040) * (q : ℂ) ^ 3
      | 1 => ((1 : ℂ) / 640) * (q : ℂ) ^ 2 + ((431 : ℂ) / 129024000) * (q : ℂ) ^ 4
      | 2 => ((1 : ℂ) / 20) * (q : ℂ) + ((19 : ℂ) / 448000) * (q : ℂ) ^ 3
          + ((79711 : ℂ) / 632217600000) * (q : ℂ) ^ 5
      | 3 => (1 : ℂ)
      | 4 => -((1 : ℂ) / 28) * (q : ℂ) - ((67 : ℂ) / 1756160) * (q : ℂ) ^ 3
          - ((49739 : ℂ) / 929359872000) * (q : ℂ) ^ 5
      | 5 => ((1 : ℂ) / 1792) * (q : ℂ) ^ 2 + ((19 : ℂ) / 23708160) * (q : ℂ) ^ 4
      | 6 => -((1 : ℂ) / 193536) * (q : ℂ) ^ 3
      | 7 => 0
      | 8 => 0
      | 9 => 0
      | 10 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 7) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((39 : ℂ) / 14336000) - ((187 : ℂ) / 1011548160000) * (q : ℂ) ^ 2
            - ((6743617 : ℂ) / 2141245145088000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => ((90667 : ℂ) / 1264435200000)
            - ((15179771 : ℂ) / 118958063616000000) * (q : ℂ) ^ 2
            - ((2906498927 : ℂ) / 11990972812492800000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => -((834179 : ℂ) / 148697579520000)
            - ((300975317 : ℂ) / 83270644531200000000) * (q : ℂ) ^ 2
            - ((537540454687 : ℂ) / 58755766781214720000000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 8) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => ((1356449 : ℂ) / 385512243200000)
            + ((163009037 : ℂ) / 54403487760384000000) * (q : ℂ) ^ 2
            + ((335420765963 : ℂ) / 86370977168385638400000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((1001407 : ℂ) / 14869757952000)
            - ((7312097 : ℂ) / 166541289062400000) * (q : ℂ) ^ 2
            - ((128128723 : ℂ) / 2203341254295552000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((83 : ℂ) / 94832640) + ((187 : ℂ) / 8497004544000) * (q : ℂ) ^ 2
            + ((6743617 : ℂ) / 17986459218739200000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 193536))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

/-- **DLMF 28.6.13**: `b₆(q) = 36 + q²/70 + 187q⁴/43904000
- 5861633q⁶/92935987200000 + O(q⁸)`. -/
@[dlmf 28.6.E13]
theorem mathieuB_six_small_q :
    (fun q : ℝ => mathieuB 6 q - (36 + 1 / 70 * q ^ 2 + 187 / 43904000 * q ^ 4 -
      5861633 / 92935987200000 * q ^ 6)) =O[𝓝 0] (fun q => q ^ 8) := by
  refine isBigO_of_ofReal_isBigO (mathieuB_even_sub_isBigO_of_trial 2 (N := 10) (K := 8)
    (p := fun q : ℝ => (36 : ℂ) + ((1 : ℂ) / 70) * (q : ℂ) ^ 2
      + ((187 : ℂ) / 43904000) * (q : ℂ) ^ 4 - ((5861633 : ℂ) / 92935987200000) * (q : ℂ) ^ 6)
    (v := fun (q : ℝ) (i : ℕ) => match i with
      | 0 => ((1 : ℂ) / 640) * (q : ℂ) ^ 2 + ((9 : ℂ) / 14336000) * (q : ℂ) ^ 4
      | 1 => ((1 : ℂ) / 20) * (q : ℂ) + ((19 : ℂ) / 448000) * (q : ℂ) ^ 3
          - ((671 : ℂ) / 70246400000) * (q : ℂ) ^ 5
      | 2 => (1 : ℂ)
      | 3 => -((1 : ℂ) / 28) * (q : ℂ) - ((67 : ℂ) / 1756160) * (q : ℂ) ^ 3
          - ((49739 : ℂ) / 929359872000) * (q : ℂ) ^ 5
      | 4 => ((1 : ℂ) / 1792) * (q : ℂ) ^ 2 + ((19 : ℂ) / 23708160) * (q : ℂ) ^ 4
      | 5 => -((1 : ℂ) / 193536) * (q : ℂ) ^ 3
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | 9 => 0
      | _ => 0)
    (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_) ?_
  · intro i hi
    interval_cases i <;> exact isBigO_one_of_continuous (by (simp only); fun_prop)
  · refine isBigO_residual_of_finite_rows (k := 6) ?_ ?_
    · intro q j hj
      split <;> first | rfl | omega
    · intro i hi hik
      interval_cases i
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((3537 : ℂ) / 140492800000)
            + ((11405179 : ℂ) / 118958063616000000) * (q : ℂ) ^ 2
            + ((5861633 : ℂ) / 148036701388800000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => ((462361 : ℂ) / 148697579520000)
            + ((226129933 : ℂ) / 83270644531200000000) * (q : ℂ) ^ 2
            - ((3933155743 : ℂ) / 6528418531246080000000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 8) (by decide)
          (s := fun q : ℝ => 0)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 7) (by decide)
          (s := fun q : ℝ => -((4598959 : ℂ) / 3469610188800000)
            - ((118508213 : ℂ) / 54403487760384000000) * (q : ℂ) ^ 2
            - ((291551763787 : ℂ) / 86370977168385638400000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 6) (by decide)
          (s := fun q : ℝ => -((1001407 : ℂ) / 14869757952000)
            + ((5293153 : ℂ) / 166541289062400000) * (q : ℂ) ^ 2
            + ((111371027 : ℂ) / 2203341254295552000000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 5) (by decide)
          (s := fun q : ℝ => ((83 : ℂ) / 94832640) + ((187 : ℂ) / 8497004544000) * (q : ℂ) ^ 2
            - ((5861633 : ℂ) / 17986459218739200000) * (q : ℂ) ^ 4)
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
      · exact isBigO_pow_of_eq_pow_mul (e := 4) (by decide)
          (s := fun q : ℝ => -((1 : ℂ) / 193536))
          (fun q => by simp only [recurrenceOperator, recurrenceLower, Nat.reduceAdd];
                       push_cast; ring)
          (by fun_prop)
  · intro q; push_cast; ring_nf

end DLMF.Mathieu
