/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Partitions
import DLMF.NumberTheory.PartitionCongruences
import DLMF.NumberTheory.RamanujanCongruences
public import DLMFMathlib.RingTheory.PowerSeriesEvaluation
import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.RingTheory.PowerSeries.Expand
public import DLMF.NumberTheory.Basic.GeneratingFunctions

/-!
# Ramanujan's dissections and the congruence modulo eleven

Ramanujan's five- and seven-dissections of the partition generating function and the
partition congruence modulo eleven (Andrews, Askey and Roy, *Special Functions*, §11.7). Here
`p(n)` is `DLMF.Partitions.partitionFunction n`, Euler's function `f(q) = ∏_{m ≥ 1} (1 - qᵐ)` is
`eulerReciprocal q`, and its formal counterpart in `ℤ⟦X⟧` is `pentagonalSeries ℤ`.

The analytic five-dissection is DLMF 27.14.15, `hasSum_partitionFunction_five` in
`DLMF.NumberTheory.Partitions`; the congruences modulo five and seven are
`DLMF.NumberTheory.RamanujanCongruences.five_dvd_card_partition` and
`DLMF.NumberTheory.RamanujanCongruences.seven_dvd_card_partition`.

## Main results

* `partitionPowerSeries_five_dissection`: the formal five-dissection
  `(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵` in `ℤ⟦X⟧`.
* `hasSum_partitionFunction_seven`, `partitionPowerSeries_seven_dissection`: the analytic and the
  formal seven-dissection.
* `eleven_dvd_card_partition`: `p(11n + 6) ≡ 0 (mod 11)`, derived from
  `DLMF.NumberTheory.ramanujan_mod_eleven`.
* `hasSumAt_mk_partitionFunction_mul_add`, `hasSumAt_expand`,
  `eulerFunction_ne_zero_of_norm_lt_one`: evaluation of the series `∑ p(an + b) xⁿ` and of
  expanded series in the unit disc, used to pass from the formal dissections to the analytic ones.
-/

public section

namespace DLMF.NumberTheory

open DLMF.Partitions PowerSeries Finset

/-! ### Evaluation of partition series (helpers) -/

section Helpers
open scoped PowerSeries.WithPiTopology

/-- Generating function of partitions with parts `≤ N` as a finite product. -/
theorem mk_card_restricted_le_eq_prod_geomSeriesOnMultiples (N : ℕ) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n (· ≤ N)).card : ℤ)) =
      ∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1) := by
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ N)]
  rw [tprod_eq_prod (s := range N) (fun i hi ↦ by
    simp at hi; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])]
  refine prod_congr rfl fun i hi ↦ ?_
  simp only [show i + 1 ≤ N by simp at hi; omega, ite_true]
  have h1 : (∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  have h2 := PowerSeries.geomSeriesOnMultiples_mul_one_sub_X_pow (Nat.succ_pos i)
  have hne : (1 - X ^ (i + 1) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp at this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- The coefficients `n ≤ N` of `∏_{m ≤ N} 1/(1 - Xᵐ)` are `p(n)`. -/
theorem coeff_prod_geomSeriesOnMultiples {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1)) = partitionFunction n := by
  rw [← mk_card_restricted_le_eq_prod_geomSeriesOnMultiples, coeff_mk, Nat.Partition.restricted]
  congr 1
  rw [Finset.filter_true_of_mem fun p _ i hi ↦ (Nat.Partition.le_of_mem_parts hi).trans hn]
  rfl

/-- `∏_{m ≤ N} (1 - tᵐ)⁻¹ ≤ exp(1/(1 - t)²)` for `0 ≤ t < 1`. -/
theorem prod_inv_one_sub_pow_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (N : ℕ) :
    ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ ≤ Real.exp (1 / (1 - t) ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  calc ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ ≤ ∏ i ∈ range N, Real.exp (t ^ i / (1 - t)) := by
        apply prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have : t ^ (i + 1) < 1 := pow_lt_one₀ ht0 ht (by omega)
          exact inv_nonneg.mpr (by linarith)
        · have hu : t ^ (i + 1) ≤ t := pow_le_of_le_one ht0 ht.le (by omega)
          have hd : 0 < 1 - t ^ (i + 1) := by linarith
          calc (1 - t ^ (i + 1))⁻¹ = t ^ (i + 1) / (1 - t ^ (i + 1)) + 1 := by
                field_simp; ring
            _ ≤ Real.exp (t ^ (i + 1) / (1 - t ^ (i + 1))) := Real.add_one_le_exp _
            _ ≤ Real.exp (t ^ i / (1 - t)) := by
                apply Real.exp_le_exp.mpr
                rw [div_le_div_iff₀ hd h1t]
                have : t ^ (i + 1) = t * t ^ i := by ring
                have hti : 0 ≤ t ^ i := pow_nonneg ht0 _
                have hti1 : t ^ (i + 1) ≤ t ^ i := pow_le_pow_of_le_one ht0 ht.le (by omega)
                nlinarith
    _ = Real.exp (∑ i ∈ range N, t ^ i / (1 - t)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - t) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← sum_div]
        have : ∑ i ∈ range N, t ^ i ≤ 1 / (1 - t) := by
          simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) ht0 ht
        calc (∑ i ∈ range N, t ^ i) / (1 - t) ≤ (1 / (1 - t)) / (1 - t) := by gcongr
          _ = 1 / (1 - t) ^ 2 := by field_simp

/-- `∑ p(n) tⁿ` converges for `0 ≤ t < 1`. -/
theorem summable_partitionFunction_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    Summable fun n ↦ (partitionFunction n : ℝ) * t ^ n := by
  refine summable_of_sum_range_le (c := Real.exp (1 / (1 - t) ^ 2))
    (fun n ↦ by positivity) fun N ↦ ?_
  set Q := ∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1)
  have hx : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht
  have hQ : PowerSeries.HasSumAt Q (t : ℂ) (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹) :=
    PowerSeries.HasSumAt.prod _ fun i _ ↦ PowerSeries.hasSumAt_geomSeriesOnMultiples
        (Nat.succ_pos i) hx
  have hre := Complex.hasSum_re (PowerSeries.hasSumAt_int_iff.mp hQ)
  have hv : (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹).re = ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ := by
    rw [show (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹) =
      ((∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hv] at hre
  have hterm : ∀ n, ((((coeff n Q : ℤ) : ℂ) * (t : ℂ) ^ n)).re = ((coeff n Q : ℤ) : ℝ) * t ^ n := by
    intro n
    rw [show (((coeff n Q : ℤ) : ℂ) * (t : ℂ) ^ n) = ((((coeff n Q : ℤ) : ℝ) * t ^ n : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  simp only [hterm] at hre
  have hnn : ∀ n, 0 ≤ ((coeff n Q : ℤ) : ℝ) * t ^ n := by
    intro n
    have : coeff n Q = ((Nat.Partition.restricted n (· ≤ N)).card : ℤ) := by
      simp only [Q]; rw [← mk_card_restricted_le_eq_prod_geomSeriesOnMultiples, coeff_mk]
    rw [this]; positivity
  calc ∑ n ∈ range N, (partitionFunction n : ℝ) * t ^ n
      = ∑ n ∈ range N, ((coeff n Q : ℤ) : ℝ) * t ^ n := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [coeff_prod_geomSeriesOnMultiples (by simp at hn; omega)]; simp
    _ ≤ ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ := sum_le_hasSum _ (fun n _ ↦ hnn n) hre
    _ ≤ _ := prod_inv_one_sub_pow_le_exp ht0 ht N


/-- Evaluation commutes with `expand`: if `P` has sum `s` at `x ^ p`, then `expand p P` has
sum `s` at `x`. -/
theorem hasSumAt_expand {p : ℕ} (hp : p ≠ 0) {P : PowerSeries ℤ} {x s : ℂ}
    (h : HasSumAt P (x ^ p) s) : HasSumAt (expand p hp P) x s := by
  rw [hasSumAt_iff] at h ⊢
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
  rw [← hinj.hasSum_iff fun n hn ↦ ?_]
  · convert h using 2 with n
    simp [coeff_expand_mul, pow_mul]
  · rw [coeff_expand_of_not_dvd p hp _ fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩]
    simp

/-- The series `∑ p(a n + b) xⁿ` converges absolutely for `‖x‖ < 1`, `a > 0`. -/
theorem hasSumAt_mk_partitionFunction_mul_add {a : ℕ} (ha : 0 < a) (b : ℕ) {x : ℂ}
    (hx : ‖x‖ < 1) :
    HasSumAt (PowerSeries.mk fun n ↦ (partitionFunction (a * n + b) : ℤ)) x
      (∑' n, (partitionFunction (a * n + b) : ℂ) * x ^ n) := by
  set t := ‖x‖
  set u : ℝ := max t (1 / 2)
  have hu0 : 0 < u := lt_max_of_lt_right (by norm_num)
  have hu1 : u < 1 := max_lt hx (by norm_num)
  set s : ℝ := u ^ (1 / (a : ℝ))
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hs1 : s < 1 := Real.rpow_lt_one hu0.le hu1 (by positivity)
  have hsa : s ^ a = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have hsum : Summable fun n ↦ (partitionFunction (a * n + b) : ℝ) * s ^ (a * n + b) :=
    (summable_partitionFunction_mul_pow hs0.le hs1).comp_injective fun m n h ↦
      Nat.eq_of_mul_eq_mul_left ha (by simpa using h)
  have hnorm : Summable fun n ↦ ‖((partitionFunction (a * n + b) : ℤ) : ℂ) * x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum.mul_right (s ^ b)⁻¹)
    rw [norm_mul, norm_pow, Complex.norm_intCast, Int.cast_natCast, Nat.abs_cast, pow_add,
      pow_mul, hsa, mul_assoc, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    gcongr
    exact le_max_left _ _
  rw [hasSumAt_int_iff]
  simp only [coeff_mk] at hnorm ⊢
  simpa using hnorm.of_norm.hasSum

/-- Formal identity `(∑ p(n) Xⁿ) ∏ (1 - Xᵐ) = 1` in `ℤ⟦X⟧`. -/
theorem mk_partitionFunction_mul_pentagonalSeries :
    (PowerSeries.mk fun n ↦ (partitionFunction n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ ↦ True)
  have h2 : (PowerSeries.mk fun n ↦ (partitionFunction n : ℤ)) = PowerSeries.mk fun n ↦
      ((Nat.Partition.restricted n (fun _ ↦ True)).card : ℤ) := by
    ext n; simp [Nat.Partition.restricted, partitionFunction]
  rw [h2, h1, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]
  simp only [ite_true]
  rw [← Multipliable.tprod_mul ?_ (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)]
  · convert tprod_one with i
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)

/-- Euler's function does not vanish in the unit disc. -/
theorem eulerFunction_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : eulerFunction x ≠ 0 := by
  have h := (hasSumAt_mk_partitionFunction_mul_add one_pos 0 hx).mul
    (RamanujanCongruences.hasSumAt_pentagonalSeries hx)
  simp only [one_mul, add_zero] at h
  rw [mk_partitionFunction_mul_pentagonalSeries] at h
  have h1 := h.unique (hasSumAt_one x)
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end Helpers

/-- The formal seven-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(7n + 5) Xⁿ) f(X)⁸ = 7 f(X⁷)³ f(X)⁴ + 49 X f(X⁷)⁷`, where `f(X) = pentagonalSeries ℤ`
(Andrews–Askey–Roy, §11.7). -/
theorem partitionPowerSeries_seven_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (7 * n + 5) : ℤ))) *
        pentagonalSeries ℤ ^ 8 =
      7 * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 3 * pentagonalSeries ℤ ^ 4 +
        49 * PowerSeries.X * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 7 := by
  sorry

/-- Ramanujan's seven-dissection: for `|q| < 1`,
`∑_{n ≥ 0} p(7n + 5) qⁿ = 7 f(q⁷)³ / f(q)⁴ + 49 q f(q⁷)⁷ / f(q)⁸`, where `f` is Euler's function
`eulerReciprocal` (Andrews–Askey–Roy, §11.7). -/
theorem hasSum_partitionFunction_seven {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionFunction (7 * n + 5) : ℂ) * q ^ n)
      (7 * eulerReciprocal (q ^ 7) ^ 3 / eulerReciprocal q ^ 4 +
        49 * q * eulerReciprocal (q ^ 7) ^ 7 / eulerReciprocal q ^ 8) := by
  have hq7 : ‖q ^ 7‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hS := hasSumAt_mk_partitionFunction_mul_add (a := 7) (by norm_num) 5 hq
  have hf := RamanujanCongruences.hasSumAt_pentagonalSeries hq
  have hf7 := hasSumAt_expand (p := 7) (by decide)
    (RamanujanCongruences.hasSumAt_pentagonalSeries hq7)
  have hL := hS.mul (hf.pow 8)
  rw [partitionPowerSeries_seven_dissection] at hL
  have hR := ((((hasSumAt_C (7 : ℤ) q).mul (hf7.pow 3)).mul (hf.pow 4)).add
    (((hasSumAt_C (49 : ℤ) q).mul (hasSumAt_X q)).mul (hf7.pow 7)))
  simp only [map_ofNat, algebraMap_int_eq] at hR
  have hE := hL.unique hR
  have h0 := eulerFunction_ne_zero_of_norm_lt_one hq
  rw [(hasProd_eulerReciprocal hq).2, (hasProd_eulerReciprocal hq7).2]
  rw [hasSumAt_int_iff] at hS
  simp only [coeff_mk] at hS
  convert hS using 1
  field_simp
  linear_combination hE.symm

/-- Ramanujan's partition congruence `p(11n + 6) ≡ 0 (mod 11)` (Andrews–Askey–Roy, §11.7;
DLMF §27.14(v)). -/
theorem eleven_dvd_card_partition (n : ℕ) : 11 ∣ partitionFunction (11 * n + 6) :=
  ramanujan_mod_eleven n

/-- The formal five-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵`, where `f(X) = pentagonalSeries ℤ` (Andrews–Askey–Roy,
§11.7). Evaluated at `|x| < 1` it gives DLMF 27.14.15 (`hasSum_partitionFunction_five`). -/
theorem partitionPowerSeries_five_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (5 * n + 4) : ℤ))) *
      pentagonalSeries ℤ ^ 6 =
        5 * (PowerSeries.expand 5 (by decide) (pentagonalSeries ℤ)) ^ 5 := by
  sorry

end DLMF.NumberTheory
