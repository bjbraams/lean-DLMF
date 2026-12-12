/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.DiagonalHooks
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Analysis.Normed.Field.Lemmas
import DLMF.Combinatorics.BoxedPartitions
import DLMF.Combinatorics.PartitionIdentities.RestrictedProducts
import DLMF.Combinatorics.PartitionIdentities.StaircaseAndPentagonal
import DLMF.Combinatorics.PartitionRefinements
import DLMF.NumberTheory.Basic.Partitions
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Formal Durfee decomposition

Andrews, Askey and Roy, *Special Functions*, §11.5, pp. 563–566.
The diagonal-hook bijection is in `DLMF.Combinatorics.DiagonalHooks`.
-/

public noncomputable section

open Finset Filter Complex PowerSeries DLMF.NumberTheory DLMF.QSeries
open scoped Classical Topology NNReal ENNReal PowerSeries.WithPiTopology

namespace DLMF.Combinatorics

/-- Generating series for partitions into at most the prescribed number of parts. -/
private def atMostSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n : ℕ => (partitionCountAtMostParts m n : ℚ))

/-- Finite Euler denominator for bounded partition length. -/
private def atMostDenominator (m : ℕ) : PowerSeries ℚ :=
  ∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (j.val + 1))

/-- The bounded-length series cancels its Euler denominator. -/
private lemma atMostSeries_mul (m : ℕ) : atMostSeries m * atMostDenominator m = 1 :=
  partitionCountAtMostParts_formal_mul_prod ℚ m

/-- The reciprocal finite denominator is the bounded-length partition series. -/
private lemma atMostDenominator_inv (m : ℕ) : (atMostDenominator m)⁻¹ = atMostSeries m := by
  have hc : constantCoeff (atMostDenominator m) ≠ 0 := by simp [atMostDenominator]
  calc
    (atMostDenominator m)⁻¹ =
        atMostSeries m * atMostDenominator m * (atMostDenominator m)⁻¹ := by
      rw [atMostSeries_mul, one_mul]
    _ = _ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- The reciprocal pentagonal series generates partitions. -/
private lemma pentagonalSeries_inv_eq_partitionSeries :
    (PowerSeries.pentagonalSeries ℚ)⁻¹ =
      PowerSeries.mk (fun n : ℕ => (partitionFunction n : ℚ)) := by
  let G := PowerSeries.mk (fun n : ℕ => (partitionFunction n : ℚ))
  let P := PowerSeries.pentagonalSeries ℚ
  have hG : Tendsto atMostSeries atTop (𝓝 G) := by
    refine (WithPiTopology.tendsto_iff_coeff_tendsto ℚ atMostSeries atTop G).mpr fun n => ?_
    exact tendsto_atTop_of_eventually_const (i₀ := n) fun m h =>
      by simp [atMostSeries, G, partitionCountAtMostParts_of_le h]
  have hP : Tendsto atMostDenominator atTop (𝓝 P) := by
    have hE : atMostDenominator = fun m => ∏ i ∈ range m, (1 - (X : PowerSeries ℚ) ^ (i + 1)) :=
      funext (Fin.prod_univ_eq_prod_range (fun i => 1 - (X : PowerSeries ℚ) ^ (i + 1)))
    rw [hE]
    exact (WithPiTopology.hasProd_one_sub_X_pow ℚ).tendsto_prod_nat
  have hmul : G * P = 1 := tendsto_nhds_unique ((hG.mul hP).congr atMostSeries_mul)
    tendsto_const_nhds
  have hcT : Tendsto (fun m => constantCoeff (atMostDenominator m)) atTop
      (𝓝 (constantCoeff P)) :=
    (WithPiTopology.continuous_constantCoeff ℚ).continuousAt.tendsto.comp hP
  have hc1 (m : ℕ) : constantCoeff (atMostDenominator m) = 1 := by
    simp [atMostDenominator]
  have hc : constantCoeff P ≠ 0 :=
    (tendsto_nhds_unique (hcT.congr hc1) tendsto_const_nhds).trans_ne one_ne_zero
  change P⁻¹ = G
  rw [← one_mul (P⁻¹), ← hmul, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Partition count associated with one Durfee square size. -/
private def durfeeCoefficient (m n : ℕ) : ℕ :=
  if m ^ 2 ≤ n then
    ∑ kl ∈ Finset.antidiagonal (n - m ^ 2),
      partitionCountAtMostParts m kl.1 * partitionCountAtMostParts m kl.2
  else 0

/-- A Durfee square exceeding the total size contributes zero. -/
private lemma durfeeCoefficient_zero_of_lt {m n : ℕ} (hn : n < m) :
    durfeeCoefficient m n = 0 := by
  rw [durfeeCoefficient, ite_eq_right (not_le_of_gt (hn.trans_le (Nat.le_self_pow (by decide) m)))]

/-- Coefficient formula for an individual Durfee term. -/
private lemma coeff_durfeeTerm (m n : ℕ) :
    coeff n ((PowerSeries.X : PowerSeries ℚ) ^ (m ^ 2) * (atMostDenominator m)⁻¹ ^ 2) =
      (durfeeCoefficient m n : ℚ) := by
  rw [atMostDenominator_inv, coeff_X_pow_mul', durfeeCoefficient]
  split_ifs with h
  · rw [pow_two (atMostSeries m), coeff_mul]
    simp [atMostSeries]
  · simp

/-- Generating series at fixed Durfee square size. -/
private lemma hasSum_durfeeCoefficient_row {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    HasSum (fun n : ℕ => (durfeeCoefficient m n : ℂ) * q ^ n)
      (q ^ (m ^ 2) / qPochhammer q q m ^ 2) := by
  let f (n : ℕ) := (partitionCountAtMostParts m n : ℂ) * q ^ n
  have hs : Summable (fun n : ℕ => ‖f n‖) := by
    apply Complex.summable_ofReal.mp
    simpa only [f, norm_mul, norm_pow, Complex.norm_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow] using
      (hasSum_partitionCountAtMostParts (q := (‖q‖ : ℂ)) (by simpa using hq) m).summable
  have hsum : ∑' n : ℕ, f n = (qPochhammer q q m)⁻¹ := by
    rw [(hasSum_partitionCountAtMostParts hq m).tsum_eq, prod_inv_distrib,
      qPochhammer_self_eq_prod]
  have hA := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs, hsum, ← pow_two] at hA
  rw [← hasSum_nat_add_iff' (m ^ 2)]
  have hzero : (∑ n ∈ range (m ^ 2), (durfeeCoefficient m n : ℂ) * q ^ n) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp [durfeeCoefficient, (mem_range.mp hn).not_ge]
  rw [hzero, sub_zero, div_eq_mul_inv, ← inv_pow]
  refine (hA.mul_left (q ^ (m ^ 2))).congr_fun fun n => ?_
  simp only [durfeeCoefficient, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
    Nat.cast_sum, Nat.cast_mul, pow_add]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun kl hkl => ?_
  have hkl' : kl.1 + kl.2 = n := by simpa using hkl
  dsimp only [f]
  rw [← hkl', pow_add]
  ring

/-- Total count over possible Durfee square sizes. -/
private def durfeeCoefficientSum (n : ℕ) : ℕ :=
  ∑ m ∈ range (n + 1), durfeeCoefficient m n

/-- The Durfee count generates the reciprocal infinite Euler product. -/
private lemma hasSum_durfeeCoefficientSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (durfeeCoefficientSum n : ℂ) * q ^ n)
      (qPochhammerInf q q)⁻¹ := by
  let F (mn : ℕ × ℕ) := (durfeeCoefficient mn.1 mn.2 : ℂ) * q ^ mn.2
  let r := (‖q‖ : ℂ)
  have hr : ‖r‖ < 1 := by simpa [r] using hq
  have hrowA (m : ℕ) : HasSum (fun n : ℕ => (‖F (m, n)‖ : ℂ))
      (r ^ (m ^ 2) / qPochhammer r r m ^ 2) := by
    simpa only [F, r, norm_mul, norm_pow, Complex.norm_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow] using hasSum_durfeeCoefficient_row hr m
  have hrowS : Summable (fun m : ℕ => ∑' n : ℕ, ‖F (m, n)‖) := by
    apply Complex.summable_ofReal.mp
    simp_rw [Complex.ofReal_tsum, fun m => (hrowA m).tsum_eq]
    exact (hasSum_durfee_square hr).summable
  have hF : Summable F := Summable.of_norm <|
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => Complex.summable_ofReal.mp (hrowA m).summable, hrowS⟩
  have hT := hF.hasSum.prod_fiberwise (fun m => hasSum_durfeeCoefficient_row hq m)
  have hF' : HasSum F (qPochhammerInf q q)⁻¹ :=
    hT.unique (hasSum_durfee_square hq) ▸ hF.hasSum
  have hswap : HasSum (fun nm : ℕ × ℕ => F (nm.2, nm.1)) (qPochhammerInf q q)⁻¹ :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF'
  refine hswap.prod_fiberwise fun n => ?_
  rw [durfeeCoefficientSum, Nat.cast_sum, sum_mul]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  have hm' : n < m := by simp only [mem_range] at hm; omega
  simp [F, durfeeCoefficient_zero_of_lt hm']

/-- The partition function generates the reciprocal infinite Euler product. -/
private lemma hasSum_partitionFunction {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionFunction n : ℂ) * q ^ n) (qPochhammerInf q q)⁻¹ := by
  have H := (hasSum_partitionCountIn_and_hasProd hq Set.univ).1
  have hM : Multipliable (fun j : ℕ => 1 - q * q ^ j) := by
    have H := multipliable_one_add_of_summable (f := fun j : ℕ => -(q * q ^ j)) ?_
    · simpa only [sub_eq_add_neg] using H
    · simp only [norm_neg, norm_mul, norm_pow]
      exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hn : (∏' j : ℕ, (1 - q * q ^ j)) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  simpa only [partitionCountIn, Nat.Partition.restricted, Set.mem_univ, implies_true, filter_true,
    Finset.card_univ, ite_true, hM.tprod_inv₀ hn, qPochhammerInf, pow_succ'] using H

/-- Natural coefficients determine an analytic expansion at the origin. -/
private lemma hasFPowerSeriesAt_of_natCoeff {c : ℕ → ℕ} {f : ℂ → ℂ}
    (h : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * q ^ n) (f q)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))) 0 := by
  let r : ℝ≥0 := 1 / 2
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))
  have hr : (0 : ℝ≥0∞) < r := by norm_num [r]
  have hr1 : (r : ℝ) < 1 := by norm_num [r]
  have hnorm : Summable (fun n : ℕ => ‖P n‖₊ * r ^ n) := by
    apply NNReal.summable_coe.mp
    apply Complex.summable_ofReal.mp
    have H := (h (q := (r : ℂ)) (by simpa using hr1)).summable
    simpa only [P, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow] using H
  refine ⟨↑r, P.le_radius_of_summable_nnNorm hnorm, hr, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < (r : ℝ) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    exact hy
  simpa only [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    using h (hy'.trans hr1)

/-- The sum over Durfee sizes equals the partition function. -/
private lemma durfeeCoefficientSum_eq_partitionFunction :
    durfeeCoefficientSum = partitionFunction := by
  have hD := hasFPowerSeriesAt_of_natCoeff (c := durfeeCoefficientSum)
    (fun h => hasSum_durfeeCoefficientSum h)
  have hP := hasFPowerSeriesAt_of_natCoeff (c := partitionFunction)
    (fun h => hasSum_partitionFunction h)
  have H := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hD.eq_formalMultilinearSeries hP)
  funext n
  exact_mod_cast congrFun H n

/-- The Durfee-square identity is a coefficientwise formal power-series identity.
Andrews–Askey–Roy, §11.5. Each coefficient receives only finitely
many summands, and every finite denominator has constant coefficient one. -/
theorem hasSum_durfee_square_formal :
    HasSum (fun m : ℕ => (PowerSeries.X : PowerSeries ℚ) ^ (m ^ 2) *
      (∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (j.val + 1)))⁻¹ ^ 2)
      ((PowerSeries.pentagonalSeries ℚ)⁻¹) := by
  rw [pentagonalSeries_inv_eq_partitionSeries, ← durfeeCoefficientSum_eq_partitionFunction,
    WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [show ∀ m : ℕ, (∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (j.val + 1))) =
    atMostDenominator m from fun _ => rfl, coeff_durfeeTerm, coeff_mk, durfeeCoefficientSum,
    Nat.cast_sum]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  have hm' : n < m := by simp only [mem_range] at hm; omega
  simp [durfeeCoefficient_zero_of_lt hm']

end DLMF.Combinatorics
