/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.DiagonalHooks
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import DLMF.QSeries.Basic.Pochhammer
public import DLMF.Combinatorics.Basic.Partitions
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import DLMF.Combinatorics.BoxedPartitions
import DLMF.Combinatorics.PartitionIdentities.RestrictedProducts
import DLMF.Combinatorics.PartitionIdentities.StaircaseAndPentagonal
import DLMF.Combinatorics.Staircase
import DLMF.QHypergeometric.BasicSummations.QGauss
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Heine
import DLMF.QSeries.QExponential
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Partition refinements and Ferrers-diagram identities

Andrews, Askey and Roy, *Special Functions*, Chapter 11. The existing Mathlib
partition type and local gap predicate are reused. The counts here refine these
by exact length, least part or bounded multiplicity.
-/

public section

open Filter Finset
open DLMF.NumberTheory DLMF.QHypergeometric DLMF.QSeries
open scoped Classical PowerSeries.WithPiTopology Topology

noncomputable section

namespace DLMF.Combinatorics

/-- Partitions with parts in a set and multiplicities at most a fixed bound.
Andrews–Askey–Roy, *Special Functions*, §11.1. -/
@[expose]
def partitionCountMultiplicityIn (S : Set ℕ) (r n : ℕ) : ℕ :=
  #{p : n.Partition | ∀ a ∈ p.parts, a ∈ S ∧ p.parts.count a ≤ r}

/-- The finite bounded-multiplicity count. -/
theorem partitionCountMultiplicityIn_def (S : Set ℕ) (r n : ℕ) :
    partitionCountMultiplicityIn S r n =
      #{p : n.Partition | ∀ a ∈ p.parts, a ∈ S ∧ p.parts.count a ≤ r} := rfl

/-- Partitions of an exact length, a minimum gap, and a minimum part.
Andrews–Askey–Roy, *Special Functions*, Theorem 11.4.2. -/
@[expose]
def partitionCountExactGap (k l m n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card = m ∧ PartsDifferAtLeast k p ∧ ∀ a ∈ p.parts, l ≤ a}

/-- The exact-length, gap and least-part conditions defining the count. -/
theorem partitionCountExactGap_def (k l m n : ℕ) :
    partitionCountExactGap k l m n =
      #{p : n.Partition | p.parts.card = m ∧ PartsDifferAtLeast k p ∧
        ∀ a ∈ p.parts, l ≤ a} := rfl

/-- The formal generating product for partitions with parts in `S`, each part repeated at most
`r` times: `∑ₙ p(S, ≤ r, n) Xⁿ = ∏_{j ∈ S, j ≥ 1} (1 + X^j + ⋯ + X^{rj})` in `ℤ⟦X⟧` with the
coefficientwise topology. Andrews–Askey–Roy, *Special Functions*, §11.1. This is Mathlib's
`Nat.Partition.hasProd_genFun` with the character `f(i, c) = [i ∈ S ∧ c ≤ r]`. -/
theorem hasProd_partitionCountMultiplicityIn_formal (S : Set ℕ) (r : ℕ) :
    HasProd (fun j : ℕ => if j + 1 ∈ S then
      ∑ k ∈ Finset.range (r + 1), (PowerSeries.X : PowerSeries ℤ) ^ ((j + 1) * k)
      else 1)
      (PowerSeries.mk (fun n : ℕ => (partitionCountMultiplicityIn S r n : ℤ))) := by
  convert Nat.Partition.hasProd_genFun (R := ℤ)
    (fun i c ↦ if i ∈ S ∧ c ≤ r then (1 : ℤ) else 0) using 1
  · ext1 i
    split_ifs with hi
    · rw [sum_range_eq_add_Ico _ (Nat.succ_pos r), sum_Ico_eq_sum_range]
      congrm $(by simp) + ?_
      rw [tsum_eq_sum (s := range r) (fun b hb => by
        have : ¬ b + 1 ≤ r := by simpa using hb
        simp only [hi, this, and_false, ite_false]
        exact zero_smul _ _)]
      refine sum_congr rfl fun b hb => ?_
      have : b + 1 ≤ r := by simpa using hb
      simp only [hi, this, and_self, ite_true, add_comm 1 b]
      exact (one_smul _ _).symm
    · simp only [hi, false_and, ite_false]
      simp only [Algebra.smul_def, map_zero, zero_mul, tsum_zero, add_zero]
  · ext n
    simp_rw [partitionCountMultiplicityIn, Nat.Partition.coeff_genFun, card_filter,
      Finsupp.prod, prod_boole]
    simp

-- Specialize the formal bounded-multiplicity product to a finite set of parts.

/-- Generating factor for a part with bounded multiplicity. -/
private def boundedPartFactor (S : Set ℕ) (r : ℕ) (q : ℂ) (j : ℕ) : ℂ :=
  if j + 1 ∈ S then ∑ k ∈ range (r + 1), q ^ ((j + 1) * k) else 1

/-- Generating series for the multiplicity count with a finite part cutoff. -/
private lemma hasSum_partitionCountMultiplicityIn_trunc (S : Set ℕ) (r N : ℕ) (q : ℂ) :
    HasSum (fun n : ℕ => (partitionCountMultiplicityIn (S ∩ Set.Iic N) r n : ℂ) * q ^ n)
      (∏ j ∈ range N, boundedPartFactor S r q j) := by
  let f (j : ℕ) : Polynomial ℤ :=
    if j + 1 ∈ S then ∑ k ∈ range (r + 1), Polynomial.X ^ ((j + 1) * k) else 1
  let P : Polynomial ℤ := ∏ j ∈ range N, f j
  let G (j : ℕ) : PowerSeries ℤ := if j + 1 ∈ S ∩ Set.Iic N then
    ∑ k ∈ range (r + 1), PowerSeries.X ^ ((j + 1) * k) else 1
  have hG : HasProd G (∏ j ∈ range N, G j) := by
    refine hasProd_prod_of_ne_finset_one fun j hj => ?_
    have hj' : ¬ j < N := fun h => hj (mem_range.mpr h)
    simp [G, hj']
  have hP : (P : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (partitionCountMultiplicityIn (S ∩ Set.Iic N) r n : ℤ)) := by
    have hG' : HasProd G (PowerSeries.mk (fun n =>
        (partitionCountMultiplicityIn (S ∩ Set.Iic N) r n : ℤ))) := by
      have H := hasProd_partitionCountMultiplicityIn_formal (S ∩ Set.Iic N) r
      convert H using 1
      funext j
      by_cases h : j + 1 ∈ S ∩ Set.Iic N <;> simp only [G, h, ite_true, ite_false]
    rw [← hG.unique hG']
    change Polynomial.coeToPowerSeries.ringHom P = _
    dsimp only [P]
    rw [map_prod]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < N := mem_range.mp hj
    by_cases hS : j + 1 ∈ S
    · simp [G, f, hS, hj', map_sum, map_pow]
    · simp [G, f, hS]
  have hc (n : ℕ) : P.coeff n = (partitionCountMultiplicityIn (S ∩ Set.Iic N) r n : ℤ) := by
    rw [← Polynomial.coeff_coe, hP, PowerSeries.coeff_mk]
  have eval_P : P.eval₂ (Int.castRingHom ℂ) q = ∏ j ∈ range N, boundedPartFactor S r q j := by
    change Polynomial.eval₂RingHom (Int.castRingHom ℂ) q P = _
    dsimp only [P]
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    by_cases hS : j + 1 ∈ S <;> simp [f, boundedPartFactor, hS, map_sum, map_pow]
  rw [← eval_P, Polynomial.eval₂_eq_sum_range]
  simp_rw [hc, map_natCast]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have h : P.natDegree < n := by simpa only [mem_range, not_lt, Nat.add_one_le_iff] using hn
  have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt h
  rw [hc, Int.natCast_eq_zero] at hc0
  simp [hc0]

/-- The bounded multiplicity factors have a convergent product. -/
private lemma multipliable_boundedPartFactor (S : Set ℕ) (r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) : Multipliable (boundedPartFactor S r q) := by
  let h (j : ℕ) := if j + 1 ∈ S then ∑ k ∈ range r, q ^ ((j + 1) * (k + 1)) else 0
  have e (j : ℕ) : boundedPartFactor S r q j = 1 + h j := by
    by_cases hj : j + 1 ∈ S
    · simp [boundedPartFactor, h, hj, sum_range_succ', add_comm]
    · simp [boundedPartFactor, h, hj]
  rw [show boundedPartFactor S r q = fun j => 1 + h j from funext e]
  apply multipliable_one_add_of_summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖).mul_left (r : ℝ))
  change ‖h j‖ ≤ (r : ℝ) * (‖q‖ ^ j * ‖q‖)
  rw [← pow_succ]
  by_cases hj : j + 1 ∈ S
  · rw [show h j = ∑ k ∈ range r, q ^ ((j + 1) * (k + 1)) by simp [h, hj]]
    calc ‖∑ k ∈ range r, q ^ ((j + 1) * (k + 1))‖ ≤
        ∑ k ∈ range r, ‖q ^ ((j + 1) * (k + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range r, ‖q‖ ^ (j + 1) := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_pow]
        apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
        exact Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by simp [nsmul_eq_mul]
  · simp [h, hj]
    positivity

/-- Geometric quotient formula for a bounded multiplicity factor. -/
private lemma boundedPartFactor_eq_quotient (S : Set ℕ) (r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) (j : ℕ) :
    boundedPartFactor S r q j = if j + 1 ∈ S then
      (1 - q ^ ((r + 1) * (j + 1))) / (1 - q ^ (j + 1)) else 1 := by
  by_cases hS : j + 1 ∈ S
  · simp only [boundedPartFactor, hS, ite_true, pow_mul q (j + 1)]
    have hne : q ^ (j + 1) ≠ 1 := by
      intro h
      have hh := pow_lt_one₀ (norm_nonneg q) hq (n := j + 1) (by omega)
      rw [← norm_pow, h, norm_one] at hh
      exact lt_irrefl _ hh
    rw [geom_sum_eq hne, mul_comm (r + 1), pow_mul]
    rw [← neg_div_neg_eq]
    ring
  · simp [boundedPartFactor, hS]

/-- The generating product for restricted bounded multiplicities.
Andrews–Askey–Roy, *Special Functions*, §11.1. -/
theorem hasProd_partitionCountMultiplicityIn (S : Set ℕ) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (partitionCountMultiplicityIn S r n : ℂ) * q ^ n) ∧
      HasProd (fun j : ℕ => if j + 1 ∈ S then
        (1 - q ^ ((r + 1) * (j + 1))) / (1 - q ^ (j + 1)) else 1)
        (∑' n : ℕ, (partitionCountMultiplicityIn S r n : ℂ) * q ^ n) := by
  let c (U : Set ℕ) (n : ℕ) := partitionCountMultiplicityIn U r n
  let r₀ := ‖q‖
  let B (n : ℕ) := (partitionCountIn Set.univ n : ℝ) * r₀ ^ n
  have hB : Summable B := by
    have H := (hasSum_partitionCountIn_and_hasProd
      (q := (r₀ : ℂ)) (by simpa [r₀] using hq) Set.univ).1.summable
    apply Complex.summable_ofReal.mp
    simpa only [B, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using H
  have hle (U : Set ℕ) (n : ℕ) : c U n ≤ partitionCountIn Set.univ n := by
    apply card_le_card
    intro p hp
    simp [Nat.Partition.restricted]
  have hnorm (U : Set ℕ) (n : ℕ) : ‖(c U n : ℂ) * q ^ n‖ ≤ B n := by
    simp only [norm_mul, Complex.norm_natCast, norm_pow, B, r₀]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle U n) (by positivity)
  have heq (N n : ℕ) (hn : n ≤ N) : c (S ∩ Set.Iic N) n = c S n := by
    unfold c partitionCountMultiplicityIn
    apply congrArg Finset.card
    ext p
    simp only [mem_filter, mem_univ, true_and, Set.mem_inter_iff, Set.mem_Iic, and_assoc]
    exact ⟨fun h a ha => ⟨(h a ha).1, (h a ha).2.2⟩,
      fun h a ha => ⟨(h a ha).1, (Nat.Partition.le_of_mem_parts ha).trans hn, (h a ha).2⟩⟩
  have hterm (n : ℕ) : Tendsto (fun N => (c (S ∩ Set.Iic N) n : ℂ) * q ^ n) atTop
      (𝓝 ((c S n : ℂ) * q ^ n)) :=
    tendsto_atTop_of_eventually_const (i₀ := n) fun N hN => by rw [heq N n hN]
  have hproducts : Tendsto (fun N => ∏ j ∈ range N, boundedPartFactor S r q j) atTop
      (𝓝 (∑' n : ℕ, (c S n : ℂ) * q ^ n)) := by
    have H := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun N n => (c (S ∩ Set.Iic N) n : ℂ) * q ^ n)
      (g := fun n => (c S n : ℂ) * q ^ n) hB hterm
      (Eventually.of_forall fun N n => hnorm (S ∩ Set.Iic N) n)
    refine H.congr fun N => ?_
    exact (hasSum_partitionCountMultiplicityIn_trunc S r N q).tsum_eq
  have hm := (multipliable_boundedPartFactor S r hq).hasProd
  have hprod := tendsto_nhds_unique hm.tendsto_prod_nat hproducts
  refine ⟨Summable.of_norm_bounded hB (hnorm S), ?_⟩
  rw [← funext (boundedPartFactor_eq_quotient S r hq)]
  rwa [← hprod]

/-- Equivalent formulas for the staircase size. -/
private lemma staircaseSize_eq (k l m : ℕ) :
    k * m.choose 2 + l * m = l * m + k * m * (m - 1) / 2 := by
  rw [Nat.choose_two_right, ← Nat.mul_div_assoc k m.even_mul_pred_self.two_dvd,
    ← Nat.mul_assoc, add_comm]

/-- Subtracting the staircase reduces the exact gap count to an ordinary count. -/
private lemma partitionCountExactGap_eq (k l m n : ℕ) (hl : 1 ≤ l) :
    partitionCountExactGap k l m n =
      if l * m + k * m * (m - 1) / 2 ≤ n then
        partitionCountAtMostParts m (n - (l * m + k * m * (m - 1) / 2)) else 0 := by
  rw [← staircaseSize_eq, ← card_partsDiffer_exactLength k l m n hl, partitionCountExactGap]
  congr 1
  apply filter_congr
  intro p hp
  tauto

/-- The formal generating function for partitions with at most a fixed number of parts. -/
theorem partitionCountAtMostParts_formal_mul_prod (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.mk (fun n : ℕ => (partitionCountAtMostParts m n : R)) *
      (∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries R) ^ (j.val + 1))) = 1 := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty, mul_one]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, partitionCountAtMostParts_zero_left]
    split_ifs <;> simp_all
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have h :
        PowerSeries.mk (fun n : ℕ => (partitionCountAtMostParts (m + 1) n : R)) *
          (1 - (PowerSeries.X : PowerSeries R) ^ (m + 1)) =
        PowerSeries.mk (fun n : ℕ => (partitionCountAtMostParts m n : R)) := by
      ext n
      simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
      nth_rw 1 [partitionCountAtMostParts_succ_eq]
      split_ifs <;> push_cast <;> ring
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_comm (∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries R) ^ (j.val + 1))) _,
      ← mul_assoc, h, ih]

/-- The formal staircase identity with its finite denominator multiplied through.
Andrews–Askey–Roy, *Special Functions*, Theorem 11.4.2. -/
theorem partitionCountExactGap_formal (k m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    PowerSeries.mk (fun n : ℕ => (partitionCountExactGap k l m n : ℤ)) *
        (∏ j : Fin m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (j.val + 1))) =
      (PowerSeries.X : PowerSeries ℤ) ^ (l * m + k * m * (m - 1) / 2) := by
  let d := l * m + k * m * (m - 1) / 2
  have he : PowerSeries.mk (fun n : ℕ => (partitionCountExactGap k l m n : ℤ)) =
      (PowerSeries.X : PowerSeries ℤ) ^ d *
        PowerSeries.mk (fun n : ℕ => (partitionCountAtMostParts m n : ℤ)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', partitionCountExactGap_eq k l m n hl]
    simp only [d, PowerSeries.coeff_mk, Nat.cast_ite, Nat.cast_zero]
  rw [he, mul_assoc, partitionCountAtMostParts_formal_mul_prod, mul_one]

/-- The staircase generating function for exact length and minimum gap.
Andrews–Askey–Roy, *Special Functions*, Theorems 11.4.1–11.4.2. -/
theorem hasSum_partitionCountExactGap (k m : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionCountExactGap k l m n : ℂ) * q ^ n)
      (q ^ (l * m + k * m * (m - 1) / 2) / qPochhammer q q m) := by
  let d := l * m + k * m * (m - 1) / 2
  rw [← hasSum_nat_add_iff' d]
  have hz : ∑ i ∈ range d, (partitionCountExactGap k l m i : ℂ) * q ^ i = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hn' : ¬ d ≤ n := (mem_range.mp hn).not_ge
    simp [partitionCountExactGap_eq k l m n hl, d, hn']
  rw [hz, sub_zero, div_eq_mul_inv, qPochhammer_self_eq_prod, ← prod_inv_distrib]
  refine ((hasSum_partitionCountAtMostParts hq m).mul_left (q ^ d)).congr_fun fun n => ?_
  have hdn : d ≤ n + d := Nat.le_add_left _ _
  rw [partitionCountExactGap_eq k l m (n + d) hl]
  simp only [← show d = l * m + k * m * (m - 1) / 2 from rfl, hdn, ite_true,
    Nat.add_sub_cancel, pow_add]
  ring

/-- The bivariate gap generating series records size and length. -/
private lemma hasSum_partitionCountExactGap_bivariate {q z : ℂ} (hq : ‖q‖ < 1)
    (k : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (hs : Summable fun m : ℕ => ‖z‖ ^ m * ‖q‖ ^ (l * m + k * m * (m - 1) / 2)) :
    HasSum (fun mn : ℕ × ℕ => (partitionCountExactGap k l mn.1 mn.2 : ℂ) * z ^ mn.1 * q ^ mn.2)
      (∑' m : ℕ, z ^ m * q ^ (l * m + k * m * (m - 1) / 2) / qPochhammer q q m) := by
  let e (m : ℕ) := l * m + k * m * (m - 1) / 2
  let F (mn : ℕ × ℕ) := (partitionCountExactGap k l mn.1 mn.2 : ℂ) * z ^ mn.1 * q ^ mn.2
  let r := ‖q‖
  let R (m : ℕ) := ‖z‖ ^ m * r ^ e m * ∏ j ∈ Icc 1 m, (1 - r ^ j)⁻¹
  have hr0 : 0 ≤ r := norm_nonneg q
  have hrowNorm (m : ℕ) : HasSum (fun n : ℕ => ‖F (m, n)‖) (R m) := by
    refine Complex.hasSum_ofReal.mp ?_
    have hrq : ‖(r : ℂ)‖ < 1 := by simpa [r] using hq
    have H := (hasSum_partitionCountExactGap k m hl hrq).mul_left ((‖z‖ : ℂ) ^ m)
    rw [qPochhammer_self_eq_prod, div_eq_mul_inv, ← prod_inv_distrib] at H
    convert H using 1
    · ext n
      simp only [F, r, norm_mul, norm_pow, Complex.norm_natCast, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    · simp [R, e, mul_assoc]
  have hR : Summable R := by
    refine Summable.of_nonneg_of_le
      (fun m => (hrowNorm m).nonneg (fun _ => norm_nonneg _)) ?_
      (hs.mul_left (Real.exp (1 / (1 - r) ^ 2)))
    intro m
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left (prod_one_sub_pow_inv_le hr0 hq _ (by simp))
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr0 _)
  have hF : Summable F := Summable.of_norm <|
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hrowNorm m).summable, by simpa only [fun m => (hrowNorm m).tsum_eq] using hR⟩
  have hrow (m : ℕ) : HasSum (fun n => F (m, n))
      (z ^ m * q ^ e m / qPochhammer q q m) := by
    rw [mul_div_assoc]
    refine ((hasSum_partitionCountExactGap k m hl hq).mul_left (z ^ m)).congr_fun fun n => ?_
    dsimp only [F]
    ring
  change HasSum F (∑' m : ℕ, z ^ m * q ^ e m / qPochhammer q q m)
  rw [(hF.hasSum.prod_fiberwise hrow).tsum_eq]
  exact hF.hasSum

/-- A quadratic exponent ensures summability against exponential growth. -/
private lemma summable_pow_choose_two_mul {r x : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 0 ≤ x) : Summable fun m : ℕ => r ^ m.choose 2 * x ^ m := by
  have ht : Tendsto (fun n : ℕ => r ^ n * x) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const x
  have hev : ∀ᶠ n : ℕ in atTop, r ^ n * x < 1 / 2 :=
    ht (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hmaj : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + (2 * M + 1))) :=
    (summable_nat_add_iff (2 * M + 1)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [← summable_nat_add_iff (2 * M + 1)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmaj
  let m := n + (2 * M + 1)
  have hineq : M * m ≤ m.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc M * m * 2 = m * (2 * M) := by ring
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by dsimp only [m]; omega)
  change r ^ m.choose 2 * x ^ m ≤ (1 / 2 : ℝ) ^ m
  calc r ^ m.choose 2 * x ^ m ≤ r ^ (M * m) * x ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr.le hineq) (pow_nonneg hx _)
    _ = (r ^ M * x) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hM M le_rfl).le _

/-- The two-variable length generating function for unrestricted partitions.
Andrews–Askey–Roy, *Special Functions*, Theorem 11.4.6. -/
theorem hasSum_partitionCountExactGap_zero_bivariate {q z : ℂ}
    (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasSum (fun mn : ℕ × ℕ =>
      (partitionCountExactGap 0 1 mn.1 mn.2 : ℂ) * z ^ mn.1 * q ^ mn.2)
      ((qPochhammerInf (z * q) q)⁻¹) := by
  have hs : Summable (fun m : ℕ => ‖z‖ ^ m * ‖q‖ ^ (1 * m + 0 * m * (m - 1) / 2)) := by
    simpa only [one_mul, zero_mul, Nat.zero_div, add_zero, ← mul_pow, ← norm_mul] using
      summable_geometric_of_lt_one (norm_nonneg _) hzq
  have h := hasSum_partitionCountExactGap_bivariate hq 0 le_rfl hs
  simpa only [one_mul, zero_mul, Nat.zero_div, add_zero, ← mul_pow,
    tsum_div_qPochhammer hq hzq, one_div] using h

/-- The two-variable length generating function for distinct partitions.
Andrews–Askey–Roy, *Special Functions*, Theorem 11.4.6. -/
theorem hasSum_partitionCountExactGap_one_bivariate {q : ℂ}
    (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun mn : ℕ × ℕ =>
      (partitionCountExactGap 1 1 mn.1 mn.2 : ℂ) * z ^ mn.1 * q ^ mn.2)
      (qPochhammerInf (-z * q) q) := by
  have hexp (m : ℕ) : 1 * m + 1 * m * (m - 1) / 2 = m.choose 2 + m :=
    (staircaseSize_eq 1 1 m).symm.trans (by simp)
  have hs : Summable (fun m : ℕ => ‖z‖ ^ m * ‖q‖ ^ (1 * m + 1 * m * (m - 1) / 2)) := by
    convert summable_pow_choose_two_mul (norm_nonneg q) hq
      (mul_nonneg (norm_nonneg z) (norm_nonneg q)) using 1
    ext m
    rw [hexp, pow_add, mul_pow]
    ring
  have h := hasSum_partitionCountExactGap_bivariate hq 1 le_rfl hs
  have hsum : (∑' m : ℕ, z ^ m * q ^ (1 * m + 1 * m * (m - 1) / 2) / qPochhammer q q m) =
      qPochhammerInf (-z * q) q := by
    rw [neg_mul, ← tsum_qExp hq]
    apply tsum_congr
    intro m
    rw [hexp, pow_add, mul_pow]
    ring
  rwa [hsum] at h

/-- The bivariate gap-two series before Rogers–Ramanujan specialization.
Andrews–Askey–Roy, *Special Functions*, Theorem 11.4.6. -/
theorem hasSum_partitionCountExactGap_two_bivariate {q : ℂ}
    (hq : ‖q‖ < 1) {l : ℕ} (hl : 1 ≤ l) (z : ℂ) :
    HasSum (fun mn : ℕ × ℕ =>
      (partitionCountExactGap 2 l mn.1 mn.2 : ℂ) * z ^ mn.1 * q ^ mn.2)
      (∑' m : ℕ, z ^ m * q ^ (l * m + m * (m - 1)) / qPochhammer q q m) := by
  have hexp (m : ℕ) : l * m + 2 * m * (m - 1) / 2 = l * m + m * (m - 1) := by
    rw [Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hs : Summable (fun m : ℕ => ‖z‖ ^ m * ‖q‖ ^ (l * m + 2 * m * (m - 1) / 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (summable_pow_choose_two_mul (norm_nonneg q) hq (norm_nonneg z))
    rw [hexp, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.le_add_left _ _)
  simpa only [hexp] using hasSum_partitionCountExactGap_bivariate hq 2 hl hs

-- The q-Gauss terms after setting both upper parameters to the reciprocal of t.

/-- Summand in the Durfee square expansion. -/
private def durfeeTerm (q t : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ range n, (t - q ^ j)) ^ 2 * q ^ n / qPochhammer q q n ^ 2

/-- Specialization of the Durfee summand at zero auxiliary parameter. -/
private lemma durfeeTerm_zero (q : ℂ) (n : ℕ) :
    durfeeTerm q 0 n = q ^ (n ^ 2) / qPochhammer q q n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [durfeeTerm]
  unfold durfeeTerm
  congr 1
  rw [← Finset.prod_pow]
  simp only [zero_sub, neg_sq, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add,
    ← Finset.sum_mul, sum_range_id_mul_two]
  congr 1
  rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
  exact Nat.sub_add_cancel (Nat.le_mul_self _)

/-- The Durfee summand varies continuously with the auxiliary parameter. -/
private lemma continuous_durfeeTerm (q : ℂ) (n : ℕ) :
    Continuous (fun t => durfeeTerm q t n) := by
  change Continuous (fun t => (∏ j ∈ range n, (t - q ^ j)) ^ 2 * q ^ n / _)
  exact ((continuous_finsetProd _ fun _ _ => continuous_id.sub continuous_const).pow 2
    |>.mul_const _).div_const _

/-- The Durfee summand is a basic hypergeometric term. -/
private lemma durfeeTerm_eq_qPhiTerm {t : ℂ} (ht : t ≠ 0) (q : ℂ) (n : ℕ) :
    durfeeTerm q t n = qPhiTerm [t⁻¹, t⁻¹] [q] q (q * t ^ 2) n := by
  have h (j : ℕ) : t * (1 - t⁻¹ * q ^ j) = t - q ^ j := by field_simp
  have hp : (∏ j ∈ range n, (t - q ^ j)) = t ^ n * qPochhammer t⁻¹ q n := by
    simp_rw [← h, prod_mul_distrib, Finset.prod_const, Finset.card_range, qPochhammer_eq_prod]
  rw [durfeeTerm, hp]
  have hphase : qPhiExponent [t⁻¹, t⁻¹] [q] = 0 := by norm_num [qPhiExponent]
  simp only [qPhiTerm, hphase, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, zpow_zero, mul_pow, ← pow_two]
  ring

/-- A summable majorant for the Durfee terms. -/
private lemma summable_durfeeTerm {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ n : ℕ, ‖durfeeTerm q t n‖ ≤ B * ‖q‖ ^ n := by
  obtain ⟨D, hD⟩ := exists_norm_recip_qPochhammer_le hq
  let E := Real.exp (1 / (1 - ‖q‖))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨E ^ 2 * D ^ 2, by positivity, fun t ht n => ?_⟩
  have hP : ‖∏ j ∈ range n, (t - q ^ j)‖ ≤ E := by
    rw [norm_prod]
    calc
      (∏ j ∈ range n, ‖t - q ^ j‖) ≤ ∏ j ∈ range n, Real.exp (‖q‖ ^ j) := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        calc
          ‖t - q ^ j‖ ≤ ‖t‖ + ‖q ^ j‖ := norm_sub_le _ _
          _ ≤ Real.exp (‖q‖ ^ j) := by rw [norm_pow]; linarith [Real.add_one_le_exp (‖q‖ ^ j)]
      _ = Real.exp (∑ j ∈ range n, ‖q‖ ^ j) := (Real.exp_sum _ _).symm
      _ ≤ E := by
        dsimp only [E]
        rw [Real.exp_le_exp, one_div, ← tsum_geometric_of_lt_one (norm_nonneg q) hq]
        exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
          (fun _ _ => by positivity)
  rw [durfeeTerm, div_eq_mul_inv, ← inv_pow, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_pow]
  calc _ ≤ (E ^ 2 * ‖q‖ ^ n) * D ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP 2)
          (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) (hD n) 2) (by positivity)
          (by positivity)
    _ = _ := by ring

/-- The Durfee-square decomposition of the unrestricted partition product.
Andrews–Askey–Roy, *Special Functions*, §11.5. -/
theorem hasSum_durfee_square {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => q ^ (m ^ 2) / qPochhammer q q m ^ 2)
      ((qPochhammerInf q q)⁻¹) := by
  let L : Filter ℂ := 𝓝[≠] (0 : ℂ)
  have hc : ∀ a : ℂ, ContinuousAt (fun t => qPochhammerInf t q) a :=
    fun a => (analyticOnNhd_qPochhammerInf hq a (Set.mem_univ _)).continuousAt
  have hn := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hb : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t ∈ Metric.ball 0 1 :=
    Metric.ball_mem_nhds _ zero_lt_one
  have hnear : ∀ᶠ t : ℂ in L, ‖t‖ < 1 ∧ t ≠ 0 := by
    filter_upwards [hb.filter_mono (show L ≤ 𝓝 0 from nhdsWithin_le_nhds),
      self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with t h₁ h₂
    exact ⟨by simpa [Metric.mem_ball] using h₁, by simpa using h₂⟩
  let G (t : ℂ) := qPochhammerInf (q * t) q ^ 2 /
    (qPochhammerInf q q * qPochhammerInf (q * t ^ 2) q)
  have hG0 : G 0 = (qPochhammerInf q q)⁻¹ := by simp [G]
  have hG : ContinuousAt G 0 := by
    have hC : Continuous (fun t => qPochhammerInf t q) := continuous_iff_continuousAt.mpr hc
    have h1 : Continuous (fun t : ℂ => qPochhammerInf (q * t) q) :=
      hC.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun t : ℂ => qPochhammerInf (q * t ^ 2) q) :=
      hC.comp (continuous_const.mul (continuous_id.pow 2))
    exact (h1.continuousAt.pow 2).div (h2.continuousAt.const_mul _) (by simpa using hn)
  have hGs : (fun t => ∑' n : ℕ, durfeeTerm q t n) =ᶠ[L] G := by
    filter_upwards [hnear] with t ht
    have htinv : 1 < ‖t⁻¹‖ := by
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr ht.2)]
      exact ht.1
    have hqt : ‖q‖ < ‖t⁻¹ * t⁻¹‖ := by rw [norm_mul]; nlinarith
    have hreg : QDenominatorRegular [q] q := by
      intro c hc n
      simp only [List.mem_singleton] at hc
      subst c
      intro H
      have hh := pow_lt_one₀ (norm_nonneg q) hq (n := n + 1) (by omega)
      have hN := congrArg (fun x : ℂ => ‖x‖) H
      simp only [norm_mul, norm_pow, norm_one] at hN
      rw [pow_succ', hN] at hh
      exact (lt_irrefl _ hh)
    have h := q_gauss (a := t⁻¹) (b := t⁻¹) hq hqt hreg
    have heq : q / (t⁻¹ * t⁻¹) = q * t ^ 2 := by field_simp
    rw [heq] at h
    simp only [div_inv_eq_mul, qPochhammerListInf, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← pow_two] at h
    have hterm : durfeeTerm q t = qPhiTerm [t⁻¹, t⁻¹] [q] q (q * t ^ 2) :=
      funext (durfeeTerm_eq_qPhiTerm ht.2 q)
    rw [hterm, ← qPhi, h]
  have hLim : Tendsto (fun t => ∑' n : ℕ, durfeeTerm q t n) L
      (𝓝 ((qPochhammerInf q q)⁻¹)) := by
    rw [← hG0]
    exact (hG.mono_left nhdsWithin_le_nhds).congr' hGs.symm
  obtain ⟨B, -, hB⟩ := summable_durfeeTerm hq
  have hmaj := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := L)
    (f := durfeeTerm q) (g := durfeeTerm q 0) hmaj
    (fun n => (continuous_durfeeTerm q n).continuousAt.mono_left nhdsWithin_le_nhds)
    (hnear.mono (fun t ht n => hB t ht.1.le n))
  have ht := tendsto_nhds_unique hT hLim
  have hterm : durfeeTerm q 0 = fun m : ℕ => q ^ (m ^ 2) / qPochhammer q q m ^ 2 :=
    funext (durfeeTerm_zero q)
  rw [← hterm, ← ht]
  exact (Summable.of_norm_bounded hmaj (hB 0 (by simp))).hasSum

/-- The number of positive integer triangles with ordered side lengths and perimeter n.
Andrews–Askey–Roy, *Special Functions*, §11.2. -/
@[expose]
def trianglePartitionCount (n : ℕ) : ℕ :=
  #{v : Fin 3 → Fin (n + 1) | (v 1).val ≤ (v 0).val ∧ (v 2).val ≤ (v 1).val ∧
    1 ≤ (v 2).val ∧ (v 0).val < (v 1).val + (v 2).val ∧ ∑ i, (v i).val = n}

/-- The finite ordered-side count. -/
theorem trianglePartitionCount_def (n : ℕ) :
    trianglePartitionCount n =
      #{v : Fin 3 → Fin (n + 1) | (v 1).val ≤ (v 0).val ∧ (v 2).val ≤ (v 1).val ∧
        1 ≤ (v 2).val ∧ (v 0).val < (v 1).val + (v 2).val ∧ ∑ i, (v i).val = n} := rfl

/-- Bounded triples representing a given triangular weight. -/
private def triangleVectors (n : ℕ) : Finset (Fin 3 → Fin (n + 1)) :=
  {v | (v 1).val ≤ (v 0).val ∧ (v 2).val ≤ (v 1).val ∧
    1 ≤ (v 2).val ∧ (v 0).val < (v 1).val + (v 2).val ∧ ∑ i, (v i).val = n}

/-- Weight of a triple of triangular indices. -/
private def triangleWeight (xyz : ℕ × ℕ × ℕ) : ℕ :=
  3 + 4 * xyz.1 + 2 * xyz.2.1 + 3 * xyz.2.2

-- The three free coordinates are the two gaps and the excess in the triangle inequality.
/-- A triple as a vector in its weight fiber. -/
private def triangleVector (xyz : ℕ × ℕ × ℕ) : triangleVectors (triangleWeight xyz) := by
  rcases xyz with ⟨x, y, z⟩
  let c := 1 + x + z
  let b := c + y
  let a := b + x
  let n := triangleWeight (x, y, z)
  have hn : a + b + c = n := by dsimp [a, b, c, n, triangleWeight]; omega
  have ha : a < n + 1 := by omega
  have hb : b < n + 1 := by omega
  have hc : c < n + 1 := by omega
  refine ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], ?_⟩
  simp only [triangleVectors, mem_filter, mem_univ, true_and, Fin.sum_univ_three]
  change b ≤ a ∧ c ≤ b ∧ 1 ≤ c ∧ a < b + c ∧ a + b + c = n
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, by omega, by omega, hn⟩

/-- Recovery of ordinary coordinates from a bounded triple. -/
private def triangleCoordinates {n : ℕ} (a : triangleVectors n) : ℕ × ℕ × ℕ :=
  ((a.val 0).val - (a.val 1).val, (a.val 1).val - (a.val 2).val,
    (a.val 2).val - 1 - ((a.val 0).val - (a.val 1).val))

/-- Coordinate agreement identifies dependent triangular vectors. -/
private lemma triangleVector_heq {m n : ℕ} (h : m = n)
    {a : triangleVectors m} {b : triangleVectors n}
    (hv : ∀ i, (a.val i).val = (b.val i).val) : a ≍ b := by
  subst n
  exact heq_of_eq (Subtype.ext (funext fun i => Fin.ext (hv i)))

/-- Bijection between triples and the disjoint union of weight fibers. -/
private def triangleEquiv : (ℕ × ℕ × ℕ) ≃ (Σ n : ℕ, triangleVectors n) where
  toFun xyz := ⟨triangleWeight xyz, triangleVector xyz⟩
  invFun v := triangleCoordinates v.2
  left_inv := by
    rintro ⟨x, y, z⟩
    change ((1 + x + z + y + x) - (1 + x + z + y),
      (1 + x + z + y) - (1 + x + z), (1 + x + z) - 1 -
        ((1 + x + z + y + x) - (1 + x + z + y))) = (x, y, z)
    simp only [Prod.mk.injEq]
    omega
  right_inv := by
    rintro ⟨n, v⟩
    have H := v.property
    simp only [triangleVectors, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at H
    rcases H with ⟨hab, hbc, hc, htri, hs⟩
    have h : triangleWeight (triangleCoordinates v) = n := by
      unfold triangleWeight triangleCoordinates
      dsimp only
      omega
    refine Sigma.ext h (triangleVector_heq h (fun i => ?_))
    let a := (v.val 0).val
    let b := (v.val 1).val
    let c := (v.val 2).val
    let x := a - b
    let y := b - c
    let z := c - 1 - x
    fin_cases i
    · change 1 + x + z + y + x = a
      dsimp only [x, y, z, a, b, c]
      omega
    · change 1 + x + z + y = b
      dsimp only [x, y, z, a, b, c]
      omega
    · change 1 + x + z = c
      dsimp only [x, y, z, a, b, c]
      omega

/-- The rational generating function for ordered integer triangles.
Andrews–Askey–Roy, *Special Functions*, §11.2. -/
theorem hasSum_trianglePartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (trianglePartitionCount n : ℂ) * q ^ n)
      (q ^ 3 / ((1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4))) := by
  have hlt (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hk
  have hgeo (k : ℕ) (hk : k ≠ 0) :
      HasSum (fun n : ℕ => (q ^ k) ^ n) (1 - q ^ k)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (hlt k hk)
  have habs (k : ℕ) (hk : k ≠ 0) : Summable (fun n : ℕ => ‖(q ^ k) ^ n‖) := by
    simpa only [norm_pow (q ^ k)] using
      summable_geometric_of_lt_one (norm_nonneg (q ^ k)) (hlt k hk)
  have h₂₃ := (hgeo 2 (by decide)).mul (hgeo 3 (by decide))
    ((habs 2 (by decide)).mul_norm (habs 3 (by decide))).of_norm
  have h₄₂₃ := (hgeo 4 (by decide)).mul h₂₃
    ((habs 4 (by decide)).mul_norm
      ((habs 2 (by decide)).mul_norm (habs 3 (by decide)))).of_norm
  have hsum : HasSum (fun xyz : ℕ × ℕ × ℕ => q ^ triangleWeight xyz)
      (q ^ 3 / ((1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4))) := by
    convert h₄₂₃.mul_left (q ^ 3) using 1
    · ext ⟨x, y, z⟩
      simp only [triangleWeight, pow_add, pow_mul]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  have hσ : HasSum (fun v : Σ n : ℕ, triangleVectors n => q ^ v.1)
      (q ^ 3 / ((1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4))) :=
    triangleEquiv.hasSum_iff.mp hsum
  refine hσ.sigma fun n => ?_
  have hcard : (univ : Finset (triangleVectors n)).card = trianglePartitionCount n := by
    change Fintype.card (triangleVectors n) = _
    rw [Fintype.card_coe]
    rfl
  simpa only [sum_const, hcard, nsmul_eq_mul] using
    (hasSum_fintype fun _ : triangleVectors n => q ^ n)

end DLMF.Combinatorics
