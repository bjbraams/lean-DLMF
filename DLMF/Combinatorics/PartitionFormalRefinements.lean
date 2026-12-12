/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.PartitionRefinements
public import Mathlib.RingTheory.PowerSeries.Inverse
import DLMF.Combinatorics.BoxedPartitions
import DLMF.Combinatorics.Staircase
import DLMF.QHypergeometric.Calculus.QBinomial
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Largest-part refinements and bivariate coefficient identities

Andrews, Askey and Roy, *Special Functions*, Theorems 11.4.3 and 11.4.6,
pp. 560–563. Formal identities use polynomial
coefficients for the length marker and finite truncations in the size variable.
-/

public noncomputable section

open scoped Classical Topology PowerSeries.WithPiTopology
open Filter Finset PowerSeries DLMF.QHypergeometric DLMF.QSeries

namespace DLMF.Combinatorics

/-- The exact length/gap/least-part partition count refined by its largest part.
Andrews–Askey–Roy, Theorem 11.4.3. The empty partition has largest
part zero, using the multiset supremum convention. -/
@[expose]
def partitionCountExactGapLargest (k l m j n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card = m ∧ PartsDifferAtLeast k p ∧
    (∀ a ∈ p.parts, l ≤ a) ∧ p.parts.sup = j}

/-- The finite filtering definition of the largest-part refinement. -/
theorem partitionCountExactGapLargest_def (k l m j n : ℕ) :
    partitionCountExactGapLargest k l m j n =
      #{p : n.Partition | p.parts.card = m ∧ PartsDifferAtLeast k p ∧
        (∀ a ∈ p.parts, l ≤ a) ∧ p.parts.sup = j} := rfl

/-- Count of partitions with bounded length and prescribed largest part. -/
private def partitionCountAtMostPartsLargest (m j n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card ≤ m ∧ p.parts.sup = j}

/-- A nonzero maximum of a natural multiset occurs in it. -/
private lemma multiset_sup_mem_of_ne_zero (s : Multiset ℕ) (h : s.sup ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.sup_cons] at h ⊢
    by_cases hsa : s.sup ≤ a
    · rw [sup_eq_left.mpr hsa]
      exact Multiset.mem_cons_self _ _
    · have has : a ≤ s.sup := (lt_of_not_ge hsa).le
      rw [sup_eq_right.mpr has] at h ⊢
      exact Multiset.mem_cons_of_mem (ih h)

/-- The maximum part vanishes precisely for an empty partition. -/
private lemma partition_parts_sup_eq_zero {n : ℕ} (p : n.Partition) :
    p.parts.sup = 0 ↔ p.parts = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have := Multiset.le_sup ha
    have := p.parts_pos ha
    omega
  · rintro h
    simp [h]

/-- Boundary count for largest part zero. -/
private lemma partitionCountAtMostPartsLargest_right_zero (m n : ℕ) :
    partitionCountAtMostPartsLargest m 0 n = if n = 0 then 1 else 0 := by
  rw [← partitionCountAtMostParts_zero_left]
  unfold partitionCountAtMostPartsLargest partitionCountAtMostParts
  congr 1
  refine filter_congr fun p _ => ?_
  simp only [partition_parts_sup_eq_zero, Nat.le_zero, Multiset.card_eq_zero]
  exact ⟨And.right, fun h => ⟨by simp [h], h⟩⟩

/-- Boundary count for zero permitted length. -/
private lemma partitionCountAtMostPartsLargest_left_zero (j n : ℕ) :
    partitionCountAtMostPartsLargest 0 j n = if j = 0 ∧ n = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [partitionCountAtMostPartsLargest_right_zero]
  · rw [ite_eq_right (fun h => hj h.1), partitionCountAtMostPartsLargest, card_eq_zero,
      filter_eq_empty_iff]
    rintro p - ⟨h, hsup⟩
    have hz : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp h)
    exact hj (by simpa [hz] using hsup.symm)

/-- Recurrence lowering the length bound or largest part. -/
private lemma partitionCountAtMostPartsLargest_succ_succ (m j n : ℕ) :
    partitionCountAtMostPartsLargest (m + 1) (j + 1) n =
      if j + 1 ≤ n then partitionCountBoxed m (j + 1) (n - (j + 1)) else 0 := by
  have hm (p : n.Partition) (hp : p.parts.sup = j + 1) : j + 1 ∈ p.parts := by
    rw [← hp]
    exact multiset_sup_mem_of_ne_zero p.parts (by omega)
  unfold partitionCountAtMostPartsLargest
  split_ifs with h
  · rw [partitionCountBoxed]
    let e := Nat.Partition.partitionWithPartEquiv (n := n) (a := j + 1) (by omega) h
    refine card_bij (fun p hp => e ⟨p, hm p (mem_filter.mp hp).2.2⟩) ?_ ?_ ?_
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · change ((e ⟨p, hm p hp'.2⟩).parts.card ≤ m)
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts,
          Multiset.card_erase_of_mem (hm p hp'.2), Nat.pred_eq_sub_one]
        omega
      · intro a ha
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at ha
        exact (Multiset.le_sup (Multiset.mem_of_mem_erase ha)).trans_eq hp'.2
    · intro p hp q hq hEq
      exact congrArg Subtype.val (e.injective hEq)
    · intro q hq
      let p := e.symm q
      have hparts : p.val.parts = (j + 1) ::ₘ q.parts :=
        Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
      refine ⟨p.val, ?_, ?_⟩
      · rw [mem_filter]
        have hq' := (mem_filter.mp hq).2
        refine ⟨mem_univ _, ?_, ?_⟩
        · rw [hparts, Multiset.card_cons]
          omega
        · rw [hparts, Multiset.sup_cons, sup_eq_left.mpr (Multiset.sup_le.mpr hq'.2)]
      · exact e.apply_symm_apply q
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨_, hp⟩
    exact h (Nat.Partition.le_of_mem_parts (hm p hp))

/-- Generating series for one fixed largest part under a length bound. -/
private lemma hasSum_partitionCountAtMostPartsLargest_row (q : ℂ) (m j : ℕ) :
    HasSum (fun n : ℕ => (partitionCountAtMostPartsLargest (m + 1) j n : ℂ) * q ^ n)
      (q ^ j * qBinom q (m + j) j) := by
  cases j with
  | zero =>
    simp only [pow_zero, add_zero, qBinom_zero_right, mul_one]
    convert hasSum_single (f := fun n : ℕ =>
      (partitionCountAtMostPartsLargest (m + 1) 0 n : ℂ) * q ^ n) 0 ?_ using 1
    · simp [partitionCountAtMostPartsLargest_right_zero]
    · intro n hn
      simp [partitionCountAtMostPartsLargest_right_zero, hn]
  | succ j =>
    rw [← hasSum_nat_add_iff' (j + 1)]
    have hz : ∑ i ∈ range (j + 1),
        (partitionCountAtMostPartsLargest (m + 1) (j + 1) i : ℂ) * q ^ i = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hn' : ¬ j + 1 ≤ n := (mem_range.mp hn).not_ge
      simp [partitionCountAtMostPartsLargest_succ_succ, hn']
    rw [hz, sub_zero, Nat.add_comm m (j + 1), qBinom_add_symm q (j + 1) m]
    refine ((hasSum_partitionCountBoxed q m (j + 1)).mul_left (q ^ (j + 1))).congr_fun
      fun n => ?_
    simp only [partitionCountAtMostPartsLargest_succ_succ, Nat.le_add_left, ite_true,
      Nat.add_sub_cancel, pow_add]
    ring

/-- Bivariate generating series tracking the largest part and size. -/
private lemma hasSum_partitionCountAtMostPartsLargest {q z : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) (m : ℕ) :
    HasSum (fun jn : ℕ × ℕ =>
      (partitionCountAtMostPartsLargest m jn.1 jn.2 : ℂ) * z ^ jn.1 * q ^ jn.2)
      (qPochhammer (z * q) q m)⁻¹ := by
  cases m with
  | zero =>
    simp only [qPochhammer_zero, inv_one]
    convert hasSum_single (f := fun jn : ℕ × ℕ =>
      (partitionCountAtMostPartsLargest 0 jn.1 jn.2 : ℂ) * z ^ jn.1 * q ^ jn.2) (0, 0) ?_
        using 1
    · simp [partitionCountAtMostPartsLargest_left_zero]
    · rintro ⟨j, n⟩ h
      have H : ¬ (j = 0 ∧ n = 0) := fun h' => h (Prod.ext h'.1 h'.2)
      simp [partitionCountAtMostPartsLargest_left_zero, H]
  | succ m =>
    let F (p : ℕ × ℕ) := (partitionCountAtMostPartsLargest (m + 1) p.1 p.2 : ℂ) *
      z ^ p.1 * q ^ p.2
    have hrow {x y : ℂ} (j : ℕ) : HasSum
        (fun n => (partitionCountAtMostPartsLargest (m + 1) j n : ℂ) * y ^ j * x ^ n)
        (qBinom x (m + j) j * (y * x) ^ j) := by
      convert (hasSum_partitionCountAtMostPartsLargest_row x m j).mul_left (y ^ j) using 1
      · ext n
        ring
      · rw [mul_pow]
        ring
    let r := (‖q‖ : ℂ)
    let w := (‖z‖ : ℂ)
    have hr : ‖r‖ < 1 := by simpa [r] using hq
    have hw : ‖w * r‖ < 1 := by simpa [r, w, norm_mul] using hzq
    have hrowa (j : ℕ) : HasSum (fun n : ℕ => (‖F (j, n)‖ : ℂ))
        (qBinom r (m + j) j * (w * r) ^ j) := by
      convert hrow (x := r) (y := w) j using 1
      ext n
      simp only [F, r, w, norm_mul, norm_pow, Complex.norm_natCast, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    have hR : Summable (fun j : ℕ => ∑' n : ℕ, ‖F (j, n)‖) := by
      apply Complex.summable_ofReal.mp
      simp_rw [Complex.ofReal_tsum, fun j => (hrowa j).tsum_eq]
      exact ((summable_and_hasSum_qBinom_add_mul_pow r hr m (w * r) hw).1).of_norm
    have hF : Summable F := Summable.of_norm <|
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun j => Complex.summable_ofReal.mp (hrowa j).summable, hR⟩
    have hS := (summable_and_hasSum_qBinom_add_mul_pow q hq m (z * q) hzq).2
    rw [prod_inv_distrib, ← qPochhammer_eq_prod] at hS
    have hT := hF.hasSum.prod_fiberwise (fun j => hrow (x := q) (y := z) j)
    exact hT.unique hS ▸ hF.hasSum

/-- Removing a staircase expresses the gap count by a bounded partition count. -/
private lemma partitionCountExactGapLargest_eq (k l m j n : ℕ) (hl : 1 ≤ l) :
    let d := k * m.choose 2 + l * m
    let b := if m = 0 then 0 else k * (m - 1) + l
    partitionCountExactGapLargest k l m j n =
      if d ≤ n ∧ b ≤ j then partitionCountAtMostPartsLargest m (j - b) (n - d) else 0 := by
  dsimp only
  let d := k * m.choose 2 + l * m
  let b := if m = 0 then 0 else k * (m - 1) + l
  have h := card_partsDiffer_exactLength_largest k l m j n hl
  have he : partitionCountExactGapLargest k l m j n =
      #{p : n.Partition | PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, l ≤ i) ∧
        p.parts.card = m ∧ p.parts.sup = j} := by
    unfold partitionCountExactGapLargest
    congr 1
    refine filter_congr fun p _ => ?_
    tauto
  rw [he, h]
  change (if d ≤ n then #{p : (n - d).Partition |
    p.parts.card ≤ m ∧ p.parts.sup + b = j} else 0) = _
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd]
    by_cases hb : b ≤ j
    · rw [ite_eq_left (And.intro hd hb), partitionCountAtMostPartsLargest]
      congr 1
      refine filter_congr fun p _ => ?_
      exact and_congr_right (fun _ => by omega)
    · rw [ite_eq_right (fun h : d ≤ n ∧ b ≤ j => hb h.2), card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨_, hP⟩
      omega
  · rw [ite_eq_right hd, ite_eq_right (fun h : d ≤ n ∧ b ≤ j => hd h.1)]

/-- Generating series for gaps with the largest part marked. -/
private lemma hasSum_partitionCountExactGapLargest {q z : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) (k l m : ℕ) (hl : 1 ≤ l) :
    HasSum (fun jn : ℕ × ℕ =>
      (partitionCountExactGapLargest k l m jn.1 jn.2 : ℂ) * z ^ jn.1 * q ^ jn.2)
      (z ^ (if m = 0 then 0 else k * (m - 1) + l) *
        q ^ (k * m.choose 2 + l * m) / qPochhammer (z * q) q m) := by
  let d := k * m.choose 2 + l * m
  let b := if m = 0 then 0 else k * (m - 1) + l
  let e (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + b, p.2 + d)
  have he : Function.Injective e := by
    rintro ⟨i, m⟩ ⟨j, n⟩ h
    simp only [e, Prod.mk.injEq] at h ⊢
    omega
  let F (p : ℕ × ℕ) := (partitionCountExactGapLargest k l m p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2
  have hC (j n : ℕ) : partitionCountExactGapLargest k l m j n =
      if d ≤ n ∧ b ≤ j then partitionCountAtMostPartsLargest m (j - b) (n - d) else 0 :=
    partitionCountExactGapLargest_eq k l m j n hl
  have hzero : ∀ p ∉ Set.range e, F p = 0 := by
    rintro ⟨j, n⟩ h
    have h' : ¬ (d ≤ n ∧ b ≤ j) := by
      rintro ⟨hn, hj⟩
      exact h ⟨(j - b, n - d), by simp [e, Nat.sub_add_cancel hj, Nat.sub_add_cancel hn]⟩
    simp only [F, hC, h', ite_false, Nat.cast_zero, zero_mul]
  change HasSum F (z ^ b * q ^ d / qPochhammer (z * q) q m)
  rw [← he.hasSum_iff hzero, div_eq_mul_inv]
  refine ((hasSum_partitionCountAtMostPartsLargest hq hzq m).mul_left (z ^ b * q ^ d)).congr_fun
    ?_
  rintro ⟨j, n⟩
  have hj : b ≤ j + b := Nat.le_add_left _ _
  have hn : d ≤ n + d := Nat.le_add_left _ _
  dsimp only [F, Function.comp_apply, e]
  rw [hC]
  simp only [hj, hn, and_self, ite_true, Nat.add_sub_cancel, pow_add]
  ring

/-- The bivariate generating function of partitions into exactly `m` parts, with `z` marking the
largest part and `q` the size: for `‖q‖ < 1` and `‖z q‖ < 1`,
`∑_{j,n} p(m parts, largest part j, size n) z^j q^n = z q^m / (zq; q)_m` when `m ≥ 1`, and `1`
(the empty partition) when `m = 0`. By conjugation this is the generating function of
partitions with largest part exactly `m`, with `z` marking the number of parts. The product
`1 / (zq; q)_m` alone counts partitions into at most `m` parts. Andrews–Askey–Roy, *Special
Functions*, §11.4. -/
theorem hasSum_partitionCountExactGapLargest_zero {q z : ℂ}
    (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (m : ℕ) :
    HasSum (fun jn : ℕ × ℕ =>
      (partitionCountExactGapLargest 0 1 m jn.1 jn.2 : ℂ) * z ^ jn.1 * q ^ jn.2)
      ((if m = 0 then 1 else z * q ^ m) / qPochhammer (z * q) q m) := by
  have h := hasSum_partitionCountExactGapLargest hq hzq 0 1 m le_rfl
  by_cases hm : m = 0
  · subst m
    simpa using h
  · simpa [hm] using h

/-- The largest-part bivariate generating function for fixed distinct length.
Andrews–Askey–Roy, Theorem 11.4.3. -/
theorem hasSum_partitionCountExactGapLargest_one {q z : ℂ}
    (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (m : ℕ) :
    HasSum (fun jn : ℕ × ℕ =>
      (partitionCountExactGapLargest 1 1 m jn.1 jn.2 : ℂ) * z ^ jn.1 * q ^ jn.2)
      (z ^ m * q ^ (m * (m + 1) / 2) / qPochhammer (z * q) q m) := by
  have h := hasSum_partitionCountExactGapLargest hq hzq 1 1 m le_rfl
  have hb : (if m = 0 then 0 else m - 1 + 1) = m := by split_ifs <;> omega
  have he : m.choose 2 + m = m * (m + 1) / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    rw [Nat.choose_two_right]
    have H := Nat.div_mul_cancel m.even_mul_pred_self.two_dvd
    have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hmul := congrArg (m * ·) hm'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [show m * (m + 1) = m * (m - 1) + 2 * m by rw [Nat.mul_add, Nat.mul_one]; omega]
    omega
  simpa only [one_mul, hb, he] using h

section

local instance : TopologicalSpace (Polynomial ℤ) := ⊥
local instance : DiscreteTopology (Polynomial ℤ) := ⟨rfl⟩

/-- Monomial marking multiplicity with optional restriction to distinct parts. -/
private def lengthCharacter (distinct : Bool) (_i c : ℕ) : Polynomial ℤ :=
  if distinct = true ∧ c ≠ 1 then 0 else Polynomial.X ^ c

/-- Local power-series factor recording the number of copies of a part. -/
private def lengthFactor (distinct : Bool) (j : ℕ) : PowerSeries (Polynomial ℤ) :=
  if distinct = true then 1 + C Polynomial.X * X ^ (j + 1)
  else invOfUnit (1 - C Polynomial.X * X ^ (j + 1)) 1

/-- Expansion of the local factor by multiplicity. -/
private lemma lengthFactor_eq (distinct : Bool) (j : ℕ) :
    lengthFactor distinct j = 1 + ∑' c : ℕ,
      C (lengthCharacter distinct (j + 1) (c + 1)) * X ^ ((j + 1) * (c + 1)) := by
  cases distinct
  · let A : PowerSeries (Polynomial ℤ) := C Polynomial.X * X ^ (j + 1)
    have h (c : ℕ) :
        C (lengthCharacter false (j + 1) (c + 1)) * X ^ ((j + 1) * (c + 1)) =
          A ^ (c + 1) := by
      simp [lengthCharacter, A, mul_pow, pow_mul]
    simp_rw [h]
    let s := ∑' c : ℕ, A ^ (c + 1)
    have hS : HasSum (fun c : ℕ => A ^ (c + 1)) s := by
      simpa only [PowerSeries.smul_eq_C_mul, h, s] using (Nat.Partition.summable_genFun_term
        (lengthCharacter false) j).hasSum
    have h0 : HasSum (fun c : ℕ => A ^ c) (1 + s) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa only [range_one, sum_singleton, pow_zero, add_sub_cancel_left] using hS
    have hs : A * (1 + s) = s := (h0.mul_left A).unique (hS.congr_fun fun c => by
      rw [pow_succ'])
    have hm : (1 - A) * (1 + s) = 1 := by linear_combination -hs
    have hcc : constantCoeff (1 - A) = (1 : Polynomial ℤ) := by simp [A]
    change invOfUnit (1 - A) 1 = 1 + s
    calc invOfUnit (1 - A) 1 = invOfUnit (1 - A) 1 * ((1 - A) * (1 + s)) := by rw [hm, mul_one]
      _ = 1 + s := by rw [← mul_assoc, invOfUnit_mul _ 1 (by simpa using hcc), one_mul]
  · have h (c : ℕ) (hc : c ≠ 0) :
        C (lengthCharacter true (j + 1) (c + 1)) * (X : PowerSeries (Polynomial ℤ)) ^
            ((j + 1) * (c + 1)) = 0 := by
      simp [lengthCharacter, hc]
    rw [tsum_eq_single 0 h]
    simp [lengthFactor, lengthCharacter]

/-- Coefficient bound for factors above the truncation index. -/
private lemma coeff_lengthFactor_of_le (b : Bool) {n j m : ℕ} (hj : n ≤ j)
    (hm : m ≤ n) : coeff m (lengthFactor b j) = coeff m (1 : PowerSeries (Polynomial ℤ)) := by
  have H : Summable (fun c : ℕ =>
      C (lengthCharacter b (j + 1) (c + 1)) * X ^ ((j + 1) * (c + 1))) := by
    simpa only [PowerSeries.smul_eq_C_mul] using
      Nat.Partition.summable_genFun_term (lengthCharacter b) j
  rw [lengthFactor_eq, map_add, H.map_tsum _ (WithPiTopology.continuous_coeff _ _)]
  have he (c : ℕ) :
      coeff m (C (lengthCharacter b (j + 1) (c + 1)) * X ^ ((j + 1) * (c + 1))) = 0 := by
    have hc : j + 1 ≤ (j + 1) * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hne : m ≠ (j + 1) * (c + 1) := by omega
    simp [coeff_X_pow, hne]
  simp_rw [he, tsum_zero, add_zero]

/-- A sufficiently long finite product determines the required coefficient. -/
private lemma coeff_lengthFactor_prod (b : Bool) (n : ℕ) :
    coeff n (∏ j : Fin n, lengthFactor b j.val) =
      coeff n (Nat.Partition.genFun (lengthCharacter b)) := by
  have hp : HasProd (lengthFactor b) (Nat.Partition.genFun (lengthCharacter b)) := by
    have H := Nat.Partition.hasProd_genFun (lengthCharacter b)
    convert H using 1
    funext j
    rw [lengthFactor_eq]
    simp only [PowerSeries.smul_eq_C_mul]
  have hc : Tendsto (fun N => coeff n (∏ j ∈ range N, lengthFactor b j)) atTop
      (𝓝 (coeff n (Nat.Partition.genFun (lengthCharacter b)))) :=
    (WithPiTopology.continuous_coeff (Polynomial ℤ) n).continuousAt.tendsto.comp
      hp.tendsto_prod_nat
  have he (N : ℕ) (hN : n ≤ N) : coeff n (∏ j ∈ range N, lengthFactor b j) =
      coeff n (∏ j ∈ range n, lengthFactor b j) := by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [prod_range_succ, ← ih]
      let p := ∏ i ∈ range j, lengthFactor b i
      change coeff n (p * lengthFactor b j) = coeff n p
      calc coeff n (p * lengthFactor b j) = coeff n (p * 1) := by
            simp only [coeff_mul]
            refine sum_congr rfl fun kl hkl => ?_
            have hk : kl.1 + kl.2 = n := by simpa using hkl
            rw [coeff_lengthFactor_of_le b hj (by omega : kl.2 ≤ n)]
        _ = _ := by rw [mul_one]
  rw [Fin.prod_univ_eq_prod_range]
  exact tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := n) he) hc

/-- Unit separation of parts is equivalent to distinctness. -/
private lemma partsDiffer_one_iff {n : ℕ} (p : n.Partition) :
    PartsDifferAtLeast 1 p ↔ p.parts.Nodup := by
  constructor
  · intro h
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    by_contra! hCount
    have ha : a ∈ p.parts := Multiset.count_pos.mp (by omega)
    have ha' : a ∈ p.parts.erase a := Multiset.count_pos.mp (by
      rw [Multiset.count_erase_self]
      omega)
    have H := h a ha a ha'
    omega
  · intro h a ha b hb
    have hne : a ≠ b := by
      rintro rfl
      have hB := Multiset.count_pos.mpr hb
      have hA := Multiset.nodup_iff_count_le_one.mp h a
      rw [Multiset.count_erase_self] at hB
      omega
    omega

/-- Product of length characters evaluates to the length monomial for allowed partitions. -/
private lemma partition_lengthCharacter_prod (b : Bool) {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod (lengthCharacter b) =
      if PartsDifferAtLeast (if b = true then 1 else 0) p then
        (Polynomial.X : Polynomial ℤ) ^ p.parts.card else 0 := by
  have hpow : (∏ i ∈ p.parts.toFinset, (Polynomial.X : Polynomial ℤ) ^ p.parts.count i) =
      Polynomial.X ^ p.parts.card := by
    rw [Finset.prod_pow_eq_pow_sum, Multiset.sum_count_eq_card (by simp)]
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  cases b
  · have hp : PartsDifferAtLeast 0 p := fun a _ b _ => by simpa using le_total a b
    simpa [lengthCharacter, hp] using hpow
  · simp only [ite_true, partsDiffer_one_iff]
    by_cases h : p.parts.Nodup
    · rw [ite_eq_left h, ← hpow]
      refine prod_congr rfl fun i hi => ?_
      have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
      have hle := Multiset.nodup_iff_count_le_one.mp h i
      have he : p.parts.count i = 1 := by omega
      simp [lengthCharacter, he]
    · rw [ite_eq_right h]
      rw [Multiset.nodup_iff_count_le_one, not_forall] at h
      obtain ⟨i, hi⟩ := h
      have hpos : i ∈ p.parts := Multiset.count_pos.mp (by omega)
      refine prod_eq_zero (Multiset.mem_toFinset.mpr hpos) ?_
      simp [lengthCharacter, show p.parts.count i ≠ 1 by omega]

/-- Length-refined coefficient of the partition generating function. -/
private lemma coeff_length_genFun (b : Bool) (n : ℕ) :
    coeff n (Nat.Partition.genFun (lengthCharacter b)) =
      ∑ m ∈ range (n + 1),
        Polynomial.C (partitionCountExactGap (if b = true then 1 else 0) 1 m n : ℤ) *
          Polynomial.X ^ m := by
  let k := if b = true then 1 else 0
  let S : Finset n.Partition := {p | PartsDifferAtLeast k p}
  rw [Nat.Partition.coeff_genFun]
  simp_rw [partition_lengthCharacter_prod]
  change (∑ p : n.Partition, if PartsDifferAtLeast k p then
      (Polynomial.X : Polynomial ℤ) ^ p.parts.card else 0) = _
  rw [← sum_filter]
  change (∑ p ∈ S, (Polynomial.X : Polynomial ℤ) ^ p.parts.card) = _
  rw [← sum_fiberwise_of_maps_to (g := fun p : n.Partition => p.parts.card)
    (t := range (n + 1)) (fun p _ => mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le))]
  refine sum_congr rfl fun m _ => ?_
  have hS : S.filter (fun p => p.parts.card = m) =
      Finset.univ.filter (fun p : n.Partition =>
        p.parts.card = m ∧ PartsDifferAtLeast k p ∧ ∀ a ∈ p.parts, 1 ≤ a) := by
    apply Finset.ext
    intro p
    have hpos : ∀ a ∈ p.parts, 1 ≤ a := fun a ha => p.parts_pos ha
    simp only [mem_filter, mem_univ, true_and, S]
    exact ⟨fun ⟨hp, hc⟩ => ⟨hc, hp, hpos⟩, fun ⟨hc, hp, _⟩ => ⟨hp, hc⟩⟩
  calc (∑ p ∈ {p ∈ S | p.parts.card = m}, (Polynomial.X : Polynomial ℤ) ^ p.parts.card) =
      ∑ _p ∈ {p ∈ S | p.parts.card = m}, (Polynomial.X : Polynomial ℤ) ^ m := by
        refine sum_congr rfl fun p hp => ?_
        rw [(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const, hS, ← partitionCountExactGap_def]; simp [nsmul_eq_mul, k]

/-- Formal length-marked unrestricted partition coefficients.
Andrews–Askey–Roy, Theorem 11.4.6. -/
theorem coeff_length_partition_product (n : ℕ) :
    coeff n (∏ j : Fin n, PowerSeries.invOfUnit
      (1 - C (Polynomial.X : Polynomial ℤ) * X ^ (j.val + 1)) 1) =
      ∑ m ∈ range (n + 1), Polynomial.C (partitionCountExactGap 0 1 m n : ℤ) *
        Polynomial.X ^ m := by
  simpa [lengthFactor] using (coeff_lengthFactor_prod false n).trans
    (coeff_length_genFun false n)

/-- Formal length-marked distinct partition coefficients.
Andrews–Askey–Roy, Theorem 11.4.6. -/
theorem coeff_length_distinct_partition_product (n : ℕ) :
    coeff n (∏ j : Fin n, (1 + C (Polynomial.X : Polynomial ℤ) * X ^ (j.val + 1))) =
      ∑ m ∈ range (n + 1), Polynomial.C (partitionCountExactGap 1 1 m n : ℤ) *
        Polynomial.X ^ m := by
  simpa [lengthFactor] using (coeff_lengthFactor_prod true n).trans
    (coeff_length_genFun true n)

end

/-- Formal bivariate gap-two coefficients, with arbitrary positive least part.
Andrews–Askey–Roy, Theorem 11.4.6. -/
theorem coeff_length_gap_two_partition_sum (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    coeff n (∑ m ∈ range (n + 1),
      C ((Polynomial.X : Polynomial ℤ) ^ m) * X ^ (l * m + m * (m - 1)) *
        PowerSeries.invOfUnit (∏ j : Fin m, (1 - X ^ (j.val + 1))) 1) =
      ∑ m ∈ range (n + 1), Polynomial.C (partitionCountExactGap 2 l m n : ℤ) *
        Polynomial.X ^ m := by
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  let e := l * m + m * (m - 1)
  let D : PowerSeries (Polynomial ℤ) := ∏ j : Fin m, (1 - X ^ (j.val + 1))
  let M := PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ)
    (PowerSeries.mk (fun t => (partitionCountExactGap 2 l m t : ℤ)))
  have hD : constantCoeff D = 1 := by simp [D]
  have hmul : M * D = X ^ e := by
    have H := congrArg (PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ))
      (partitionCountExactGap_formal 2 m hl)
    have h : l * m + 2 * m * (m - 1) / 2 = e := by
      dsimp only [e]
      rw [Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simpa [M, D, h, map_prod] using H
  have heq : X ^ e * invOfUnit D 1 = M := by
    rw [← hmul, mul_assoc, mul_invOfUnit D 1 (by simpa using hD), mul_one]
  change coeff n (C (Polynomial.X ^ m) * X ^ e * invOfUnit D 1) = _
  rw [mul_assoc, heq, coeff_C_mul]
  simp [M, mul_comm]

end DLMF.Combinatorics
