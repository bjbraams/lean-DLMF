/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Polynomial.HermiteInterpolation

/-!
# Polynomial majorants and minorants of a step function

Hermite interpolation gives polynomial bounds for the indicator of an interval ending at one of
the interpolation nodes. These polynomials have degree at most twice the number of nodes minus
two and agree with the step values at each node. The argument counts the derivative's zeros at
the nodes and in the gaps where adjacent node values agree.

See Andrews, Askey and Roy, *Special Functions*, §5.4, Theorem 5.4.4.
-/

public noncomputable section

open Set

namespace Polynomial

namespace StepInterpolation

private def nodeValue {n : ℕ} (j i : Fin (n + 1)) : ℝ := if i ≤ j then 1 else 0

private theorem sum_multiplicity {n : ℕ} (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i = j then 1 else (2 : ℕ)) = 2 * n + 1 := by
  let m (i : Fin (n + 1)) : ℕ := if i = j then 1 else 2
  have h : ∑ i ∈ Finset.univ.erase j, m i = 2 * n := by
    calc
      _ = ∑ _i ∈ Finset.univ.erase j, (2 : ℕ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [m, ite_eq_right (Finset.ne_of_mem_erase hi)]
      _ = _ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.mul_comm]
  have hsum := Finset.sum_erase_add (s := Finset.univ) m (Finset.mem_univ j)
  change ∑ i, m i = _
  rw [← hsum, h]
  simp [m]

private theorem exists_interpolant {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (j : Fin (n + 1)) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * n ∧ (∀ i, p.eval (x i) = nodeValue j i) ∧
      ∀ i, i ≠ j → p.derivative.eval (x i) = 0 := by
  let m (i : Fin (n + 1)) : ℕ := if i = j then 1 else 2
  let jet (i : Fin (n + 1)) (k : Fin (m i)) : ℝ :=
    if k.val = 0 then nodeValue j i else 0
  obtain ⟨p, hp⟩ := (TauCeti.ordinaryHermiteJet_bijective hx.injective m
    (fun _ k _ => isUnit_iff_ne_zero.mpr (by positivity : (k.factorial : ℝ) ≠ 0))).2 jet
  have hm : (∑ i, m i) = 2 * n + 1 := sum_multiplicity j
  have hdeg : (p : ℝ[X]).degree < ((2 * n + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.mem_degreeLT.mp p.property).trans_le (WithBot.coe_le_coe.mpr hm.le)
  have hnat : (p : ℝ[X]).natDegree ≤ 2 * n := by
    by_cases hz : (p : ℝ[X]) = 0
    · simp [hz]
    · have hlt : (p : ℝ[X]).natDegree < 2 * n + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdeg
      omega
  refine ⟨p, hnat, ?_, ?_⟩
  · intro i
    have hk : 0 < m i := by simp only [m]; split_ifs <;> decide
    have h := congrFun (congrFun hp i) (⟨0, hk⟩ : Fin (m i))
    simpa [TauCeti.ordinaryHermiteJet_apply, jet] using h
  · intro i hi
    have hk : 1 < m i := by simp [m, hi]
    have h := congrFun (congrFun hp i) (⟨1, hk⟩ : Fin (m i))
    simpa [TauCeti.ordinaryHermiteJet_apply, jet] using h

private theorem nodeValue_gap_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    nodeValue j.castSucc i.castSucc = nodeValue j.castSucc i.succ := by
  unfold nodeValue
  congr 1
  apply propext
  change (i.val ≤ j.val) ↔ (i.val + 1 ≤ j.val)
  have := Fin.val_ne_iff.mpr hij
  omega

private theorem exists_gap_derivative_zero {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {i : Fin n} (h : p.eval (x i.castSucc) = p.eval (x i.succ)) :
    ∃ z ∈ Ioo (x i.castSucc) (x i.succ), p.derivative.eval z = 0 := by
  obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero (hx (Fin.castSucc_lt_succ (i := i)))
    p.continuous.continuousOn h
  exact ⟨z, hz, (p.hasDerivAt z).deriv.symm.trans hd⟩

private theorem exists_transition_derivative_neg {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i) :
    ∃ z ∈ Ioo (x j.castSucc) (x j.succ), p.derivative.eval z < 0 := by
  have hlt : x j.castSucc < x j.succ := hx (Fin.castSucc_lt_succ (i := j))
  obtain ⟨z, hz, hd⟩ := exists_deriv_eq_slope (fun x => p.eval x) hlt p.continuous.continuousOn
    (fun y _ => (p.hasDerivAt y).differentiableAt.differentiableWithinAt)
  rw [(p.hasDerivAt z).deriv, hv, hv, nodeValue, nodeValue, ite_eq_left le_rfl,
    ite_eq_right (Fin.castSucc_lt_succ (i := j)).not_ge] at hd
  refine ⟨z, hz, ?_⟩
  rw [hd]
  exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hlt)

private theorem succ_le_castSucc {n : ℕ} {i k : Fin n} (h : i < k) : i.succ ≤ k.castSucc := by
  change i.val + 1 ≤ k.val
  change i.val < k.val at h
  omega

private theorem castSucc_lt_last_of_fin {n : ℕ} (i : Fin n) : i.castSucc < Fin.last n := by
  exact i.isLt

private theorem gap_points_ne_nodes {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {i : Fin n} {z : ℝ} (hz : z ∈ Ioo (x i.castSucc) (x i.succ)) (k : Fin (n + 1)) :
    z ≠ x k := by
  by_cases hk : k ≤ i.castSucc
  · exact (lt_of_le_of_lt (hx.monotone hk) hz.1).ne'
  · have hk' : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      have hk'' : ¬ k.val ≤ i.val := hk
      omega
    exact (hz.2.trans_le (hx.monotone hk')).ne

private theorem gap_points_ordered {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {i k : Fin n} (hik : i < k) {u v : ℝ}
    (hu : u ∈ Ioo (x i.castSucc) (x i.succ))
    (hv : v ∈ Ioo (x k.castSucc) (x k.succ)) : u < v :=
  hu.2.trans_le ((hx.monotone (succ_le_castSucc hik)).trans hv.1.le)

private theorem gap_root_sets {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {I : Finset (Fin n)} {c : Fin n → ℝ}
    (hc : ∀ i ∈ I, c i ∈ Ioo (x i.castSucc) (x i.succ)) :
    let A := I.image (fun i => x i.castSucc)
    let B := I.image c
    Set.InjOn c I ∧ Disjoint A B ∧ x (Fin.last n) ∉ A ∪ B := by
  classical
  intro A B
  have hB : Set.InjOn c I := by
    intro i hi k hk h
    have hi' := hi
    have hk' := hk
    rcases lt_trichotomy i k with hik | hEq | hki
    · exact False.elim ((gap_points_ordered hx hik (hc i hi') (hc k hk')).ne h)
    · exact hEq
    · exact False.elim ((gap_points_ordered hx hki (hc k hk') (hc i hi')).ne h.symm)
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨k, hk, hcz⟩ := Finset.mem_image.mp hzB
    exact gap_points_ne_nodes hx (hc k hk) _ hcz
  have hlast : x (Fin.last n) ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hilast⟩ := Finset.mem_image.mp h
      exact (hx (castSucc_lt_last_of_fin i)).ne hilast
    · obtain ⟨i, hi, hclast⟩ := Finset.mem_image.mp h
      exact gap_points_ne_nodes hx (hc i hi) _ hclast
  exact ⟨hB, hAB, hlast⟩

private theorem selected_derivative_roots {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    (hd : ∀ i, i ≠ j.castSucc → p.derivative.eval (x i) = 0)
    (hdeg : p.natDegree ≤ 2 * n) {c : Fin n → ℝ}
    (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.derivative.eval (c i) = 0) :
    ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i) := by
  classical
  let I := Finset.univ.erase j
  let A := I.image (fun i => x i.castSucc)
  let B := I.image c
  let S := insert (x (Fin.last n)) (A ∪ B)
  have hA : Set.InjOn (fun i : Fin n => x i.castSucc) I := fun i _ k _ h =>
    Fin.castSucc_injective _ (hx.injective h)
  obtain ⟨hB, hAB, hlast⟩ := gap_root_sets hx
    (I := I) (c := c) (fun i hi => (hc i (Finset.mem_erase.mp hi).1).1)
  have hcard : S.card = 2 * n - 1 := by
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    simp only [S, Finset.card_insert_of_notMem hlast, Finset.card_union_of_disjoint hAB, A, B,
      Finset.card_image_of_injOn hA, Finset.card_image_of_injOn hB, I,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hzero (z : ℝ) (hz : z ∈ S) : p.derivative.eval z = 0 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hd _ (castSucc_lt_last_of_fin j).ne'
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hd _ (fun h => (Finset.mem_erase.mp hi).1 (Fin.castSucc_injective _ h))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (hc i (Finset.mem_erase.mp hi).1).2
  obtain ⟨z, _, hneg⟩ := exists_transition_derivative_neg hx hv
  have hne : p.derivative ≠ 0 := fun h => hneg.ne (by simp [h])
  have hle : p.derivative.natDegree ≤ S.card := by
    rw [hcard]
    exact (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hdeg 1)
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero hzero hle hne
  have hsplit : p.derivative.Splits := splits_iff_card_roots.mpr (by
    rw [hr, Finset.card_val]
    exact le_antisymm (by simpa only [hr, Finset.card_val] using card_roots' p.derivative) hle)
  intro z
  rw [hsplit.eval_eq_prod_roots, hr, Finset.prod_map_val,
    show S = insert (x (Fin.last n)) (A ∪ B) from rfl, Finset.prod_insert hlast,
    Finset.prod_union hAB, Finset.prod_image hA, Finset.prod_image hB,
    ← Finset.prod_mul_distrib]
  ring

private theorem pair_pos_of_other_gap {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {i k : Fin n} {t c : ℝ} (ht : t ∈ Ioo (x i.castSucc) (x i.succ))
    (hc : c ∈ Ioo (x k.castSucc) (x k.succ)) (hki : k ≠ i) :
    0 < (t - x k.castSucc) * (t - c) := by
  rcases lt_or_gt_of_ne hki with hk | hk
  · have hct := hc.2.trans_le (hx.monotone (succ_le_castSucc hk)) |>.trans ht.1
    exact mul_pos (sub_pos.mpr (hc.1.trans hct)) (sub_pos.mpr hct)
  · have htx := ht.2.trans_le (hx.monotone (succ_le_castSucc hk))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr htx) (sub_neg.mpr (htx.trans hc.1))

private theorem leadingCoeff_derivative_pos {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    {c : Fin n → ℝ} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i)) :
    0 < p.derivative.leadingCoeff := by
  obtain ⟨z, hz, hneg⟩ := exists_transition_derivative_neg hx hv
  rw [hfactor] at hneg
  have hprod : 0 < ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i) :=
    Finset.prod_pos fun i hi => pair_pos_of_other_gap hx hz
      (hc i (Finset.mem_erase.mp hi).1) (Finset.mem_erase.mp hi).1
  have hright : z < x (Fin.last n) := hz.2.trans_le (hx.monotone (Fin.le_last _))
  by_contra! hle
  exact hneg.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hle
    (sub_nonpos.mpr hright.le)) hprod.le)

private theorem pair_nonneg_of_le_or_ge {a c t : ℝ} (hac : a ≤ c)
    (ht : t ≤ a ∨ c ≤ t) : 0 ≤ (t - a) * (t - c) := by
  rcases ht with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hac))
  · exact mul_nonneg (sub_nonneg.mpr (hac.trans h)) (sub_nonneg.mpr h)

private theorem derivative_nonpos_of_gap_products_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ}
    {p : ℝ[X]} {j : Fin n} {c : Fin n → ℝ}
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 ≤ p.derivative.leadingCoeff) {t : ℝ} (ht : t ≤ x (Fin.last n))
    (h : ∀ i, i ≠ j → 0 ≤ (t - x i.castSucc) * (t - c i)) :
    p.derivative.eval t ≤ 0 := by
  rw [hfactor]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlead (sub_nonpos.mpr ht))
    (Finset.prod_nonneg fun i hi => h i (Finset.mem_erase.mp hi).1)

private theorem eval_ge_nodes_on_same_value_gap {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    {c : Fin n → ℝ} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 ≤ p.derivative.leadingCoeff) {i : Fin n} (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) : nodeValue j.castSucc i.castSucc ≤ p.eval t := by
  have hi := hc i hij
  have hiright : x i.succ ≤ x (Fin.last n) := hx.monotone (Fin.le_last _)
  by_cases htc : t ≤ c i
  · have hm : MonotoneOn (fun z => p.eval z) (Icc (x i.castSucc) (c i)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.continuous.continuousOn
        (fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(p.hasDerivAt z).deriv, hfactor, ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)]
      have hp : 0 ≤ ∏ k ∈ (Finset.univ.erase j).erase i, (z - x k.castSucc) * (z - c k) := by
        refine Finset.prod_nonneg fun k hk => ?_
        obtain ⟨hki, hkj⟩ := Finset.mem_erase.mp hk
        exact (pair_pos_of_other_gap hx ⟨hz.1, hz.2.trans hi.2⟩
          (hc k (Finset.mem_erase.mp hkj).1) hki).le
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlead
        (sub_nonpos.mpr (hz.2.le.trans (hi.2.le.trans hiright))))
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1.le) (sub_nonpos.mpr hz.2.le)) hp)
    rw [← hv]
    exact hm ⟨le_rfl, hi.1.le⟩ ⟨ht.1, htc⟩ ht.1
  · have hm : AntitoneOn (fun z => p.eval z) (Icc (c i) (x i.succ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.continuous.continuousOn
        (fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(p.hasDerivAt z).deriv]
      refine derivative_nonpos_of_gap_products_nonneg hfactor hlead (hz.2.le.trans hiright)
        fun k hkj => ?_
      by_cases hki : k = i
      · subst k
        exact pair_nonneg_of_le_or_ge hi.1.le (Or.inr hz.1.le)
      · exact (pair_pos_of_other_gap hx ⟨hi.1.trans hz.1, hz.2⟩ (hc k hkj) hki).le
    rw [nodeValue_gap_eq hij, ← hv]
    exact hm ⟨(lt_of_not_ge htc).le, ht.2⟩ ⟨hi.2.le, le_rfl⟩ ht.2

private theorem exists_gap_of_between_extreme {n : ℕ} {x : Fin (n + 1) → ℝ} {t : ℝ}
    (hleft : x 0 ≤ t) (hright : t < x (Fin.last n)) :
    ∃ i : Fin n, t ∈ Icc (x i.castSucc) (x i.succ) := by
  let S := Finset.univ.filter (fun i => x i ≤ t)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩⟩
  let k := S.max' hS
  have hk : x k ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hklast : k ≠ Fin.last n := fun h => hright.not_ge (h ▸ hk)
  have hkval : k.val < n := by
    have := k.isLt
    have hne : k.val ≠ n := fun h => hklast (Fin.ext h)
    omega
  let i : Fin n := k.castLT hkval
  have hik : i.castSucc = k := Fin.ext rfl
  refine ⟨i, ⟨hik ▸ hk, ?_⟩⟩
  by_contra! h
  have hi : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩
  have hle : i.succ ≤ k := S.le_max' i.succ hi
  exact (Fin.castSucc_lt_succ (i := i)).not_ge (hik.symm ▸ hle)

private theorem before_first_eval_ge_one {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    {c : Fin n → ℝ} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 ≤ p.derivative.leadingCoeff) {t : ℝ} (ht : t ≤ x 0) : 1 ≤ p.eval t := by
  have hm : AntitoneOn (fun z => p.eval z) (Iic (x 0)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) p.continuous.continuousOn
      (fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Iic] at hz
    rw [(p.hasDerivAt z).deriv]
    refine derivative_nonpos_of_gap_products_nonneg hfactor hlead
      (hz.le.trans (hx.monotone (Fin.zero_le _))) fun i hi => ?_
    exact pair_nonneg_of_le_or_ge (hc i hi).1.le
      (Or.inl (hz.le.trans (hx.monotone (Fin.zero_le _))))
  have hfirst : p.eval (x 0) = 1 := by rw [hv, nodeValue, ite_eq_left (Fin.zero_le _)]
  rw [← hfirst]
  exact hm ht (mem_Iic.mpr le_rfl) ht

private theorem after_last_eval_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    {c : Fin n → ℝ} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 ≤ p.derivative.leadingCoeff) {t : ℝ} (ht : x (Fin.last n) ≤ t) : 0 ≤ p.eval t := by
  have hm : MonotoneOn (fun z => p.eval z) (Ici (x (Fin.last n))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) p.continuous.continuousOn
      (fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(p.hasDerivAt z).deriv, hfactor]
    exact mul_nonneg (mul_nonneg hlead (sub_nonneg.mpr hz.le))
      (Finset.prod_nonneg fun i hi => by
        have hci := hc i (Finset.mem_erase.mp hi).1
        exact pair_nonneg_of_le_or_ge hci.1.le
          (Or.inr (hci.2.le.trans ((hx.monotone (Fin.le_last _)).trans hz.le))))
  have hlast : p.eval (x (Fin.last n)) = 0 := by
    rw [hv, nodeValue, ite_eq_right (castSucc_lt_last_of_fin j).not_ge]
  rw [← hlast]
  exact hm (mem_Ici.mpr le_rfl) ht ht

private theorem eval_ge_indicator_on_gap {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {p : ℝ[X]} {j : Fin n} (hv : ∀ i, p.eval (x i) = nodeValue j.castSucc i)
    {c : Fin n → ℝ} (hc : ∀ i, i ≠ j → c i ∈ Ioo (x i.castSucc) (x i.succ))
    (hfactor : ∀ z, p.derivative.eval z = p.derivative.leadingCoeff * (z - x (Fin.last n)) *
      ∏ i ∈ Finset.univ.erase j, (z - x i.castSucc) * (z - c i))
    (hlead : 0 ≤ p.derivative.leadingCoeff) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) : (if t ≤ x j.castSucc then 1 else 0) ≤ p.eval t := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hpos := eval_ge_nodes_on_same_value_gap hx hv hc hfactor hlead hij.ne ht
    rw [nodeValue, ite_eq_left (show i.castSucc ≤ j.castSucc from hij.le)] at hpos
    exact (by split_ifs <;> norm_num : (if t ≤ x j.castSucc then (1 : ℝ) else 0) ≤ 1).trans hpos
  · subst i
    by_cases h : t ≤ x j.castSucc
    · have hEq := le_antisymm h ht.1
      rw [hEq, hv, nodeValue, ite_eq_left le_rfl, ite_eq_left le_rfl]
    rw [ite_eq_right h]
    have hm : AntitoneOn (fun z => p.eval z) (Icc (x j.castSucc) (x j.succ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.continuous.continuousOn
        (fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(p.hasDerivAt z).deriv]
      refine derivative_nonpos_of_gap_products_nonneg hfactor hlead
        (hz.2.le.trans (hx.monotone (Fin.le_last _))) fun k hkj => ?_
      exact (pair_pos_of_other_gap hx hz (hc k hkj) hkj).le
    have hs : p.eval (x j.succ) = 0 := by
      rw [hv, nodeValue, ite_eq_right (Fin.castSucc_lt_succ (i := j)).not_ge]
    rw [← hs]
    exact hm ht ⟨(hx (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ ht.2
  · have hpos := eval_ge_nodes_on_same_value_gap hx hv hc hfactor hlead hij.ne' ht
    have hcast : j.castSucc < i.castSucc := hij
    rw [nodeValue, ite_eq_right hcast.not_ge] at hpos
    rw [ite_eq_right ((hx hcast).trans_le ht.1).not_ge]
    exact hpos

private theorem exists_majorant_of_castSucc {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (j : Fin n) : ∃ p : ℝ[X], p.natDegree ≤ 2 * n ∧
      (∀ i, p.eval (x i) = nodeValue j.castSucc i) ∧
      ∀ t : ℝ, (if t ≤ x j.castSucc then 1 else 0) ≤ p.eval t := by
  obtain ⟨p, hdeg, hv, hd⟩ := exists_interpolant hx j.castSucc
  have hgap (i : Fin n) :
      ∃ z, i ≠ j → z ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.derivative.eval z = 0 := by
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · obtain ⟨z, hz, hz'⟩ := exists_gap_derivative_zero hx (p := p) (i := i)
        (by rw [hv, hv, nodeValue_gap_eq hij])
      exact ⟨z, fun _ => ⟨hz, hz'⟩⟩
  choose c hc using hgap
  have hfactor := selected_derivative_roots hx hv hd hdeg hc
  have hmem i hi := (hc i hi).1
  have hlead := (leadingCoeff_derivative_pos hx hv hmem hfactor).le
  refine ⟨p, hdeg, hv, fun t => ?_⟩
  by_cases hleft : t ≤ x 0
  · exact ((show (if t ≤ x j.castSucc then 1 else 0) ≤ (1 : ℝ) by split_ifs <;> norm_num)).trans
      (before_first_eval_ge_one hx hv hmem hfactor hlead hleft)
  by_cases hright : x (Fin.last n) ≤ t
  · rw [ite_eq_right ((hx (castSucc_lt_last_of_fin j)).trans_le hright).not_ge]
    exact after_last_eval_nonneg hx hv hmem hfactor hlead hright
  obtain ⟨i, hi⟩ := exists_gap_of_between_extreme (lt_of_not_ge hleft).le (lt_of_not_ge hright)
  exact eval_ge_indicator_on_gap hx hv hmem hfactor hlead hi

end StepInterpolation

open StepInterpolation in
/-- A polynomial of degree at most `2 * n` matches the indicator of `Iic (x j)`
at `n + 1` increasing nodes and bounds it from above on the real line. -/
theorem exists_step_majorant {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (j : Fin (n + 1)) : ∃ p : ℝ[X], p.natDegree ≤ 2 * n ∧
      (∀ i, p.eval (x i) = if i ≤ j then 1 else 0) ∧
      ∀ t : ℝ, (if t ≤ x j then 1 else 0) ≤ p.eval t := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact ⟨1, by simp, fun i => by simp [Fin.le_last], fun t => by
      split_ifs <;> simp⟩
  · exact exists_majorant_of_castSucc hx k

/-- A polynomial of degree at most `2 * n` matches the indicator of `Iio (x j)`
at `n + 1` increasing nodes and bounds it from below on the real line. -/
theorem exists_step_minorant {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (j : Fin (n + 1)) : ∃ p : ℝ[X], p.natDegree ≤ 2 * n ∧
      (∀ i, p.eval (x i) = if i < j then 1 else 0) ∧
      ∀ t : ℝ, p.eval t ≤ (if t < x j then 1 else 0) := by
  let y (i : Fin (n + 1)) := -x (Fin.rev i)
  have hy : StrictMono y := fun _ _ h => neg_lt_neg (hx (Fin.rev_lt_rev.mpr h))
  obtain ⟨q, hdeg, hnodes, hpoint⟩ := exists_step_majorant hy (Fin.rev j)
  let p := 1 - q.comp (-X)
  have hpdeg : p.natDegree ≤ 2 * n := by
    change (1 - q.comp (-X)).natDegree ≤ 2 * n
    apply (natDegree_sub_le (1 : ℝ[X]) (q.comp (-X))).trans
    rw [natDegree_one, max_eq_right (Nat.zero_le _)]
    exact natDegree_comp_le.trans (by simpa only [natDegree_neg, natDegree_X, mul_one] using hdeg)
  have heval (t : ℝ) : p.eval t = 1 - q.eval (-t) := by
    simp only [p, eval_sub, eval_one, eval_comp, eval_neg, eval_X]
  have hstep {r s : ℝ} : (1 : ℝ) - (if -r ≤ -s then 1 else 0) =
      if r < s then 1 else 0 := by
    by_cases h : r < s
    · rw [ite_eq_left h, ite_eq_right (neg_lt_neg h).not_ge]
      norm_num
    · rw [ite_eq_right h, ite_eq_left (neg_le_neg (le_of_not_gt h))]
      norm_num
  have hj : y (Fin.rev j) = -x j := by simp only [y, Fin.rev_rev]
  refine ⟨p, hpdeg, ?_, fun t => ?_⟩
  · intro i
    have hi : y (Fin.rev i) = -x i := by simp only [y, Fin.rev_rev]
    rw [heval, ← hi, hnodes]
    simp only [Fin.rev_le_rev]
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_right h.not_ge]
      norm_num
    · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h)]
      norm_num
  · rw [heval, ← hstep]
    exact sub_le_sub_left (by simpa only [hj] using hpoint (-t)) 1

end Polynomial
