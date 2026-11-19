/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Simple polynomial roots and Stieltjes equilibrium comparison

An injective list of at least `degree p` roots factors a polynomial over a domain. Factoring
one simple linear factor and applying Mathlib's exact logarithmic derivative formula
`Polynomial.Splits.eval_derivative_eq_eval_mul_sum` expresses the second derivative at a root
through the sum of inverse root gaps. This identity holds over every field.

For strictly increasing arrays in an open interval, Stieltjes equations consist of twice the
inverse-gap sum and two endpoint forces. Increasing a nonnegative endpoint weight moves every
root strictly away from that endpoint, with the other nonnegative weight fixed. A maximum
coordinate-displacement argument proves the comparison over arbitrary ordered fields.
The empty array, singleton array and zero endpoint weights are allowed.

## Main results

* `Polynomial.eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero`:
  factorization from a complete injective root list over an arbitrary domain.
* `Polynomial.eval_derivative_ne_zero_and_eval_derivative_derivative_eq_sum_inv_sub`:
  nonvanishing of the first derivative and the inverse-gap second-derivative identity.
* `lt_of_stieltjes_equations_of_left_weight_lt`:
  strict rightward motion when the left endpoint weight increases.
* `lt_of_stieltjes_equations_of_right_weight_lt`:
  strict leftward motion when the right endpoint weight increases.
-/

public noncomputable section
open Finset

namespace Polynomial

/-- An injective list of at least `natDegree p` roots gives the leading-coefficient
factorization. The coefficient domain is arbitrary, and the zero polynomial is allowed. -/
theorem eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero {K ι : Type*}
    [CommRing K] [IsDomain K] [Fintype ι]
    {p : K[X]} {x : ι → K} (hx : Function.Injective x)
    (hdeg : p.natDegree ≤ Fintype.card ι) (hroot : ∀ i, p.eval (x i) = 0) :
    p = C p.leadingCoeff * ∏ i, (X - C (x i)) := by
  classical
  obtain rfl | hp := eq_or_ne p 0
  · simp only [leadingCoeff_zero, C_0, zero_mul]
  have hnd : (univ.val.map x).Nodup := Multiset.Nodup.map hx univ.nodup
  have hle : univ.val.map x ≤ p.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_roots hp, IsRoot]
    exact hroot i
  have hroots : p.roots = univ.val.map x := by
    apply (Multiset.eq_of_le_of_card_le hle ?_).symm
    simpa only [Multiset.card_map, card_val, card_univ] using p.card_roots'.trans hdeg
  have hcard : p.roots.card = p.natDegree := by
    apply Nat.le_antisymm p.card_roots'
    simpa only [hroots, Multiset.card_map, card_val, card_univ] using hdeg
  have h := (C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) hcard).symm
  simpa only [hroots, Multiset.map_map, Function.comp_def, prod_eq_multiset_prod] using h

/-- At each simple root, the first derivative is nonzero and the second derivative is twice
the first derivative times the sum of inverse gaps to the remaining roots. The factorization
has an arbitrary nonzero leading scalar; no characteristic-zero assumption is needed. -/
theorem eval_derivative_ne_zero_and_eval_derivative_derivative_eq_sum_inv_sub
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {p : K[X]} {x : ι → K} {c : K} (hc : c ≠ 0) (hx : Function.Injective x)
    (hp : p = C c * ∏ i, (X - C (x i))) (i : ι) :
    p.derivative.eval (x i) ≠ 0 ∧
      p.derivative.derivative.eval (x i) = 2 * p.derivative.eval (x i)*
        ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let R : K[X] := ∏ j ∈ univ.erase i, (X - C (x j))
  have hR : R.eval (x i) ≠ 0 := by
    simp only [R, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
      (hx.ne ((mem_erase.mp hj).1.symm))
  have hp' : p = C c * ((X - C (x i)) * R) := by
    rw [hp]
    congr 1
    exact (prod_erase_mul univ (fun j => X - C (x j)) (mem_univ i)).symm.trans
      (mul_comm _ _)
  have hd : p.derivative.eval (x i) = c * R.eval (x i) := by
    rw [hp']
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_X, sub_zero, one_mul, eval_mul, eval_C, eval_add, eval_sub, eval_X,
      sub_self, zero_mul, add_zero]
  have hdd : p.derivative.derivative.eval (x i) = 2 * c * R.derivative.eval (x i) := by
    rw [hp']
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_X, sub_zero, one_mul, derivative_add, eval_mul, eval_C, eval_add,
      eval_sub, eval_X, sub_self, zero_mul, add_zero]
    ring
  have hsplit : R.Splits := Splits.prod fun j _ => Splits.X_sub_C (x j)
  have hRroots : R.roots = (univ.erase i).val.map x := by
    have h := roots_multiset_prod_X_sub_C ((univ.erase i).val.map x)
    simpa only [R, Multiset.map_map, Function.comp_def, prod_eq_multiset_prod] using h
  -- Mathlib supplies the exact logarithmic derivative of the remaining split factor.
  have hlog := hsplit.eval_derivative_eq_eval_mul_sum hR
  rw [hRroots, Multiset.map_map] at hlog
  simp only [Function.comp_def, one_div] at hlog
  have hlog' : R.derivative.eval (x i) =
      R.eval (x i) * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) := by
    simpa only [sum_eq_multiset_sum] using hlog
  refine ⟨by rw [hd];exact mul_ne_zero hc hR, ?_⟩
  rw [hdd, hd, hlog']
  ring


end Polynomial

/-- Increasing a nonnegative left endpoint weight moves every ordered Stieltjes root right. -/
theorem lt_of_stieltjes_equations_of_left_weight_lt {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι]
    {a b L₁ L₂ R : K} {x y : ι → K} (hx : StrictMono x) (hy : StrictMono y)
    (hxm : ∀ i, x i ∈ Set.Ioo a b) (hym : ∀ i, y i ∈ Set.Ioo a b)
    (hL : 0 ≤ L₁) (hLL : L₁ < L₂) (hR : 0 ≤ R)
    (hFx : ∀ i, 2 * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) +
      L₁ / (x i - a) + R / (x i - b) = 0)
    (hFy : ∀ i, 2 * (∑ j ∈ univ.erase i, (y i - y j)⁻¹) +
      L₂ / (y i - a) + R / (y i - b) = 0) : ∀ i, x i < y i := by
  classical
  intro i
  by_contra! hbad
  obtain ⟨k, _, hmax⟩ := exists_max_image (univ : Finset ι) (fun j => x j - y j)
    ⟨i, mem_univ i⟩
  have hyx : y k ≤ x k := by linarith [hmax i (mem_univ i)]
  have hsum : (∑ j ∈ univ.erase k, (x k - x j)⁻¹) ≤
      ∑ j ∈ univ.erase k, (y k - y j)⁻¹ := by
    apply sum_le_sum
    intro j hj
    have hjk : j ≠ k := (mem_erase.mp hj).1
    have hgap : y k - y j ≤ x k - x j := by linarith [hmax j (mem_univ j)]
    rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact (inv_le_inv₀ (sub_pos.mpr (hx hjk)) (sub_pos.mpr (hy hjk))).mpr hgap
    · exact (inv_le_inv_of_neg (sub_neg.mpr (hx hkj)) (sub_neg.mpr (hy hkj))).mpr hgap
  have hleft : L₁ / (x k - a) < L₂ / (y k - a) := by
    exact (div_le_div_of_nonneg_left hL (sub_pos.mpr (hym k).1)
      (sub_le_sub_right hyx a)).trans_lt
        ((div_lt_div_iff_of_pos_right (sub_pos.mpr (hym k).1)).mpr hLL)
  have hright : R / (x k - b) ≤ R / (y k - b) := by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv_of_neg (sub_neg.mpr (hxm k).2) (sub_neg.mpr (hym k).2)).mpr
        (sub_le_sub_right hyx b)) hR
  linarith [hFx k, hFy k]

/-- Increasing a nonnegative right endpoint weight moves every ordered Stieltjes root left. -/
theorem lt_of_stieltjes_equations_of_right_weight_lt {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι]
    {a b L R₁ R₂ : K} {x y : ι → K} (hx : StrictMono x) (hy : StrictMono y)
    (hxm : ∀ i, x i ∈ Set.Ioo a b) (hym : ∀ i, y i ∈ Set.Ioo a b)
    (hL : 0 ≤ L) (hR : 0 ≤ R₁) (hRR : R₁ < R₂)
    (hFx : ∀ i, 2 * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) +
      L / (x i - a) + R₁ / (x i - b) = 0)
    (hFy : ∀ i, 2 * (∑ j ∈ univ.erase i, (y i - y j)⁻¹) +
      L / (y i - a) + R₂ / (y i - b) = 0) : ∀ i, y i < x i := by
  classical
  intro i
  by_contra! hbad
  obtain ⟨k, _, hmax⟩ := exists_max_image (univ : Finset ι) (fun j => y j - x j)
    ⟨i, mem_univ i⟩
  have hxy : x k ≤ y k := by linarith [hmax i (mem_univ i)]
  have hsum : (∑ j ∈ univ.erase k, (y k - y j)⁻¹) ≤
      ∑ j ∈ univ.erase k, (x k - x j)⁻¹ := by
    apply sum_le_sum
    intro j hj
    have hjk : j ≠ k := (mem_erase.mp hj).1
    have hgap : x k - x j ≤ y k - y j := by linarith [hmax j (mem_univ j)]
    rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact (inv_le_inv₀ (sub_pos.mpr (hy hjk)) (sub_pos.mpr (hx hjk))).mpr hgap
    · exact (inv_le_inv_of_neg (sub_neg.mpr (hy hkj)) (sub_neg.mpr (hx hkj))).mpr hgap
  have hleft : L / (y k - a) ≤ L / (x k - a) :=
    div_le_div_of_nonneg_left hL (sub_pos.mpr (hxm k).1) (sub_le_sub_right hxy a)
  have hright : R₂ / (y k - b) < R₁ / (x k - b) := by
    have hR₂ : 0 ≤ R₂ := hR.trans hRR.le
    have hle : R₂ / (y k - b) ≤ R₂ / (x k - b) := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_le_inv_of_neg (sub_neg.mpr (hym k).2) (sub_neg.mpr (hxm k).2)).mpr
          (sub_le_sub_right hxy b)) hR₂
    exact hle.trans_lt (div_lt_div_of_neg_of_lt (sub_neg.mpr (hxm k).2) hRR)
  linarith [hFx k, hFy k]

