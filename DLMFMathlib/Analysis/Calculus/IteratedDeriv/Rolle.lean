/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle's theorem on an interval for finitely many zeros

The zeros supplied by Rolle's theorem can be chosen to avoid the original finite set of zeros.
Iteration preserves an open interval containing the prescribed zeros.
-/

public section

open Finset Set

namespace Real

/-- The gap zeros given by Rolle's theorem avoid all the prescribed zeros of the function.
This refines the separation in `TauCeti.exists_finset_deriv_eq_zero`. -/
theorem exists_finset_deriv_eq_zero_disjoint {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b)) {s : Finset ℝ} (hs : s.Nonempty)
    (hmem : ∀ x ∈ s, x ∈ Ioo a b) (hzeros : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, #t + 1 = #s ∧ Disjoint s t ∧ (∀ x ∈ t, deriv f x = 0) ∧
      (∀ x ∈ t, x ∈ Ioo a b) := by
  classical
  suffices ∃ t : Finset ℝ, #t + 1 = #s ∧ Disjoint s t ∧ (∀ x ∈ t, deriv f x = 0) ∧
      (∀ x ∈ t, a < x ∧ x < s.max' hs) from by
    obtain ⟨t, hcard, hdisj, hderiv, hlt⟩ := this
    exact ⟨t, hcard, hdisj, hderiv, fun x hx =>
      ⟨(hlt x hx).1, (hlt x hx).2.trans (hmem _ (s.max'_mem hs)).2⟩⟩
  induction s using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert x s hmax ih =>
      have hxs : x ∉ s := fun hx => (lt_irrefl x) (hmax _ hx)
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · exact ⟨∅, by simp, by simp, by simp, by simp⟩
      obtain ⟨t, hcard, hdisj, hderiv, hlt⟩ := ih hs'
        (fun y hy => hmem y (mem_insert_of_mem hy)) (fun y hy => hzeros y (mem_insert_of_mem hy))
      have hsmem : s.max' hs' ∈ insert x s := mem_insert_of_mem (s.max'_mem hs')
      obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero (hmax _ (s.max'_mem hs'))
        (hf.mono (Icc_subset_Ioo (hmem _ hsmem).1 (hmem _ (mem_insert_self _ _)).2))
        ((hzeros _ hsmem).trans (hzeros _ (mem_insert_self _ _)).symm)
      have hynt : y ∉ t := fun hyt => (lt_asymm hy.1) (hlt _ hyt).2
      have hyxs : y ∉ insert x s := by
        intro hy'
        rcases mem_insert.mp hy' with h | h
        · exact hy.2.ne h
        · exact hy.1.not_ge (s.le_max' _ h)
      refine ⟨insert y t, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hynt, card_insert_of_notMem hxs, hcard]
      · apply Finset.disjoint_left.mpr
        intro z hz hzt
        rcases mem_insert.mp hzt with rfl | hzt
        · exact hyxs hz
        rcases mem_insert.mp hz with rfl | hz
        · exact (hlt _ hzt).2.not_ge (hmax _ (s.max'_mem hs')).le
        · exact Finset.disjoint_left.mp hdisj hz hzt
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hdy
        · exact hderiv _ hz
      · intro z hz
        have hxmax := (insert x s).le_max' x (mem_insert_self _ _)
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨(hmem _ hsmem).1.trans hy.1, hy.2.trans_le hxmax⟩
        · exact ⟨(hlt _ hz).1, (hlt _ hz).2.trans_le (le_max' _ _ hsmem)⟩

/-- Repeated Rolle's theorem inside an open interval. Differentiating `k` times loses at
most `k` members of a prescribed finite zero set. The derivative sequence only needs to
be valid on the interval. -/
theorem exists_card_le_card_add_of_hasDerivAt_on_Ioo {F : ℕ → ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hF : ∀ n < k, ∀ x ∈ Ioo a b, HasDerivAt (F n) (F (n + 1) x) x) {s : Finset ℝ}
    (hmem : ∀ x ∈ s, x ∈ Ioo a b) (hzeros : ∀ x ∈ s, F 0 x = 0) :
    ∃ t : Finset ℝ, (∀ x ∈ t, x ∈ Ioo a b) ∧ (∀ x ∈ t, F k x = 0) ∧ #s ≤ #t + k := by
  induction k with
  | zero => exact ⟨s, hmem, hzeros, by simp⟩
  | succ k ih =>
    obtain ⟨t, htmem, htzero, hcard⟩ := ih fun n hn => hF n (hn.trans k.lt_succ_self)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨∅, by simp, by simp, by simp only [Finset.card_empty, zero_add] at *; omega⟩
    have hk := hF k k.lt_succ_self
    have hsubset : Icc (t.min' ht) (t.max' ht) ⊆ Ioo a b :=
      Icc_subset_Ioo (htmem _ (t.min'_mem ht)).1 (htmem _ (t.max'_mem ht)).2
    obtain ⟨u, hucard, huzero, hubetween, -⟩ := TauCeti.exists_finset_deriv_eq_zero ht
      (fun x hx => (hk x (hsubset hx)).continuousAt.continuousWithinAt) htzero
    have humem : ∀ x ∈ u, x ∈ Ioo a b := by
      intro x hx
      obtain ⟨y, hy, z, hz, hyx, hxz⟩ := hubetween x hx
      exact ⟨(htmem _ hy).1.trans hyx, hxz.trans (htmem _ hz).2⟩
    exact ⟨u, humem, fun x hx => (hk x (humem x hx)).deriv ▸ huzero x hx, by omega⟩

end Real
