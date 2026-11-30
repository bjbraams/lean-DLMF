/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.T5

/-!
# First positive zeros from a sign change

`ContinuousOn.isLeast_positive_zero_of_eventually_neg` locates the attained least
positive zero of a real function continuous on `(0,b]`, negative near zero and positive
at `b`. It also gives strict negativity before that first zero. No regularity at zero
or outside `(0,b]`, and no isolation or discreteness of the zero set, is required.
The proof uses Mathlib's intermediate value theorem and `IsClosed.isLeast_csInf`.
-/

public noncomputable section
open Filter Set
open scoped Topology

/-- A real function continuous on `(0,b]`, negative near the positive origin and positive
at `b`, has an attained first positive zero in `(0,b)`, with negative values before it. -/
theorem ContinuousOn.isLeast_positive_zero_of_eventually_neg {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Ioc 0 b)) (hb : 0 < b) (hfb : 0 < f b)
    (hnear : ∀ᶠ x in 𝓝[>] 0, f x < 0) :
    let X := sInf {x : ℝ | 0 < x ∧ f x = 0}
    0 < X ∧ X < b ∧ IsLeast {x : ℝ | 0 < x ∧ f x = 0} X ∧
      ∀ x ∈ Ioo 0 X, f x < 0 := by
  let S := {x : ℝ | 0 < x ∧ f x = 0}
  obtain ⟨δ, hδ, hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hδpos : 0 < δ := hδ
  have hδS (x : ℝ) (hx : x ∈ S) : δ ≤ x := by
    by_contra hn
    exact (hneg ⟨hx.1, lt_of_not_ge hn⟩).ne hx.2
  let d := min (δ / 2) (b / 2)
  have hd : 0 < d := lt_min (half_pos hδ) (half_pos hb)
  have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith [hδpos])
  have hdb : d < b := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hdb.le
    (hf.mono (fun x hx => ⟨hd.trans_le hx.1, hx.2⟩)) ⟨(hneg ⟨hd, hdδ⟩).le, hfb.le⟩
  have hw0 := hd.trans_le hw.1
  have hwb : w < b := lt_of_le_of_ne hw.2 (by
    intro he
    rw [he] at hfw
    exact hfb.ne' hfw)
  have hwS : w ∈ S := ⟨hw0, hfw⟩
  let T := S ∩ Iic b
  have hclosed : IsClosed T := by
    have hfc : ContinuousOn f (Icc δ b) :=
      hf.mono (fun x hx => ⟨hδpos.trans_le hx.1, hx.2⟩)
    have hc := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    convert hc using 1
    ext x
    exact ⟨fun hx => ⟨⟨hδS x hx.1, hx.2⟩, hx.1.2⟩,
      fun hx => ⟨⟨hδ.trans_le hx.1.1, hx.2⟩, hx.1.2⟩⟩
  have hleastT : IsLeast T (sInf T) := hclosed.isLeast_csInf ⟨w, hwS, hwb.le⟩
    ⟨δ, fun x hx => hδS x hx.1⟩
  have hXb : sInf T < b := (hleastT.2 ⟨hwS, hwb.le⟩).trans_lt hwb
  have hleast : IsLeast S (sInf T) := by
    refine ⟨hleastT.1.1, fun x hx => ?_⟩
    by_cases hxb : x ≤ b
    · exact hleastT.2 ⟨hx, hxb⟩
    · exact hXb.le.trans (le_of_not_ge hxb)
  have he : sInf S = sInf T := hleast.csInf_eq
  dsimp only
  rw [he]
  refine ⟨hleast.1.1, hXb, hleast, ?_⟩
  intro x hx
  by_contra hn
  let d := min (δ / 2) (x / 2)
  have hd : 0 < d := lt_min (half_pos hδ) (half_pos hx.1)
  have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
  have hdx : d < x := (min_le_right _ _).trans_lt (by linarith [hx.1])
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hdx.le
    (hf.mono (fun t ht => ⟨hd.trans_le ht.1, ht.2.trans (hx.2.le.trans hXb.le)⟩))
    ⟨(hneg ⟨hd, hdδ⟩).le, not_lt.mp hn⟩
  exact (not_lt_of_ge (hleast.2 ⟨hd.trans_le hw.1, hfw⟩)) (hw.2.trans_lt hx.2)
