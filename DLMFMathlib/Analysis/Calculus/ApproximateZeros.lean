/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Approximating a simple zero by zeros of pointwise approximants

If continuous real functions converge pointwise on a neighborhood of a simple zero,
the intermediate value theorem supplies zeros near the limiting zero. A closest zero
in a fixed compact interval gives one selection converging along the original filter.
-/

public noncomputable section

open Set Filter SignType
open scoped Topology

namespace Filter

/-- A real function with a nonzero derivative at a zero attains both strict signs inside every
open interval centered at that zero. -/
private theorem exists_neg_pos_mem_Icc_of_hasDerivAt {g : ℝ → ℝ} {t d δ : ℝ}
    (hg : HasDerivAt g d t) (hgt : g t = 0) (hd : d ≠ 0) (hδ : 0 < δ) :
    ∃ a b, a ∈ Icc (t - δ) (t + δ) ∧ b ∈ Icc (t - δ) (t + δ) ∧ g a < 0 ∧ 0 < g b := by
  rcases hd.lt_or_gt with hd | hd
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_sign_eq_of_deriv_neg (hg.deriv ▸ hd) hgt)
    let x := min r δ / 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx₀ : x < r := by dsimp only [x]; linarith [min_le_left r δ]
    have hx₁ : x ≤ δ := by dsimp only [x]; linarith [min_le_right r δ]
    refine ⟨t + x, t - x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h' := h (y := t + x) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hx])
      rwa [sign_neg (by linarith : t - (t + x) < 0), sign_eq_neg_one_iff] at h'
    · have h' := h (y := t - x) (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hx])
      rwa [sign_pos (by linarith : 0 < t - (t - x)), sign_eq_one_iff] at h'
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_sign_eq_of_deriv_pos (hg.deriv ▸ hd) hgt)
    let x := min r δ / 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx₀ : x < r := by dsimp only [x]; linarith [min_le_left r δ]
    have hx₁ : x ≤ δ := by dsimp only [x]; linarith [min_le_right r δ]
    refine ⟨t - x, t + x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h' := h (y := t - x) (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hx])
      rwa [sign_neg (by linarith : t - x - t < 0), sign_eq_neg_one_iff] at h'
    · have h' := h (y := t + x) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hx])
      rwa [sign_pos (by linarith : 0 < t + x - t), sign_eq_one_iff] at h'

/-- If continuous functions converge pointwise on `[t - R, t + R]` to a function with a simple
zero at `t`, then their zeros in that interval admit a selection converging to `t`. -/
theorem exists_tendsto_zero_of_hasDerivAt {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {t d R : ℝ} (hR : 0 < R)
    (hf : ∀ i, ContinuousOn (f i) (Icc (t - R) (t + R)))
    (hlim : ∀ x ∈ Icc (t - R) (t + R), Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hg : HasDerivAt g d t) (hg0 : g t = 0) (hd : d ≠ 0) :
    ∃ z : ι → ℝ, (∀ᶠ i in l, z i ∈ Icc (t - R) (t + R) ∧ f i (z i) = 0) ∧
      Tendsto z l (𝓝 t) := by
  classical
  have hsmall {δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
      ∀ᶠ i in l, ∃ u ∈ Icc (t - δ) (t + δ), f i u = 0 := by
    have hsub : Icc (t - δ) (t + δ) ⊆ Icc (t - R) (t + R) :=
      Icc_subset_Icc (by linarith) (by linarith)
    obtain ⟨a, b, ha, hb, hna, hpb⟩ := exists_neg_pos_mem_Icc_of_hasDerivAt hg hg0 hd hδ
    filter_upwards [(hlim a (hsub ha)).eventually_lt_const hna,
      (hlim b (hsub hb)).eventually_const_lt hpb] with i hia hib
    exact isPreconnected_Icc.intermediate_value ha hb ((hf i).mono hsub) ⟨hia.le, hib.le⟩
  let S (i : ι) := Icc (t - R) (t + R) ∩ (f i) ⁻¹' ({0} : Set ℝ)
  have hS (i : ι) : IsCompact (S i) :=
    isCompact_Icc.of_isClosed_subset
      ((hf i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hc : Continuous (fun x : ℝ => dist x t) := continuous_id.dist continuous_const
  let z (i : ι) : ℝ := if h : (S i).Nonempty then
    ((hS i).exists_isMinOn h hc.continuousOn).choose
    else t
  have hz (i : ι) (hi : (S i).Nonempty) : z i ∈ S i ∧ IsMinOn (fun u => dist u t) (S i) (z i) := by
    simpa only [z, dite_eq_left hi] using
      ((hS i).exists_isMinOn hi hc.continuousOn).choose_spec
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hsmall hR le_rfl] with i ⟨u, hu, he⟩
    obtain ⟨hx, hzero⟩ := (hz i ⟨u, hu, he⟩).1
    exact ⟨hx, hzero⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := min R (ε / 2)
    have hδ : 0 < δ := lt_min hR (by positivity)
    have hδR : δ ≤ R := min_le_left _ _
    have hδε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
    filter_upwards [hsmall hδ hδR] with i ⟨u, hu, hzero⟩
    have huS : u ∈ S i := ⟨Icc_subset_Icc (by linarith) (by linarith) hu, hzero⟩
    have hdist : dist u t ≤ δ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (isMinOn_iff.mp (hz i ⟨u, huS⟩).2 u huS).trans_lt (hdist.trans_lt hδε)

end Filter
