module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.LocalSolutions
import all DLMF.Heun.Basic.Equation
import all DLMF.Heun.Pochhammer.Path
import DLMF.Heun.LocalSeries

/-!
# Single-valued eigenfunctions on the two disks of the contour

The analytic eigenfunction on the disk about zero matches the reflected Frobenius solution
on the disk about one. The two disks contain the contour.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Heun

/-- The analytic solution at one agrees locally with the reflected normalized solution up to scale.
-/
private theorem analyticAt_one_eq_reflected_local {a q α β γ δ : ℂ} {f : ℂ → ℂ}
    (ha : 1 < ‖a‖) (hδ : ∀ n : ℕ, δ ≠ -(n : ℂ))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ‖a‖))
    (hs : IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) f (Metric.ball 0 ‖a‖ \ {0, 1})) :
    f =ᶠ[𝓝 (1 : ℂ)] (fun z =>
      f 1 * heunLocal (1 - a) (α * β - q) α β δ γ (1 - z)) := by
  let R := min (‖a‖ - 1) (1 / 2)
  let U := Metric.ball (0 : ℂ) R
  let w (z : ℂ) := f (1 - z)
  have hR : 0 < R := lt_min (sub_pos.mpr ha) (by norm_num)
  have hR₁ : R ≤ ‖a‖ - 1 := min_le_left _ _
  have hR₂ : R ≤ 1 / 2 := min_le_right _ _
  have ha₁ : a ≠ 1 := fun e => by simp [e] at ha
  have hw : AnalyticAt ℂ w 0 := by
    have H := hf 1 (mem_ball_zero_iff.mpr (by simpa using ha))
    have h₀ : AnalyticAt ℂ (fun z : ℂ => 1 - z) 0 :=
      analyticAt_const.sub analyticAt_id
    exact (by simpa only [sub_zero] using H : AnalyticAt ℂ f (1 - (0 : ℂ))).comp h₀
  have hmaps : ∀ z ∈ U \ {0}, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 1 - a ∧
      1 - z ∈ Metric.ball (0 : ℂ) ‖a‖ \ {0, 1} := by
    intro z hz
    have H := mem_ball_zero_iff.mp hz.1
    have hb : ‖1 - z‖ < ‖a‖ := by
      have hh := norm_sub_le (1 : ℂ) z
      simp only [norm_one] at hh
      linarith
    have hz₀ : z ≠ 0 := hz.2
    have hz₁ : z ≠ 1 := fun he => by
      rw [he, norm_one] at H
      linarith
    have hza : z ≠ 1 - a := by
      intro he
      rw [he, sub_sub_cancel] at hb
      exact lt_irrefl _ hb
    exact ⟨hz₀, hz₁, hza, mem_ball_zero_iff.mpr hb, by simp [sub_ne_zero.mpr (Ne.symm hz₁), hz₀]⟩
  have H := isHeunSolutionOn_comp_one_sub (a := 1 - a) (q := α * β - q) (α := α) (β := β)
    (γ := δ) (δ := γ) (ε := heunEpsilon α β γ δ) (w := f)
    (Metric.isOpen_ball.sdiff isClosed_singleton) hmaps
    (by simpa only [sub_sub_cancel] using hs)
  have he : heunEpsilon α β γ δ = heunEpsilon α β δ γ := by unfold heunEpsilon; ring
  rw [he] at H
  have h := eventuallyEq_heunLocal_of_analyticAt (sub_ne_zero.mpr ha₁.symm) hδ
    (Metric.ball_mem_nhds _ hR) hw H
  have ht : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => 1 - z) := continuous_const.sub continuous_id
    simpa only [sub_self] using hc.tendsto 1
  simpa only [w, Function.comp_def, sub_zero, sub_sub_cancel] using h.comp_tendsto ht

/-- Constant multiples preserve the Heun equation. -/
private theorem isHeunSolutionOn_const_mul {a q α β γ δ ε c : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hw : IsHeunSolutionOn a q α β γ δ ε w U) :
    IsHeunSolutionOn a q α β γ δ ε (fun z => c * w z) U :=
  isLinearODE2On_gauge_mul (p := heunCoeffP a γ δ ε) (r := heunCoeffR a q α β)
    (L := fun _ => 0) (L' := fun _ => 0) hU
    (fun z _ => by simpa only [zero_mul] using hasDerivAt_const z c)
    (fun z _ => hasDerivAt_const z 0) (fun _ _ => by simp) (fun _ _ => by simp) hw

/-- Disk used for the normalized eigenfunction lift. -/
private def heunEigenfunctionDisk (a : ℂ) : Set ℂ :=
  Metric.ball 0 ‖a‖ ∪ Metric.ball 1 (heunLocalRadius (1 - a))

/-- Existence of compatible eigenfunction germs on two disks. -/
private theorem exists_heunEigenfunction_on_two_disks {a q α β γ δ : ℂ}
    (ha : 1 < ‖a‖) (hδ : ∀ n : ℕ, δ ≠ -(n : ℂ)) (h : IsHeunEigenvalue01 a q α β γ δ) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (heunEigenfunctionDisk a) ∧
      F =ᶠ[𝓝 0] heunLocal a q α β γ δ ∧
      IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) F
        (heunEigenfunctionDisk a \ ({0, 1, a} : Set ℂ)) := by
  classical
  obtain ⟨f, hf, he, hs⟩ := h.2
  let U := Metric.ball (0 : ℂ) ‖a‖
  let V := Metric.ball (1 : ℂ) (heunLocalRadius (1 - a))
  let v (z : ℂ) := heunLocal (1 - a) (α * β - q) α β δ γ z
  let g (z : ℂ) := f 1 * v (1 - z)
  have ha₁ : a ≠ 1 := fun e => by simp [e] at ha
  have hne := sub_ne_zero.mpr ha₁.symm
  have hlocal := heunLocal_isHeunSolutionOn (a := 1 - a) (q := α * β - q)
    (α := α) (β := β) (γ := δ) (δ := γ) hne hδ
  have hUV : ∀ z ∈ V, 1 - z ∈ Metric.ball 0 (heunLocalRadius (1 - a)) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [norm_sub_rev]
    simpa only [V, Metric.mem_ball, dist_eq_norm] using hz
  have hg : AnalyticOnNhd ℂ g V := fun z hz =>
    analyticAt_const.mul ((hlocal.1 (1 - z) (hUV z hz)).comp
      (analyticAt_const.sub analyticAt_id))
  have h₁ : (1 : ℂ) ∈ U ∩ V :=
    ⟨mem_ball_zero_iff.mpr (by simpa using ha), Metric.mem_ball_self (heunLocalRadius_pos hne)⟩
  have hfg : EqOn f g (U ∩ V) :=
    (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hg.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected h₁
      (analyticAt_one_eq_reflected_local ha hδ hf hs)
  let F (z : ℂ) := if z ∈ U then f z else g z
  have hF₀ : EqOn F f U := fun z hz => ite_eq_left hz
  have hF₁ : EqOn F g V := fun z hz => by
    by_cases hz' : z ∈ U
    · exact (ite_eq_left hz').trans (hfg ⟨hz', hz⟩)
    · exact ite_eq_right hz'
  have hc₀ : IsClosed ({0, 1} : Set ℂ) := isClosed_singleton.union isClosed_singleton
  have hc₁ : IsClosed ({0, 1, a} : Set ℂ) :=
    isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)
  have hgS : IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) g
      (V \ ({0, 1, a} : Set ℂ)) := by
    let T := Metric.ball (0 : ℂ) (heunLocalRadius (1 - a)) \ {0}
    have ht : IsOpen T := Metric.isOpen_ball.sdiff isClosed_singleton
    have h := isHeunSolutionOn_const_mul (c := f 1) ht hlocal.2
    have heps : heunEpsilon α β δ γ = heunEpsilon α β γ δ := by unfold heunEpsilon; ring
    rw [heps] at h
    exact isHeunSolutionOn_comp_one_sub (Metric.isOpen_ball.sdiff hc₁) (fun z hz => by
      have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a := by simpa using hz.2
      exact ⟨hz'.1, hz'.2.1, hz'.2.2, hUV z hz.1, sub_ne_zero.mpr hz'.2.1.symm⟩) h
  have hF₀' := isLinearODE2On_congr (Metric.isOpen_ball.sdiff hc₀)
    (fun _ hz => (hF₀ hz.1).symm) hs
  have hF₁' := isLinearODE2On_congr (Metric.isOpen_ball.sdiff hc₁)
    (fun _ hz => (hF₁ hz.1).symm) hgS
  have hA₀ := (analyticOnNhd_congr Metric.isOpen_ball hF₀).2 hf
  have hA₁ := (analyticOnNhd_congr Metric.isOpen_ball hF₁).2 hg
  refine ⟨F, fun z hz => hz.elim (hA₀ z) (hA₁ z), ?_, ?_⟩
  · have hf₀ : F =ᶠ[𝓝 (0 : ℂ)] f :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (one_pos.trans ha)) (fun _ hz => hF₀ hz)
    exact hf₀.trans he
  · have H (z : ℂ) (hz : z ∈ heunEigenfunctionDisk a \ ({0, 1, a} : Set ℂ)) :
        (z ∈ U \ ({0, 1} : Set ℂ)) ∨ (z ∈ V \ ({0, 1, a} : Set ℂ)) := by
      have havoid : z ∉ ({0, 1} : Set ℂ) := fun hn => hz.2 (by
        simp only [mem_insert_iff, mem_singleton_iff] at hn ⊢
        tauto)
      exact hz.1.imp (fun hu => ⟨hu, havoid⟩) (fun hv => ⟨hv, hz.2⟩)
    intro z hz
    exact (H z hz).elim (hF₀' z) (hF₁' z)

end DLMF.Heun
