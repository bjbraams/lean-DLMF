/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Gluing local analytic extensions

A function on a connected subset without isolated points can be extended to a
connected open neighborhood if it has analytic extensions near each point.
On overlapping shrunken discs one center belongs to both original discs.
The identity principle there gives agreement on the disc intersection.
-/

public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Complex

/-- Local holomorphic extensions on a connected set without isolated points glue on a
connected open neighborhood. Additional pointwise properties may be imposed on the extensions. -/
theorem exists_analytic_extension_open_of_local {S : Set ℂ} {f : ℂ → ℂ}
    (hS : IsConnected S) (hacc : ∀ z ∈ S, z ∈ closure (S \ {z}))
    (P : ℂ → ℂ → Prop)
    (hLocal : ∀ z ∈ S, ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball z r) ∧ EqOn g f (ball z r ∩ S) ∧ ∀ w ∈ ball z r, P w (g w)) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ S ⊆ U ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g U ∧ EqOn g f S ∧ ∀ w ∈ U, P w (g w) := by
  classical
  have : Nonempty S := hS.nonempty.to_subtype
  have hLocal' : ∀ z : S, ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball (z : ℂ) r) ∧ EqOn g f (ball (z : ℂ) r ∩ S) ∧
        ∀ w ∈ ball (z : ℂ) r, P w (g w) := fun z => hLocal z z.2
  choose r hr G hG hEq hP using hLocal'
  let V (z : S) := ball (z : ℂ) (r z / 4)
  let U := ⋃ z : S, V z
  have hv (z : S) : (z : ℂ) ∈ V z := mem_ball_self (by have := hr z; positivity)
  have hVU (z : S) : V z ⊆ U := subset_iUnion V z
  have hSU : S ⊆ U := fun z hz => hVU ⟨z, hz⟩ (hv ⟨z, hz⟩)
  have hConnected : IsConnected U := by
    have hu : U = ⋃ z : S, S ∪ V z := by
      apply Subset.antisymm
      · intro w hw
        obtain ⟨z, hz⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨z, Or.inr hz⟩
      · intro w hw
        obtain ⟨z, hz⟩ := mem_iUnion.mp hw
        exact hz.elim (hSU ·) (hVU z ·)
    rw [hu]
    apply IsConnected.iUnion_of_reflTransGen
    · intro z
      exact IsConnected.union ⟨(z : ℂ), z.2, hv z⟩ hS
        ((convex_ball (z : ℂ) _).isConnected ⟨(z : ℂ), hv z⟩)
    · intro y z
      exact Relation.ReflTransGen.single ⟨(y : ℂ), Or.inl y.2, Or.inl y.2⟩
  have hSub (z : S) : V z ⊆ ball (z : ℂ) (r z) :=
    ball_subset_ball (by have := hr z; linarith)
  have hAgree' (x y : S) (hxy : r y ≤ r x) {w : ℂ} (hwx : w ∈ V x) (hwy : w ∈ V y) :
      G x w = G y w := by
    let B := ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)
    have hy : (y : ℂ) ∈ B := by
      have hY := dist_triangle (y : ℂ) w (x : ℂ)
      have hd : dist (y : ℂ) w < r y / 4 := by
        rw [dist_comm]
        exact hwy
      have hd' : dist w (x : ℂ) < r x / 4 := hwx
      exact ⟨(show dist (y : ℂ) (x : ℂ) < r x by linarith [hr x]),
        mem_ball_self (hr y)⟩
    have hB : IsOpen B := isOpen_ball.inter isOpen_ball
    have hp : ∃ᶠ u in 𝓝[≠] (y : ℂ), u ∈ S :=
      mem_closure_ne_iff_frequently_within.mp (hacc y y.2)
    have hBe : ∀ᶠ u in 𝓝[≠] (y : ℂ), u ∈ B := by
      have H : ∀ᶠ u in 𝓝 (y : ℂ), u ∈ B := hB.mem_nhds hy
      exact H.filter_mono nhdsWithin_le_nhds
    have he : ∃ᶠ u in 𝓝[≠] (y : ℂ), G x u = G y u := by
      apply (hp.and_eventually hBe).mono
      intro u hu
      exact (hEq x ⟨hu.2.1, hu.1⟩).trans (hEq y ⟨hu.2.2, hu.1⟩).symm
    exact ((hG x).mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      ((hG y).mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hy he ⟨hSub x hwx, hSub y hwy⟩
  have hAgree (x y : S) {w : ℂ} (hx : w ∈ V x) (hy : w ∈ V y) : G x w = G y w := by
    rcases le_total (r y) (r x) with h | h
    · exact hAgree' x y h hx hy
    · exact (hAgree' y x h hy hx).symm
  let g (w : ℂ) := if h : w ∈ U then G (Classical.choose (mem_iUnion.mp h)) w else f w
  have hg (x : S) : EqOn g (G x) (V x) := by
    intro w hw
    have hwu : w ∈ U := hVU x hw
    rw [show g w = G (Classical.choose (mem_iUnion.mp hwu)) w by simp only [g, dite_eq_left hwu]]
    exact hAgree _ x (Classical.choose_spec (mem_iUnion.mp hwu)) hw
  refine ⟨U, isOpen_iUnion (fun _ => isOpen_ball), hConnected, hSU, g, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx⟩ := mem_iUnion.mp hw
    refine (hG x w (hSub x hx)).congr ?_
    have H : ∀ᶠ v in 𝓝 w, v ∈ V x := isOpen_ball.mem_nhds hx
    exact H.mono fun v hv' => (hg x hv').symm
  · intro z hz
    let x : S := ⟨z, hz⟩
    exact (hg x (hv x)).trans (hEq x ⟨hSub x (hv x), hz⟩)
  · intro w hw
    obtain ⟨x, hx⟩ := mem_iUnion.mp hw
    rw [hg x hx]
    exact hP x w (hSub x hx)

end Complex
