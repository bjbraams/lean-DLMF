/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Linear
import TauCeti.Analysis.Analytic.Complexification.Neighborhood

/-!
# Holomorphic extensions of complex-valued real analytic scalar functions

`AnalyticOnNhd.exists_complexification_ofReal` extends analytic data on any open
real domain to a holomorphic function on an open complex neighborhood. The real
points of that neighborhood are exactly the original domain.
The proof applies pinned TauCeti's `AnalyticOnNhd.exists_complexification` to the
real and imaginary parts in one real coordinate, then combines the extensions.
-/

public section

open Set

/-- A complex-valued real analytic function extends holomorphically to an open
complex neighborhood of its real domain. No conjugation symmetry is required
for complex-valued data. -/
theorem AnalyticOnNhd.exists_complexification_ofReal {f : ℝ → ℂ} {U : Set ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) :
    ∃ V : Set ℂ, IsOpen V ∧ (∀ x : ℝ, (x : ℂ) ∈ V ↔ x ∈ U) ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ ∀ x ∈ U, F x = f x := by
  let ev : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let ι : ℂ →L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  have hι (z : ℂ) : ι z = fun _ => z := rfl
  have hre : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ => (f (x 0)).re) (ev ⁻¹' U) := by
    intro x hx
    exact (Complex.reCLM.analyticAt _).comp ((hf _ hx).comp (ev.analyticAt x))
  have him : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ => (f (x 0)).im) (ev ⁻¹' U) := by
    intro x hx
    exact (Complex.imCLM.analyticAt _).comp ((hf _ hx).comp (ev.analyticAt x))
  obtain ⟨Vr, hVr, hVrreal, _, Fr, hFr, hFrreal, _⟩ :=
    hre.exists_complexification (hU.preimage ev.continuous)
  obtain ⟨Vi, hVi, hVireal, _, Fi, hFi, hFireal, _⟩ :=
    him.exists_complexification (hU.preimage ev.continuous)
  let V := ι ⁻¹' Vr ∩ ι ⁻¹' Vi
  have hV : IsOpen V := (hVr.preimage ι.continuous).inter (hVi.preimage ι.continuous)
  have hVreal (x : ℝ) : (x : ℂ) ∈ V ↔ x ∈ U := by
    have hr := hVrreal (fun _ => x)
    have hi := hVireal (fun _ => x)
    simpa only [V, mem_inter_iff, mem_preimage, hι, ev, ContinuousLinearMap.proj_apply,
      and_self] using hr.and hi
  let F := fun z => Fr (ι z) + Fi (ι z) * Complex.I
  refine ⟨V, hV, hVreal, F, ?_, ?_⟩
  · intro z hz
    exact ((hFr _ hz.1).comp (ι.analyticAt z)).add
      (((hFi _ hz.2).comp (ι.analyticAt z)).mul analyticAt_const)
  · intro x hx
    have hr := hFrreal (fun _ => x) hx
    have hi := hFireal (fun _ => x) hx
    dsimp only [F]
    rw [hι, hr, hi]
    exact Complex.re_add_im _
