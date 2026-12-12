/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Functions with the same derivative, and functions without zeros

## Main results

* `eq_of_forall_hasDerivAt`: two functions on `𝕜` with the same derivative everywhere that agree
  at one point agree everywhere.
* `Continuous.pos_of_forall_ne_zero`: a continuous real function without zeros that is positive
  at one point is positive everywhere.
-/

public section

open Set

/-- Two functions on `𝕜` with the same derivative everywhere that agree at one point agree
everywhere. -/
theorem eq_of_forall_hasDerivAt {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f g f' : 𝕜 → G} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (f' x) x) {x₀ : 𝕜} (h0 : f x₀ = g x₀) (x : 𝕜) : f x = g x := by
  have hd : ∀ w, HasDerivAt (fun w => f w - g w) 0 w := fun w => by
    have h := (hf w).sub (hg w)
    rwa [sub_self] at h
  have hc := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) x x₀
  simp only [h0, sub_self] at hc
  exact sub_eq_zero.mp hc

/-- A continuous real function without zeros that is positive at one point is positive
everywhere. -/
theorem Continuous.pos_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0)
    {a : ℝ} (ha : 0 < f a) (x : ℝ) : 0 < f x := by
  by_contra hx
  push Not at hx
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := a) (b := x) hf.continuousOn
    (show (0 : ℝ) ∈ uIcc (f a) (f x) from mem_uIcc.mpr (Or.inr ⟨hx, ha.le⟩))
  exact h c hc
