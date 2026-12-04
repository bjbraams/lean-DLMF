/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Order

/-!
# Wronskian criterion for two meromorphic functions

Kristensson, *Second Order Differential Equations*, Chapter 2, Lemma 2.1,
pp. 5–6. No common differential equation is assumed. At poles the statement is
about punctured germs, so arbitrary totalized values at isolated singular points
do not create a false pointwise linear-dependence assertion.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-- If a nontrivial constant combination `a f + b g` vanishes near `w`, the Wronskian of the
differentiable functions `f` and `g` vanishes at `w`. -/
theorem wronskian_eq_zero_of_linearCombination_eventuallyEq_zero {f g : ℂ → ℂ} {w a b : ℂ}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : (fun x => a * f x + b * g x) =ᶠ[𝓝 w] 0) : ODE.wronskian f g w = 0 := by
  have hd : a * deriv f w + b * deriv g w = 0 :=
    ((hf.hasDerivAt.const_mul a).add (hg.hasDerivAt.const_mul b)).congr_of_eventuallyEq
      h.symm |>.unique (hasDerivAt_const w 0)
  have h0 : a * f w + b * g w = 0 := h.self_of_nhds
  rw [ODE.wronskian_def]
  rcases hab with ha | hb
  · refine (mul_eq_zero.1 ?_).resolve_left ha
    linear_combination deriv g w * h0 - g w * hd
  · refine (mul_eq_zero.1 ?_).resolve_left hb
    linear_combination f w * hd - deriv f w * h0

/-- Two analytic functions on a connected open domain have identically zero
Wronskian exactly when a nontrivial constant linear combination vanishes.
Kristensson, Chapter 2, Lemma 2.1, pp. 5–6. -/
theorem wronskian_eq_zero_iff_linearCombination_eq_zero {D : Set ℂ}
    (hD : IsOpen D) (hconnected : IsPreconnected D) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D) :
    (∀ z ∈ D, ODE.wronskian f g z = 0) ↔
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ D, a * f z + b * g z = 0 := by
  constructor
  · intro hW
    by_cases hg0 : ∀ z ∈ D, g z = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, fun z hz => by simp [hg0 z hz]⟩
    push Not at hg0
    obtain ⟨z₀, hz₀, hgz₀⟩ := hg0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hD.inter (hg.continuousOn.isOpen_inter_preimage hD isOpen_ne)) z₀ ⟨hz₀, hz₀, hgz₀⟩
    have hq : ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (fun w => f w / g w) 0 z := by
      intro z hz
      obtain ⟨hzD, -, hgz⟩ := hball hz
      have h := ((hf z hzD).differentiableAt.hasDerivAt).div
        (hg z hzD).differentiableAt.hasDerivAt hgz
      refine h.congr_deriv ?_
      have hw := hW z hzD
      rw [ODE.wronskian_def] at hw
      rw [div_eq_zero_iff]
      left
      linear_combination -hw
    have hconst : ∀ z ∈ Metric.ball z₀ ε, f z / g z = f z₀ / g z₀ := fun z hz =>
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
        (fun z hz => (hq z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hq z hz).deriv) hz (Metric.mem_ball_self hε)
    set c := f z₀ / g z₀
    have hev : f =ᶠ[𝓝 z₀] fun z => c * g z := by
      filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
      have h1 := hconst z hz
      have hgz := (hball hz).2.2
      rw [div_eq_iff hgz] at h1
      rw [h1]
    have heq := hf.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => analyticAt_const.mul (hg z hz)) hconnected hz₀ hev
    exact ⟨1, -c, Or.inl one_ne_zero, fun z hz => by rw [heq hz, Pi.mul_apply]; ring⟩
  · rintro ⟨a, b, hab, h⟩ z hz
    exact wronskian_eq_zero_of_linearCombination_eventuallyEq_zero
      (hf z hz).differentiableAt (hg z hz).differentiableAt hab
      (Filter.eventually_of_mem (hD.mem_nhds hz) h)

/-- The same criterion for meromorphic functions is an equality of punctured germs,
including at poles and arbitrarily totalized removable points. Kristensson,
Chapter 2, Lemma 2.1, pp. 5–6. -/
theorem wronskian_eventuallyEq_zero_iff_linearCombination_eventuallyEq_zero
    {D : Set ℂ} (hD : IsOpen D) (hconnected : IsPreconnected D) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f D) (hg : MeromorphicOn g D) :
    (∀ z ∈ D, ODE.wronskian f g =ᶠ[𝓝[≠] z] 0) ↔
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ z ∈ D, (fun w => a * f w + b * g w) =ᶠ[𝓝[≠] z] 0 := by
  constructor
  · intro hW
    rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact ⟨1, 0, Or.inl one_ne_zero, fun z hz => hz.elim⟩
    have hev : ∀ᶠ w in 𝓝[≠] z₀, (AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w) ∧
        ODE.wronskian f g w = 0 ∧ w ∈ D :=
      ((hf z₀ hz₀).eventually_analyticAt.and (hg z₀ hz₀).eventually_analyticAt).and
        ((hW z₀ hz₀).and (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hz₀)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set w₀ : ℂ := z₀ + (ε / 2 : ℝ)
    have hB : Metric.ball w₀ (ε / 2) ⊆ Metric.ball z₀ ε ∩ {z₀}ᶜ := by
      intro w hw
      rw [Metric.mem_ball] at hw
      have hdw : dist w₀ z₀ = ε / 2 := by
        simp [w₀, dist_eq_norm, abs_of_pos hε]
      refine ⟨?_, fun h => ?_⟩
      · rw [Metric.mem_ball]; linarith [dist_triangle w w₀ z₀]
      · rw [Set.mem_singleton_iff.1 h, dist_comm] at hw; linarith
    obtain ⟨a, b, hab, hlin⟩ := (wronskian_eq_zero_iff_linearCombination_eq_zero
      Metric.isOpen_ball (convex_ball w₀ (ε / 2)).isPreconnected
      (fun w hw => (hball (hB hw)).1.1) (fun w hw => (hball (hB hw)).1.2)).1
      (fun w hw => (hball (hB hw)).2.1)
    have hw₀D : w₀ ∈ D := (hball (hB (Metric.mem_ball_self (by linarith)))).2.2
    have hm : MeromorphicOn (fun w => a * f w + b * g w) D := fun z hz =>
      ((MeromorphicAt.const a z).mul (hf z hz)).add ((MeromorphicAt.const b z).mul (hg z hz))
    have htop : meromorphicOrderAt (fun w => a * f w + b * g w) w₀ = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      exact Filter.eventually_of_mem (nhdsWithin_le_nhds
        (Metric.ball_mem_nhds w₀ (by linarith))) fun w hw => hlin w hw
    refine ⟨a, b, hab, fun z hz => ?_⟩
    have := hm.meromorphicOrderAt_eq_top_of_isPreconnected hconnected hw₀D hz htop
    exact meromorphicOrderAt_eq_top_iff.1 this
  · rintro ⟨a, b, hab, h⟩ z hz
    have hev : ∀ᶠ w in 𝓝[≠] z, (AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w) ∧
        a * f w + b * g w = 0 :=
      ((hf z hz).eventually_analyticAt.and (hg z hz).eventually_analyticAt).and (h z hz)
    rw [← eventually_eventually_nhdsWithin] at hev
    filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz
    rw [IsOpen.nhdsWithin_eq isOpen_compl_singleton hwz] at hw
    exact wronskian_eq_zero_of_linearCombination_eventuallyEq_zero
      hw.self_of_nhds.1.1.differentiableAt hw.self_of_nhds.1.2.differentiableAt hab
      (hw.mono fun x hx => hx.2)

end Complex
