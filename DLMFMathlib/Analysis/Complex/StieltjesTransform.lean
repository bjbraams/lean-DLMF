/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Holomorphy of Stieltjes transforms on the slit plane

## Main results

* `Complex.exists_forall_le_norm_add_of_mem_slitPlane`: points of the slit plane stay uniformly
  away from the closed negative ray.
* `Complex.ofReal_add_ne_zero_of_mem_slitPlane`: `t + z ≠ 0` for `z` in the slit plane and
  real `t ≥ 0`.
* `Complex.differentiableOn_stieltjes_integral`, `Complex.differentiableOn_stieltjes`: the
  Stieltjes transform `z ↦ ∫_{t > 0} g(t)/(t+z) dt` is holomorphic on the slit plane when `g`,
  respectively `g(t)/(t+1)`, is integrable on the positive half-line.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-- Points of the slit plane stay uniformly away from the closed negative ray. -/
theorem exists_forall_le_norm_add_of_mem_slitPlane {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Metric.ball z₀ δ, δ ≤ ‖(t : ℂ) + z‖ := by
  have hd : ∃ d > 0, ∀ t : ℝ, 0 ≤ t → d ≤ ‖(t : ℂ) + z₀‖ := by
    by_cases hre : 0 < z₀.re
    · refine ⟨z₀.re, hre, fun t ht => ?_⟩
      calc z₀.re ≤ ((t : ℂ) + z₀).re := by simp; linarith
        _ ≤ _ := re_le_norm _
    · have him : z₀.im ≠ 0 := by
        rcases mem_slitPlane_iff.mp hz₀ with h | h
        · exact absurd h hre
        · exact h
      refine ⟨|z₀.im|, abs_pos.mpr him, fun t _ => ?_⟩
      calc |z₀.im| = |((t : ℂ) + z₀).im| := by simp
        _ ≤ _ := abs_im_le_norm _
  obtain ⟨d, hd0, hd⟩ := hd
  refine ⟨d / 2, by linarith, fun t ht z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := hd t ht
  have h2 : ‖(t : ℂ) + z₀‖ ≤ ‖(t : ℂ) + z‖ + ‖z - z₀‖ := by
    calc ‖(t : ℂ) + z₀‖ = ‖((t : ℂ) + z) - (z - z₀)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- The Stieltjes transform of an integrable function on the positive half-line is
holomorphic on the slit plane. -/
theorem differentiableOn_stieltjes_integral {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, g t / ((t : ℂ) + z)) slitPlane := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, hδb⟩ := exists_forall_le_norm_add_of_mem_slitPlane hz₀
  have hpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using le_of_lt ht
  have hne : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Metric.ball z₀ δ, (t : ℂ) + z ≠ 0 := fun t ht z hz h => by
    have := hδb t ht z hz; rw [h, norm_zero] at this; linarith
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => g t / ((t : ℂ) + z))
      (volume.restrict (Ioi 0)) := fun z =>
    hg.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : Integrable (fun t : ℝ => g t / ((t : ℂ) + z₀)) (volume.restrict (Ioi 0)) := by
    refine (hg.norm.const_mul δ⁻¹).mono' (hmeas z₀) ?_
    filter_upwards [hpos] with t ht
    rw [norm_div, div_eq_mul_inv, mul_comm]
    gcongr
    exact hδb t ht z₀ (Metric.mem_ball_self hδ)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun z (t : ℝ) => g t / ((t : ℂ) + z))
    (F' := fun z (t : ℝ) => -(g t / ((t : ℂ) + z) ^ 2))
    (bound := fun t => (δ ^ 2)⁻¹ * ‖g t‖)
    (Metric.ball_mem_nhds _ hδ) (Eventually.of_forall hmeas) hint
    ((hg.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))).neg)
    ?_ (hg.norm.const_mul _) ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hpos] with t ht z hz
    rw [norm_neg, norm_div, norm_pow, div_eq_mul_inv, mul_comm]
    gcongr
    exact hδb t ht z hz
  · filter_upwards [hpos] with t ht z hz
    have h0 := hne t ht z hz
    have h := ((hasDerivAt_id z).const_add (t : ℂ)).inv h0
    have h' := h.const_mul (g t)
    simp only [id_eq] at h'
    convert h' using 1
    · ext w; simp [div_eq_mul_inv]
    · field_simp

/-- For `z` in the slit plane and real `t ≥ 0`, `t + z ≠ 0`. -/
theorem ofReal_add_ne_zero_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ≠ 0 := by
  obtain ⟨δ, hδ, hδb⟩ := exists_forall_le_norm_add_of_mem_slitPlane hz
  intro h
  have := hδb t ht z (Metric.mem_ball_self hδ)
  rw [h, norm_zero] at this; linarith

/-- A Stieltjes transform is holomorphic on the slit plane as soon as `g(t)/(t+1)` is integrable. -/
theorem differentiableOn_stieltjes {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t : ℝ => g t / ((t : ℂ) + 1)) (Ioi 0)) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, g t / ((t : ℂ) + z)) slitPlane := by
  set h : ℝ → ℂ := fun t => g t / ((t : ℂ) + 1) with hh
  have hS := differentiableOn_stieltjes_integral hg
  have hD : DifferentiableOn ℂ (fun z => (∫ t : ℝ in Ioi 0, h t) +
      (1 - z) * ∫ t : ℝ in Ioi 0, h t / ((t : ℂ) + z)) slitPlane :=
    (differentiableOn_const _).add ((differentiableOn_const _ |>.sub differentiableOn_id).mul hS)
  refine hD.congr fun z hz => ?_
  obtain ⟨δ, hδ, hδb⟩ := exists_forall_le_norm_add_of_mem_slitPlane hz
  have hint : IntegrableOn (fun t : ℝ => h t / ((t : ℂ) + z)) (Ioi 0) := by
    refine (hg.norm.const_mul δ⁻¹).mono' (hg.aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, div_eq_mul_inv, mul_comm]
    gcongr
    exact hδb t (le_of_lt ht) z (Metric.mem_ball_self hδ)
  rw [← integral_const_mul, ← integral_add hg (hint.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h1 : (t : ℂ) + 1 ≠ 0 := ofReal_add_ne_zero_of_mem_slitPlane one_mem_slitPlane (le_of_lt ht)
  have h2 : (t : ℂ) + z ≠ 0 := ofReal_add_ne_zero_of_mem_slitPlane hz (le_of_lt ht)
  simp only [hh]
  field_simp
  ring

end Complex
