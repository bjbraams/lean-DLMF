module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.Path
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Continuous logarithms along the Pochhammer contour

Each centered circle contributes its signed turn to the logarithm. A circle avoiding
the singularity has a single-valued logarithm in its disk. The two opposite turns
about each center cancel.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Heun

/-- The circle ratio stays in the right half-plane for an exterior pole. -/
private theorem circleArc_ratio_re_pos {p ζ r : ℂ} (h : ‖ζ - p‖ < ‖r - p‖) (t : ℝ) :
    0 < ((circleArc p ζ t - r) / (p - r)).re := by
  let c := circleArc p ζ t
  have hn : p - r ≠ 0 := by
    intro he
    have H := norm_nonneg (ζ - p)
    rw [norm_sub_rev r p, he, norm_zero] at h
    linarith
  have he : (c - r) / (p - r) - 1 = (c - p) / (p - r) := by
    field_simp [hn]
    ring
  have hD : ‖(c - p) / (p - r)‖ < 1 := by
    rw [norm_div, norm_circleArc_sub_center, norm_sub_rev p r]
    exact (div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm))).mpr h
  have hE := (abs_re_le_norm ((c - r) / (p - r) - 1)).trans_lt (he.symm ▸ hD)
  rw [sub_re, one_re] at hE
  linarith [(abs_lt.mp hE).1]

/-- Continuous logarithm along a circle relative to a pole. -/
private def circleLog (p ζ r : ℂ) (t : ℝ) : ℂ :=
  if r = p then log (ζ - r) + 2 * π * I * (t : ℂ)
  else log (ζ - r) - log ((ζ - r) / (p - r)) + log ((circleArc p ζ t - r) / (p - r))

/-- Logarithmic increment of a positive circuit. -/
private def circleLogJump (p r : ℂ) : ℂ := if r = p then 2 * π * I else 0

/-- The circuit increment has exponential one. -/
private theorem exp_circleLogJump (p r : ℂ) : cexp (circleLogJump p r) = 1 := by
  simp only [circleLogJump]
  split_ifs
  · exact Complex.exp_two_pi_mul_I
  · exact Complex.exp_zero

/-- The lifted circular logarithm is continuous. -/
private theorem continuous_circleLog {p ζ r : ℂ} (hr : r = p ∨ ‖ζ - p‖ < ‖r - p‖) :
    Continuous (circleLog p ζ r) := by
  change Continuous (fun t => circleLog p ζ r t)
  rcases hr with rfl | hr
  · simp only [circleLog, ↓reduceIte]
    exact continuous_const.add (continuous_ofReal.const_mul _)
  · have hne : r ≠ p := fun h => by
      subst r
      simp only [sub_self, norm_zero, not_lt.mpr (norm_nonneg _)] at hr
    simp only [circleLog, hne, ↓reduceIte]
    refine continuous_const.add (continuous_iff_continuousAt.mpr fun t => ?_)
    have hs : (circleArc p ζ t - r) / (p - r) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (circleArc_ratio_re_pos hr t))
    have hc : Continuous (fun u => (circleArc p ζ u - r) / (p - r)) :=
      (((contDiff_circleArc p ζ).continuous.sub continuous_const).div_const _)
    change ContinuousAt (Complex.log ∘ fun u : ℝ => (circleArc p ζ u - r) / (p - r)) t
    exact (Complex.differentiableAt_log hs).continuousAt.comp
      (f := fun u : ℝ => (circleArc p ζ u - r) / (p - r)) hc.continuousAt

/-- Exponentiating the lift recovers the shifted circular path. -/
private theorem exp_circleLog {p ζ r : ℂ} (hζ : ζ ≠ p)
    (hr : r = p ∨ ‖ζ - p‖ < ‖r - p‖) (t : ℝ) :
    cexp (circleLog p ζ r t) = circleArc p ζ t - r := by
  rcases hr with rfl | hr
  · rw [circleLog, ite_eq_left rfl, Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr hζ)]
    simp only [circleArc, add_comm r, add_sub_cancel_right]
  · have hne : r ≠ p := fun h => by
      subst r
      simp only [sub_self, norm_zero, not_lt.mpr (norm_nonneg _)] at hr
    have hζr : ζ ≠ r := fun h => by rw [h] at hr; exact lt_irrefl _ hr
    have h₀ := div_ne_zero (sub_ne_zero.mpr hζr) (sub_ne_zero.mpr hne.symm)
    have h₁ := div_ne_zero (sub_ne_zero.mpr (circleArc_ne hζ (Or.inr hr) t))
      (sub_ne_zero.mpr hne.symm)
    rw [circleLog, ite_eq_right hne, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (sub_ne_zero.mpr hζr), Complex.exp_log h₀, Complex.exp_log h₁]
    field_simp [sub_ne_zero.mpr hζr, sub_ne_zero.mpr hne.symm]

/-- The lift starts at the principal logarithm. -/
private theorem circleLog_zero (p ζ r : ℂ) : circleLog p ζ r 0 = log (ζ - r) := by
  simp only [circleLog, ofReal_zero, mul_zero, add_zero, circleArc_zero, sub_add_cancel]
  split_ifs <;> rfl

/-- A forward circuit adds the logarithmic increment. -/
private theorem circleLog_one (p ζ r : ℂ) :
    circleLog p ζ r 1 = log (ζ - r) + circleLogJump p r := by
  simp only [circleLog, circleLogJump, ofReal_one, mul_one, circleArc_one, sub_add_cancel]
  split_ifs <;> simp only [add_zero]

/-- A backward circuit subtracts the logarithmic increment. -/
private theorem circleLog_neg_one (p ζ r : ℂ) :
    circleLog p ζ r (-1) = log (ζ - r) - circleLogJump p r := by
  simp only [circleLog, circleLogJump, ofReal_neg, ofReal_one, mul_neg, mul_one, circleArc_neg_one,
    sub_add_cancel]
  split_ifs <;> simp only [sub_eq_add_neg, neg_zero, add_zero]

/-- Logarithm lifted along the four Pochhammer arcs. -/
private def pochhammerLog (p₁ p₂ ζ r : ℂ) : ℝ → ℂ :=
  quarterJoin
    (fun t => circleLog p₂ ζ r (4 * t))
    (fun t => circleLogJump p₂ r + circleLog p₁ ζ r (4 * t - 1))
    (fun t => circleLogJump p₂ r + circleLogJump p₁ r + circleLog p₂ ζ r (-(4 * t - 2)))
    (fun t => circleLogJump p₁ r + circleLog p₁ ζ r (-(4 * t - 3)))

/-- The logarithm lifts agree continuously at arc junctions. -/
private theorem continuousOn_pochhammerLog {p₁ p₂ ζ r : ℂ}
    (hr₁ : r = p₁ ∨ ‖ζ - p₁‖ < ‖r - p₁‖) (hr₂ : r = p₂ ∨ ‖ζ - p₂‖ < ‖r - p₂‖) :
    ContinuousOn (pochhammerLog p₁ p₂ ζ r) (Icc 0 1) := by
  unfold pochhammerLog
  refine continuousOn_quarterJoin
    (((continuous_circleLog hr₂).comp (by fun_prop)).continuousOn)
    ((((continuous_circleLog hr₁).comp (by fun_prop)).const_add _).continuousOn)
    ((((continuous_circleLog hr₂).comp (by fun_prop)).const_add _).continuousOn)
    ((((continuous_circleLog hr₁).comp (by fun_prop)).const_add _).continuousOn) ?_ ?_ ?_
  · norm_num [circleLog_one, circleLog_zero]
    ring
  · norm_num [circleLog_one, circleLog_zero]
    ring
  · norm_num [circleLog_neg_one, circleLog_zero]
    ring

/-- Exponentiating the Pochhammer lift recovers the shifted path. -/
private theorem exp_pochhammerLog {p₁ p₂ ζ r : ℂ} (hζ₁ : ζ ≠ p₁) (hζ₂ : ζ ≠ p₂)
    (hr₁ : r = p₁ ∨ ‖ζ - p₁‖ < ‖r - p₁‖) (hr₂ : r = p₂ ∨ ‖ζ - p₂‖ < ‖r - p₂‖) (t : ℝ) :
    cexp (pochhammerLog p₁ p₂ ζ r t) = pochhammerLoop p₁ p₂ ζ t - r := by
  rw [pochhammerLoop_eq_quarterJoin]
  simp only [pochhammerLog, quarterJoin]
  split_ifs <;> simp [pochhammerArcs, Complex.exp_add, exp_circleLogJump,
    exp_circleLog hζ₁ hr₁, exp_circleLog hζ₂ hr₂]

/-- The Pochhammer lift starts at the principal logarithm. -/
private theorem pochhammerLog_zero (p₁ p₂ ζ r : ℂ) :
    pochhammerLog p₁ p₂ ζ r 0 = log (ζ - r) := by
  norm_num [pochhammerLog, quarterJoin, circleLog_zero]

/-- The four logarithmic increments cancel at the endpoint. -/
private theorem pochhammerLog_one (p₁ p₂ ζ r : ℂ) :
    pochhammerLog p₁ p₂ ζ r 1 = log (ζ - r) := by
  norm_num [pochhammerLog, quarterJoin, circleLog_neg_one]

end DLMF.Heun
