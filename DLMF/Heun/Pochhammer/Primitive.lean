module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The fundamental theorem along the continued contour

We integrate a continued derivative on each quarter of the Pochhammer loop and sum the changes
in its primitive. The resulting `continuedPathIntegral` vanishes when the primitive returns to
its starting value at the base point.
-/

noncomputable section

open Complex Set Filter MeasureTheory TauCeti
open scoped Real Topology Interval

namespace DLMF.Heun

/-- Evaluating the continued germs along their path gives a continuous function. -/
private theorem continuousOn_apply_of_isAnalyticContinuationAlong {γ : ℝ → ℂ} {F : ℝ → ℂ → ℂ} {S :
    Set ℝ}
    (h : IsAnalyticContinuationAlong F γ S) :
    ContinuousOn (fun t => F t (γ t)) S := by
  intro t ht
  have H := (h.analyticAt t ht).continuousAt.comp_continuousWithinAt (h.continuousOn t ht)
  exact H.congr_of_eventuallyEq_of_mem
    ((h.locallyEq t ht).mono fun u hu => hu.eq_of_nhds) ht

/-- Initial time of the indexed quarter of the loop. -/
private def arcStart (j : Fin 4) : ℝ := ((j : ℕ) / 4 : ℝ)

/-- Final time of the indexed quarter of the loop. -/
private def arcEnd (j : Fin 4) : ℝ := (((j : ℕ) + 1) / 4 : ℝ)

/-- The initial time of each arc precedes its final time. -/
private theorem arcStart_le_arcEnd (j : Fin 4) : arcStart j ≤ arcEnd j := by
  unfold arcStart arcEnd
  linarith

/-- Each arc parameter interval lies in the unit interval. -/
private theorem arc_mem_unitInterval {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (arcStart j) (arcEnd j)) :
    t ∈ Icc (0 : ℝ) 1 := by
  have hn : (j : ℕ) < 4 := j.isLt
  have hnr : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show (j : ℕ) ≤ 3 by omega)
  constructor
  · have hh : 0 ≤ arcStart j := by unfold arcStart; positivity
    exact hh.trans ht.1
  · have hh : arcEnd j ≤ 1 := by unfold arcEnd; linarith
    exact ht.2.trans hh

/-- Inside each quarter the loop has the derivative of the corresponding arc. -/
private theorem hasDerivAt_pochhammerLoop_interior {p₁ p₂ ζ : ℂ} {j : Fin 4} {t : ℝ}
    (ht : t ∈ Ioo (arcStart j) (arcEnd j)) :
    HasDerivAt (pochhammerLoop p₁ p₂ ζ) (deriv (pochhammerArcs p₁ p₂ ζ j) t) t := by
  have he : pochhammerLoop p₁ p₂ ζ =ᶠ[𝓝 t] pochhammerArcs p₁ p₂ ζ j :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun _ hu => eqOn_pochhammerArcs p₁ p₂ ζ j hu)
  exact (((contDiff_pochhammerArcs p₁ p₂ ζ j).differentiable (by simp)) t).hasDerivAt
    |>.congr_of_eventuallyEq he

/-- The continued integrand times the path derivative is integrable on each quarter. -/
private theorem intervalIntegrable_pochhammerArc {p₁ p₂ ζ : ℂ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (j : Fin 4) :
    IntervalIntegrable (fun t => f t * deriv (pochhammerLoop p₁ p₂ ζ) t)
      volume (arcStart j) (arcEnd j) := by
  have hc : ContinuousOn (fun t => f t * deriv (pochhammerArcs p₁ p₂ ζ j) t)
      (Icc (arcStart j) (arcEnd j)) :=
    (hf.mono (fun _ ht => arc_mem_unitInterval ht)).mul
      ((contDiff_pochhammerArcs p₁ p₂ ζ j).continuous_deriv (by simp)).continuousOn
  refine (hc.intervalIntegrable_of_Icc (arcStart_le_arcEnd j)).congr_uIoo ?_
  rw [uIoo_of_le (arcStart_le_arcEnd j)]
  exact fun _ ht => congrArg (fun z => f _ * z) (hasDerivAt_pochhammerLoop_interior ht).deriv.symm

/-- The integral of a continued derivative along one arc is the endpoint change of its primitive.
-/
private theorem integral_continued_derivative_pochhammerArc {p₁ p₂ ζ : ℂ} {F : ℝ → ℂ → ℂ}
    (h : IsAnalyticContinuationAlong F (pochhammerLoop p₁ p₂ ζ) (Icc 0 1)) (j : Fin 4) :
    let γ := pochhammerLoop p₁ p₂ ζ
    (∫ t in arcStart j..arcEnd j, deriv (F t) (γ t) * deriv γ t) =
      F (arcEnd j) (γ (arcEnd j)) - F (arcStart j) (γ (arcStart j)) := by
  dsimp only
  have hc := continuousOn_apply_of_isAnalyticContinuationAlong h
  have hdc := continuousOn_apply_of_isAnalyticContinuationAlong h.deriv
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (arcStart_le_arcEnd j)
    (hc.mono (fun _ ht => arc_mem_unitInterval ht)) (fun t ht => ?_)
    (intervalIntegrable_pochhammerArc hdc j)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    have hu := arc_mem_unitInterval (j := j) (t := arcStart j)
      ⟨le_rfl, arcStart_le_arcEnd j⟩
    have hv := arc_mem_unitInterval (j := j) (t := arcEnd j)
      ⟨arcStart_le_arcEnd j, le_rfl⟩
    exact ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩
  have hG := (h.analyticAt t ⟨ht'.1.le, ht'.2.le⟩).differentiableAt.hasDerivAt
  have hγ := hasDerivAt_pochhammerLoop_interior (p₁ := p₁) (p₂ := p₂) (ζ := ζ) ht
  rw [hγ.deriv]
  refine (hG.comp t hγ).congr_of_eventuallyEq ?_
  have hEq := h.locallyEq t ⟨ht'.1.le, ht'.2.le⟩
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht'.1 ht'.2)] at hEq
  exact hEq.mono fun u hu => hu.eq_of_nhds

/-- The four arc integrals telescope to the total change of the continued primitive. -/
private theorem integral_continued_derivative_pochhammer {p₁ p₂ ζ : ℂ} {F : ℝ → ℂ → ℂ}
    (h : IsAnalyticContinuationAlong F (pochhammerLoop p₁ p₂ ζ) (Icc 0 1)) :
    let γ := pochhammerLoop p₁ p₂ ζ
    (∫ t in (0 : ℝ)..1, deriv (F t) (γ t) * deriv γ t) = F 1 ζ - F 0 ζ := by
  dsimp only
  let γ := pochhammerLoop p₁ p₂ ζ
  let f (t : ℝ) := deriv (F t) (γ t) * deriv γ t
  let w (t : ℝ) := F t (γ t)
  have hi (j : Fin 4) : IntervalIntegrable f volume (arcStart j) (arcEnd j) :=
    intervalIntegrable_pochhammerArc (continuousOn_apply_of_isAnalyticContinuationAlong h.deriv) j
  have hp (j : Fin 4) : (∫ t in arcStart j..arcEnd j, f t) = w (arcEnd j) - w (arcStart j) :=
    integral_continued_derivative_pochhammerArc h j
  have h₀ : IntervalIntegrable f volume 0 (1 / 4) := by
    convert hi 0 using 1 <;> norm_num [arcStart, arcEnd]
  have h₁ : IntervalIntegrable f volume (1 / 4) (1 / 2) := by
    convert hi 1 using 1 <;> norm_num [arcStart, arcEnd]
  have h₂ : IntervalIntegrable f volume (1 / 2) (3 / 4) := by
    convert hi 2 using 1 <;> norm_num [arcStart, arcEnd]
  have h₃ : IntervalIntegrable f volume (3 / 4) 1 := by
    convert hi 3 using 1 <;> norm_num [arcStart, arcEnd]
  have H := intervalIntegral.integral_add_adjacent_intervals h₀ h₁
  have I := intervalIntegral.integral_add_adjacent_intervals (h₀.trans h₁) h₂
  have J := intervalIntegral.integral_add_adjacent_intervals ((h₀.trans h₁).trans h₂) h₃
  have P₀ : (∫ t in (0 : ℝ)..1 / 4, f t) = w (1 / 4) - w 0 := by
    convert hp 0 using 1 <;> norm_num [arcStart, arcEnd]
  have P₁ : (∫ t in (1 / 4 : ℝ)..1 / 2, f t) = w (1 / 2) - w (1 / 4) := by
    convert hp 1 using 1 <;> norm_num [arcStart, arcEnd]
  have P₂ : (∫ t in (1 / 2 : ℝ)..3 / 4, f t) = w (3 / 4) - w (1 / 2) := by
    convert hp 2 using 1 <;> norm_num [arcStart, arcEnd]
  have P₃ : (∫ t in (3 / 4 : ℝ)..1, f t) = w 1 - w (3 / 4) := by
    convert hp 3 using 1 <;> norm_num [arcStart, arcEnd]
  have hζ : w 1 - w 0 = F 1 ζ - F 0 ζ := by
    simp only [w, γ, pochhammerLoop_one, pochhammerLoop_zero]
  change (∫ t in (0 : ℝ)..1, f t) = _
  linear_combination -H - I - J + P₀ + P₁ + P₂ + P₃ + hζ

/-- Any continuation agreeing with the initial germ computes the continued path integral. -/
private theorem continuedPathIntegral_eq_integral {γ : ℝ → ℂ} {f : ℂ → ℂ} {F : ℝ → ℂ → ℂ}
    (hF : IsAnalyticContinuationAlong F γ (Icc 0 1)) (h₀ : F 0 =ᶠ[𝓝 (γ 0)] f) :
    continuedPathIntegral γ f = ∫ t in (0 : ℝ)..1, F t (γ t) * deriv γ t := by
  classical
  have h : ∃ G : ℝ → ℂ → ℂ, IsAnalyticContinuationAlong G γ (Icc 0 1) ∧
      G 0 =ᶠ[𝓝 (γ 0)] f := ⟨F, hF, h₀⟩
  rw [continuedPathIntegral_def, dite_eq_left h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [h.choose_spec.1.eq_of_eventuallyEq hF (convex_Icc 0 1).isPreconnected
    (by norm_num) ht (h.choose_spec.2.trans h₀.symm)]

/-- The integral of a derivative vanishes if its continued primitive has equal endpoint values. -/
private theorem continuedPathIntegral_eq_zero_of_closed_primitive {p₁ p₂ ζ c : ℂ}
    {f : ℂ → ℂ} {F W : ℝ → ℂ → ℂ}
    (hF : IsAnalyticContinuationAlong F (pochhammerLoop p₁ p₂ ζ) (Icc 0 1))
    (hW : IsAnalyticContinuationAlong W (pochhammerLoop p₁ p₂ ζ) (Icc 0 1))
    (h₀ : F 0 =ᶠ[𝓝 (pochhammerLoop p₁ p₂ ζ 0)] f) (hclose : W 1 ζ = W 0 ζ)
    (hc : c ≠ 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, let z := pochhammerLoop p₁ p₂ ζ t;
      deriv (W t) z = c * F t z) :
    continuedPathIntegral (pochhammerLoop p₁ p₂ ζ) f = 0 := by
  rw [continuedPathIntegral_eq_integral hF h₀]
  apply (mul_eq_zero.mp ?_).resolve_left hc
  rw [← intervalIntegral.integral_const_mul]
  have H := integral_continued_derivative_pochhammer hW
  rw [hclose, sub_self] at H
  refine Eq.trans (intervalIntegral.integral_congr fun t ht => ?_) H
  rw [uIcc_of_le zero_le_one] at ht
  rw [hd t ht, mul_assoc]

end DLMF.Heun
