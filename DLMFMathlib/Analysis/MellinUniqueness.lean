/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import DLMFMathlib.Analysis.Fourier.L1Uniqueness
import Mathlib.Analysis.MellinInversion

/-!
# Almost-everywhere uniqueness from one Mellin line

Andrews, Askey and Roy, *Special Functions*, Lemma 10.12.4. Only the positive
half-line is determined by a Mellin transform.
-/

public section

namespace MeasureTheory

open Set Complex Real in
/-- An absolutely Mellin-integrable function with zero transform on one whole vertical
line vanishes almost everywhere on the positive ray. Andrews–Askey–Roy,
*Special Functions*, Lemma 10.12.4. -/
theorem ae_eq_zero_of_mellin_vertical_eq_zero {f : ℝ → ℂ} {σ : ℝ}
    (hf : MellinConvergent f (σ : ℂ))
    (hzero : ∀ t : ℝ, mellin f ((σ : ℂ) + t * Complex.I) = 0) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), f x = 0 := by
  have hd : ∀ x ∈ univ, HasDerivWithinAt (rexp ∘ Neg.neg) (-rexp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (rexp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have himg : rexp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have hinj : univ.InjOn (rexp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  set h : ℝ → ℂ := fun x => x ^ (σ - 1) • f x
  have hmc : IntegrableOn h (Ioi 0) := by
    refine (integrableOn_congr_fun (fun x (hx : x ∈ Ioi 0) => ?_) measurableSet_Ioi).1 hf
    simp only [h, Complex.real_smul, Complex.ofReal_cpow (le_of_lt hx), smul_eq_mul]
    push_cast
    rfl
  set g : ℝ → ℂ := fun u => Real.exp (-σ * u) • f (Real.exp (-u))
  have hkey : ∀ u : ℝ, |-rexp (-u)| • h ((rexp ∘ Neg.neg) u) = g u := by
    intro u
    simp only [h, g, Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos _), smul_smul]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    ring_nf
  have hg : Integrable g := by
    have hf' := hmc
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hd hinj] at hf'
    have h1 := integrableOn_univ.1 hf'
    rwa [show (fun x => |-rexp (-x)| • h ((rexp ∘ Neg.neg) x)) = g from funext hkey] at h1
  have hFg : FourierTransform.fourier g = 0 := by
    funext ξ
    have h := hzero (2 * π * ξ)
    rw [mellin_eq_fourier] at h
    simpa [g, mul_div_cancel_left₀ _ (show 2 * π ≠ 0 by simp [Real.pi_ne_zero])] using h
  have hg0 := hg.ae_eq_zero_of_fourier_eq_zero hFg
  have hint : ∫ x in Ioi (0 : ℝ), ‖h x‖ = 0 := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj]
    simp only [Measure.restrict_univ]
    refine (integral_congr_ae (hg0.mono fun u hu => ?_)).trans (integral_zero ℝ ℝ)
    have hk := hkey u
    rw [hu] at hk
    rw [abs_neg, abs_of_pos (Real.exp_pos _)] at hk ⊢
    rw [smul_eq_mul, ← norm_smul_of_nonneg (Real.exp_pos _).le, hk, Pi.zero_apply, norm_zero]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => ‖h x‖ :=
    ae_of_all _ fun _ => norm_nonneg _
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hmc.norm).1 hint
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
  have hx' : ‖h x‖ = 0 := hx
  simp only [h, norm_smul, mul_eq_zero, norm_eq_zero] at hx'
  exact hx'.resolve_left (Real.rpow_pos_of_pos hxpos _).ne'

end MeasureTheory
