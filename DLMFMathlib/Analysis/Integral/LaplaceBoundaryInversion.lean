/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Fourier.Inversion

/-!
# Laplace inversion on the line of absolute convergence

Olver, *Asymptotics and Special Functions*, Chapter 8, Theorem 11.1,
pp. 315–316. The inversion limit is symmetric and retains
jumps. The inner integral is the defining unilateral Laplace transform. The proof uses
TauCeti's Dini inversion and sinc-kernel formula for symmetric Fourier truncations.
-/

public noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace Complex

/-- An integrable even function with a finite right derivative at zero has a locally
integrable Dini quotient at zero. -/
private theorem intervalIntegrable_symmetric_difference_quotient {H : ℝ → ℂ}
    (hi : Integrable H) (heven : ∀ u, H (-u) = H u)
    {d : ℂ} (hd : HasDerivWithinAt H d (Ici 0) 0) :
    ∃ R : ℝ, 0 < R ∧ IntervalIntegrable (fun u : ℝ => (u : ℂ)⁻¹ • (H (0 - u) - H 0))
      volume (-R) R := by
  obtain ⟨r, hr, hbound⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.limsup_norm_slope_le (lt_add_one ‖d‖))
  refine ⟨r / 2, half_pos hr, (intervalIntegrable_const (c := ‖d‖ + 1)).mono_fun' ?_ ?_⟩
  · have hm := (hi.comp_sub_left (0 : ℝ)).aestronglyMeasurable.sub
      (aestronglyMeasurable_const (b := H 0))
    exact (by fun_prop : Measurable (fun u : ℝ => (u : ℂ)⁻¹)).aestronglyMeasurable.smul
      hm.restrict
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le (by linarith : -(r / 2) ≤ r / 2)] at hu
    have hu' : |u| < r := by
      rw [abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb := hbound ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hu',
      abs_nonneg u⟩
    have he : H |u| = H (0 - u) := by
      rw [zero_sub]
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h, heven]
      · rw [abs_of_neg h]
    have hb' : ‖|u| - 0‖⁻¹ * ‖H |u| - H 0‖ < ‖d‖ + 1 := hb
    simpa only [he, sub_zero, norm_inv, norm_smul, norm_real, Real.norm_eq_abs, abs_abs]
      using hb'.le

/-- Multiplication by the finite symmetric Fourier kernel preserves integrability. -/
private theorem integrable_sinc_mul_of_integrable {g : ℝ → ℂ} (hg : Integrable g) (T : ℝ) :
    Integrable (fun u : ℝ => (2 * T * Real.sinc (2 * Real.pi * T * u) : ℂ) • g u) := by
  refine (hg.norm.const_mul (2 * |T|)).mono' ?_ ?_
  · exact (by fun_prop : Continuous (fun u : ℝ =>
      (2 * T * Real.sinc (2 * Real.pi * T * u) : ℂ))).aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  · filter_upwards with u
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- Centering and averaging a function with its reflection preserve its truncated
Fourier inversion integral at the center. -/
private theorem intervalIntegral_fourierInv_symmetric (t : ℝ) {g H : ℝ → ℂ}
    (hg : Integrable g) (hH : Integrable H)
    (hHae : H =ᵐ[volume] fun u => (1 / 2 : ℂ) * (g (t - u) + g (t + u))) (T : ℝ) :
    (∫ y in -T..T, Real.fourierChar (y * t) • 𝓕 g y) = (∫ y in -T..T, 𝓕 H y) := by
  have ha := hg.intervalIntegral_fourierInv_fourier_eq_integral_sinc t T
  have hb := hH.intervalIntegral_fourierInv_fourier_eq_integral_sinc 0 T
  simp only [mul_zero, Circle.smul_def, Real.fourierChar_apply, ofReal_zero, zero_mul,
    exp_zero, one_smul, zero_sub] at hb
  rw [ha, hb]
  let K (u : ℝ) : ℂ := 2 * T * Real.sinc (2 * Real.pi * T * u)
  have heven (u : ℝ) : K (-u) = K u := by simp [K, mul_neg, Real.sinc_neg]
  have hleft := integrable_sinc_mul_of_integrable (hg.comp_sub_left t) T
  have hright := integrable_sinc_mul_of_integrable (hg.comp_add_left t) T
  have hsame : (∫ u, K u • g (t + u)) = ∫ u, K u • g (t - u) := by
    calc
      _ = ∫ u, K (-u) • g (t + -u) :=
        (integral_neg_eq_self (fun u : ℝ => K u • g (t + u)) volume).symm
      _ = _ := by simp only [heven, sub_eq_add_neg]
  calc
    _ = (1 / 2 : ℂ) * ((∫ u, K u • g (t - u)) + ∫ u, K u • g (t + u)) := by
      rw [hsame]
      ring
    _ = ∫ u, K u • ((1 / 2 : ℂ) * (g (t - u) + g (t + u))) := by
      rw [← integral_add hleft hright, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u => by simp only [smul_eq_mul]; ring)
    _ = ∫ u, K u • H (-u) := by
      rw [← integral_neg_eq_self (fun u : ℝ => K u • H (-u)) volume]
      apply integral_congr_ae
      filter_upwards [hHae] using fun u hu => by
        rw [heven, neg_neg, hu]

/-- The exponentially weighted zero extension is integrable on and to the right of
an absolute-convergence line. -/
private theorem integrable_weighted_zeroExtension {f : ℝ → ℂ} {c σ : ℝ} (hc : σ ≤ c)
    (hi : IntegrableOn (fun u => Real.exp (-σ * u) • f u) (Ioi 0)) :
    Integrable ((Ioi (0 : ℝ)).indicator (fun u => (Real.exp (-c * u) : ℂ) * f u)) := by
  refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (Real.exp ((σ - c) * u) : ℂ))
      (volume.restrict (Ioi 0)) := (by fun_prop : Continuous
        (fun u : ℝ => (Real.exp ((σ - c) * u) : ℂ))).aestronglyMeasurable
  refine Integrable.mono hi ?_ ?_
  · refine (hmeas.mul hi.aestronglyMeasurable).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.mul_apply, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [Complex.real_smul, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hu.le)) (norm_nonneg _)

/-- The exponentially weighted, centered average has a right derivative at the origin
when its value there is set to the midpoint of the two weighted traces. -/
private theorem exists_hasDerivWithinAt_laplaceSymmetricAverage {f : ℝ → ℂ} {c t : ℝ}
    (ht : 0 < t) {left right dleft dright : ℂ}
    (hl : HasDerivWithinAt (Function.update f t left) dleft (Iic t) t)
    (hr : HasDerivWithinAt (Function.update f t right) dright (Ici t) t) :
    let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun u => (Real.exp (-c * u) : ℂ) * f u)
    let V := (Real.exp (-c * t) : ℂ) * ((left + right) / 2)
    let H : ℝ → ℂ := Function.update (fun u => (1 / 2 : ℂ) * (g (t - u) + g (t + u))) 0 V
    ∃ d : ℂ, HasDerivWithinAt H d (Ici 0) 0 := by
  intro g V H
  have hH0 : H 0 = V := Function.update_self ..
  have hW : DifferentiableAt ℝ (fun u : ℝ => (Real.exp (-c * u) : ℂ)) t := by fun_prop
  have hleft := hW.hasDerivAt.hasDerivWithinAt.mul hl
  have hright := hW.hasDerivAt.hasDerivWithinAt.mul hr
  have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
  have hadd : HasDerivAt (fun u : ℝ => t + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hdleft := hleft.scomp_of_eq 0 hsub.hasDerivWithinAt (s := Ici 0)
    (fun u hu => sub_le_self _ hu) (by simp)
  have hdright := hright.scomp_of_eq 0 hadd.hasDerivWithinAt (s := Ici 0)
    (fun u hu => le_add_of_nonneg_right hu) (by simp)
  refine ⟨_, ((hdleft.add hdright).const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq_of_mem
    ?_ (mem_Ici.mpr le_rfl)⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu hut
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu
  · simp only [hH0, V, Pi.mul_apply, Pi.add_apply, Function.comp_apply,
      sub_zero, add_zero, Function.update_self]
    ring
  · have hleft_ne : t - u ≠ t := by linarith
    have hright_ne : t + u ≠ t := by linarith
    simp only [H, Function.update_of_ne hu.ne', Pi.mul_apply, Pi.add_apply, Function.comp_apply,
      Function.update_of_ne hleft_ne, Function.update_of_ne hright_ne,
      g, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hut)),
      indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < t + u))]

/-- Symmetric Fourier truncation of the weighted zero extension equals the corresponding
vertical unilateral Laplace integral after rescaling the frequency and undoing the weight. -/
private theorem intervalIntegral_fourierInv_eq_laplace_vertical (f : ℝ → ℂ) (c t T : ℝ) :
    let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun u => (Real.exp (-c * u) : ℂ) * f u)
    exp ((c : ℂ) * t) * (∫ y in -(T / (2 * Real.pi))..(T / (2 * Real.pi)),
      Real.fourierChar (y * t) • 𝓕 g y) =
    (2 * Real.pi : ℂ)⁻¹ * ∫ y in -T..T,
      exp (((c : ℂ) + I * y) * t) *
        (∫ u in Ioi (0 : ℝ), exp (-((c : ℂ) + I * y) * u) * f u) := by
  intro g
  let L (y : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), exp (-((c : ℂ) + I * y) * u) * f u
  let B (y : ℝ) : ℂ := exp (((c : ℂ) + I * y) * t) * L y
  have hfourier (y : ℝ) : 𝓕 g y = L (2 * Real.pi * y) := by
    rw [Real.fourier_eq']
    dsimp only [L]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : 0 < u
    · simp only [g, indicator_of_mem (mem_Ioi.mpr hu), smul_eq_mul, Real.inner_apply]
      rw [← mul_assoc, ofReal_exp, ← exp_add]
      congr 2
      push_cast
      ring
    · simp [g, hu]
  have hkernel (y : ℝ) :
      exp ((c : ℂ) * t) * (Real.fourierChar (y * t) • 𝓕 g y) = B (2 * Real.pi * y) := by
    rw [hfourier, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
    dsimp only [B]
    congr 2
    push_cast
    ring
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr (fun y _ => hkernel y)]
  rw [intervalIntegral.integral_comp_mul_left B hpi.ne', mul_neg,
    mul_div_cancel₀ _ hpi.ne']
  simp [Complex.real_smul, B, L]

/-- Symmetric Laplace inversion averages finite one-sided differentiable traces.
Olver, Chapter 8, Theorem 11.1, pp. 315–316. The contour may lie on the
absolute-convergence boundary. `Function.update` records each one-sided value
without forcing the original point value to equal either trace. -/
theorem tendsto_laplace_vertical_integral_of_one_sided_derivatives
    {f : ℝ → ℂ} {σ c t : ℝ} (ht : 0 < t) (hc : σ ≤ c)
    (hi : IntegrableOn (fun u => Real.exp (-σ * u) • f u) (Ioi 0))
    {left right dleft dright : ℂ}
    (hl : HasDerivWithinAt (Function.update f t left) dleft (Iic t) t)
    (hr : HasDerivWithinAt (Function.update f t right) dright (Ici t) t) :
    Tendsto (fun T : ℝ => (2 * Real.pi : ℂ)⁻¹ * ∫ y in -T..T,
      exp (((c : ℂ) + I * y) * t) *
        (∫ u in Ioi (0 : ℝ), exp (-((c : ℂ) + I * y) * u) * f u)) atTop
      (𝓝 ((left + right) / 2)) := by
  let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun u => (Real.exp (-c * u) : ℂ) * f u)
  have hg : Integrable g := integrable_weighted_zeroExtension hc hi
  -- Assign the midpoint at the center. The Fourier integral is unchanged at a singleton.
  let V := (Real.exp (-c * t) : ℂ) * ((left + right) / 2)
  let H : ℝ → ℂ := Function.update (fun u => (1 / 2 : ℂ) * (g (t - u) + g (t + u))) 0 V
  have hHae : H =ᵐ[volume] fun u => (1 / 2 : ℂ) * (g (t - u) + g (t + u)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    exact Function.update_of_ne hu _ _
  have hH : Integrable H := ((hg.comp_sub_left t).add (hg.comp_add_left t)).const_mul _
    |>.congr hHae.symm
  have hHeven (u : ℝ) : H (-u) = H u := by
    by_cases h : u = 0
    · simp [h]
    · simp only [H, Function.update_of_ne h, Function.update_of_ne (neg_ne_zero.mpr h)]
      rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have hH0 : H 0 = V := Function.update_self ..
  obtain ⟨d, hd⟩ : ∃ d : ℂ, HasDerivWithinAt H d (Ici 0) 0 :=
    exists_hasDerivWithinAt_laplaceSymmetricAverage (c := c) ht hl hr
  obtain ⟨R, hR, hquotient⟩ := intervalIntegrable_symmetric_difference_quotient hH hHeven hd
  have hF := hH.tendsto_intervalIntegral_fourierInv_fourier hR.ne' hquotient
  simp only [mul_zero, Circle.smul_def, Real.fourierChar_apply, ofReal_zero, zero_mul,
    exp_zero, one_smul, hH0] at hF
  have hF' := hF.congr (fun T => (intervalIntegral_fourierInv_symmetric t hg hH hHae T).symm)
  have hlim := (hF'.comp (tendsto_id.atTop_div_const Real.two_pi_pos)).const_mul
    (exp ((c : ℂ) * t))
  have hval : exp ((c : ℂ) * t) * V = (left + right) / 2 := by
    dsimp only [V]
    rw [ofReal_exp, ← mul_assoc, ← exp_add]
    have he : (c : ℂ) * t + ↑(-c * t) = 0 := by push_cast; ring
    rw [he, exp_zero, one_mul]
  rw [hval] at hlim
  exact hlim.congr (intervalIntegral_fourierInv_eq_laplace_vertical f c t)

end Complex
