/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Scorer.RealZeros

/-!
# The Scorer principal-value representation

The symmetric principal value of the Bessel kernel in DLMF 9.12.23 converges
at positive real arguments. Airy bounds control the endpoint singularity of
`K_{1/3}`, and the proof retains the actual symmetric cancellation at the pole.

## Main result

* `scorerGi_principalValue_converges`: convergence of the symmetric principal value
  at each positive real argument.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Airy
/-- `Ai` is bounded on `[0, ∞)`. -/
private theorem ScorerPrincipalValue.exists_norm_airyAi_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → ‖airyAi s‖ ≤ M := by
  obtain ⟨R, hR⟩ := (eventually_atTop.mp ((tendsto_order.1
    DLMF.Airy.Real.tendsto_airyAi_atTop.norm).2 1 (by norm_num)))
  have hc : ContinuousOn (fun s : ℝ => airyAi s) (Icc 0 R) :=
    Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s =>
      ((hasDerivAt_airyAi (s : ℂ)).comp_ofReal (z := s)).continuousAt)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun s hs => ?_⟩
  rcases le_or_gt s R with h | h
  · exact (hC s ⟨hs, h⟩).trans (le_max_left _ _)
  · rw [airyAi_ofReal_eq, Complex.norm_real]
    exact (hR s h.le).le.trans (le_max_right _ _)

/-- `K_{1/3}(t) = O(t^{-1/3})` on `(0, ∞)`, through `Ai(x) = π⁻¹ √(x/3) K_{1/3}(ζ)`. -/
private theorem ScorerPrincipalValue.exists_norm_besselK_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖DLMF.Bessel.besselK (1 / 3) (t : ℂ)‖ ≤ C * t ^ (-(1 / 3) : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := ScorerPrincipalValue.exists_norm_airyAi_le
  refine ⟨M * π * Real.sqrt 3 * (3 / 2 : ℝ) ^ (-(1 / 3) : ℝ), by positivity, fun t ht => ?_⟩
  set s : ℝ := (3 * t / 2) ^ (2 / 3 : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hζ : airyZeta s = t := by
    rw [airyZeta, hs, ← Real.rpow_mul (by positivity)]
    norm_num
  have hA := airyAi_eq_besselK hs0
  rw [hζ] at hA
  have hq : 0 < π⁻¹ * Real.sqrt (s / 3) := by positivity
  have hK : DLMF.Bessel.besselK (1 / 3) (t : ℂ) =
      airyAi s / ((π⁻¹ * Real.sqrt (s / 3) : ℝ) : ℂ) := by
    rw [hA, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hq.ne')]
  have hsq : Real.sqrt s = (3 / 2 : ℝ) ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_mul (by positivity), show 3 * t / 2 = 3 / 2 * t by ring,
      Real.mul_rpow (by norm_num) ht.le]
    norm_num
  rw [hK, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  rw [div_le_iff₀ hq]
  have h1 := hM s hs0.le
  have h3 : Real.sqrt (s / 3) = Real.sqrt s / Real.sqrt 3 := Real.sqrt_div' s (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := by positivity
  have e : M * π * Real.sqrt 3 * (3 / 2 : ℝ) ^ (-(1 / 3) : ℝ) * t ^ (-(1 / 3) : ℝ) *
      (π⁻¹ * Real.sqrt (s / 3)) = M := by
    rw [h3, hsq, Real.rpow_neg (by norm_num), Real.rpow_neg ht.le]
    have : (0:ℝ) < (3 / 2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have : (0:ℝ) < t ^ (1 / 3 : ℝ) := by positivity
    field_simp
  rw [e]; exact h1

/-- `t ↦ K_{1/3}(t)` is differentiable at every `t > 0`. -/
private theorem ScorerPrincipalValue.hasDerivAt_besselK {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => DLMF.Bessel.besselK (1 / 3) (s : ℂ))
      ((1 / 3 / (t : ℂ)) * DLMF.Bessel.besselK (1 / 3) t -
        DLMF.Bessel.besselK (1 / 3 + 1) t) t :=
  (DLMF.Bessel.hasDerivAt_besselK (1 / 3) (Complex.ofReal_mem_slitPlane.mpr ht)).comp_ofReal

/-- Convergence of the symmetric principal value in DLMF 9.12.23. -/
@[dlmf 9.12.E23]
theorem scorerGi_principalValue_converges {x : ℝ} (hx : 0 < x) :
    let f := fun t : ℝ => DLMF.Bessel.besselK (1 / 3) t /
      ((airyZeta x : ℂ) ^ 2 - (t : ℂ) ^ 2)
    HasPrincipalValueIoi f (airyZeta x) (principalValueIoi f (airyZeta x)) := by
  intro f
  set c := airyZeta x with hcdef
  have hc : 0 < c := airyZeta_pos hx
  set K : ℝ → ℂ := fun s => DLMF.Bessel.besselK (1 / 3) (s : ℂ) with hK
  have hKc : ContinuousOn K (Ioi 0) := fun t ht =>
    (ScorerPrincipalValue.hasDerivAt_besselK ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC0, hC⟩ := ScorerPrincipalValue.exists_norm_besselK_le
  set h : ℝ → ℂ := fun t => K t * (-((c : ℂ) + t)⁻¹) with hh
  have hfh : ∀ t : ℝ, 0 ≤ t → t ≠ c → f t = h t / (t - c) := by
    intro t ht htc
    have h1 : (t : ℂ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast htc)
    have h2 : (c : ℂ) + t ≠ 0 := by exact_mod_cast (by linarith : c + t ≠ 0)
    simp only [f, h, hK]
    rw [show (c : ℂ) ^ 2 - (t : ℂ) ^ 2 = -(((t : ℂ) - c) * ((c : ℂ) + t)) by ring]
    field_simp
  set b : ℝ := c + 1 with hb
  have hcb : c < b := by rw [hb]; linarith
  have hKi : IntegrableOn K (Icc 0 b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have hr : IntegrableOn (fun t : ℝ => C * t ^ (-(1 / 3) : ℝ)) (Ioc 0 b) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
        (r := (-(1 / 3) : ℝ)) (by norm_num)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp this).const_mul C
    refine hr.mono' ((hKc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t ht.1
  have hqc : ContinuousOn (fun t : ℝ => -((c : ℂ) + t)⁻¹) (Icc 0 b) := by
    intro t ht
    have : (c : ℂ) + t ≠ 0 := by exact_mod_cast (by linarith [ht.1] : c + t ≠ 0)
    exact ((continuous_const.add continuous_ofReal).continuousAt.inv₀ this).neg.continuousWithinAt
  have hhi : IntegrableOn h (Icc 0 b) := hKi.mul_continuousOn hqc isCompact_Icc
  have hhd : DifferentiableAt ℝ h c := by
    have : (c : ℂ) + c ≠ 0 := by exact_mod_cast (by linarith : c + c ≠ 0)
    exact (ScorerPrincipalValue.hasDerivAt_besselK hc).differentiableAt.mul
      (((differentiableAt_const _).add Complex.ofRealCLM.differentiableAt).inv this).neg
  have hsub0 := pv_integrableOn_sub_of_differentiableAt hhi hhd
  have hsub : IntegrableOn (fun t => f t - h c / (t - c)) (Icc 0 b) := by
    refine hsub0.congr_fun_ae ?_
    have : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), t ≠ c :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [this, ae_restrict_mem measurableSet_Icc] with t ht ht'
    simp only [hfh t ht'.1 ht]
  have htail : ∀ d : ℝ, c < d → IntegrableOn f (Ioi d) := by
    intro d hd
    have hd0 : 0 < d := hc.trans hd
    have hk : 0 < 1 - c ^ 2 / d ^ 2 := by
      have : c ^ 2 / d ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      linarith
    have hr : IntegrableOn (fun t : ℝ => C * d ^ (-(1 / 3) : ℝ) / (1 - c ^ 2 / d ^ 2) *
        t ^ (-2 : ℝ)) (Ioi d) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hd0).const_mul _
    have hfc : ContinuousOn f (Ioi d) := by
      intro t ht
      have ht0 : 0 < t := hd0.trans ht
      have hne : (c : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
        rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero]
        nlinarith [show c < t from hd.trans ht]
      exact ((ScorerPrincipalValue.hasDerivAt_besselK ht0).continuousAt.div
        (continuous_const.sub (continuous_ofReal.pow 2)).continuousAt hne).continuousWithinAt
    refine hr.mono' (hfc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : d < t := ht
    have ht0 : 0 < t := hd0.trans ht
    have hden : (1 - c ^ 2 / d ^ 2) * t ^ 2 ≤ t ^ 2 - c ^ 2 := by
      have : c ^ 2 / d ^ 2 * t ^ 2 ≥ c ^ 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : d ^ 2 ≤ t ^ 2 := by nlinarith
        nlinarith [sq_nonneg c]
      nlinarith
    have hpos : 0 < (1 - c ^ 2 / d ^ 2) * t ^ 2 := by positivity
    simp only [f]
    rw [norm_div, show (c : ℂ) ^ 2 - (t : ℂ) ^ 2 = ((c ^ 2 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith), Real.rpow_neg ht0.le,
      Real.rpow_two]
    have hKt : ‖DLMF.Bessel.besselK (1 / 3) (t : ℂ)‖ ≤ C * d ^ (-(1 / 3) : ℝ) :=
      (hC t ht0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hd0 ht.le (by norm_num)) hC0)
    rw [div_le_iff₀ (by nlinarith)]
    calc ‖DLMF.Bessel.besselK (1 / 3) (t : ℂ)‖ ≤ C * d ^ (-(1 / 3) : ℝ) := hKt
      _ = C * d ^ (-(1 / 3) : ℝ) / (1 - c ^ 2 / d ^ 2) * (t ^ 2)⁻¹ *
          ((1 - c ^ 2 / d ^ 2) * t ^ 2) := by
            have : (0:ℝ) < d ^ 2 - c ^ 2 := by nlinarith
            field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hI : ∀ d : ℝ, c < d → HasIntegralAtTop f d (∫ t in Ioi d, f t) := fun d hd =>
    intervalIntegral_tendsto_integral_Ioi d (htail d hd) tendsto_id
  have himp : ∀ d : ℝ, c < d → improperAtTop f d = ∫ t in Ioi d, f t := fun d hd =>
    (hI d hd).limUnder_eq
  have hP : HasPrincipalValueIoi f c ((∫ t in (0:ℝ)..b, (f t - h c / (t - c))) +
      h c * Real.log ((b - c) / (c - 0)) + ∫ t in Ioi b, f t) := by
    refine ⟨fun ε hε => ?_, ?_⟩
    · rw [himp _ (by linarith)]; exact hI _ (by linarith)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ t in (0:ℝ)..c - ε, f t) + improperAtTop f (c + ε) =
        ((∫ t in (0:ℝ)..c - ε, f t) + ∫ t in c + ε..b, f t) + ∫ t in Ioi b, f t := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hcb)] with ε hε
      have hd : c < c + ε := by linarith [hε.1]
      have hdb : c + ε ≤ b := by linarith [hε.2]
      have hfi : IntervalIntegrable f volume (c + ε) b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hdb).mpr
          ((htail _ hd).mono_set Ioc_subset_Ioi_self)
      have hloc : ∀ R, b ≤ R → IntervalIntegrable f volume b R := fun R hR =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          ((htail _ (by linarith)).mono_set Ioc_subset_Ioi_self)
      have h := pv_tendsto_intervalIntegral_atTop_of_le (hI b hcb) hfi hloc
      rw [himp _ hd, tendsto_nhds_unique
        (intervalIntegral_tendsto_integral_Ioi _ (htail _ hd) tendsto_id) h]
      ring
    exact ((pv_tendsto_of_integrableOn_sub (h c) hc hcb hsub).add_const _).congr'
      (EventuallyEq.symm hev)
  refine ⟨hP.1, ?_⟩
  rw [principalValueIoi, hP.2.limUnder_eq]
  exact hP.2

end DLMF.Airy

end
