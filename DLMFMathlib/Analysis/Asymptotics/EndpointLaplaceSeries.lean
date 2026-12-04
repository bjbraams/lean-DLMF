/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.LaplaceCoefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Endpoint Laplace expansions with complex amplitude exponent

Olver, *Asymptotics and Special Functions*, Chapter 3, Theorem 8.1,
pp. 85–87. The coefficients are the finite formal-power
coefficients rather than an unspecified inverse-substitution sequence.

The leading limit (Olver, Theorem 7.1) is proved by the rescaling `t = x^(-1/μ) s` of the
local integral and dominated convergence; the part away from the endpoint is exponentially
small by the phase gap. The differentiated phase equivalent is not needed for it.
-/

public noncomputable section

open Filter Set MeasureTheory Asymptotics Finset PowerSeries
open scoped Topology

namespace Asymptotics.EndpointLaplace

/-- The rescaled power `x^((lam - 1)/μ)` turns `t^(lam - 1)` at `t = x^(-1/μ) s` into
`s^(lam - 1)`, and `x t^μ = s^μ`. -/
theorem rescale_pow {μ x s r : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hs : 0 ≤ s) :
    x ^ (r / μ) * (x ^ (-1 / μ) * s) ^ r = s ^ r := by
  rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) hs, ← Real.rpow_mul hx.le, ← mul_assoc,
    ← Real.rpow_add hx]
  have : r / μ + -1 / μ * r = 0 := by field_simp; ring
  rw [this, Real.rpow_zero, one_mul]

/-- Rescaling the local endpoint integral by `t = x^(-1/μ) s`. -/
theorem integral_rescale {h : ℝ → ℂ} {δ μ lam x : ℝ} (hx : 0 < x) :
    ((x ^ (lam / μ) : ℝ) : ℂ) * ∫ t in Ioo 0 δ, h t =
      ∫ s, ((x ^ ((lam - 1) / μ) : ℝ) : ℂ) *
        (Ioo 0 (δ / x ^ (-1 / μ))).indicator (fun s => h (x ^ (-1 / μ) * s)) s := by
  set b := x ^ (-1 / μ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hx _
  rw [integral_const_mul]
  have h1 : (fun s => (Ioo 0 (δ / b)).indicator (fun s => h (b * s)) s) =
      fun s => (Ioo 0 δ).indicator h (b * s) := by
    ext s
    have hmem : b * s ∈ Ioo 0 δ ↔ s ∈ Ioo 0 (δ / b) := by
      rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hb0, mul_comm s b]
      exact and_congr_left' (mul_pos_iff_of_pos_left hb0)
    by_cases hs : s ∈ Ioo 0 (δ / b)
    · rw [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hmem.mp h))]
  rw [h1, Measure.integral_comp_mul_left (fun t => (Ioo 0 δ).indicator h t) b,
    integral_indicator measurableSet_Ioo, abs_of_pos (inv_pos.mpr hb0), Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [hb, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  congr 1
  ring

/-- The local endpoint Laplace integral, rescaled by `x^(lam/μ)`, tends to its Gamma-function
limit. Only one-sided power bounds and the leading equivalents of phase and amplitude are
used. -/
theorem tendsto_rpow_mul_integral_Ioo {p : ℝ → ℝ} {q : ℝ → ℂ} {μ lam P δ K : ℝ} {Q : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P) (hδ : 0 < δ)
    (hpc : ContinuousOn p (Ioo 0 δ)) (hqc : ContinuousOn q (Ioo 0 δ))
    (hplow : ∀ t ∈ Ioo 0 δ, P / 2 * t ^ μ ≤ p t)
    (hqup : ∀ t ∈ Ioo 0 δ, ‖q t‖ ≤ K * t ^ (lam - 1))
    (hphase : Tendsto (fun t => p t / t ^ μ) (𝓝[>] 0) (𝓝 P))
    (hamplitude : Tendsto (fun t => q t / (t ^ (lam - 1) : ℝ)) (𝓝[>] 0) (𝓝 Q)) :
    Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in Ioo 0 δ, Real.exp (-x * p t) • q t) atTop
        (𝓝 (Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  set b : ℝ → ℝ := fun x => x ^ (-1 / μ) with hbdef
  set G : ℝ → ℝ → ℂ := fun x s => ((x ^ ((lam - 1) / μ) : ℝ) : ℂ) *
    (Set.Ioo 0 (δ / b x)).indicator
      (fun s => Real.exp (-x * p (b x * s)) • q (b x * s)) s with hG
  set bound : ℝ → ℝ := (Set.Ioi 0).indicator
    fun s => K * (s ^ (lam - 1) * Real.exp (-(P / 2) * s ^ μ)) with hbound
  set L : ℝ → ℂ := (Set.Ioi 0).indicator
    fun s => (s ^ (lam - 1) * Real.exp (-P * s ^ μ)) • Q with hL
  have hK : 0 ≤ K := by
    obtain ⟨t, ht⟩ : (Set.Ioo (0 : ℝ) δ).Nonempty := Set.nonempty_Ioo.mpr hδ
    have h := (norm_nonneg _).trans (hqup t ht)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos ht.1 _)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [hbdef, neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hμ)
  have hbpos (x : ℝ) (hx : 0 < x) : 0 < b x := Real.rpow_pos_of_pos hx _
  have hmem {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo 0 (δ / b x)) : b x * s ∈ Set.Ioo 0 δ :=
    ⟨mul_pos (hbpos x hx) hs.1, by rw [mul_comm, ← lt_div_iff₀ (hbpos x hx)]; exact hs.2⟩
  have hxμ {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : x * (b x * s) ^ μ = s ^ μ := by
    have h := rescale_pow (r := μ) hμ hx hs
    rwa [div_self hμ.ne', Real.rpow_one] at h
  have hmeas : ∀ᶠ x in atTop, AEStronglyMeasurable (G x) volume := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hmaps : MapsTo (fun s => b x * s) (Set.Ioo 0 (δ / b x)) (Set.Ioo 0 δ) :=
      fun s hs => hmem hx hs
    have hc : ContinuousOn (fun s => Real.exp (-x * p (b x * s)) • q (b x * s))
        (Set.Ioo 0 (δ / b x)) := by
      have hlin : ContinuousOn (fun s : ℝ => b x * s) (Set.Ioo 0 (δ / b x)) :=
        (continuous_const.mul continuous_id).continuousOn
      exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hpc.comp hlin hmaps))).smul (hqc.comp hlin hmaps)
    exact aestronglyMeasurable_const.mul
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hc.aestronglyMeasurable measurableSet_Ioo))
  have hbd : ∀ᶠ x in atTop, ∀ᵐ s ∂volume, ‖G x s‖ ≤ bound s := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Set.Ioo 0 (δ / b x)
    · have ht := hmem hx hs
      simp only [hG, hbound]
      rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Set.Ioi 0 from hs.1),
        norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hpow := rescale_pow (r := lam - 1) hμ hx hs.1.le
      have hexp : Real.exp (-x * p (b x * s)) ≤ Real.exp (-(P / 2) * s ^ μ) := by
        refine Real.exp_le_exp.mpr ?_
        have := hplow _ ht
        rw [← hxμ hx hs.1.le]
        nlinarith
      calc x ^ ((lam - 1) / μ) * (Real.exp (-x * p (b x * s)) * ‖q (b x * s)‖)
          ≤ x ^ ((lam - 1) / μ) * (Real.exp (-(P / 2) * s ^ μ) * (K * (b x * s) ^ (lam - 1))) := by
            gcongr
            exact hqup _ ht
        _ = K * ((x ^ ((lam - 1) / μ) * (b x * s) ^ (lam - 1)) *
            Real.exp (-(P / 2) * s ^ μ)) := by ring
        _ = _ := by rw [hpow]
    · simp only [hG]
      rw [indicator_of_notMem hs, mul_zero, norm_zero]
      exact indicator_nonneg (fun s (hs : s ∈ Set.Ioi 0) => mul_nonneg hK
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)) s
  have hbi : Integrable bound := by
    rw [hbound]
    exact IntegrableOn.integrable_indicator ((integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith : -1 < lam - 1) hμ (half_pos hP)).const_mul K) measurableSet_Ioi
  have hlim : ∀ᵐ s ∂volume, Tendsto (fun x => G x s) atTop (𝓝 (L s)) := by
    refine Eventually.of_forall fun s => ?_
    rcases le_or_gt s 0 with hs | hs
    · have h0 : ∀ x, G x s = 0 := fun x => by
        simp only [hG]
        rw [indicator_of_notMem (fun h : s ∈ Set.Ioo 0 (δ / b x) => absurd h.1
          (not_lt.mpr hs)), mul_zero]
      simp only [h0, hL, indicator_of_notMem (fun h : s ∈ Set.Ioi 0 => absurd h (not_lt.mpr hs))]
      exact tendsto_const_nhds
    have hbs : Tendsto (fun x => b x * s) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using hb0.mul_const s,
        (eventually_gt_atTop 0).mono fun x hx => mul_pos (hbpos x hx) hs⟩
    have h1 := (hphase.comp hbs)
    have h2 := (hamplitude.comp hbs)
    have hF : Tendsto (fun x => ((Real.exp (-(s ^ μ * (p (b x * s) / (b x * s) ^ μ))) : ℝ) : ℂ) *
        (((s ^ (lam - 1) : ℝ) : ℂ) * (q (b x * s) / ((b x * s) ^ (lam - 1) : ℝ)))) atTop
        (𝓝 (((Real.exp (-(s ^ μ * P)) : ℝ) : ℂ) * (((s ^ (lam - 1) : ℝ) : ℂ) * Q))) := by
      refine Tendsto.mul ?_ (h2.const_mul _)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (h1.const_mul _).neg)
    rw [hL, indicator_of_mem (show s ∈ Set.Ioi 0 from hs), Complex.real_smul]
    refine (hF.congr' ?_).trans_eq (by push_cast; ring_nf)
    have hsmall : ∀ᶠ x in atTop, b x * s < δ :=
      (tendsto_nhdsWithin_iff.mp hbs).1.eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop 0, hsmall] with x hx hxs
    have hsI : s ∈ Set.Ioo 0 (δ / b x) :=
      ⟨hs, by rw [lt_div_iff₀ (hbpos x hx), mul_comm]; exact hxs⟩
    have hbs0 : 0 < b x * s := mul_pos (hbpos x hx) hs
    simp only [hG]
    rw [indicator_of_mem hsI, Complex.real_smul]
    have hpow : x ^ ((lam - 1) / μ) * (b x * s) ^ (lam - 1) = s ^ (lam - 1) :=
      rescale_pow hμ hx hs.le
    have hne1 : ((b x * s) ^ μ) ≠ 0 := (Real.rpow_pos_of_pos hbs0 _).ne'
    have hne2 : (((b x * s) ^ (lam - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hbs0 _).ne'
    have he : -(s ^ μ * (p (b x * s) / (b x * s) ^ μ)) = -x * p (b x * s) := by
      rw [← hxμ hx hs.le]; field_simp
    rw [he, ← hpow]
    push_cast
    field_simp
  have hT := tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hbi hlim
  have hval : ∫ s, L s = Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ) := by
    rw [hL, integral_indicator measurableSet_Ioi, integral_smul_const,
      integral_rpow_mul_exp_neg_mul_rpow hμ (by linarith) hP, sub_add_cancel, neg_div,
      Real.rpow_neg hP.le, Complex.real_smul]
    push_cast
    field_simp
  rw [← hval]
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (integral_rescale (δ := δ) (lam := lam)
    (h := fun t => Real.exp (-x * p t) • q t) hx).symm

end Asymptotics.EndpointLaplace

namespace Asymptotics

/-- A separated endpoint minimum with differentiable phase expansion gives the full Laplace
expansion, for arbitrary complex amplitude exponent of positive real part. Olver,
Chapter 3, Theorem 8.1. The real phase is normalized to vanish at the
endpoint; an arbitrary phase value is restored by multiplying by its exponential. -/
theorem hasAsymptoticExpansion_integral_exp_of_endpoint_series
    {S : Set ℝ} (hS : MeasurableSet S) (hpositive : S ⊆ Ioi 0)
    {p : ℝ → ℝ} {q : ℝ → ℂ} {μ δ x₀ : ℝ} {lam : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam.re) (hδ : 0 < δ) (hnear : Ioo 0 δ ⊆ S)
    (hp : AEStronglyMeasurable p (volume.restrict S))
    (hdiff : DifferentiableOn ℝ p (Ioo 0 δ))
    (hderiv : ContinuousOn (deriv p) (Ioo 0 δ))
    (hq : ContinuousOn q (Ioo 0 δ)) (P : ℝ⟦X⟧) (Q : ℂ⟦X⟧)
    (hP : 0 < constantCoeff P)
    (hphase : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ)) (fun n => coeff n P) p)
    (hphase' : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ - 1))
      (fun n => ((n : ℝ) + μ) * coeff n P) (deriv p))
    (hamplitude : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => (t : ℂ) ^ ((n : ℂ) + lam - 1)) (fun n => coeff n Q) q)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ S, ε ≤ t → η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) :
    HasAsymptoticExpansion atTop
      (fun n (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + lam) / μ))
      (fun n => Complex.Gamma (((n : ℂ) + lam) / μ) / μ *
        coeff n (Q * logarithmicPower (PowerSeries.map Complex.ofRealHom P)
          (Real.log (constantCoeff P)) (-((n : ℂ) + lam) / μ)))
      (fun x => ∫ t in S, Real.exp (-x * p t) • q t) := by
  sorry

open EndpointLaplace in
/-- The leading endpoint Laplace limit needs only differentiable equivalents, not a complete
asymptotic series. Olver, Chapter 3, Theorem 7.1, pp. 80–83. -/
theorem tendsto_rpow_mul_integral_exp_of_endpoint_equivalents
    {S : Set ℝ} (hS : MeasurableSet S) (hpositive : S ⊆ Ioi 0)
    {p : ℝ → ℝ} {q : ℝ → ℂ} {μ lam P δ x₀ : ℝ} {Q : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P) (hδ : 0 < δ)
    (hnear : Ioo 0 δ ⊆ S) (hp : AEStronglyMeasurable p (volume.restrict S))
    (hdiff : DifferentiableOn ℝ p (Ioo 0 δ))
    (hderiv : ContinuousOn (deriv p) (Ioo 0 δ)) (hq : ContinuousOn q (Ioo 0 δ))
    (hphase : Tendsto (fun t => p t / t ^ μ) (𝓝[>] 0) (𝓝 P))
    (hphase' : Tendsto (fun t => deriv p t / t ^ (μ - 1)) (𝓝[>] 0) (𝓝 (μ * P)))
    (hamplitude : Tendsto (fun t => q t / (t ^ (lam - 1) : ℝ)) (𝓝[>] 0) (𝓝 Q))
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ S, ε ≤ t → η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) :
    Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in S, Real.exp (-x * p t) • q t) atTop
        (𝓝 (Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  clear hderiv hphase'
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), P / 2 < p t / t ^ μ :=
    hphase.eventually (lt_mem_nhds (half_lt_self hP))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t / (t ^ (lam - 1) : ℝ)‖ < ‖Q‖ + 1 :=
    hamplitude.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev1.and hev2)
  set δ' := min δ₂ δ
  have hδ'0 : 0 < δ' := lt_min hδ₂ hδ
  have hA : Ioo 0 δ' ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_right _ _)
  have hA₂ (t : ℝ) (ht : t ∈ Ioo 0 δ') : t ∈ Ioo 0 δ₂ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hplow : ∀ t ∈ Ioo 0 δ', P / 2 * t ^ μ ≤ p t := fun t ht =>
    ((lt_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mp (hsub (hA₂ t ht)).1).le
  have hqup : ∀ t ∈ Ioo 0 δ', ‖q t‖ ≤ (‖Q‖ + 1) * t ^ (lam - 1) := by
    intro t ht
    have h := (hsub (hA₂ t ht)).2
    have hpos := Real.rpow_pos_of_pos ht.1 (lam - 1)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos] at h
    exact h.le
  have hnearlim := tendsto_rpow_mul_integral_Ioo hμ hlam hP hδ'0
    (hdiff.continuousOn.mono hA) (hq.mono hA) hplow hqup hphase hamplitude
  obtain ⟨η, hη, hηp⟩ := hgap δ' hδ'0
  have hfar_mem (t : ℝ) (ht : t ∈ S \ Ioo 0 δ') : η ≤ p t :=
    hηp t ht.1 (not_lt.mp fun h => ht.2 ⟨hpositive ht.1, h⟩)
  have hpnn (t : ℝ) (ht : t ∈ S) : 0 ≤ p t := by
    by_cases htA : t ∈ Ioo 0 δ'
    · exact le_trans (by have := Real.rpow_pos_of_pos htA.1 μ; positivity) (hplow t htA)
    · exact hη.le.trans (hfar_mem t ⟨ht, htA⟩)
  have hqm : AEStronglyMeasurable q (volume.restrict S) := by
    refine ((Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul x₀)).smul
      hi.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
    change Real.exp (x₀ * p t) • (Real.exp (-x₀ * p t) • q t) = q t
    rw [smul_smul, ← Real.exp_add]
    simp
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun t => Real.exp (-x * p t) • q t)
      (volume.restrict S) :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul (-x))).smul hqm
  set M := ∫ t in S, ‖Real.exp (-x₀ * p t) • q t‖
  have hfar : Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in S \ Ioo 0 δ', Real.exp (-x * p t) • q t) atTop (𝓝 0) := by
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (lam / μ) η hη).const_mul
      (M * Real.exp (x₀ * η)))
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (max x₀ 0)] with x hx
    have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
    have hbd : ‖∫ t in S \ Ioo 0 δ', Real.exp (-x * p t) • q t‖ ≤
        Real.exp (-(x - x₀) * η) * M := by
      calc _ ≤ ∫ t in S \ Ioo 0 δ', Real.exp (-(x - x₀) * η) * ‖Real.exp (-x₀ * p t) • q t‖ := by
            refine norm_integral_le_of_norm_le
              ((IntegrableOn.mono_set hi.norm sdiff_subset).const_mul _) ?_
            filter_upwards [ae_restrict_mem (hS.diff measurableSet_Ioo)] with t ht
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
            gcongr
            nlinarith [hfar_mem t ht]
        _ ≤ Real.exp (-(x - x₀) * η) * M := by
            rw [integral_const_mul]
            gcongr
            exact setIntegral_mono_set hi.norm (Eventually.of_forall fun t => norm_nonneg _)
              (Eventually.of_forall fun t (ht : t ∈ S \ Ioo 0 δ') => ht.1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    calc _ ≤ x ^ (lam / μ) * (Real.exp (-(x - x₀) * η) * M) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hx0 _)
      _ = M * Real.exp (x₀ * η) * (x ^ (lam / μ) * Real.exp (-η * x)) := by
          rw [show -(x - x₀) * η = x₀ * η + -η * x by ring, Real.exp_add]; ring
  have hsum := hnearlim.add hfar
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max x₀ 0)] with x hx
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hint : IntegrableOn (fun t => Real.exp (-x * p t) • q t) S := by
    refine Integrable.mono' hi.norm (hmeas x) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    nlinarith [hpnn t ht]
  rw [← mul_add, ← integral_inter_add_sdiff measurableSet_Ioo hint,
    inter_eq_right.mpr (hA.trans hnear)]


end Asymptotics
