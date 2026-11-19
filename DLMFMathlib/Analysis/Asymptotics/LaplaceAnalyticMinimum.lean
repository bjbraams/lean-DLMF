/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
import DLMFMathlib.Analysis.Asymptotics.LaplaceMinimum
import DLMFMathlib.Analysis.Asymptotics.LaplaceAbsoluteMajorants
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Full Laplace expansions at analytic minima

A local quadratic parameter and an analytic transformed amplitude yield a full Laplace
expansion, with the complement controlled by a positive phase gap. A nondegenerate
isolated real analytic minimum therefore gives one coefficient sequence valid throughout
every closed right-half-plane sector.

The amplitude may take values in any complex Banach space. Globally the phase need only
be measurable, separated from its minimum off every neighborhood, and admit one
exponentially weighted integrable amplitude. The proof combines real analytic inverse
coordinates, the finite Gaussian sector expansion, and exponential phase-gap estimates.
A specified chart exposes each coefficient as `Γ(n+1/2)` times the even Taylor
coefficient of its transformed amplitude.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped Topology
namespace Asymptotics
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- A local quadratic parameter with analytic transformed amplitude gives the full
Laplace expansion when the complementary phase has a positive gap. -/
theorem hasAsymptoticExpansion_integral_cexp_of_quadratic_chart
    {S : Set ℝ} (hS : MeasurableSet S) {phase : ℝ → ℝ} {q : ℝ → V}
    (hp : AEStronglyMeasurable phase (volume.restrict S))
    {g g' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ x ∈ Set.Icc (-r) r, HasDerivWithinAt g (g' x) (Set.Icc (-r) r) x)
    (hginj : Set.InjOn g (Set.Icc (-r) r)) (hsub : g '' Set.Icc (-r) r ⊆ S)
    (hphase : ∀ x ∈ Set.Icc (-r) r, phase (g x) = x ^ 2)
    {H : ℝ → V} {p : FormalMultilinearSeries ℝ ℝ V} (hH : HasFPowerSeriesAt H p 0)
    (hHcont : ContinuousOn H (Set.Icc (-r) r))
    (hamp : ∀ x ∈ Set.Icc (-r) r, H x = |g' x| • q (g x))
    {x₀ η : ℝ} (hη : 0 < η)
    (hgap : ∀ t ∈ S \ g '' Set.Icc (-r) r, η ≤ phase t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * phase t) • q t) S)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + 1 / 2)))
      (fun n => Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n))
      (fun z : ℂ => ∫ t in S, Complex.exp (-z * phase t) • q t) := by
  let U := g '' Set.Icc (-r) r
  let D := S \ U
  let T : ℂ → V := fun z => ∫ t in D, Complex.exp (-z * phase t) • q t
  have hUmeas : MeasurableSet U :=
    (isCompact_Icc.image_of_continuousOn (fun x hx => (hg x hx).continuousWithinAt)).measurableSet
  have hDmeas : MeasurableSet D := hS.diff hUmeas
  have hmin : ∀ t ∈ S, 0 ≤ phase t := by
    intro t ht
    by_cases htu : t ∈ U
    · obtain ⟨x, hx, rfl⟩ := htu
      rw [hphase x hx]
      exact sq_nonneg x
    · exact hη.le.trans (hgap t ⟨ht, htu⟩)
  have hlocal (z : ℂ) : (∫ t in U, Complex.exp (-z * phase t) • q t) =
      ∫ x in -r..r, Complex.exp (-z * (x : ℂ) ^ 2) • H x := by
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hg hginj,
      intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [hphase x hx, hamp x hx, Complex.ofReal_pow, smul_comm]
  have hsplit : ∀ᶠ z in sectorAtTop δ,
      (∫ t in S, Complex.exp (-z * phase t) • q t) =
        (∫ t in U, Complex.exp (-z * phase t) • q t) + T z := by
    refine eventually_sectorAtTop (R := max 1 (x₀ / δ)) fun z hn hs => ?_
    have hre : x₀ ≤ z.re := by
      have hx := (div_le_iff₀ hδ).mp ((le_max_right 1 (x₀ / δ)).trans hn)
      exact hx.trans (by simpa only [mul_comm] using hs)
    have hint := (integrableOn_and_norm_integral_cexp_le_of_phase_gap volume hp hre
      ((ae_restrict_mem hS).mono fun t ht => hmin t ht) hi).1
    have hS' : S = U ∪ D := (Set.union_sdiff_cancel hsub).symm
    rw [hS', setIntegral_union Set.disjoint_sdiff_right hDmeas
      (hint.mono_set hsub) (hint.mono_set Set.sdiff_subset)]
  have hTail (N : ℕ) : T =O[sectorAtTop δ]
      (fun z : ℂ => z ^ (-((N : ℂ) + 1 / 2))) := by
    let s : ℝ := (N : ℝ) + 1 / 2
    have hlim := tendsto_norm_rpow_smul_integral_cexp_of_phase_gap volume
      (hp.mono_set Set.sdiff_subset) hη hδ
      ((ae_restrict_mem hDmeas).mono fun t ht => hgap t ht)
      (hi.mono_set Set.sdiff_subset) (s := s)
    have hlim' : Tendsto (fun z : ℂ => z ^ (s : ℂ) • T z)
        (sectorAtTop δ) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (tendsto_zero_iff_norm_tendsto_zero.mp hlim).congr
      intro z
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) s)]
      rw [Complex.norm_cpow_real]
    have hsmall := ((isLittleO_one_iff ℂ).mpr hlim').isBigO
    have h := (isBigO_refl (fun z : ℂ => z ^ (-(s : ℂ))) (sectorAtTop δ)).smul hsmall
    refine h.congr' ?_ ?_
    · filter_upwards [(tendsto_norm_sectorAtTop δ).eventually (eventually_gt_atTop 0)] with z hz
      rw [smul_smul, ← Complex.cpow_add _ _ (norm_pos_iff.mp hz), neg_add_cancel,
        Complex.cpow_zero, one_smul]
    · exact Eventually.of_forall fun z => by
        dsimp only [s]
        simp only [smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hGauss := hasAsymptoticExpansion_integral_cexp_neg_mul_sq hH hr hδ hHcont
  intro N
  refine ((hGauss N).add (hTail N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsplit] with z hz
  rw [hz, hlocal]
  module

/-- A specified analytic quadratic chart determines all coefficients of the sectorial
Laplace expansion from the even Taylor coefficients of its transformed amplitude. -/
theorem hasAsymptoticExpansion_integral_cexp_of_analytic_quadratic_chart
    {S : Set ℝ} (hS : MeasurableSet S) {phase : ℝ → ℝ} {q : ℝ → V} {t : ℝ}
    (hp : AEStronglyMeasurable phase (volume.restrict S))
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = t) (hgd : 0 < deriv g 0)
    (hgunit : ∀ᶠ x in 𝓝 (0 : ℝ), phase (g x) - phase t = x ^ 2)
    {p : FormalMultilinearSeries ℝ ℝ V}
    (hH : HasFPowerSeriesAt (fun x => deriv g x • q (g x)) p 0) (hinter : S ∈ 𝓝 t)
    (hgap : ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ S, ρ ≤ |x - t| → η ≤ phase x - phase t)
    {x₀ : ℝ} (hi : IntegrableOn (fun x =>
      Real.exp (-x₀ * (phase x - phase t)) • q x) S) :
    ∀ δ : ℝ, 0 < δ → HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℂ)))
      (fun n => Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n))
      (fun z : ℂ => z ^ (1 / 2 : ℂ) •
        ∫ x in S, Complex.exp (-z * (phase x - phase t)) • q x) := by
  let H : ℝ → V := fun x => deriv g x • q (g x)
  let hstrict := hg.hasStrictDerivAt.hasStrictFDerivAt_equiv hgd.ne'
  let e := hstrict.toOpenPartialHomeomorph g
  have hecoe : (e : ℝ → ℝ) = g := hstrict.toOpenPartialHomeomorph_coe
  have hesource : e.source ∈ 𝓝 (0 : ℝ) :=
    e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
  have hdpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv g x :=
    hg.deriv.continuousAt.tendsto.eventually (Ioi_mem_nhds hgd)
  have hgt : Tendsto g (𝓝 0) (𝓝 t) := hg0 ▸ hg.continuousAt.tendsto
  have hgood : ∀ᶠ x in 𝓝 (0 : ℝ), AnalyticAt ℝ g x ∧ ContinuousAt H x ∧
      phase (g x) - phase t = x ^ 2 ∧ 0 < deriv g x ∧ g x ∈ S ∧ x ∈ e.source := by
    filter_upwards [hg.eventually_analyticAt, hH.analyticAt.eventually_continuousAt,
      hgunit, hdpos, hgt.eventually hinter, hesource] with x hga hHa hph hdp hSx hex
    exact ⟨hga, hHa, hph, hdp, hSx, hex⟩
  obtain ⟨ε, hε, hεgood⟩ := Metric.eventually_nhds_iff.mp hgood
  let r := ε / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsmall (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : AnalyticAt ℝ g x ∧ ContinuousAt H x ∧
      phase (g x) - phase t = x ^ 2 ∧ 0 < deriv g x ∧ g x ∈ S ∧ x ∈ e.source := by
    apply hεgood
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (by dsimp only [r]; linarith)
  have hginj : Set.InjOn g (Set.Icc (-r) r) := by
    intro x hx y hy hxy
    apply e.injOn (hsmall x hx).2.2.2.2.2 (hsmall y hy).2.2.2.2.2
    simpa only [hecoe] using hxy
  have hsub : g '' Set.Icc (-r) r ⊆ S := by
    rintro x ⟨u, hu, rfl⟩
    exact (hsmall u hu).2.2.2.2.1
  have hU : g '' Set.Icc (-r) r ∈ 𝓝 t := by
    have he : map g (𝓝 0) = 𝓝 t := by simpa only [hg0] using hg.hasStrictDerivAt.map_nhds_eq hgd.ne'
    rw [← he]
    exact image_mem_map (Icc_mem_nhds (by linarith : -r < 0) hr)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨η, hη, hηgap⟩ := hgap ρ hρ
  have htail : ∀ x ∈ S \ g '' Set.Icc (-r) r, η ≤ phase x - phase t := by
    intro x hx
    apply hηgap x hx.1
    by_contra hnot
    apply hx.2
    apply hρU
    simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hnot
  intro δ hδ
  have h := hasAsymptoticExpansion_integral_cexp_of_quadratic_chart hS
    (hp.sub (aestronglyMeasurable_const (b := phase t))) hr
    (fun x hx => (hsmall x hx).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
    hginj hsub (fun x hx => (hsmall x hx).2.2.1) hH
    (fun x hx => (hsmall x hx).2.1.continuousWithinAt)
    (fun x hx => by rw [abs_of_pos (hsmall x hx).2.2.2.1]) hη htail hi hδ
  have hnormalized := h.mul_left (fun z : ℂ => z ^ (1 / 2 : ℂ))
  simp only [Pi.sub_apply, Complex.ofReal_sub] at hnormalized
  apply hnormalized.congr_scale
  intro n
  filter_upwards [(tendsto_norm_sectorAtTop δ).eventually (eventually_gt_atTop 0)] with z hz
  rw [← Complex.cpow_add _ _ (norm_pos_iff.mp hz)]
  congr 1
  ring

/-- A nondegenerate isolated analytic minimum has a full sectorial Laplace expansion.
The amplitude may take values in any complex Banach space. Only one exponentially
weighted integral and positive phase gaps away from the minimum are required globally. -/
theorem exists_hasAsymptoticExpansion_integral_cexp_of_analytic_minimum
    {S : Set ℝ} (hS : MeasurableSet S) {phase : ℝ → ℝ} {q : ℝ → V} {t : ℝ}
    (hp : AEStronglyMeasurable phase (volume.restrict S))
    (hphase : AnalyticAt ℝ phase t) (hfirst : deriv phase t = 0)
    (hsecond : 0 < iteratedDeriv 2 phase t) (hq : AnalyticAt ℝ q t) (hinter : S ∈ 𝓝 t)
    (hgap : ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ S, ρ ≤ |x - t| → η ≤ phase x - phase t)
    {x₀ : ℝ} (hi : IntegrableOn (fun x =>
      Real.exp (-x₀ * (phase x - phase t)) • q x) S) :
    ∃ a : ℕ → V, ∀ δ : ℝ, 0 < δ → HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℂ))) a
      (fun z : ℂ => z ^ (1 / 2 : ℂ) •
        ∫ x in S, Complex.exp (-z * (phase x - phase t)) • q x) := by
  obtain ⟨e, _, he, he0, hed, hephase⟩ := Real.exists_analytic_quadratic_chart
    hphase hfirst hsecond
  obtain ⟨p, hpH⟩ := he.deriv.smul (hq.comp_of_eq he he0)
  refine ⟨fun n => Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n), ?_⟩
  apply hasAsymptoticExpansion_integral_cexp_of_analytic_quadratic_chart hS hp he he0
    (by rw [hed.deriv]; positivity) hephase hpH hinter hgap hi

end Asymptotics
