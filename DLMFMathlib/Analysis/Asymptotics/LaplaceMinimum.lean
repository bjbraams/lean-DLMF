/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Asymptotics.Defs
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.LaplaceAbsoluteMajorants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DLMFMathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Laplace asymptotics at finitely many separated quadratic minima

Olver, *Asymptotics and Special Functions*, Chapter 3, §7.1, p. 80,
synopsis O-3.06. Only local quadratic equivalents and amplitude continuity are
required near the minima; the remaining domain may be unbounded and improper.
A complex-sector phase-gap estimate makes every outer contribution smaller than every
real power of the argument norm, for arbitrary measures and complex normed targets.
Square-root rescaling and dominated convergence give the local Gaussian leading term
throughout a closed right-half-plane sector. Positive real factors of principal powers
use `TauCeti.ofReal_mul_cpow` from `TauCeti.Analysis.SpecialFunctions.Pow.Complex`.
The finite-minima sector theorem permits an empty index type and arbitrary complex Banach
amplitudes; its positive-real restriction gives the square-root-normalized real theorem.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace Asymptotics

open Complex in
/-- A positive a.e. phase gap makes a complex Laplace integral negligible after multiplication
by every real power of the argument norm, uniformly in a closed right-half-plane sector.
The measure and complex normed target are arbitrary, and completeness is unnecessary. -/
theorem tendsto_norm_rpow_smul_integral_cexp_of_phase_gap {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ν : Measure A) {S : Set A} {p : A → ℝ} {q : A → E} {x₀ η δ s : ℝ}
    (hp : AEStronglyMeasurable p (ν.restrict S)) (hη : 0 < η) (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂ν.restrict S, η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S ν) :
    Tendsto (fun z : ℂ => ‖z‖ ^ s • ∫ t in S, exp (-z * p t) • q t ∂ν)
      (sectorAtTop δ) (𝓝 0) := by
  let C : ℝ := ∫ t in S, Real.exp (-x₀ * p t) * ‖q t‖ ∂ν
  have hC : 0 ≤ C := integral_nonneg (fun t =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s
    (δ * η) (mul_pos hδ hη)).comp (tendsto_norm_sectorAtTop δ)).const_mul
      (C * Real.exp (x₀ * η))
  rw [mul_zero] at hlim
  dsimp only [Function.comp_def] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  refine eventually_sectorAtTop (R := x₀ / δ) fun z hn hs => ?_
  have hx : x₀ ≤ z.re := (by
    have h := (div_le_iff₀ hδ).mp hn
    nlinarith [h] : x₀ ≤ δ * ‖z‖).trans hs
  have hb := (integrableOn_and_norm_integral_cexp_le_of_phase_gap ν hp hx hgap hi).2
  have he : Real.exp (-(z.re - x₀) * η) ≤
      Real.exp (x₀ * η) * Real.exp (-(δ * η) * ‖z‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hs hη.le
    nlinarith [hmul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
  calc
    _ ≤ ‖z‖ ^ s * (Real.exp (-(z.re - x₀) * η) * C) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ‖z‖ ^ s * ((Real.exp (x₀ * η) * Real.exp (-(δ * η) * ‖z‖)) * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hC)
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

section QuadraticMinimum

open Complex

/-- Quadratic phase equivalents remain valid after the positive square-root rescaling. -/
theorem tendsto_rescaled_quadratic_phase {A : Type*} {l : Filter A} {r : A → ℝ}
    {p : ℝ → ℝ} {a level c v : ℝ} (hr : Tendsto r l atTop) (hv : v ≠ 0)
    (hp : Tendsto (fun u : ℝ => (p u - level) / (u - a) ^ 2)
      (𝓝[≠] a) (𝓝 c)) :
    Tendsto (fun z => r z * (p (a + v / Real.sqrt (r z)) - level)) l
      (𝓝 (c * v ^ 2)) := by
  have hs := Real.tendsto_sqrt_atTop.comp hr
  have hd : Tendsto (fun z => v / Real.sqrt (r z)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hu : Tendsto (fun z => a + v / Real.sqrt (r z)) l (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [Function.comp_def] using tendsto_const_nhds.add hd
    · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
      simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
      exact div_ne_zero hv (Real.sqrt_pos.mpr hz).ne'
  have h := (hp.comp hu).mul_const (v ^ 2)
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
  have hs0 := (Real.sqrt_pos.mpr hz).ne'
  dsimp only [Function.comp_def]
  rw [add_sub_cancel_left, div_pow, Real.sq_sqrt hz.le]
  field_simp

/-- The local quadratic model controls the complex Laplace integrand after rescaling. -/
theorem tendsto_cexp_smul_sub_gaussian_of_quadratic_phase {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ → ℝ} {q : ℝ → E} {a level c v δ : ℝ}
    (hp : Tendsto (fun u : ℝ => (p u - level) / (u - a) ^ 2)
      (𝓝[≠] a) (𝓝 c)) (hc : 0 < c) (hv : v ≠ 0)
    (hq : ContinuousAt q a) (hδ : 0 < δ) :
    Tendsto (fun z : ℂ =>
      exp (-z * (p (a + v / Real.sqrt ‖z‖) - level)) •
          q (a + v / Real.sqrt ‖z‖) -
        exp (-(z / (‖z‖ : ℂ)) * ((c * v ^ 2 : ℝ) : ℂ)) • q a)
      (sectorAtTop δ) (𝓝 0) := by
  let R (z : ℂ) := ‖z‖ * (p (a + v / Real.sqrt ‖z‖) - level)
  let b (z : ℂ) := z / (‖z‖ : ℂ)
  have hR : Tendsto R (sectorAtTop δ) (𝓝 (c * v ^ 2)) :=
    tendsto_rescaled_quadratic_phase (tendsto_norm_sectorAtTop δ) hv hp
  have hRdiff : Tendsto (fun z => R z - c * v ^ 2) (sectorAtTop δ) (𝓝 0) := by
    have h := hR.sub_const (c * v ^ 2)
    rw [sub_self] at h
    exact h
  have hu : Tendsto (fun z : ℂ => a + v / Real.sqrt ‖z‖) (sectorAtTop δ) (𝓝 a) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_norm_sectorAtTop δ)))
  have hqdiff : Tendsto (fun z : ℂ => q (a + v / Real.sqrt ‖z‖) - q a)
      (sectorAtTop δ) (𝓝 0) := by
    simpa [Function.comp_def] using (hq.tendsto.comp hu).sub_const (q a)
  have hphase (z : ℂ) (hz : 0 < ‖z‖) :
      -z * (p (a + v / Real.sqrt ‖z‖) - level) = -b z * R z := by
    dsimp only [b, R]
    simp only [ofReal_mul, ofReal_sub]
    field_simp [ofReal_ne_zero.mpr hz.ne']
  have he : Tendsto (fun z => exp (-b z * R z) - exp (-b z * ((c * v ^ 2 : ℝ) : ℂ)))
      (sectorAtTop δ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hRdiff)
    filter_upwards [hR.eventually (eventually_gt_nhds (mul_pos hc (sq_pos_of_ne_zero hv))),
      (eventually_sectorAtTop (p := fun z => 1 ≤ ‖z‖ ∧ δ * ‖z‖ ≤ z.re)
        (R := 1) (fun z hn hs => ⟨hn, hs⟩))] with z hRpos hz
    have hn : 0 < ‖z‖ := by linarith [hz.1]
    have hb : 0 ≤ (b z).re := by
      dsimp only [b]
      rw [div_ofReal_re]
      exact div_nonneg ((mul_nonneg hδ.le (norm_nonneg z)).trans hz.2) hn.le
    have hbn : ‖b z‖ = 1 := by
      dsimp only [b]
      rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hn.ne']
    have he := norm_exp_sub_exp_le (-b z * R z) (-b z * ((c * v ^ 2 : ℝ) : ℂ))
    have hmax : max (-b z * (R z : ℂ)).re (-b z * (c * v ^ 2 : ℝ)).re ≤ 0 := by
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact max_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hRpos.le)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (mul_nonneg hc.le (sq_nonneg v)))
    calc
      _ ≤ ‖-b z * (R z : ℂ) - -b z * (c * v ^ 2 : ℝ)‖ := by
        exact he.trans (mul_le_of_le_one_right (norm_nonneg _)
          ((Real.exp_le_exp.mpr hmax).trans_eq Real.exp_zero))
      _ = ‖R z - c * v ^ 2‖ := by
        rw [← mul_sub, norm_mul, norm_neg, hbn, one_mul, ← ofReal_sub, norm_real]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsum := (tendsto_zero_iff_norm_tendsto_zero.mp hqdiff).add
    ((tendsto_zero_iff_norm_tendsto_zero.mp he).mul_const ‖q a‖)
  rw [zero_mul, add_zero] at hsum
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hsum
  filter_upwards [hR.eventually (eventually_gt_nhds (mul_pos hc (sq_pos_of_ne_zero hv))),
    (eventually_sectorAtTop (p := fun z => 1 ≤ ‖z‖ ∧ δ * ‖z‖ ≤ z.re)
        (R := 1) (fun z hn hs => ⟨hn, hs⟩))] with z hRpos hz
  have hn : 0 < ‖z‖ := by linarith [hz.1]
  have hb : 0 ≤ (b z).re := by
    dsimp only [b]
    rw [div_ofReal_re]
    exact div_nonneg ((mul_nonneg hδ.le (norm_nonneg z)).trans hz.2) hn.le
  have hnorm : ‖exp (-b z * R z)‖ ≤ 1 := by
    rw [norm_exp, ← Real.exp_zero, Real.exp_le_exp]
    simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hRpos.le
  rw [hphase z hn]
  calc
    _ = ‖exp (-b z * R z) • (q (a + v / Real.sqrt ‖z‖) - q a) +
        (exp (-b z * R z) - exp (-b z * ((c * v ^ 2 : ℝ) : ℂ))) • q a‖ := by
      congr 1
      module
    _ ≤ ‖exp (-b z * R z)‖ * ‖q (a + v / Real.sqrt ‖z‖) - q a‖ +
        ‖exp (-b z * R z) - exp (-b z * ((c * v ^ 2 : ℝ) : ℂ))‖ * ‖q a‖ := by
      simpa only [norm_smul] using norm_add_le
        (exp (-b z * R z) • (q (a + v / Real.sqrt ‖z‖) - q a))
        ((exp (-b z * R z) - exp (-b z * ((c * v ^ 2 : ℝ) : ℂ))) • q a)
    _ ≤ _ := by
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hnorm)

/-- Rescaled local Laplace integrals approach their Gaussian models in a complex sector. -/
theorem tendsto_integral_sub_gaussian_of_quadratic_minimum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ → ℝ} {q : ℝ → E} {a level c d r M δ : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hc : 0 < c) (hδ : 0 < δ)
    (hp : AEStronglyMeasurable p (volume.restrict (Ioo (a-r) (a+r))))
    (hqm : AEStronglyMeasurable q (volume.restrict (Ioo (a-r) (a+r))))
    (hphase : Tendsto (fun u : ℝ => (p u - level) / (u - a) ^ 2)
      (𝓝[≠] a) (𝓝 c)) (hq : ContinuousAt q a)
    (hbound : ∀ u ∈ Ioo (a-r) (a+r), u ≠ a → d * (u-a)^2 ≤ p u-level)
    (hqb : ∀ u ∈ Ioo (a-r) (a+r), ‖q u‖ ≤ M) :
    Tendsto (fun z : ℂ => ∫ v : ℝ,
      ((Ioo (a-r) (a+r)).indicator
        (fun u => exp (-z * (p u-level)) • q u) (a+v / Real.sqrt ‖z‖) -
       exp (-(z / (‖z‖ : ℂ)) * ((c * v ^ 2 : ℝ) : ℂ)) • q a))
      (sectorAtTop δ) (𝓝 0) := by
  let U := Ioo (a-r) (a+r)
  let F (z : ℂ) (v : ℝ) := U.indicator
    (fun u => exp (-z * (p u-level)) • q u) (a+v / Real.sqrt ‖z‖)
  let G (z : ℂ) (v : ℝ) := exp (-(z / (‖z‖ : ℂ)) * ((c*v^2 : ℝ) : ℂ)) • q a
  let k := min d c
  have hk : 0 < k := lt_min hd hc
  have ha : a ∈ U := ⟨by linarith, by linarith⟩
  have hM : 0 ≤ M := (norm_nonneg (q a)).trans (hqb a ha)
  have hv0 : ∀ᵐ v : ℝ, v ≠ 0 := Measure.ae_ne volume 0
  have : (sectorAtTop δ).IsCountablyGenerated := by
    dsimp only [sectorAtTop]
    infer_instance
  have hmeas : ∀ᶠ z in sectorAtTop δ, AEStronglyMeasurable (fun v => F z v-G z v) volume := by
    refine eventually_sectorAtTop (R := 1) fun z hn _ => ?_
    have hs : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hq : AEStronglyMeasurable (fun u => exp (-z * (p u-level)) • q u)
        (volume.restrict U) := by
      refine ((Complex.continuous_exp.comp_aestronglyMeasurable
        ((continuous_ofReal.comp_aestronglyMeasurable
          (hp.sub (aestronglyMeasurable_const (b := level)))).const_mul (-z))).smul hqm).congr
            (Eventually.of_forall fun u => ?_)
      simp only [Pi.smul_apply', Pi.sub_apply, ofReal_sub]
    have hI := (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hq
    have hscale := Measure.quasiMeasurePreserving_smul
      (μ := (volume : Measure ℝ)) (inv_ne_zero hs)
    have htrans := (measurePreserving_add_left volume a).quasiMeasurePreserving
    have hF := hI.comp_quasiMeasurePreserving (htrans.comp hscale)
    have hF' : AEStronglyMeasurable (F z) volume := by
      simpa only [F, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using hF
    exact hF'.sub (by fun_prop)
  have hlim : ∀ᵐ v : ℝ, Tendsto (fun z => F z v-G z v) (sectorAtTop δ) (𝓝 0) := by
    filter_upwards [hv0] with v hv
    have hu : Tendsto (fun z : ℂ => a+v / Real.sqrt ‖z‖) (sectorAtTop δ) (𝓝 a) := by
      simpa [Function.comp_def] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_norm_sectorAtTop δ)))
    have hU : U ∈ 𝓝 a := Ioo_mem_nhds ha.1 ha.2
    apply (tendsto_cexp_smul_sub_gaussian_of_quadratic_phase hphase hc hv hq hδ).congr'
    filter_upwards [hu.eventually hU] with z hz
    dsimp only [F, G]
    rw [indicator_of_mem hz]
  have hbound' : ∀ᶠ z in sectorAtTop δ, ∀ᵐ v : ℝ,
      ‖F z v-G z v‖ ≤ (2*M) * Real.exp (-(δ*k)*v^2) := by
    refine eventually_sectorAtTop (R := 1) fun z hn hs => ?_
    have hn0 : 0 < ‖z‖ := by linarith
    have hs0 : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    filter_upwards [hv0] with v hv
    have hsquare : ‖z‖ * (v / Real.sqrt ‖z‖)^2 = v^2 := by
      rw [div_pow, Real.sq_sqrt (norm_nonneg z)]
      field_simp
    have hF : ‖F z v‖ ≤ M * Real.exp (-(δ*k)*v^2) := by
      by_cases hu : a+v / Real.sqrt ‖z‖ ∈ U
      · have hua : a+v / Real.sqrt ‖z‖ ≠ a := by
          simpa only [ne_eq, add_eq_left] using div_ne_zero hv hs0
        have hb := hbound _ hu hua
        rw [add_sub_cancel_left] at hb
        have hP : 0 ≤ p (a+v / Real.sqrt ‖z‖)-level :=
          (mul_nonneg hd.le (sq_nonneg _)).trans hb
        have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hδ.le (norm_nonneg z))
        have h2 := mul_le_mul_of_nonneg_right hs hP
        have h3 : δ*k*v^2 ≤ z.re*(p (a+v / Real.sqrt ‖z‖)-level) := by
          have h4 := mul_le_mul_of_nonneg_left (min_le_left d c)
            (mul_nonneg hδ.le (sq_nonneg v))
          dsimp only [k]
          have he : δ * ‖z‖ * (d * (v / Real.sqrt ‖z‖)^2) = δ*d*v^2 := by
            calc
              _ = δ*d*(‖z‖*(v / Real.sqrt ‖z‖)^2) := by ring
              _ = _ := by rw [hsquare]
          rw [he] at h1
          nlinarith [h1,h2,h4]
        dsimp only [F]
        rw [indicator_of_mem hu, norm_smul, norm_exp]
        simp only [mul_re, neg_re, neg_im, sub_re, sub_im, ofReal_re, ofReal_im,
          mul_zero, sub_zero]
        calc
          _ ≤ Real.exp (-(δ*k)*v^2) * M :=
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [h3])) (hqb _ hu)
              (norm_nonneg _) (Real.exp_pos _).le
          _ = _ := mul_comm _ _
      · simp only [F, indicator_of_notMem hu, norm_zero]
        positivity
    have hG : ‖G z v‖ ≤ M * Real.exp (-(δ*k)*v^2) := by
      have hb : δ ≤ (z / (‖z‖ : ℂ)).re := by
        rw [div_ofReal_re]
        exact (le_div_iff₀ hn0).mpr hs
      have h1 := mul_le_mul_of_nonneg_right hb (mul_nonneg hc.le (sq_nonneg v))
      have h2 := mul_le_mul_of_nonneg_left (min_le_right d c)
        (mul_nonneg hδ.le (sq_nonneg v))
      dsimp only [G]
      rw [norm_smul, norm_exp]
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
      calc
        _ ≤ Real.exp (-(δ*k)*v^2) * M :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [h1,h2])) (hqb a ha)
            (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    exact (norm_sub_le _ _).trans ((add_le_add hF hG).trans_eq (by ring))
  have hi : Integrable (fun v : ℝ => (2*M)*Real.exp (-(δ*k)*v^2)) :=
    (integrable_exp_neg_mul_sq (mul_pos hδ hk)).const_mul (2*M)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence
      (fun v : ℝ => (2*M)*Real.exp (-(δ*k)*v^2)) hmeas hbound' hi hlim



/-- A bounded amplitude and a strictly positive quadratic phase give the local Gaussian term. -/
theorem tendsto_cpow_half_smul_integral_cexp_of_quadratic_minimum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {p : ℝ → ℝ} {q : ℝ → E} {a level c d r M δ : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hc : 0 < c) (hδ : 0 < δ)
    (hp : AEStronglyMeasurable p (volume.restrict (Ioo (a-r) (a+r))))
    (hqm : AEStronglyMeasurable q (volume.restrict (Ioo (a-r) (a+r))))
    (hphase : Tendsto (fun u : ℝ => (p u-level)/(u-a)^2) (𝓝[≠] a) (𝓝 c))
    (hq : ContinuousAt q a)
    (hbound : ∀ u ∈ Ioo (a-r) (a+r), u ≠ a → d*(u-a)^2 ≤ p u-level)
    (hqb : ∀ u ∈ Ioo (a-r) (a+r), ‖q u‖ ≤ M) :
    Tendsto (fun z : ℂ => z^(1/2 : ℂ) •
      ∫ u in Ioo (a-r) (a+r), exp (-z*(p u-level)) • q u)
      (sectorAtTop δ) (𝓝 ((Real.sqrt (Real.pi/c) : ℂ) • q a)) := by
  let U := Ioo (a-r) (a+r)
  let F (z : ℂ) (v : ℝ) := U.indicator
    (fun u => exp (-z*(p u-level)) • q u) (a+v / Real.sqrt ‖z‖)
  let G (z : ℂ) (v : ℝ) := exp (-(z / (‖z‖ : ℂ))*((c*v^2 : ℝ) : ℂ)) • q a
  let B (z : ℂ) := z^(1/2 : ℂ)/(Real.sqrt ‖z‖ : ℂ)
  have hb (z : ℂ) (hn : 0 < ‖z‖) : ‖B z‖ = 1 := by
    have he : ‖z^(1/2 : ℂ)‖ = Real.sqrt ‖z‖ := by
      simpa only [ofReal_div, ofReal_one, ofReal_ofNat, Real.sqrt_eq_rpow] using
        norm_cpow_real z (1/2 : ℝ)
    dsimp only [B]
    rw [norm_div, he, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_self (Real.sqrt_pos.mpr hn).ne']
  have h := tendsto_integral_sub_gaussian_of_quadratic_minimum hr hd hc hδ hp hqm
    hphase hq hbound hqb
  have herr : Tendsto (fun z => B z • ∫ v : ℝ, F z v-G z v) (sectorAtTop δ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp h).congr'
    refine eventually_sectorAtTop (R := 1) fun z hn _ => ?_
    dsimp only
    rw [norm_smul, hb z (by linarith), one_mul]
  have hdiff : Tendsto (fun z : ℂ => z^(1/2 : ℂ) •
      (∫ u in U, exp (-z*(p u-level)) • q u) -
        (Real.sqrt (Real.pi/c) : ℂ) • q a) (sectorAtTop δ) (𝓝 0) := by
    apply herr.congr'
    refine eventually_sectorAtTop (R := 1) fun z hn hs => ?_
    have hn0 : 0 < ‖z‖ := by linarith
    have hz : 0 < z.re := (mul_pos hδ hn0).trans_le hs
    have hs0 : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hc' : 0 < (z / (‖z‖ : ℂ) * c).re := by
      rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofReal_re]
      exact mul_pos (div_pos hz hn0) hc
    have hiG : Integrable (G z) := by
      have h := (integrable_cexp_neg_mul_sq hc').smul_const (q a)
      refine h.congr (Eventually.of_forall fun v => ?_)
      dsimp only [G]
      congr 2
      push_cast
      ring
    have hmeas : AEStronglyMeasurable (fun u => exp (-z*(p u-level)) • q u)
        (volume.restrict U) := by
      refine ((Complex.continuous_exp.comp_aestronglyMeasurable
        ((continuous_ofReal.comp_aestronglyMeasurable
          (hp.sub (aestronglyMeasurable_const (b := level)))).const_mul (-z))).smul hqm).congr
            (Eventually.of_forall fun u => ?_)
      simp only [Pi.smul_apply', Pi.sub_apply, ofReal_sub]
    have hi0 : IntegrableOn (fun u => exp (-z*(p u-level)) • q u) U := by
      have hiM : IntegrableOn (fun _ : ℝ => M) U := by
        dsimp only [IntegrableOn, U]
        exact integrable_const M
      refine hiM.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with u hu hua
      have hP : 0 ≤ p u-level :=
        (mul_nonneg hd.le (sq_nonneg _)).trans (hbound u hu hua)
      rw [norm_smul, norm_exp]
      have he : (-z*((p u-level : ℝ) : ℂ)).re ≤ 0 := by
        simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) hP
      have he' : ‖exp (-z*(p u-level))‖ ≤ 1 := by
        rw [norm_exp]
        simpa only [ofReal_sub] using
          (Real.exp_le_exp.mpr he).trans_eq Real.exp_zero
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
        simpa only [norm_exp] using he')).trans (hqb u hu)
    have hiF : Integrable (F z) := by
      have h := ((integrable_indicator_iff measurableSet_Ioo).mpr hi0).comp_add_left a
      have h := h.comp_mul_left' (inv_ne_zero hs0)
      simpa only [F, div_eq_mul_inv, mul_comm] using h
    have hI : (∫ v : ℝ, F z v) = Real.sqrt ‖z‖ •
        ∫ u in U, exp (-z*(p u-level)) • q u := by
      dsimp only [F]
      have h := (Measure.integral_comp_inv_mul_left
        (fun u => U.indicator (fun u => exp (-z*(p u-level)) • q u) (a+u))
          (Real.sqrt ‖z‖)).trans (congrArg (fun x : E => |Real.sqrt ‖z‖| • x)
            (integral_add_left_eq_self _ a))
      rw [integral_indicator (show MeasurableSet U from measurableSet_Ioo)] at h
      simpa only [div_eq_mul_inv, mul_comm,
        abs_of_nonneg (Real.sqrt_nonneg _)] using h
    have hG : (∫ v : ℝ, G z v) =
        (((Real.pi : ℂ)/(z/(‖z‖ : ℂ)*c))^(1/2 : ℂ)) • q a := by
      rw [← integral_gaussian_complex hc', ← integral_smul_const]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [G]
      congr 2
      push_cast
      ring
    have hGaussFactor : (z ^ (1/2 : ℂ) / (Real.sqrt ‖z‖ : ℂ)) *
        ((Real.pi : ℂ) / (z / (‖z‖ : ℂ) * c)) ^ (1/2 : ℂ) =
        (Real.sqrt (Real.pi / c) : ℂ) := by
      have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hR : 0 < Real.pi / c * ‖z‖ := mul_pos (div_pos Real.pi_pos hc) hn
      have harg : z.arg ≠ Real.pi := (mem_slitPlane_iff_arg.mp
        (mem_slitPlane_iff.mpr (Or.inl hz))).1
      have he : (Real.pi : ℂ) / (z / (‖z‖ : ℂ) * c) =
          ((Real.pi / c * ‖z‖ : ℝ) : ℂ) * z⁻¹ := by
        push_cast
        field_simp
      have hroot : ((Real.pi / c * ‖z‖ : ℝ) : ℂ) ^ (1/2 : ℂ) =
          (Real.sqrt (Real.pi / c * ‖z‖) : ℂ) := by
        rw [Real.sqrt_eq_rpow, ofReal_cpow hR.le]
        norm_num
      -- TauCeti factors a positive real Gaussian scale from the principal power.
      rw [he, TauCeti.ofReal_mul_cpow hR.le, inv_cpow z _ harg, hroot]
      have hsq : Real.sqrt (Real.pi / c * ‖z‖) =
          Real.sqrt (Real.pi / c) * Real.sqrt ‖z‖ :=
        Real.sqrt_mul (div_nonneg Real.pi_pos.le hc.le) _
      rw [hsq, ofReal_mul]
      have hp : z ^ (1/2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
      have hs : (Real.sqrt ‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
      field_simp
    dsimp only
    rw [integral_sub hiF hiG, smul_sub, hI, ← Complex.coe_smul,
      smul_smul, hG, smul_smul, hGaussFactor]
    have he : B z*(Real.sqrt ‖z‖ : ℂ) = z^(1/2 : ℂ) :=
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr hs0)
    rw [he]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp hdiff)


end QuadraticMinimum

open Complex in
/-- Finitely many isolated quadratic minima contribute the sum of their Gaussian leading
terms, uniformly throughout a closed right-half-plane sector. The index type may be empty. -/
theorem tendsto_cpow_half_smul_integral_cexp_of_finite_minima {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : Set ℝ} (hS : MeasurableSet S) {p : ℝ → ℝ} {q : ℝ → E}
    (hp : AEStronglyMeasurable p (volume.restrict S))
    (t : ι → ℝ) (ht : Function.Injective t) (hinterior : ∀ i, S ∈ 𝓝 (t i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) (level x₀ : ℝ)
    (hphase : ∀ i, Tendsto (fun u : ℝ => (p u - level) / (u - t i) ^ 2)
      (𝓝[≠] (t i)) (𝓝 (c i / 2))) (hq : ∀ i, ContinuousAt q (t i))
    (hgap : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ u ∈ S, (∀ i, δ ≤ |u - t i|) → η ≤ p u - level)
    (hi : IntegrableOn (fun u => Real.exp (-x₀ * (p u - level)) • q u) S)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ => z ^ (1 / 2 : ℂ) • ∫ u in S, exp (-z * (p u - level)) • q u)
      (sectorAtTop δ) (𝓝 (∑ i, (Real.sqrt (2 * Real.pi / c i) : ℂ) • q (t i))) := by
  classical
  obtain ⟨V, hV, hVdis⟩ := (finite_range t).t2_separation
  have hlocal (i : ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, |u - t i| < ε →
      u ∈ S ∧ u ∈ V (t i) ∧ ‖q u‖ ≤ ‖q (t i)‖+1 ∧
        (u ≠ t i → c i / 4 * (u - t i) ^ 2 ≤ p u - level) := by
    have hphase' : ∀ᶠ u in 𝓝[≠] (t i), c i / 4 ≤ (p u - level) / (u - t i) ^ 2 :=
      (hphase i).eventually (eventually_ge_nhds (by linarith [hc i]))
    have hq' : ∀ᶠ u in 𝓝 (t i), ‖q u‖ ≤ ‖q (t i)‖+1 :=
      (hq i).norm.tendsto.eventually (eventually_le_nhds (by linarith))
    have hU : ∀ᶠ u in 𝓝 (t i), u ∈ S ∧ u ∈ V (t i) ∧
        ‖q u‖ ≤ ‖q (t i)‖+1 ∧ (u ≠ t i → c i / 4 * (u - t i) ^ 2 ≤ p u - level) := by
      filter_upwards [hinterior i, (hV (t i)).2.mem_nhds (hV (t i)).1, hq',
        eventually_nhdsWithin_iff.mp hphase'] with u hu hv hqu hpu
      refine ⟨hu, hv, hqu, fun hua => ?_⟩
      exact (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hua))).mp (hpu hua)
    obtain ⟨ε, hε, hεbound⟩ := Metric.eventually_nhds_iff.mp hU
    exact ⟨ε, hε, fun u hu => hεbound (by simpa only [Real.dist_eq] using hu)⟩
  choose ε hε hεbound using hlocal
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < ε i :=
    (eventually_all.mpr fun i => eventually_lt_nhds (hε i)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrsmall⟩ := (hpos.and hsmall).exists
  let U (i : ι) := Ioo (t i - r) (t i + r)
  have hUb (i : ι) (u : ℝ) (hu : u ∈ U i) : |u - t i| < ε i := by
    have h : |u - t i| < r := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact h.trans (hrsmall i)
  have hUS (i : ι) : U i ⊆ S := fun u hu => (hεbound i u (hUb i u hu)).1
  have hUV (i : ι) : U i ⊆ V (t i) := fun u hu => (hεbound i u (hUb i u hu)).2.1
  have hUdis : Pairwise fun i j => Disjoint (U i) (U j) := fun i j hij =>
    (hVdis (mem_range_self i) (mem_range_self j) (ht.ne hij)).mono (hUV i) (hUV j)
  have hUmeas (i : ι) : MeasurableSet (U i) := measurableSet_Ioo
  have hUS' : (⋃ i, U i) ⊆ S := iUnion_subset hUS
  let D := S \ ⋃ i, U i
  have hDmeas : MeasurableSet D := hS.diff (MeasurableSet.iUnion hUmeas)
  obtain ⟨η, hη, hηbound⟩ := hgap r hr
  have hDgap (u : ℝ) (hu : u ∈ D) : η ≤ p u - level := by
    apply hηbound u hu.1
    intro i
    have hnu : u ∉ U i := fun h => hu.2 (mem_iUnion.mpr ⟨i, h⟩)
    by_contra! h
    exact hnu (by
      have h := abs_lt.mp h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hqm : AEStronglyMeasurable q (volume.restrict S) := by
    have hw := (Real.continuous_exp.comp_aestronglyMeasurable
      ((hp.sub (aestronglyMeasurable_const (b := level))).const_mul x₀))
    refine (hw.smul hi.aestronglyMeasurable).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply', Pi.sub_apply]
    rw [smul_smul, ← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have hmin : ∀ᵐ u ∂volume.restrict S, 0 ≤ p u - level := by
    have haway : ∀ᵐ u : ℝ, ∀ i, u ≠ t i := ae_all_iff.mpr fun i => Measure.ae_ne volume (t i)
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae haway] with u hu hua
    by_cases hU : u ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hU
      exact (mul_nonneg (by linarith [hc i] : 0 ≤ c i / 4) (sq_nonneg _)).trans
        ((hεbound i u (hUb i u hi)).2.2.2 (hua i))
    · exact hη.le.trans (hDgap u ⟨hu, hU⟩)
  have htail := tendsto_norm_rpow_smul_integral_cexp_of_phase_gap volume
    ((hp.sub (aestronglyMeasurable_const (b := level))).mono_set sdiff_subset)
    hη hδ ((ae_restrict_mem hDmeas).mono fun u hu => hDgap u hu)
    (hi.mono_set sdiff_subset) (s := 1 / 2)
  have htail' : Tendsto (fun z : ℂ => z ^ (1 / 2 : ℂ) •
      ∫ u in D, exp (-z * (p u - level)) • q u) (sectorAtTop δ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp htail).congr
    intro z
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (1 / 2 : ℝ))]
    have he := norm_cpow_real z (1 / 2 : ℝ)
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat, D, Pi.sub_apply, ofReal_sub] using
      congrArg (fun a : ℝ => a*‖∫ u in D, exp (-z * (p u - level)) • q u‖) he.symm
  have hlocals (i : ι) : Tendsto (fun z : ℂ => z ^ (1 / 2 : ℂ) •
      ∫ u in U i, exp (-z * (p u - level)) • q u) (sectorAtTop δ)
        (𝓝 ((Real.sqrt (2 * Real.pi / c i) : ℂ) • q (t i))) := by
    have h := tendsto_cpow_half_smul_integral_cexp_of_quadratic_minimum
      hr (by linarith [hc i] : 0 < c i / 4) (by linarith [hc i] : 0 < c i / 2) hδ
      (AEStronglyMeasurable.mono_set (hUS i) hp)
      (AEStronglyMeasurable.mono_set (hUS i) hqm) (hphase i) (hq i)
      (fun u hu hua => (hεbound i u (hUb i u hu)).2.2.2 hua)
      (fun u hu => (hεbound i u (hUb i u hu)).2.2.1)
    have he : Real.pi / (c i / 2) = 2 * Real.pi / c i := by ring
    rw [he] at h
    exact h
  have hsum := (tendsto_finsetSum Finset.univ (fun i _ => hlocals i)).add htail'
  rw [add_zero] at hsum
  apply hsum.congr'
  refine eventually_sectorAtTop (R := max 1 (x₀ / δ)) fun z hn hs => ?_
  have hre : x₀ ≤ z.re := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right 1 (x₀ / δ)).trans hn)
    nlinarith [h]
  have hint : IntegrableOn (fun u => exp (-z * (p u - level)) • q u) S := by
    simpa only [Pi.sub_apply, ofReal_sub] using
      (integrableOn_and_norm_integral_cexp_le_of_phase_gap volume
        (hp.sub (aestronglyMeasurable_const (b := level))) hre hmin hi).1
  have hsplit : (∫ u in S, exp (-z * (p u - level)) • q u) =
      (∑ i, ∫ u in U i, exp (-z * (p u - level)) • q u) +
        ∫ u in D, exp (-z * (p u - level)) • q u := by
    have hS' : S = (⋃ i, U i) ∪ D := (union_sdiff_cancel hUS').symm
    rw [hS', setIntegral_union disjoint_sdiff_right (hDmeas)
      (hint.mono_set hUS') (hint.mono_set sdiff_subset),
      integral_iUnion_fintype hUmeas hUdis (fun i => hint.mono_set (hUS i))]
  dsimp only
  rw [hsplit, smul_add, Finset.smul_sum]

open Complex in
/-- Each isolated quadratic global minimum contributes its own Gaussian leading term.
Olver, Chapter 3, §7.1, synopsis O-3.06. A single absolutely convergent Laplace
integral controls all distant tails. The domain can have finite or infinite endpoints. -/
theorem tendsto_sqrt_mul_integral_exp_of_finite_minima {ι : Type*} [Fintype ι]
    [Nonempty ι] {S : Set ℝ} (hS : MeasurableSet S) {p : ℝ → ℝ} {q : ℝ → ℂ}
    (hp : AEStronglyMeasurable p (volume.restrict S))
    (t : ι → ℝ) (ht : Function.Injective t) (hinterior : ∀ i, S ∈ 𝓝 (t i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) (level x₀ : ℝ)
    (hphase : ∀ i, Tendsto (fun u : ℝ => (p u - level) / (u - t i) ^ 2)
      (𝓝[≠] (t i)) (𝓝 (c i / 2)))
    (hq : ∀ i, ContinuousAt q (t i))
    (hgap : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ u ∈ S, (∀ i, δ ≤ |u - t i|) → η ≤ p u - level)
    (hi : IntegrableOn (fun u => Real.exp (-x₀ * (p u - level)) • q u) S) :
    Tendsto (fun x : ℝ => Real.sqrt x •
      ∫ u in S, Real.exp (-x * (p u - level)) • q u) atTop
        (𝓝 (∑ i, (Real.sqrt (2 * Real.pi / c i) : ℂ) * q (t i))) := by
  have h := tendsto_cpow_half_smul_integral_cexp_of_finite_minima hS hp t ht
    hinterior c hc level x₀ hphase hq hgap hi (by norm_num : (0 : ℝ) < 1)
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) atTop (sectorAtTop 1) := by
    rw [sectorAtTop]
    apply tendsto_inf.mpr
    constructor
    · apply tendsto_comap_iff.mpr
      simpa only [Function.comp_def, norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    · apply tendsto_principal.mpr
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simpa only [mem_ofPred_eq, one_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx, ofReal_re] using le_refl x
  have hreal := h.comp htend
  simp only [smul_eq_mul] at hreal
  apply hreal.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  have hroot : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx]
    norm_num
  rw [hroot, ← Complex.real_smul]
  congr 1
  refine setIntegral_congr_fun hS fun u _ => ?_
  simp only [Complex.real_smul, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_sub]

end Asymptotics
