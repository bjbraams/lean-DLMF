/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricCoordinates
public import Mathlib.Analysis.Asymptotics.Defs
import DLMF.Core.AsymptoticCoefficients
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.IncompleteGamma.Beta
import DLMF.IncompleteGamma.BetaUniformBounds
import DLMFMathlib.Analysis.Asymptotics.GaussianErfcExpansion
import DLMFMathlib.Analysis.Asymptotics.UniformInversePowers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

/-!
# The symmetric uniform incomplete beta expansion

The real beta CDF is a ratio of Gaussian integrals after the signed phase substitution
of DLMF 8.18.10. Subtracting the Gaussian CDF and rescaling yields the ratio of
the normalized Gaussian tail difference and the normalized whole mass.
Integration by parts gives both expansions with uniform errors. The quotient coefficients
agree with the coefficients defined by successive asymptotic limits in DLMF 8.18.9.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Statistical.IncompleteBetaUniform

/-- Evaluate the beta density in the inverse eta coordinate. -/
private theorem betaDensity_etaInverse_eq {s t w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    let x := Real.betaEtaInverse s w
    x ^ (t * s - 1) * (1 - x) ^ (t * (1 - s) - 1) =
      s ^ (t * s) * (1 - s) ^ (t * (1 - s)) * gaussianWeight t w / (x * (1 - x)) := by
  let x := Real.betaEtaInverse s w
  obtain ⟨hx, hx1, hη⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hs' := sub_pos.mpr hs1
  have hx' := sub_pos.mpr hx1
  have hϕ := (Real.betaEta_equation hs hs1 hx hx1).1
  rw [hη] at hϕ
  have he : gaussianWeight t w =
      (x / s) ^ (t * s) * ((1 - x) / (1 - s)) ^ (t * (1 - s)) := by
    rw [Real.rpow_def_of_pos (div_pos hx hs), Real.rpow_def_of_pos (div_pos hx' hs'),
      ← Real.exp_add, gaussianWeight]
    congr 1
    linear_combination t * hϕ
  change x ^ (t * s - 1) * (1 - x) ^ (t * (1 - s) - 1) = _
  rw [he, Real.div_rpow hx.le hs.le, Real.div_rpow hx'.le hs'.le,
    Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx'.ne']
  field_simp [(Real.rpow_pos_of_pos hs (t * s)).ne', (Real.rpow_pos_of_pos hs' _).ne']

/-- Regularized incomplete beta function in the uniform coordinate. -/
private def betaUniformCDF (t s w : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) (Real.betaEtaInverse s w)

/-- Normalization of the beta integral after the uniform substitution. -/
private def betaUniformPrefactor (t s : ℝ) : ℝ :=
  s ^ (t * s) * (1 - s) ^ (t * (1 - s)) / ProbabilityTheory.beta (t * s) (t * (1 - s))

/-- Differentiate the distribution function in the uniform coordinate. -/
private theorem hasDerivAt_betaUniformCDF {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s < 1)
    (w : ℝ) :
    HasDerivAt (betaUniformCDF t s)
      (betaUniformPrefactor t s * (gaussianWeight t w * betaUniformInitialAmplitude (s, w))) w := by
  obtain ⟨hx, hx1, _⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hX := (analyticAt_etaInverse (w := w) hs hs1).differentiableAt.hasDerivAt
  have hf := (TauCeti.hasDerivAt_regularizedIncompleteBeta
    (mul_pos ht hs) (mul_pos ht (sub_pos.mpr hs1)) hx hx1).comp w hX
  refine (show HasDerivAt (betaUniformCDF t s) _ w from hf).congr_deriv ?_
  have hB := betaDensity_etaInverse_eq (t := t) (w := w) hs hs1
  dsimp only at hB
  rw [hB]
  unfold betaUniformPrefactor betaUniformInitialAmplitude
  ring

/-- Endpoint limits of the transformed beta distribution. -/
private theorem betaUniformCDF_limits {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (betaUniformCDF t s) atBot (𝓝 0) ∧ Tendsto (betaUniformCDF t s) atTop (𝓝 1) := by
  have ha := mul_pos ht hs
  have hb := mul_pos ht (sub_pos.mpr hs1)
  have hC := TauCeti.continuous_regularizedIncompleteBeta ha.ne' (t * (1 - s))
  have hl := (hC.tendsto 0).comp (betaEtaInverse_tendsto_atBot hs hs1)
  have hh := (hC.tendsto 1).comp (betaEtaInverse_tendsto_atTop hs hs1)
  rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl] at hl
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl] at hh
  exact ⟨hl, hh⟩

/-- Represent the transformed beta probability by Gaussian integrals. -/
private theorem betaUniformCDF_gaussian {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s < 1)
    (hI : Integrable (fun w : ℝ => gaussianWeight t w * betaUniformInitialAmplitude (s, w)))
    (w : ℝ) :
    betaUniformCDF t s w = gaussianLeft t w (fun v => betaUniformInitialAmplitude (s, v)) /
      gaussianWhole t (fun v => betaUniformInitialAmplitude (s, v)) ∧
        gaussianWhole t (fun v => betaUniformInitialAmplitude (s, v)) ≠ 0 := by
  let f (v : ℝ) := gaussianWeight t v * betaUniformInitialAmplitude (s, v)
  let c := betaUniformPrefactor t s
  let F := betaUniformCDF t s
  obtain ⟨hB, hT⟩ := betaUniformCDF_limits ht hs hs1
  have hInt : Integrable (fun v : ℝ => c * f v) := hI.const_mul c
  have hd r : HasDerivAt F (c * f r) r := hasDerivAt_betaUniformCDF ht hs hs1 r
  have hL : (∫ v in Iic w, c * f v) = F w :=
    (integral_Iic_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hInt.integrableOn hB).trans
      (sub_zero _)
  have hR : (∫ v in Ioi w, c * f v) = 1 - F w :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hInt.integrableOn hT
  have hW : c * (∫ v : ℝ, f v) = 1 := by
    rw [← integral_const_mul, ← intervalIntegral.integral_Iic_add_Ioi (b := w) hInt.integrableOn
      hInt.integrableOn, hL, hR]
    ring
  have hW₀ : (∫ v : ℝ, f v) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hW
    exact zero_ne_one hW
  refine ⟨?_, hW₀⟩
  change F w = (∫ v in Iic w, f v) / (∫ v : ℝ, f v)
  apply (eq_div_iff hW₀).mpr
  rw [integral_const_mul] at hL
  rw [← hL, mul_assoc, mul_comm (∫ v in Iic w, f v), ← mul_assoc, hW, one_mul]

/-- Scaled error of the uniform Gaussian approximation. -/
private def betaUniformScaled (t s w : ℝ) : ℂ :=
  let x := Real.betaEtaInverse s w
  Real.sqrt (2 * π * t) * Real.exp (t * w ^ 2 / 2) *
    (regularizedIncompleteBeta (t * s) (t * (1 - s)) x -
      DLMF.Confluent.erfc (-w * Real.sqrt (t / 2)) / 2)

/-- Express the real scaled error by normalized Gaussian integrals. -/
private theorem real_scaled_betaUniformCDF_gaussian {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s < 1)
    (hI : Integrable (fun w : ℝ => gaussianWeight t w * betaUniformInitialAmplitude (s, w)))
    (w : ℝ) :
    Real.sqrt (2 * π * t) * Real.exp (t * w ^ 2 / 2) *
      (betaUniformCDF t s w - TauCeti.Real.erfc (-w * Real.sqrt (t / 2)) / 2) =
      gaussianNormalizedTail t w (fun v => betaUniformInitialAmplitude (s, v)) /
        gaussianNormalizedMass t (fun v => betaUniformInitialAmplitude (s, v)) := by
  have hT : gaussianTailRatio t w = TauCeti.Real.erfc (-w * Real.sqrt (t / 2)) / 2 := by
    rw [gaussianTailRatio, integral_gaussianWeight_Iic ht w]
    change _ / (Real.sqrt (2 * π / t)) = _
    field_simp [(gaussianMass_pos ht).ne']
  obtain ⟨hL, hW⟩ := betaUniformCDF_gaussian ht hs hs1 hI w
  rw [← hT, hL]
  have hE : Real.exp (t * w ^ 2 / 2) = (gaussianWeight t w)⁻¹ := by
    rw [gaussianWeight, ← Real.exp_neg]
    congr 1
    ring
  rw [hE, sqrt_mul_gaussianMass ht]
  unfold gaussianNormalizedTail gaussianNormalizedMass gaussianTailDifference
  let p (v : ℝ) := betaUniformInitialAmplitude (s, v)
  let G := gaussianMass t
  let W := gaussianWhole t p
  let L := gaussianLeft t w p
  let E := gaussianWeight t w
  let θ := gaussianTailRatio t w
  change t * G * E⁻¹ * (L / W - θ) = t / E * (L - θ * W) / (W / G)
  have hw : W ≠ 0 := hW
  field_simp [hw, (gaussianMass_pos ht).ne', (gaussianWeight_pos t w).ne']

set_option maxHeartbeats 600000 in
/-- Complex form of the Gaussian representation of the scaled error. -/
private theorem betaUniformScaled_gaussian {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s < 1)
    (hI : Integrable (fun w : ℝ => gaussianWeight t w * betaUniformInitialAmplitude (s, w)))
    (w : ℝ) :
    betaUniformScaled t s w =
      ((gaussianNormalizedTail t w (fun v => betaUniformInitialAmplitude (s, v)) /
        gaussianNormalizedMass t (fun v => betaUniformInitialAmplitude (s, v)) : ℝ) : ℂ) := by
  let x := Real.betaEtaInverse s w
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.betaEtaInverse_spec hs hs1 w).1.le, (Real.betaEtaInverse_spec hs hs1 w).2.1.le⟩
  have ha := mul_pos ht hs
  have hb := mul_pos ht (sub_pos.mpr hs1)
  have he : regularizedIncompleteBeta ((t * s : ℝ) : ℂ) ((t * (1 - s) : ℝ) : ℂ) (x : ℂ) =
      (betaUniformCDF t s w : ℂ) := by
    rw [regularizedIncompleteBeta_ofReal (by simpa only [ofReal_re] using ha)
      (by simpa only [ofReal_re] using hb) hx, Real.regularizedIncompleteBeta_ofReal ha hb hx]
    rfl
  have H := congrArg Complex.ofReal (real_scaled_betaUniformCDF_gaussian ht hs hs1 hI w)
  have he' : regularizedIncompleteBeta ((t : ℂ) * (s : ℂ)) ((t : ℂ) * (1 - (s : ℂ))) (x : ℂ) =
      (betaUniformCDF t s w : ℂ) := by
    simpa only [ofReal_mul, ofReal_sub, ofReal_one] using he
  unfold betaUniformScaled
  dsimp only
  have harg : -(w : ℂ) * (Real.sqrt (t / 2) : ℂ) =
      ((-w * Real.sqrt (t / 2) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_neg]
  rw [he', harg, DLMF.Confluent.erfc_ofReal]
  simpa only [ofReal_mul, ofReal_sub, ofReal_div, ofReal_ofNat] using H

/-- Uniform amplitude and quotient estimates for Gaussian integration. -/
private theorem betaUniformAmplitudeFamily {δ : ℝ} (hδ : 0 < δ) :
    ∃ M B : ℕ → ℝ, ∀ s ∈ Icc δ (1 - δ),
        GaussianAmplitudeSequence (fun n w => betaUniformAmplitude n (s, w))
          (fun n w => betaUniformQuotient n (s, w)) M ∧
          (∀ n, |betaUniformAmplitude n (s, 0)| ≤ B n) := by
  choose M _ hQ using betaUniformQuotient_abs_bound hδ
  choose B _ hP using amplitude_zero_abs_bound hδ
  refine ⟨M, B, ?_⟩
  intro s hs
  refine ⟨⟨fun n w => betaUniformAmplitude_split n s w, ?_, fun n w => hQ n s hs w⟩,
    fun n => hP n s hs⟩
  intro n w
  have H := analyticAt_real_of_localHolomorphic (localHolomorphic_quotient n)
    (w := w) (hδ.trans_le hs.1) (hs.2.trans_lt (by linarith))
  have A : AnalyticAt ℝ (fun u : ℝ => (s, u)) w := analyticAt_const.prod analyticAt_id
  have hA : AnalyticAt ℝ (fun u => betaUniformQuotient n (s, u)) w := H.comp A
  exact hA.differentiableAt.hasDerivAt

/-- The central initial amplitude is at least one. -/
private theorem betaUniformAmplitude_zero_lower {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    1 ≤ betaUniformAmplitude 0 (s, 0) := by
  change 1 ≤ betaUniformInitialAmplitude (s, 0)
  rw [betaUniformInitialAmplitude_zero hs hs1]
  apply (one_le_inv₀ (Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1)))).mpr
  calc
    Real.sqrt (s * (1 - s)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
    _ = 1 := Real.sqrt_one

/-- Limit as the scale diverges with shape bounded away from zero and one. -/
private def betaUniformFilter (δ : ℝ) : Filter (ℝ × ℝ × ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | p.2.1 ∈ Icc δ (1 - δ)}

/-- Total normalized Gaussian mass with the initial amplitude. -/
private def betaUniformMassTerm (p : ℝ × ℝ × ℝ) : ℝ :=
  gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude 0 (p.2.1, w))

/-- Normalized Gaussian tail with the initial amplitude. -/
private def betaUniformTailTerm (p : ℝ × ℝ × ℝ) : ℝ :=
  gaussianNormalizedTail p.1 p.2.2 (fun w => betaUniformAmplitude 0 (p.2.1, w))

/-- Mass coefficient given by the nth central amplitude. -/
private def betaUniformMassCoeff (n : ℕ) (p : ℝ × ℝ) : ℝ := betaUniformAmplitude n (p.1, 0)

/-- Tail coefficient given by the negative amplitude quotient. -/
private def betaUniformTailCoeff (n : ℕ) (p : ℝ × ℝ) : ℝ := -betaUniformQuotient n p

/-- Inverse power coefficient of the tail to mass quotient. -/
private def betaUniformCoeff (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  quotientInversePowerCoeff betaUniformMassCoeff betaUniformTailCoeff n p

/-- The scale tends to infinity along the uniform filter. -/
private theorem betaUniformFilter_tendsto (δ : ℝ) :
    Tendsto (Prod.fst : ℝ × ℝ × ℝ → ℝ) (betaUniformFilter δ) atTop :=
  tendsto_comap.mono_left inf_le_left

/-- The shape eventually belongs to the prescribed compact interval. -/
private theorem eventually_betaUniformFilter_mem (δ : ℝ) :
    ∀ᶠ p in betaUniformFilter δ, p.2.1 ∈ Icc δ (1 - δ) :=
  (show ∀ᶠ p in 𝓟 {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc δ (1 - δ)},
    p.2.1 ∈ Icc δ (1 - δ) from eventually_principal.mpr fun _ hp => hp).filter_mono inf_le_right

/-- Uniform quotient expansion for the normalized Gaussian integrals. -/
private theorem betaUniformFilter_divExpansion {δ : ℝ} (hδ : 0 < δ) :
    UniformInversePowers (betaUniformFilter δ) Prod.fst
      (fun p => betaUniformTailTerm p / betaUniformMassTerm p)
      (fun n => betaUniformCoeff n ∘ Prod.snd) := by
  obtain ⟨M, B, hAll⟩ := betaUniformAmplitudeFamily hδ
  let l := betaUniformFilter δ
  let a (n : ℕ) (p : ℝ × ℝ × ℝ) := betaUniformMassCoeff n p.2
  let b (n : ℕ) (p : ℝ × ℝ × ℝ) := betaUniformTailCoeff n p.2
  let A := betaUniformMassTerm
  let T (p : ℝ × ℝ × ℝ) := p.1
  let K (n : ℕ) := B n + M n * (2 / Real.sqrt (2 * π))
  have hT := betaUniformFilter_tendsto δ
  have ht₁ := hT.eventually_ge_atTop (1 : ℝ)
  have ht₀ := hT.eventually_gt_atTop (0 : ℝ)
  have hS := eventually_betaUniformFilter_mem δ
  have hc0 : ∀ᶠ p in l, 1 ≤ a 0 p :=
    hS.mono fun _ hs =>
      betaUniformAmplitude_zero_lower (hδ.trans_le hs.1) (hs.2.trans_lt (by linarith))
  have H (n : ℕ) : ∀ᶠ p : ℝ × ℝ × ℝ in l,
      |gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude n (p.2.1, w))| ≤ K n := by
    filter_upwards [hS, ht₁] with p hs ht
    obtain ⟨h, ha⟩ := hAll p.2.1 hs
    have hh := abs_gaussianNormalizedMass_sub_const h ht n
    have he := abs_add_le (gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude n (p.2.1, w)) -
      betaUniformAmplitude n (p.2.1, 0)) (betaUniformAmplitude n (p.2.1, 0))
    rw [sub_add_cancel] at he
    exact he.trans ((add_le_add hh (ha n)).trans_eq (add_comm _ _))
  have hA : UniformInversePowers l T A a := by
    intro N
    apply IsBigO.of_bound (K N)
    filter_upwards [H N, ht₀, hS] with p hp ht hs
    have h := (hAll p.2.1 hs).1.normalizedMass_expand ht N
    have he : A p - truncatedInversePowers T a N p =
        gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude N (p.2.1, w)) / p.1 ^ N := by
      unfold A betaUniformMassTerm truncatedInversePowers a betaUniformMassCoeff
      simp only [T, inv_pow, ← div_eq_mul_inv]
      exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))
    rw [he, div_eq_mul_inv, ← inv_pow, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hTail : UniformInversePowers l T betaUniformTailTerm b := by
    intro N
    apply IsBigO.of_bound (2 * M N)
    filter_upwards [ht₀, hS] with p ht hs
    have h := (hAll p.2.1 hs).1
    have he : betaUniformTailTerm p - truncatedInversePowers T b N p =
        gaussianNormalizedTail p.1 p.2.2 (fun w => betaUniformAmplitude N (p.2.1, w)) /
          p.1 ^ N := by
      unfold betaUniformTailTerm truncatedInversePowers b betaUniformTailCoeff
      simp only [T, inv_pow, ← div_eq_mul_inv]
      exact sub_eq_iff_eq_add.mpr ((h.normalizedTail_expand ht N p.2.2).trans (add_comm _ _))
    rw [he, div_eq_mul_inv, ← inv_pow, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h.normalizedTail_abs_le ht N p.2.2) (norm_nonneg _)
  have hLower : ∀ᶠ p in l, (1 : ℝ) / 2 ≤ A p := by
    filter_upwards [hS, H 1, hc0, hT.eventually_ge_atTop (2 * K 1), ht₀] with p hs hkp hc htk hp
    have hh := ((hAll p.2.1 hs).1.normalizedMass_step hp 0)
    have hErr : -(1 / 2 : ℝ) ≤
        gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude 1 (p.2.1, w)) / p.1 := by
      apply (le_div_iff₀ hp).mpr
      linarith [neg_abs_le (gaussianNormalizedMass p.1
        (fun w => betaUniformAmplitude 1 (p.2.1, w)))]
    change gaussianNormalizedMass p.1 (fun w => betaUniformAmplitude 0 (p.2.1, w)) ≥ _
    rw [hh]
    have hc' : 1 ≤ betaUniformAmplitude 0 (p.2.1, 0) := hc
    linarith
  have hInv₀ : (fun p => (a 0 p)⁻¹) =O[l] fun _ => (1 : ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards [hc0] with p hp
    have hpos := zero_lt_one.trans_le hp
    simp only [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_le_one_of_one_le₀ hp
  have hInv : (fun p => (A p)⁻¹) =O[l] fun _ => (1 : ℝ) := by
    apply IsBigO.of_bound 2
    filter_upwards [hLower] with p hp
    have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp
    simp only [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hp |>.trans_eq (by norm_num)
  have ha (n : ℕ) : a n =O[l] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (B n)
    filter_upwards [hS] with p hp
    simpa only [a, betaUniformMassCoeff, Real.norm_eq_abs, abs_one, mul_one]
      using (hAll p.2.1 hp).2 n
  have hb (n : ℕ) : b n =O[l] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (M n)
    filter_upwards [hS] with p hp
    simpa only [b, betaUniformTailCoeff, Real.norm_eq_abs, abs_neg, abs_one, mul_one]
      using (hAll p.2.1 hp).1.bound n p.2.2
  have h := div_uniformInversePowers (ht₀.mono fun _ hp => hp.ne')
    (hc0.mono fun _ hp => (zero_lt_one.trans_le hp).ne')
    (hLower.mono fun _ hp => ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hp).ne')
    hInv₀ hInv ha hb hA hTail
  intro N
  refine (h N).congr_left fun p => ?_
  simp only [truncatedInversePowers]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have H := quotientInversePowerCoeff_comp betaUniformMassCoeff betaUniformTailCoeff
    (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) n p
  exact congrArg (· * p.1⁻¹ ^ n) H

/-- Uniform inverse power expansion of the scaled approximation error. -/
private theorem betaUniformFilter_scaledExpansion {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun p : ℝ × ℝ × ℝ => betaUniformScaled p.1 p.2.1 p.2.2 -
      ∑ n ∈ Finset.range N, (betaUniformCoeff n p.2 : ℂ) / (p.1 : ℂ) ^ n)
      =O[betaUniformFilter δ] fun p => p.1⁻¹ ^ N := by
  obtain ⟨M, B, hAll⟩ := betaUniformAmplitudeFamily hδ
  obtain ⟨C, _, hC⟩ := (betaUniformFilter_divExpansion hδ N).exists_nonneg
  apply IsBigO.of_bound C
  have ht₀ := (betaUniformFilter_tendsto δ).eventually_gt_atTop (0 : ℝ)
  have hS := eventually_betaUniformFilter_mem δ
  filter_upwards [hC.bound, ht₀, hS] with p hp ht hs
  have he := betaUniformScaled_gaussian (s := p.2.1) (t := p.1) ht
    (hδ.trans_le hs.1) (hs.2.trans_lt (by linarith)) ((hAll p.2.1 hs).1.integrable ht 0) p.2.2
  rw [he]
  have h₀ (s w : ℝ) : betaUniformAmplitude 0 (s, w) = betaUniformInitialAmplitude (s, w) := rfl
  simpa only [truncatedInversePowers, Function.comp_apply, inv_pow, ← div_eq_mul_inv,
    ← ofReal_pow, ← ofReal_div, ← ofReal_sum, ← ofReal_sub, norm_real,
    betaUniformTailTerm, betaUniformMassTerm, h₀] using hp

/-- Identify the uniform coefficients with the beta expansion coefficients. -/
private theorem betaUniformCoeff_eq {δ s w : ℝ} (hδ : 0 < δ) (hs : s ∈ Icc δ (1 - δ)) (n : ℕ) :
    (-1 : ℂ) ^ n * betaSymmetricC n s w = (betaUniformCoeff n (s, w) : ℂ) := by
  let f (t : ℝ) := betaUniformScaled t s w
  let U (t : ℝ) := (t, s, w)
  let c (n : ℕ) : ℂ := (betaUniformCoeff n (s, w) : ℂ)
  have hU : Tendsto U atTop (betaUniformFilter δ) := by
    apply tendsto_inf.2
    refine ⟨?_, ?_⟩
    · exact tendsto_comap_iff.2 tendsto_id
    · exact tendsto_principal.2 (Eventually.of_forall fun _ => hs)
  have H : HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹) (PowerSeries.mk c) f := by
    apply hasAsymptoticPowerSeries_def.mpr
    apply hasAsymptoticExpansion_iff.mpr
    intro N
    have h := (betaUniformFilter_scaledExpansion hδ N).comp_tendsto hU
    apply isBigO_norm_right.mp
    simpa only [Function.comp_def, U, f, c, PowerSeries.coeff_mk, smul_eq_mul, inv_pow,
      div_eq_mul_inv, mul_comm, ← ofReal_pow, ← ofReal_inv, norm_real] using h.norm_right
  have h := DLMF.Core.asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries H n
  change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * DLMF.Core.asymptoticCoeff f n) =
    (betaUniformCoeff n (s, w) : ℂ)
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, h, PowerSeries.coeff_mk]

end DLMF.Statistical.IncompleteBetaUniform

namespace DLMF.Statistical

open IncompleteBetaUniform

-- The bound on δ keeps the parameter interval nonempty.
set_option linter.unusedVariables false in
/-- Uniform Gaussian expansion of the symmetric incomplete Beta function as the shape parameter
grows, away from both endpoint parameters. -/
@[dlmf 8.18.E9]
theorem incompleteBeta_symmetric_uniform_expansion {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2) (N : ℕ) :
    IsBigO (comap (fun p : ℝ × ℝ × ℝ => p.1) atTop ⊓ 𝓟
        {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ δ ≤ p.2.1 ∧ p.2.1 ≤ 1-δ ∧ 0 < p.2.2 ∧ p.2.2 < 1})
        (fun p => let η := Real.betaEta p.2.1 p.2.2;
        Real.sqrt (2*π*p.1)*Real.exp
        (p.1*η^2/2)*(regularizedIncompleteBeta (p.1*p.2.1) (p.1*(1-p.2.1)) p.2.2-DLMF.Confluent.erfc
        (-η*Real.sqrt (p.1/2))/2)-∑ k ∈ Finset.range N,
        (-1 : ℂ)^k*betaSymmetricC k p.2.1 η/(p.1 : ℂ)^k) (fun p => p.1^(-(N : ℤ))) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ δ ≤ p.2.1 ∧ p.2.1 ≤ 1 - δ ∧ 0 < p.2.2 ∧ p.2.2 < 1}
  let l := comap (fun p : ℝ × ℝ × ℝ => p.1) atTop ⊓ 𝓟 S
  let U (p : ℝ × ℝ × ℝ) := (p.1, p.2.1, Real.betaEta p.2.1 p.2.2)
  have hS : ∀ᶠ p in l, p ∈ S := (eventually_mem_principal S).filter_mono inf_le_right
  have hU : Tendsto U l (betaUniformFilter δ) := by
    refine tendsto_inf.2 ⟨?_, ?_⟩
    · exact tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left)
    · apply tendsto_principal.2
      filter_upwards [hS] with p hp
      exact ⟨hp.2.1, hp.2.2.1⟩
  have h := (betaUniformFilter_scaledExpansion hδ N).comp_tendsto hU
  refine h.congr' ?_ (Eventually.of_forall fun p => by
    simp only [Function.comp_def, U, zpow_neg, zpow_natCast, inv_pow])
  filter_upwards [hS] with p hp
  let s := p.2.1
  let x := p.2.2
  let w := Real.betaEta s x
  have hs : s ∈ Icc δ (1 - δ) := ⟨hp.2.1, hp.2.2.1⟩
  have he : Real.betaEtaInverse s w = x :=
    betaEtaInverse_eq_of_betaEta (hδ.trans_le hs.1) (hs.2.trans_lt (by linarith))
      hp.2.2.2.1 hp.2.2.2.2 rfl
  change betaUniformScaled p.1 s w -
      (∑ n ∈ Finset.range N, (betaUniformCoeff n (s, w) : ℂ) / (p.1 : ℂ) ^ n) = _
  unfold betaUniformScaled
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [betaUniformCoeff_eq hδ hs n]

end DLMF.Statistical
