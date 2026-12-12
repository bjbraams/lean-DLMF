/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Bessel.Debye.SecondKindContinuation
import DLMF.Bessel.Basic.SecondKind
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform second-kind Debye expansion in right subsectors

A radial path from infinity is progressive in the negative Debye phase. Scaling each compact
portion of the path reduces its variation bound to that on a finite radial segment.
The value and derivative errors use the same second-kind flux estimate.
-/

noncomputable section

open Set Filter Complex Asymptotics
open scoped Real Topology

namespace DLMF.Bessel.Debye.ComplexExpansion

/-- Logarithmic ray with reciprocal radial parameter. -/
private def reverseRay (z : ℂ) (s : ℝ) : ℂ := ray z s⁻¹

/-- Rescale the reversed ray by a positive constant. -/
private lemma reverseRay_scale {a s : ℝ} (ha : 0 < a) (z : ℂ) :
    reverseRay z s = ray (((a⁻¹ : ℝ) : ℂ) * z) (a / s) := by
  unfold reverseRay ray
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  calc
    _ = ((a : ℂ) * (a : ℂ)⁻¹) * (s : ℂ)⁻¹ * z := by
      rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'), one_mul]
    _ = _ := by ring

/-- Continuous differentiability at positive reverse parameters. -/
private lemma reverseRay_contDiffAt {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 1 (reverseRay z) s := by
  let r := s⁻¹
  have hr : 0 < r := inv_pos.mpr hs
  have hlin : AnalyticAt ℂ (fun w : ℂ => w * z) (r : ℂ) := analyticAt_id.mul analyticAt_const
  have hc := (hlin.clog (mul_ofReal_mem_slitPlane hr hz)).contDiffAt (n := (1 : ℕ∞))
  have hreal := (hc.restrict_scalars ℝ).comp r Complex.ofRealCLM.contDiff.contDiffAt
  exact hreal.comp s (contDiffAt_id.inv hs.ne')

/-- Endpoint limits of the reversed logarithmic ray. -/
private lemma reverseRay_at_infinity {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun s => (reverseRay z s).re) (𝓝[>] 0) atTop ∧
      Tendsto (fun s => (reverseRay z s).im) (𝓝[>] 0) (𝓝 z.arg) := by
  have hlog : ∀ᶠ s in 𝓝[>] (0 : ℝ), reverseRay z s = (Real.log s⁻¹ : ℝ) + Complex.log z := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [reverseRay, ray, Complex.log_ofReal_mul (inv_pos.mpr hs) (ne_zero_of_re_pos hz)]
  constructor
  · have h := tendsto_atTop_add_const_right _ (Complex.log z).re
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    refine h.congr' ?_
    filter_upwards [hlog] with s hs
    rw [hs, Complex.add_re, Complex.ofReal_re, Function.comp_apply]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlog] with s hs
    rw [hs, Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]

/-- The real part of the scaled phase decreases along the reversed ray. -/
private lemma antitone_phaseOnLog_reverseRay {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 < z.re) :
    AntitoneOn (fun s => ((ν : ℂ) * Debye.phaseOnLog (reverseRay z s)).re) (Ioc 0 1) := by
  intro a ha b hb hab
  change ((ν : ℂ) * Debye.phaseOnLog (reverseRay z b)).re ≤
    ((ν : ℂ) * Debye.phaseOnLog (reverseRay z a)).re
  rw [reverseRay_scale (s := a) ha.1 z, reverseRay_scale (s := b) ha.1 z]
  let Z := ((a⁻¹ : ℝ) : ℂ) * z
  have hZ : 0 < Z.re := by
    simp only [Z, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos (inv_pos.mpr ha.1) hz
  have ha' : a / a ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ha.1 ha.1, (div_le_one ha.1).2 le_rfl⟩
  have hb' : a / b ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ha.1 hb.1, (div_le_one hb.1).2 hab⟩
  exact phaseOnLog_ray_isProgressive hν hZ hb' ha'
    (div_le_div_of_nonneg_left ha.1.le ha.1 hab)

/-- Uniform sector bound for coefficient variation on reversed rays. -/
private lemma exists_reverseRay_variation {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      BoundedVariationOn (coefficientOnLog j ∘ reverseRay z) (Ioc 0 1) ∧
        (eVariationOn (coefficientOnLog j ∘ reverseRay z) (Ioc 0 1)).toReal ≤ C := by
  obtain ⟨C, hC, hvar⟩ := exists_uniform_ray_coefficient_variation hδ hδπ j
  refine ⟨C, hC, fun z hz harg => ?_⟩
  have hfin : eVariationOn (coefficientOnLog j ∘ reverseRay z) (Ioc 0 1) ≤ ENNReal.ofReal C := by
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup_le fun ⟨a, b⟩ => iSup_le fun hab => ?_
    have ha : a ∈ Ioc (0 : ℝ) 1 := hab.1
    let Z := ((a⁻¹ : ℝ) : ℂ) * z
    have hZ : Z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero ha.1.ne')) hz
    have hZa : |Z.arg| ≤ π / 2 - δ := by
      simpa only [Z, Complex.arg_real_mul _ (inv_pos.mpr ha.1)] using harg
    obtain ⟨hBV, hVC⟩ := hvar Z hZ hZa
    have hF : EqOn (coefficientOnLog j ∘ reverseRay z)
        ((coefficientOnLog j ∘ ray Z) ∘ fun s : ℝ => a / s) (Ioc 0 1 ∩ Icc a b) := by
      intro s _
      simp only [Function.comp_apply, reverseRay_scale ha.1 (s := s) z, Z]
    rw [eVariationOn.congr hF]
    have hM : MapsTo (fun s : ℝ => a / s) (Ioc 0 1 ∩ Icc a b) (Ioc 0 1) := fun s hs =>
      ⟨div_pos ha.1 hs.1.1, (div_le_one hs.1.1).2 hs.2.1⟩
    have hA : AntitoneOn (fun s : ℝ => a / s) (Ioc 0 1 ∩ Icc a b) :=
      fun x hx _ _ hxy => div_le_div_of_nonneg_left ha.1.le hx.1.1 hxy
    refine (eVariationOn.comp_le_of_antitoneOn _ _ hA hM).trans ?_
    exact (ENNReal.le_ofReal_iff_toReal_le hBV hC.le).2 hVC
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin).trans_eq (ENNReal.toReal_ofReal hC.le)⟩

/-- Uniform sector estimate for the coupled second-kind errors. -/
private lemma exists_secondKindDrivenNorm_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      drivenNorm (secondKindCompanion ν N) (secondKindFluxCorrection ν N) (Complex.log z) ≤
        C / ν ^ N := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_reverseRay_variation hδ hδπ 1
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := exists_reverseRay_variation hδ hδπ N
  refine ⟨2 * Cₙ * Real.exp (2 * C₁), by positivity, ?_⟩
  intro ν hν z hz harg
  have hb : |z.arg| < π / 2 := harg.trans_lt (by linarith)
  have hzr : 0 < z.re := (Complex.abs_arg_lt_pi_div_two_iff.1 hb).resolve_right hz
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hνr : 0 < (ν : ℂ).re := by simp [hν0]
  have hνb : 0 < ((ν : ℂ) * exp (z.arg * I)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_mul_I]
    simpa only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
      using mul_pos hν0 (Real.cos_pos_of_mem_Ioo (abs_lt.mp hb))
  obtain ⟨hBV₁, hV₁⟩ := h₁ z hz harg
  obtain ⟨hBVₙ, hVₙ⟩ := hₙ z hz harg
  have hpc (s : ℝ) (hs : 0 < s) (hs' : s < 1) : TauCeti.IsPiecewiseC1On (reverseRay z) s 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn fun r hr => (reverseRay_contDiffAt hzr
      (hs.trans_le ((uIcc_of_le hs'.le ▸ hr).1))).contDiffWithinAt
  have hcont : ContinuousOn (reverseRay z) (Ioc 0 1) := fun s hs =>
    (reverseRay_contDiffAt hzr hs.1).continuousAt.continuousWithinAt
  have ht := secondKindDrivenNorm_le hνr hN hcont hpc
    (fun s hs => rayArgument_mem_liftDomain hzr (inv_pos.mpr hs.1)) (reverseRay_at_infinity hzr).1
    hb hνb (reverseRay_at_infinity hzr).2 (antitone_phaseOnLog_reverseRay hν0 hzr) hBV₁ hBVₙ
  have hr : reverseRay z 1 = Complex.log z := by simp [reverseRay, ray]
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le] at ht
  have he : 2 / ν * C₁ ≤ 2 * C₁ := by
    rw [div_mul_eq_mul_div]
    exact div_le_self (by positivity) hν
  exact ht.trans (calc
    _ ≤ 2 / ν ^ N * Cₙ * Real.exp (2 / ν * C₁) := by gcongr
    _ ≤ 2 / ν ^ N * Cₙ * Real.exp (2 * C₁) := by gcongr
    _ = _ := by ring)

/-- The principal scale is real for positive orders. -/
private lemma scale_ofReal {ν : ℝ} (hν : 0 < ν) :
    secondKindScale (ν : ℂ) = (Real.sqrt (2 * ν / Real.pi) : ℂ) := by
  rw [secondKindScale, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0 ≤ 2 * ν / π)]
  push_cast
  norm_num

/-- Principal branch formula for normalized Bessel K. -/
private lemma secondKindNormalized_log {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    secondKindNormalized (ν : ℂ) (ν : ℂ) (log z) =
      (Real.sqrt (2 * ν / Real.pi) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
        exp ((ν : ℂ) * Debye.phase z) * besselK (ν : ℂ) ((ν : ℂ) * z) := by
  have hw : log z ∈ Debye.liftDomain := by
    simpa [ray] using rayArgument_mem_liftDomain hz zero_lt_one
  have hlog : log ((ν : ℂ) * z) = log (ν : ℂ) + log z := by
    rw [Complex.log_ofReal_mul hν (ne_zero_of_re_pos hz), ← Complex.ofReal_log hν.le]
  have hz' : (ν : ℂ) * z ∈ slitPlane := mul_ofReal_mem_slitPlane hν hz
  have he : exp (2 * log z) = z ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log (ne_zero_of_re_pos hz), pow_two]
  rw [secondKindNormalized_eq _ _ hw, scale_ofReal hν, he, phaseOnLog_log hz, ← hlog,
    besselKOnLog_log _ hz']

/-- Principal branch formula for the second-kind error. -/
private lemma secondKindError_log {ν : ℝ} (hν : 0 < ν) (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    secondKindError (ν : ℂ) N (log z) =
      (Real.sqrt (2 * ν / Real.pi) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * besselK (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n := by
  rw [secondKindError, secondKindNormalized_log hν hz, truncated, sum_div_neg_pow_eq]
  have he : liftedVariable (log z) = (1 + z ^ 2) ^ (-1 / 2 : ℂ) := by
    rw [liftedVariable, liftedRoot, sqrt_eq_cpow_half, ← Complex.cpow_neg,
      show (-(1 / 2) : ℂ) = -1 / 2 by ring, two_mul, Complex.exp_add,
      Complex.exp_log (ne_zero_of_re_pos hz), pow_two]
  rw [he]

/-- The coupled error norm dominates the second-kind error. -/
private lemma secondKindError_norm_le (ν : ℂ) (N : ℕ) (w : ℂ) :
    ‖secondKindError ν N w‖ ≤
      drivenNorm (secondKindCompanion ν N) (secondKindFluxCorrection ν N) w := by
  rw [show secondKindError ν N w = secondKindCompanion ν N w - secondKindFluxCorrection ν N w
    by simp [secondKindCompanion]]
  exact norm_sub_le _ _

/-- Uniform large-order sector remainder for Bessel K. -/
private theorem exists_uniform_besselK_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * ν / Real.pi) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * besselK (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  have hp (N : ℕ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ → ‖secondKindError ν N (log z)‖ ≤ C / ν ^ N := by
    obtain ⟨C, hC, hbound⟩ := exists_secondKindDrivenNorm_bound hδ hδπ hN
    exact ⟨C, hC, fun ν hν z hz harg => (secondKindError_norm_le ν N (log z)).trans
      (hbound ν hν z hz harg)⟩
  have haux : ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ → ‖secondKindError ν N (log z)‖ ≤ C / ν ^ N := by
    by_cases hN : 0 < N
    · exact hp N hN
    · obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN
      obtain ⟨C, hC, hbound⟩ := hp 1 zero_lt_one
      refine ⟨C + 1, by linarith, fun ν hν z hz harg => ?_⟩
      have he : secondKindError ν 0 (log z) = secondKindError ν 1 (log z) + 1 := by
        simp [secondKindError, truncated, Debye.coefficientU_def]
      rw [he, pow_zero, div_one]
      calc
        _ ≤ ‖secondKindError ν 1 (log z)‖ + 1 := by
          simpa only [norm_one] using norm_add_le (secondKindError ν 1 (log z)) (1 : ℂ)
        _ ≤ C + 1 := add_le_add (by
          have h := hbound ν hν z hz harg
          rw [pow_one] at h
          exact h.trans (div_le_self hC.le hν)) le_rfl
  obtain ⟨C, hC, hbound⟩ := haux
  refine ⟨C, 1, hC, le_rfl, fun ν hν z hz harg => ?_⟩
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  rw [← secondKindError_log (zero_lt_one.trans_le hν) N hzr]
  exact hbound ν hν z hz harg

/-- Weighted derivative of the normalized second-kind solution. -/
private def secondKindDerivativeAction (ν w : ℂ) : ℂ :=
  let t := liftedVariable w
  (1 + t * (t ^ 2 - 1) / (2 * (-ν))) * secondKindNormalized ν ν w +
    t * secondKindNormalizedDerivative ν w / (-ν)

/-- Simplify the reference weight after multiplication by the lifted variable. -/
private lemma liftedVariable_mul_reference {ν w : ℂ} (hw : w ∈ Debye.liftDomain) :
    liftedVariable w * secondKindReference ν w =
      secondKindScale ν * liftedVariable w ^ (1 / 2 : ℂ) * exp (ν * Debye.phaseOnLog w) := by
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  have he : liftedVariable w * liftedVariable w ^ (-(1 / 2) : ℂ) =
      liftedVariable w ^ (1 / 2 : ℂ) := by
    nth_rw 1 [← Complex.cpow_one (liftedVariable w)]
    rw [← Complex.cpow_add _ _ ht, show (1 : ℂ) + -(1 / 2) = 1 / 2 by ring]
  unfold secondKindReference
  rw [← mul_assoc, mul_left_comm, he]

/-- Recover the shifted wave derivative from the weighted derivative. -/
private lemma secondKindDerivativeAction_eq {ν : ℂ} (hν : ν ≠ 0) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    ν * secondKindDerivativeAction ν w =
      -(liftedVariable w * secondKindReference ν w * secondKindWaveDerivative ν w) := by
  have hRt : liftedVariable w * liftedRoot w = 1 := inv_mul_cancel₀ (liftedRoot_ne_zero hw)
  unfold secondKindDerivativeAction secondKindNormalizedDerivative secondKindNormalized
    secondKindReferenceLogDerivative
  field_simp
  linear_combination -(secondKindReference ν w * secondKindWave ν ν w * ν * 2) * (hRt : _)

/-- Evaluate the shifted derivative on the principal branch. -/
private lemma secondKindWaveDerivative_log {ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : 0 < z.re) :
    secondKindWaveDerivative (ν : ℂ) (log z) =
      (ν : ℂ) * z * deriv (besselK (ν : ℂ)) ((ν : ℂ) * z) := by
  let u := log (ν : ℂ) + log z
  have hu : exp u = (ν : ℂ) * z := by
    change exp (log (ν : ℂ) + log z) = _
    rw [Complex.exp_add, Complex.exp_log (ofReal_ne_zero.mpr hν.ne'),
      Complex.exp_log (ne_zero_of_re_pos hz)]
  have hs : exp u ∈ slitPlane := hu.symm ▸ mul_ofReal_mem_slitPlane hν hz
  have hd := (hasDerivAt_besselK (ν : ℂ) hs).differentiableAt.hasDerivAt.comp u
    (Complex.hasDerivAt_exp u)
  have heq : (besselK (ν : ℂ) ∘ exp) =ᶠ[𝓝 u] besselKOnLog (ν : ℂ) := by
    have hu' : u = log ((ν : ℂ) * z) := by
      change log (ν : ℂ) + log z = _
      rw [Complex.log_ofReal_mul hν (ne_zero_of_re_pos hz), ← Complex.ofReal_log hν.le]
    have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show
        0 < ((ν : ℂ) * z).re by
      simpa only [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos hν hz)))
    have hh : u.im ∈ Ioo (-π : ℝ) π := by
      rw [hu', Complex.log_im]
      exact ⟨by linarith only [ha.1, Real.pi_pos], by linarith only [ha.2, Real.pi_pos]⟩
    have hi := Complex.continuous_im.continuousAt.tendsto (x := u)
    filter_upwards [hi.eventually (Ioo_mem_nhds hh.1 hh.2),
      Complex.continuous_exp.continuousAt.tendsto.eventually (isOpen_slitPlane.eventually_mem hs)]
      with q hq hq'
    rw [Function.comp_apply, ← besselKOnLog_log (ν : ℂ) hq', Complex.log_exp hq.1 hq.2.le]
  have h := (hd.congr_of_eventuallyEq heq.symm).deriv
  change deriv (besselKOnLog (ν : ℂ)) u = _
  rw [h, hu, mul_comm (deriv (besselK (ν : ℂ)) ((ν : ℂ) * z))]

/-- Principal branch formula for the weighted derivative. -/
private lemma secondKindDerivativeAction_log {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    secondKindDerivativeAction (ν : ℂ) (log z) =
      -(Real.sqrt (2 * ν / Real.pi) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
        exp ((ν : ℂ) * Debye.phase z) * deriv (besselK (ν : ℂ)) ((ν : ℂ) * z) := by
  have hw : log z ∈ Debye.liftDomain := by
    simpa [ray] using rayArgument_mem_liftDomain hz zero_lt_one
  have hν0 := ofReal_ne_zero.mpr hν.ne'
  apply mul_left_cancel₀ hν0
  rw [secondKindDerivativeAction_eq hν0 hw, ← mul_assoc, liftedVariable_mul_reference hw,
    secondKindWaveDerivative_log hν hz, scale_ofReal hν, phaseOnLog_log hz,
    liftedVariable_half_log_cpow hz, show (-(1 / 4) : ℂ) = -1 / 4 by ring]
  ring

/-- Separate the truncated V series from the second-kind derivative errors. -/
private lemma secondKind_matchedDerivative_eq {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) (w : ℂ) :
    let t := liftedVariable w
    secondKindDerivativeAction ν w - truncatedV (-ν) (N + 1) t =
      (1 + t * (t ^ 2 - 1) / (2 * (-ν))) * secondKindError ν (N + 1) w +
        2 * secondKindFluxCorrection ν (N + 1) w + derivativeCorrection N t / (-ν) ^ (N + 1) := by
  intro t
  have h := derivativeAction_succ (neg_ne_zero.mpr hν) N t
  unfold truncatedDerivativeAction at h
  simp only [secondKindDerivativeAction, secondKindError, secondKindFluxCorrection,
    secondKindScaledDerivativeError]
  linear_combination h

/-- Pointwise estimate for the second-kind derivative remainder. -/
private lemma norm_secondKind_matchedDerivative_le {ν : ℝ} (hν : 1 ≤ ν) (N : ℕ) {w : ℂ} {B M : ℝ}
    (hB : ‖liftedVariable w * (liftedVariable w ^ 2 - 1) / 2‖ ≤ B)
    (hM : ‖derivativeCorrection N (liftedVariable w)‖ ≤ M) :
    let t := liftedVariable w
    ‖secondKindDerivativeAction (ν : ℂ) w - truncatedV (-(ν : ℂ)) (N + 1) t‖ ≤
      (3 + B) * drivenNorm (secondKindCompanion (ν : ℂ) (N + 1))
        (secondKindFluxCorrection (ν : ℂ) (N + 1)) w + M / ν ^ (N + 1) := by
  intro t
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hνc := ofReal_ne_zero.mpr hν0.ne'
  have hb : 0 ≤ B := (norm_nonneg _).trans hB
  have hC : ‖1 + t * (t ^ 2 - 1) / (2 * (-(ν : ℂ)))‖ ≤ 1 + B := by
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [show t * (t ^ 2 - 1) / (2 * (-(ν : ℂ))) = (t * (t ^ 2 - 1) / 2) / -ν by ring,
      norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le]
    exact (div_le_self (norm_nonneg _) hν).trans hB
  have he := secondKindError_norm_le (ν : ℂ) (N + 1) w
  have hy : ‖secondKindFluxCorrection (ν : ℂ) (N + 1) w‖ ≤
      drivenNorm (secondKindCompanion (ν : ℂ) (N + 1))
        (secondKindFluxCorrection (ν : ℂ) (N + 1)) w :=
    le_add_of_nonneg_left (norm_nonneg _)
  rw [secondKind_matchedDerivative_eq hνc]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul, norm_mul, norm_ofNat]
    exact (add_le_add (mul_le_mul hC he (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hy (by norm_num))).trans_eq (by ring)
  · rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le]
    exact div_le_div_of_nonneg_right hM (by positivity)

/-- Uniform sector bound for the matched second-kind derivative error. -/
private lemma exists_norm_secondKind_matchedDerivative_le {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π / 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖secondKindDerivativeAction ν (log z) - truncatedV (-(ν : ℂ)) (N + 1)
        (liftedVariable (log z))‖ ≤ C / ν ^ (N + 1) := by
  obtain ⟨C, hC, hT⟩ := exists_secondKindDrivenNorm_bound hδ hδπ (Nat.succ_pos N)
  let K := (Real.sqrt (Real.sin δ))⁻¹
  have hc : Continuous (fun t : ℂ => t * (t ^ 2 - 1) / 2) := by fun_prop
  have hcor : Continuous (derivativeCorrection N) := by
    have hU : Continuous (Debye.coefficientU N) := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_coefficientU N t).continuousAt
    have hD : Continuous (coefficientDerivative N) := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_deriv_coefficientU N t).continuousAt
    have hf : Continuous flux := by unfold flux; fun_prop
    exact (hc.mul hU).add (hf.mul hD)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hcor.continuousOn
  let B' := max 1 B
  let M' := max 1 M
  have hB' : 0 ≤ B' := zero_le_one.trans (le_max_left _ _)
  have hM' : 0 ≤ M' := zero_le_one.trans (le_max_left _ _)
  refine ⟨(3 + B') * C + M', add_pos_of_pos_of_nonneg
    (mul_pos (by linarith only [hB']) hC) hM', ?_⟩
  intro ν hν z hz harg
  have ht : liftedVariable (log z) ∈ Metric.closedBall (0 : ℂ) K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_liftedVariable_le hδ hz harg
  have hh := norm_secondKind_matchedDerivative_le hν N (B := B') (M := M')
    ((hB _ ht).trans (le_max_right _ _)) ((hM _ ht).trans (le_max_right _ _))
  exact hh.trans (calc
    _ ≤ (3 + B') * (C / ν ^ (N + 1)) + M' / ν ^ (N + 1) := by gcongr; exact hT ν hν z hz harg
    _ = _ := by ring)

/-- Uniform large-order sector remainder for the derivative of Bessel K. -/
private theorem exists_uniform_deriv_besselK_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖-(Real.sqrt (2 * ν / Real.pi) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * deriv (besselK (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  have hbound : ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖secondKindDerivativeAction ν (log z) - truncatedV (-(ν : ℂ)) N
        (liftedVariable (log z))‖ ≤ C / ν ^ N := by
    cases N with
    | zero =>
      obtain ⟨C, hC, he⟩ := exists_norm_secondKind_matchedDerivative_le hδ hδπ 0
      refine ⟨C + 1, by positivity, fun ν hν z hz harg => ?_⟩
      have hh : ‖secondKindDerivativeAction ν (log z) - 1‖ ≤ C / ν := by
        simpa [truncatedV, Debye.coefficientV_def] using he ν hν z hz harg
      simp only [truncatedV, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
      calc
        _ = ‖(secondKindDerivativeAction ν (log z) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖secondKindDerivativeAction ν (log z) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hh.trans (div_le_self hC.le hν)) (by simp)
    | succ k => exact exists_norm_secondKind_matchedDerivative_le hδ hδπ k
  obtain ⟨C, hC, he⟩ := hbound
  refine ⟨C, 1, hC, le_rfl, fun ν hν z hz harg => ?_⟩
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  have hh := he ν hν z hz harg
  rw [secondKindDerivativeAction_log (zero_lt_one.trans_le hν) hzr, liftedVariable_log_cpow hzr,
    truncatedV, sum_div_neg_pow_eq] at hh
  simpa only [show (-(1 / 2) : ℂ) = -1 / 2 by ring] using hh

end DLMF.Bessel.Debye.ComplexExpansion
