/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Fourier.PoissonKernel
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cauchy and Poisson integrals on the upper half-plane

The real and imaginary parts of the normalized Cauchy integral are expressed
through the Poisson kernels. The rescaled Poisson integral extends continuously
to the real axis for bounded continuous data. Jensen's inequality gives its
contraction on each horizontal line.
-/

public noncomputable section

set_option maxHeartbeats 600000

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-- The normalized Cauchy integral of a real function on the real axis. -/
@[expose] def halfPlaneCauchy (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((I / (π : ℂ)) * (f t : ℂ)) / (z - (t : ℂ))

/-- The imaginary part is bounded by the distance to any real point. -/
theorem im_le_norm_sub_ofReal (z : ℂ) (t : ℝ) : z.im ≤ ‖z - (t : ℂ)‖ := by
  calc z.im = (z - (t : ℂ)).im := by simp
    _ ≤ |(z - (t : ℂ)).im| := le_abs_self _
    _ ≤ _ := Complex.abs_im_le_norm _

private lemma halfPlaneCauchy_aestronglyMeasurable {f : ℝ → ℝ} (hf : Integrable f) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ =>
      ((I / (π : ℂ)) * (f t : ℂ)) / (z - (t : ℂ))) volume := by
  have hfc : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hd : Continuous (fun t : ℝ => z - (t : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  exact ((aestronglyMeasurable_const (b := I / (π : ℂ))).mul hfc).div₀ hd.aestronglyMeasurable

private lemma halfPlaneCauchy_integrable {f : ℝ → ℝ} (hf : Integrable f) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun t : ℝ => ((I / (π : ℂ)) * (f t : ℂ)) / (z - (t : ℂ))) := by
  have hm := halfPlaneCauchy_aestronglyMeasurable hf z
  refine (hf.norm.const_mul (1 / (π * z.im))).mono' hm (ae_of_all _ fun t => ?_)
  rw [norm_div, norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_real, Real.norm_eq_abs]
  calc (1 / π * |f t|) / ‖z - (t : ℂ)‖ ≤ (1 / π * |f t|) / z.im :=
      div_le_div_of_nonneg_left (by positivity) hz (im_le_norm_sub_ofReal z t)
    _ = _ := by ring

/-- The Cauchy integral of integrable data is holomorphic above the real axis. -/
theorem halfPlaneCauchy_analyticOnNhd {f : ℝ → ℝ} (hf : Integrable f) :
    AnalyticOnNhd ℂ (halfPlaneCauchy f) {z : ℂ | 0 < z.im} := by
  have hs : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply DifferentiableOn.analyticOnNhd _ hs
  intro z hz
  change 0 < z.im at hz
  let d := z.im / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hb (w : ℂ) (hw : w ∈ ball z d) : d ≤ w.im := by
    have h := (Complex.abs_im_le_norm (w-z)).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hw)
    rw [Complex.sub_im] at h
    dsimp [d] at *
    linarith [neg_abs_le (w.im - z.im)]
  let F (w : ℂ) (t : ℝ) := ((I / (π : ℂ)) * (f t : ℂ)) / (w - (t : ℂ))
  let F' (w : ℂ) (t : ℝ) := -((I / (π : ℂ)) * (f t : ℂ)) / (w - (t : ℂ)) ^ 2
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) := by
    filter_upwards [ball_mem_nhds z hd] with w hw
    exact (halfPlaneCauchy_integrable hf (hd.trans_le (hb w hw))).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' z) volume := by
    have hfc : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have hd' : Continuous (fun t : ℝ => (z - (t : ℂ)) ^ 2) :=
      (continuous_const.sub Complex.continuous_ofReal).pow 2
    exact (((aestronglyMeasurable_const (b := I / (π : ℂ))).mul hfc).neg).div₀
      hd'.aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, ∀ w ∈ ball z d, ‖F' w t‖ ≤ (1 / (π * d ^ 2)) * ‖f t‖ := by
    refine ae_of_all _ fun t w hw => ?_
    have hdn := (hb w hw).trans (im_le_norm_sub_ofReal w t)
    simp only [F', norm_div, norm_neg, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_pow]
    calc (1 / π * |f t|) / ‖w - (t : ℂ)‖ ^ 2 ≤ (1 / π * |f t|) / d ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = _ := by ring
  have hdiff : ∀ᵐ t : ℝ, ∀ w ∈ ball z d, HasDerivAt (F · t) (F' w t) w := by
    refine ae_of_all _ fun t w hw => ?_
    have hn := norm_pos_iff.mp (hd.trans_le ((hb w hw).trans (im_le_norm_sub_ofReal w t)))
    convert (hasDerivAt_const w ((I / (π : ℂ)) * (f t : ℂ))).div
      ((hasDerivAt_id w).sub_const (t : ℂ)) hn using 1
    · rfl
    · simp [F']
  have hdF := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hd)
    hm (halfPlaneCauchy_integrable hf hz) hm' hbound (hf.norm.const_mul _) hdiff).2
  exact hdF.differentiableAt.differentiableWithinAt

/-- A lower bound on the distance to the support bounds the Cauchy integral. -/
theorem halfPlaneCauchy_norm_le {f : ℝ → ℝ} (hf : Integrable f) {z : ℂ}
    {d : ℝ} (hd : 0 < d) (h : ∀ t, f t ≠ 0 → d ≤ ‖z - (t : ℂ)‖) :
    ‖halfPlaneCauchy f z‖ ≤ (1 / (π * d)) * ∫ t, |f t| := by
  have hmaj := hf.norm.const_mul (1 / (π * d))
  have hm := halfPlaneCauchy_aestronglyMeasurable hf z
  have hb : ∀ᵐ t : ℝ, ‖((I / (π : ℂ)) * (f t : ℂ)) / (z - (t : ℂ))‖ ≤
      (1 / (π * d)) * ‖f t‖ := by
    apply ae_of_all
    intro t
    by_cases ht : f t = 0
    · simp [ht]
    simp only [norm_div, norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc (1 / π * |f t|) / ‖z - (t : ℂ)‖ ≤ (1 / π * |f t|) / d :=
        div_le_div_of_nonneg_left (by positivity) hd (h t ht)
      _ = _ := by ring
  have hi := hmaj.mono' hm hb
  calc ‖halfPlaneCauchy f z‖ ≤ ∫ t : ℝ, ‖((I / (π : ℂ)) * (f t : ℂ)) / (z - (t : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (1 / (π * d)) * ‖f t‖ := integral_mono_ae hi.norm hmaj hb
    _ = _ := by simp only [Real.norm_eq_abs, integral_const_mul]

private lemma halfPlaneCauchy_re_im_integrand (z : ℂ) (t a : ℝ) :
    (((I / (π : ℂ)) * (a : ℂ)) / (z - (t : ℂ))).re =
        Real.poissonKernelLine z.re z.im t * a ∧
      (((I / (π : ℂ)) * (a : ℂ)) / (z - (t : ℂ))).im =
        ((z.re - t) / (π * ((t - z.re)^2 + z.im^2))) * a := by
  have hn : normSq (z - (t : ℂ)) = (t - z.re)^2 + z.im^2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have hI : I / (π : ℂ) = (↑(π⁻¹) : ℂ) * I := by
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  rw [hI]
  constructor <;> simp only [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, hn, zero_mul, mul_zero, sub_zero, zero_add, Real.poissonKernelLine]
  all_goals simp only [div_eq_mul_inv, mul_inv_rev]
  all_goals ring

/-- The real part of the Cauchy integral is the Poisson integral. -/
theorem halfPlaneCauchy_re {f : ℝ → ℝ} (hf : Integrable f) {z : ℂ} (hz : 0 < z.im) :
    (halfPlaneCauchy f z).re = ∫ t, Real.poissonKernelLine z.re z.im t * f t := by
  unfold halfPlaneCauchy
  refine (Complex.reCLM.integral_comp_comm (halfPlaneCauchy_integrable hf hz)).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun t => (halfPlaneCauchy_re_im_integrand z t (f t)).1)

/-- The imaginary part of the Cauchy integral is the conjugate Poisson integral. -/
theorem halfPlaneCauchy_im {f : ℝ → ℝ} (hf : Integrable f) {z : ℂ} (hz : 0 < z.im) :
    (halfPlaneCauchy f z).im = ∫ t, ((z.re - t) /
      (π * ((t - z.re)^2 + z.im^2))) * f t := by
  unfold halfPlaneCauchy
  refine (Complex.imCLM.integral_comp_comm (halfPlaneCauchy_integrable hf hz)).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun t => (halfPlaneCauchy_re_im_integrand z t (f t)).2)

/-- The rescaled Poisson integral, extended to the real axis by its boundary data. -/
@[expose] def halfPlanePoisson (f : ℝ → ℝ) (z : ℂ) : ℝ :=
  ∫ u : ℝ, Real.poissonKernelLine 0 1 u * f (z.re + z.im * u)

/-- The rescaled Poisson integral of bounded continuous data is continuous. -/
theorem halfPlanePoisson_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ t, |f t| ≤ B) : Continuous (halfPlanePoisson f) := by
  refine continuous_of_dominated (bound := fun u => B * Real.poissonKernelLine 0 1 u)
    (fun z => ?_) (fun z => ae_of_all _ fun u => ?_)
    ((Real.integrable_poissonKernelLine 0 zero_lt_one).const_mul B)
    (ae_of_all _ fun u => ?_)
  · have hc : Continuous (fun u : ℝ => z.re + z.im * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact ((Real.continuous_poissonKernelLine 0 zero_lt_one).mul
      (hf.comp hc)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.poissonKernelLine_nonneg 0 zero_lt_one u), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.poissonKernelLine_nonneg 0 zero_lt_one u)
  · have hc : Continuous (fun z : ℂ => z.re + z.im * u) :=
      Complex.continuous_re.add (Complex.continuous_im.mul continuous_const)
    exact continuous_const.mul (hf.comp hc)

/-- On the real axis the rescaled Poisson integral equals its boundary data. -/
theorem halfPlanePoisson_on_real (f : ℝ → ℝ) {z : ℂ} (hz : z.im = 0) :
    halfPlanePoisson f z = f z.re := by
  simp only [halfPlanePoisson, hz, zero_mul, add_zero, integral_mul_const,
    Real.integral_poissonKernelLine_univ (0 : ℝ) zero_lt_one, one_mul]

/-- At positive height the rescaled Poisson integral has the usual kernel. -/
theorem halfPlanePoisson_eq_integral {f : ℝ → ℝ} {z : ℂ} (hz : 0 < z.im) :
    halfPlanePoisson f z = ∫ t, Real.poissonKernelLine z.re z.im t * f t := by
  let G (t : ℝ) := Real.poissonKernelLine z.re z.im t * f t
  have he := (measurePreserving_add_left volume z.re).integral_comp
    (MeasurableEquiv.addLeft z.re).measurableEmbedding G
  have hd := Measure.integral_comp_div (fun t => G (z.re + t)) z.im⁻¹
  simp only [div_inv_eq_mul, abs_inv, abs_of_pos hz, smul_eq_mul] at hd
  have h (u : ℝ) :
      Real.poissonKernelLine 0 1 u = z.im * Real.poissonKernelLine z.re z.im (z.re + u * z.im) := by
    unfold Real.poissonKernelLine
    rw [add_sub_cancel_left, sub_zero, one_pow, mul_pow]
    have hden : 0 < π * (u ^ 2 * z.im ^ 2 + z.im ^ 2) := by positivity
    have hden' : 0 < π * (u ^ 2 + 1) := by positivity
    field_simp [hden.ne', hden'.ne']
  have hscale : (∫ t, G (z.re + z.im * t)) = z.im⁻¹ * ∫ t, G (z.re + t) := by
    simpa only [mul_comm z.im, inv_inv] using hd
  calc
    halfPlanePoisson f z = z.im * (∫ u, G (z.re + z.im * u)) := by
      unfold halfPlanePoisson
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [h u, ← mul_assoc, mul_comm u z.im]
    _ = (∫ t, G (z.re + t)) := by rw [hscale, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
    _ = _ := he

/-- The Poisson integral of integrable data is harmonic in the upper half-plane. -/
theorem halfPlanePoisson_harmonic {f : ℝ → ℝ} (hf : Integrable f) :
    InnerProductSpace.HarmonicOnNhd (halfPlanePoisson f) {z : ℂ | 0 < z.im} := by
  have h : InnerProductSpace.HarmonicOnNhd
      (fun z => (halfPlaneCauchy f z).re) {z : ℂ | 0 < z.im} :=
    fun z hz => (halfPlaneCauchy_analyticOnNhd hf z hz).harmonicAt_re
  intro z hz
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have he : (fun w => (halfPlaneCauchy f w).re) =ᶠ[𝓝 z] halfPlanePoisson f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (halfPlaneCauchy_re hf hw).trans (halfPlanePoisson_eq_integral hw).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds he).mp (h z hz)

private lemma poissonKernelLine_le_inv_norm {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    Real.poissonKernelLine z.re z.im t ≤ 1 / (π * ‖z - (t : ℂ)‖) := by
  have hn := im_le_norm_sub_ofReal z t
  have hnp := hz.trans_le hn
  have he : ‖z - (t : ℂ)‖ ^ 2 = (t - z.re)^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  rw [Real.poissonKernelLine, ← he, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc z.im * (π * ‖z - (t : ℂ)‖) = π * (z.im * ‖z - (t : ℂ)‖) := by ring
    _ ≤ π * ‖z - (t : ℂ)‖ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hnp.le) Real.pi_pos.le

private lemma abs_poissonKernel_mul_le_of_tail {f : ℝ → ℝ} {z : ℂ}
    {R δ : ℝ} (hz : 0 < z.im) (hRpos : 0 < R) (hzn : 2 * R ≤ ‖z‖) (hδ : 0 < δ)
    (hsmall : ∀ t : ℝ, R ≤ |t| → |f t| ≤ δ) (t : ℝ) :
    ‖Real.poissonKernelLine z.re z.im t * f t‖ ≤
      (1 / (π * R)) * |f t| + δ * Real.poissonKernelLine z.re z.im t := by
  let P := Real.poissonKernelLine z.re z.im
  have hPN := Real.poissonKernelLine_nonneg z.re hz t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ P t from hPN)]
  by_cases ht : R ≤ |t|
  · calc P t * |f t| ≤ (δ) * P t := by
          rw [mul_comm (δ)]
          exact mul_le_mul_of_nonneg_left (hsmall t ht) hPN
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hdist : R ≤ ‖z - (t : ℂ)‖ := by
      have h := norm_add_le (z - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
      linarith [lt_of_not_ge ht]
    have hPb : P t ≤ 1 / (π * R) := (poissonKernelLine_le_inv_norm hz t).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le))
    calc P t * |f t| ≤ (1 / (π * R)) * |f t| :=
          mul_le_mul_of_nonneg_right hPb (abs_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) hPN)

/-- The Poisson integral of data vanishing at infinity also vanishes there. -/
theorem halfPlanePoisson_decay {f : ℝ → ℝ} (hf : Integrable f)
    (hvan : ∀ ε > (0 : ℝ), ∃ R > 0, ∀ t : ℝ, R ≤ |t| → |f t| ≤ ε) {ε : ℝ}
    (hε : 0 < ε) : ∃ R > 0, ∀ z, 0 ≤ z.im → R ≤ ‖z‖ → |halfPlanePoisson f z| ≤ ε := by
  obtain ⟨R₀, hR₀, hsmall⟩ := hvan (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := exists_gt (max R₀ ((∫ t, |f t|) / (π * (ε / 2))))
  have hRpos := hR₀.trans_le ((le_max_left _ _).trans hR.le)
  have hRbound : ((1 / (π * R)) * ∫ t, |f t|) ≤ ε / 2 := by
    have h := ((le_max_right _ _).trans hR.le)
    rw [div_le_iff₀ (by positivity : 0 < π * (ε / 2))] at h
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < π * R)]
    nlinarith
  refine ⟨2 * R, by positivity, fun z hz hzn => ?_⟩
  rcases hz.eq_or_lt with hz | hz
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz.symm)
    have hzn' : 2 * R ≤ |z.re| := by
      calc 2 * R ≤ ‖z‖ := hzn
        _ = ‖(z.re : ℂ)‖ := congrArg norm hz'
        _ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [halfPlanePoisson_on_real f hz.symm]
    have hr : R₀ ≤ |z.re| := by
      linarith [le_max_left R₀ ((∫ t, |f t|) / (π * (ε / 2)))]
    exact (hsmall z.re hr).trans (by linarith)
  rw [halfPlanePoisson_eq_integral hz]
  let P := Real.poissonKernelLine z.re z.im
  have hP := Real.integrable_poissonKernelLine z.re hz
  have hPf : Integrable (fun t => P t * f t) := by
    refine (hf.norm.const_mul (1 / (π * z.im))).mono'
      ((Real.continuous_poissonKernelLine z.re hz).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.poissonKernelLine_nonneg _ hz _), P]
    exact mul_le_mul_of_nonneg_right (Real.poissonKernelLine_le _ hz _) (abs_nonneg _)
  have hb (t : ℝ) := abs_poissonKernel_mul_le_of_tail hz hRpos hzn (half_pos hε)
    (fun t ht => hsmall t ((le_max_left _ _).trans (hR.le.trans ht))) t
  have hfa : Integrable (fun t => |f t|) := hf.norm
  change |∫ t, P t * f t| ≤ ε
  calc |∫ t, P t * f t| ≤ ∫ t, ‖P t * f t‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => P t * f t)
    _ ≤ ∫ t, (1 / (π * R)) * |f t| + (ε / 2) * P t :=
        integral_mono hPf.norm ((hfa.const_mul _).add (hP.const_mul _)) hb
    _ = (1 / (π * R)) * (∫ t, |f t|) + ε / 2 := by
        rw [integral_add (hfa.const_mul _) (hP.const_mul _), integral_const_mul, integral_const_mul,
          Real.integral_poissonKernelLine_univ _ hz, mul_one]
    _ ≤ _ := by linarith

end Complex

namespace Real

private def standardPoissonMeasure : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (Real.poissonKernelLine 0 1 u)

private instance : IsProbabilityMeasure standardPoissonMeasure := by
  constructor
  unfold standardPoissonMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (Real.integrable_poissonKernelLine 0 zero_lt_one)
    (ae_of_all _ (Real.poissonKernelLine_nonneg 0 zero_lt_one))
  rw [Real.integral_poissonKernelLine_univ 0 zero_lt_one, ENNReal.ofReal_one] at h
  exact h.symm

private lemma integral_standardPoissonMeasure (g : ℝ → ℝ) :
    (∫ u, g u ∂standardPoissonMeasure) = ∫ u, Real.poissonKernelLine 0 1 u * g u := by
  unfold standardPoissonMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((Real.continuous_poissonKernelLine 0 zero_lt_one).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (Real.poissonKernelLine_nonneg _ zero_lt_one _), smul_eq_mul]

private lemma integrable_prod_add_right_of_integrable {g : ℝ → ℝ} (hg : Integrable g)
    (hgc : Continuous g) (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    Integrable (fun z : ℝ × ℝ => g (z.1 + y * z.2)) ((volume : Measure ℝ).prod ν) := by
  let G (z : ℝ × ℝ) := g (z.1 + y * z.2)
  have hc : Continuous G := hgc.comp (continuous_fst.add (continuous_const.mul continuous_snd))
  apply (integrable_prod_iff' (μ := (volume : Measure ℝ)) (ν := ν)
    hc.aestronglyMeasurable).mpr
  have hpres (u : ℝ) : MeasurePreserving (fun x : ℝ => x + y * u) volume volume :=
    measurePreserving_add_right _ _
  have hsec (u : ℝ) : Integrable (fun x : ℝ => G (x,u)) volume := by
    change Integrable (g ∘ fun x : ℝ => x + y * u) volume
    exact (hpres u).integrable_comp_of_integrable hg
  refine ⟨ae_of_all _ hsec, ?_⟩
  have hconst (u : ℝ) : (∫ x : ℝ, ‖G (x,u)‖) = ∫ t : ℝ, ‖g t‖ :=
    (hpres u).integral_comp
      (MeasurableEquiv.addRight (y * u)).measurableEmbedding (fun t : ℝ => ‖g t‖)
  simp_rw [hconst]
  exact integrable_const _

private lemma poisson_average_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ t, |f t| ≤ B)
    {x y : ℝ} (hfi : Integrable (fun u => f (x + y * u)) standardPoissonMeasure) :
    |∫ u, f (x + y * u) ∂standardPoissonMeasure| ^ p ≤
      ∫ u, |f (x + y * u)| ^ p ∂standardPoissonMeasure := by
  let ν := standardPoissonMeasure
  let m (x : ℝ) := ∫ u, f (x + y * u) ∂ν
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  let g (u : ℝ) := |f (x + y * u)|
  have hgc : Continuous g := (hf.comp
    (continuous_const.add (continuous_const.mul continuous_id))).abs
  have hgi : Integrable (fun u => g u ^ p) ν := by
    refine (integrable_const (B ^ p)).mono'
      ((Real.continuous_rpow_const hp₀).comp hgc).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hB _) hp₀
  have hb : |m x| ≤ ∫ u, g u ∂ν := by
    simpa only [m, g, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := ν) (fun u : ℝ => f (x + y * u)))
  calc |m x| ^ p ≤ (∫ u, g u ∂ν) ^ p := Real.rpow_le_rpow (abs_nonneg _) hb hp₀
    _ ≤ _ := (convexOn_rpow hp).map_integral_le
      (Real.continuous_rpow_const hp₀).continuousOn isClosed_Ici
      (ae_of_all _ fun u => show 0 ≤ g u from abs_nonneg _) hfi.norm hgi

/-- Poisson averaging contracts the integral of the `p`-th power. -/
theorem integrable_rpow_poissonMean_and_le {p : ℝ} (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ t, |f t| ≤ B)
    (hfi : Integrable fun t => |f t| ^ p) (y : ℝ) :
    Integrable (fun x : ℝ => |∫ u, Real.poissonKernelLine 0 1 u * f (x + y * u)| ^ p) ∧
      ∫ x : ℝ, |∫ u, Real.poissonKernelLine 0 1 u * f (x + y * u)| ^ p ≤ ∫ t, |f t| ^ p := by
  let ν := standardPoissonMeasure
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure standardPoissonMeasure)
  let m (x : ℝ) := ∫ u, f (x + y * u) ∂ν
  let G (xu : ℝ × ℝ) := |f (xu.1 + y * xu.2)| ^ p
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hGc : Continuous G := by
    have hc : Continuous (fun xu : ℝ × ℝ => xu.1 + y * xu.2) :=
      continuous_fst.add (continuous_const.mul continuous_snd)
    exact (Real.continuous_rpow_const hp₀).comp (hf.comp hc).abs
  have hmi (x : ℝ) : Integrable (fun u => f (x + y * u)) ν := by
    have hc : Continuous (fun u => f (x + y * u)) := hf.comp
      (continuous_const.add (continuous_const.mul continuous_id))
    exact (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => hB _)
  have hGi : Integrable G (volume.prod ν) :=
    integrable_prod_add_right_of_integrable hfi ((Real.continuous_rpow_const hp₀).comp hf.abs) ν y
  have hstay (x : ℝ) : |m x| ^ p ≤ ∫ u, G (x,u) ∂ν :=
    poisson_average_rpow_le hp hf hB (hmi x)
  have hm' : Continuous m := by
    refine continuous_of_dominated (bound := fun _ => B) (fun x => (hmi x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun u => hB _) (integrable_const _) (ae_of_all _ fun u => ?_)
    exact hf.comp (continuous_id.add continuous_const)
  have hmi' : Integrable (fun x => |m x| ^ p) := by
    apply hGi.integral_prod_left.mono' ((Real.continuous_rpow_const hp₀).comp
      hm'.abs).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖|m x| ^ p‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hstay x
  have H := integral_mono hmi' hGi.integral_prod_left hstay
  have he : (∫ x, ∫ u, G (x,u) ∂ν) = ∫ t, |f t| ^ p := by
    rw [integral_integral_swap hGi]
    have he' (u : ℝ) : (∫ x, G (x,u)) = ∫ t, |f t| ^ p :=
      (measurePreserving_add_right volume (y * u)).integral_comp
        (MeasurableEquiv.addRight (y * u)).measurableEmbedding (fun t => |f t| ^ p)
    simp_rw [he', integral_const, probReal_univ, one_smul]
  rw [he] at H
  have hme (x : ℝ) : m x = ∫ u, Real.poissonKernelLine 0 1 u * f (x + y * u) :=
    integral_standardPoissonMeasure _
  exact ⟨by simpa only [hme] using hmi', by simpa only [hme] using H⟩

end Real
