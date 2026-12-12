/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Fourier.HilbertRiesz
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import DLMFMathlib.Analysis.Fourier.Pichorides.RealEstimate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Pichorides' inequality on the real line

The sharp lower-exponent bound for real continuous data extends to complex data
by averaging rotations. Density gives the regularized bound on `L^p` and skew
symmetry gives the upper-exponent bound by duality. Fatou's lemma then gives
the same bound for the almost-everywhere boundary limit.
-/

public noncomputable section

set_option maxHeartbeats 900000

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Complex

private def rotatedRealPart (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp ((θ : ℂ) * I) * z).re

private lemma abs_rotatedRealPart_le (θ : ℝ) (z : ℂ) : |rotatedRealPart θ z| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_exp, Complex.mul_re]
  simp

private def angularMeanFactor (p : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| ^ p

private lemma angularMeanFactor_pos {p : ℝ} (hp : 0 ≤ p) : 0 < angularMeanFactor p :=
  intervalIntegral.integral_pos (by positivity)
    (((Real.continuous_rpow_const hp).comp Real.continuous_cos.abs).continuousOn)
    (fun θ _ => Real.rpow_nonneg (abs_nonneg _) _)
    ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

private lemma rotatedRealPart_eq_norm_mul_cos (θ : ℝ) (z : ℂ) :
    rotatedRealPart θ z = ‖z‖ * Real.cos (θ + z.arg) := by
  unfold rotatedRealPart
  calc (Complex.exp ((θ : ℂ) * I) * z).re =
      (Complex.exp ((θ : ℂ) * I) * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I))).re := by
        rw [norm_mul_exp_arg_mul_I]
    _ = (((‖z‖ : ℂ) * Complex.exp (((θ + z.arg : ℝ) : ℂ) * I))).re := by
      push_cast
      rw [add_mul, Complex.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]

private lemma integral_rotatedRealPart_rpow {p : ℝ} (z : ℂ) :
    (∫ θ in Ioc (0 : ℝ) (2 * π), |rotatedRealPart θ z| ^ p) = angularMeanFactor p * ‖z‖ ^ p := by
  let G (θ : ℝ) := |Real.cos θ| ^ p
  have hperiod : Function.Periodic G (2 * π) := fun θ => by
    simp only [G, Real.cos_periodic θ]
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ (2 : ℝ) * π)]
  simp_rw [rotatedRealPart_eq_norm_mul_cos, abs_mul, abs_of_nonneg (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (abs_nonneg _), intervalIntegral.integral_const_mul]
  change ‖z‖ ^ p * (∫ θ in (0 : ℝ)..(2 * π), G (θ + z.arg)) = _
  rw [intervalIntegral.integral_comp_add_right]
  have h := hperiod.intervalIntegral_add_eq z.arg 0
  rw [mul_comm, angularMeanFactor]
  congr 1
  simpa only [zero_add, add_zero, add_comm] using h

private lemma integral_norm_rpow_le_of_rotations {f g : ℝ → ℂ} {p A : ℝ} (hp : 0 ≤ p)
    (hf : Continuous f) (hg : Continuous g) (hfi : Integrable fun x => ‖f x‖ ^ p)
    (hgi : Integrable fun x => ‖g x‖ ^ p)
    (h : ∀ θ : ℝ, (∫ x, |rotatedRealPart θ (g x)| ^ p) ≤
      A * ∫ x, |rotatedRealPart θ (f x)| ^ p) :
    (∫ x, ‖g x‖ ^ p) ≤ A * ∫ x, ‖f x‖ ^ p := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2 * π))
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let J (u : ℝ → ℂ) (z : ℝ × ℝ) := |rotatedRealPart z.1 (u z.2)| ^ p
  have hJ (u : ℝ → ℂ) (hu : Continuous u) (hui : Integrable fun x => ‖u x‖ ^ p) :
      Integrable (J u) (ν.prod volume) := by
    have hc : Continuous (J u) := by
      have hθ : Continuous (fun z : ℝ × ℝ => Complex.exp ((z.1 : ℂ) * I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul_const _)
      exact (Real.continuous_rpow_const hp).comp
        (Complex.continuous_re.comp (hθ.mul (hu.comp continuous_snd))).abs
    have hm : AEStronglyMeasurable (J u) (ν.prod (volume : Measure ℝ)) :=
      hc.aestronglyMeasurable
    refine (hui.comp_snd ν).mono' hm (ae_of_all _ fun z => ?_)
    change ‖J u z‖ ≤ ‖u z.2‖ ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_rotatedRealPart_le _ _) hp
  have hswap (u : ℝ → ℂ) (hu : Integrable (J u) (ν.prod volume)) :
      (∫ θ, ∫ x, J u (θ,x) ∂volume ∂ν) = angularMeanFactor p * ∫ x, ‖u x‖ ^ p := by
    rw [integral_integral_swap hu]
    simp only [J, ν, integral_rotatedRealPart_rpow, integral_const_mul]
  have hm := integral_mono (hJ g hg hgi).integral_prod_left
    ((hJ f hf hfi).integral_prod_left.const_mul A) h
  rw [integral_const_mul, hswap g (hJ g hg hgi), hswap f (hJ f hf hfi)] at hm
  exact le_of_mul_le_mul_left ((mul_left_comm A _ _).symm ▸ hm) (angularMeanFactor_pos hp)

end Complex

namespace Real

/-- Convolution on the real line with the conjugate Poisson kernel at height `y`. -/
@[expose] def conjugatePoissonIntegral (y : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t

private lemma conjugatePoissonKernelLine_abs_le (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    |Real.conjugatePoissonKernelLine x y t| ≤ (1 + y⁻¹) / π / (1 + ‖t - x‖) := by
  let a := |t - x|
  have ha : 0 ≤ a := abs_nonneg _
  have hs : (t - x)^2 = a^2 := (sq_abs _).symm
  have hd : 0 < a^2 + y^2 := by positivity
  have hpi : 0 < π := Real.pi_pos
  rw [Real.conjugatePoissonKernelLine, abs_mul, abs_inv, abs_of_pos hpi, abs_div, hs,
    abs_of_pos hd, Real.norm_eq_abs]
  change π⁻¹ * (a / (a^2 + y^2)) ≤ (1 + y⁻¹) / π / (1 + a)
  have he : a ≤ y⁻¹ * (a^2 + y^2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hy]
    nlinarith [sq_nonneg (a - y)]
  have he' : a * (1 + a) ≤ (1 + y⁻¹) * (a^2 + y^2) := by
    nlinarith [sq_nonneg y]
  calc
    π⁻¹ * (a / (a^2 + y^2)) = (a / (a^2 + y^2)) / π := by ring
    _ ≤ ((1 + y⁻¹) / (1 + a)) / π := by
      exact div_le_div_of_nonneg_right ((div_le_div_iff₀ hd (by positivity)).mpr he') hpi.le
    _ = _ := by ring

private lemma continuous_conjugatePoissonKernelLine {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : ℝ × ℝ => Real.conjugatePoissonKernelLine z.1 y z.2) := by
  unfold Real.conjugatePoissonKernelLine
  apply continuous_const.mul
  have hs : Continuous (fun z : ℝ × ℝ => z.2 - z.1) :=
    continuous_snd.sub continuous_fst
  refine hs.div ((hs.pow 2).add continuous_const) fun z => ?_
  exact (by positivity : 0 < (z.2 - z.1)^2 + y^2).ne'

private lemma continuous_ofReal_conjugatePoissonKernelLine {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : ℝ × ℝ => (Real.conjugatePoissonKernelLine z.1 y z.2 : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_conjugatePoissonKernelLine hy)

private lemma continuous_cast_conjugatePoissonKernel_of_continuous_sub {d : ℝ → ℝ}
    (hd : Continuous d) {y : ℝ} (hy : 0 < y) :
    Continuous (fun t : ℝ => ((π⁻¹ * (d t / ((d t)^2 + y^2)) : ℝ) : ℂ)) := by
  have hh : Continuous (fun t : ℝ => (d t)^2 + y^2) := (hd.pow 2).add continuous_const
  have hdiv : Continuous (fun t : ℝ => d t / ((d t)^2 + y^2)) :=
    hd.div hh fun t => (by positivity : 0 < (d t)^2 + y^2).ne'
  exact Complex.continuous_ofReal.comp (continuous_const.mul hdiv)

private lemma continuous_conjugatePoissonKernelLine_right (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun t : ℝ => (Real.conjugatePoissonKernelLine x y t : ℂ)) :=
  continuous_cast_conjugatePoissonKernel_of_continuous_sub
    (d := fun t : ℝ => t - x) (continuous_id.sub continuous_const) hy

private lemma conjugatePoissonKernel_mul_integrable {f : ℝ → ℂ} (hf : Integrable f)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => (Real.conjugatePoissonKernelLine x y t : ℂ) * f t) := by
  let M := (1 + y⁻¹) / π
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : AEStronglyMeasurable (fun t : ℝ => (Real.conjugatePoissonKernelLine x y t : ℂ))
      volume := (continuous_conjugatePoissonKernelLine_right x hy).aestronglyMeasurable
  refine (hf.norm.const_mul M).mono' (hK.mul hf.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((conjugatePoissonKernelLine_abs_le x t hy).trans
    (div_le_self hM (le_add_of_nonneg_right (norm_nonneg _)))) (norm_nonneg _)

private lemma memLp_conjugatePoissonKernelLine (x : ℝ) {y q : ℝ} (hy : 0 < y) (hq : 1 < q) :
    MemLp (fun t => (Real.conjugatePoissonKernelLine x y t : ℂ)) (ENNReal.ofReal q) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let K (t : ℝ) : ℂ := (Real.conjugatePoissonKernelLine x y t : ℂ)
  have hc : Continuous K := continuous_conjugatePoissonKernelLine_right x hy
  have hm : AEStronglyMeasurable K volume := hc.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hq₀).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq₀.le]
  let M := (1 + y⁻¹) / π
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have H : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-q)) :=
    integrable_one_add_norm (by simpa using hq)
  have hshift : Integrable (fun t : ℝ => (1 + ‖t - x‖) ^ (-q)) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_of_integrable H
  have hc' : Continuous (fun t => ‖K t‖ ^ q) := hc.norm.rpow_const (fun _ => Or.inr hq₀.le)
  refine (hshift.const_mul (M ^ q)).mono' hc'.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hnorm : ‖K t‖ = |Real.conjugatePoissonKernelLine x y t| := by
    exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm]
  have hb := Real.rpow_le_rpow (abs_nonneg _) (conjugatePoissonKernelLine_abs_le x t hy) hq₀.le
  rwa [Real.div_rpow hM (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hb

private lemma aestronglyMeasurable_conjugatePoissonIntegral {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (y : ℝ) :
    AEStronglyMeasurable (conjugatePoissonIntegral y f) volume := by
  let g := hf.mk f
  have hgm : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hK : Measurable (fun z : ℝ × ℝ =>
      (Real.conjugatePoissonKernelLine z.1 y z.2 : ℂ)) := by
    unfold Real.conjugatePoissonKernelLine
    fun_prop
  have he (x : ℝ) : conjugatePoissonIntegral y f x = conjugatePoissonIntegral y g x :=
    integral_congr_ae (hf.ae_eq_mk.mono fun t ht => by
      change (Real.conjugatePoissonKernelLine x y t : ℂ) * f t =
        (Real.conjugatePoissonKernelLine x y t : ℂ) * g t
      rw [ht])
  have hg : StronglyMeasurable (conjugatePoissonIntegral y g) :=
    (hK.mul (hgm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  exact hg.aestronglyMeasurable.congr (ae_of_all _ (fun x => (he x).symm))

private lemma conjugatePoissonIntegral_sub {p q : ℝ}
    (hpq : p.HolderConjugate q) {f g : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p))
    (hg : MemLp g (ENNReal.ofReal p)) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    conjugatePoissonIntegral y (f - g) x =
      conjugatePoissonIntegral y f x - conjugatePoissonIntegral y g x := by
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  have hk := memLp_conjugatePoissonKernelLine x hy hpq.symm.lt
  have H (u : ℝ → ℂ) (hu : MemLp u (ENNReal.ofReal p)) :
      Integrable (fun t => (Real.conjugatePoissonKernelLine x y t : ℂ) * u t) :=
    (memLp_one_iff_integrable.mp (hk.mul hu))
  simp only [conjugatePoissonIntegral, Pi.sub_apply, mul_sub]
  exact integral_sub (H f hf) (H g hg)

private lemma eLpNorm_le_of_rpow_integral_le {f g : ℝ → ℂ} {p A : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p))
    (h : (∫ x, ‖g x‖ ^ p) ≤ A ^ p * ∫ t, ‖f t‖ ^ p) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop := ENNReal.ofReal_ne_top (r := p)
  rw [hg.eLpNorm_eq_integral_rpow_norm hp₀ hptop, hf.eLpNorm_eq_integral_rpow_norm hp₀ hptop,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ∫ x, ‖g x‖ ^ p) h (by positivity : 0 ≤ p⁻¹)
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (by positivity), ← Real.rpow_mul hA,
    mul_inv_cancel₀ hp.ne', Real.rpow_one] at hm
  exact hm

private lemma exists_compactSupport_approximation {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) :
    ∃ g : ℕ → ℝ → ℂ, (∀ n, HasCompactSupport (g n)) ∧ (∀ n, Continuous (g n)) ∧
      Tendsto (fun n => eLpNorm (g n - f) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (g n) p volume) atTop (𝓝 (eLpNorm f p volume)) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let F : Lp ℂ p (volume : Measure ℝ) := hf.toLp f
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) hpt
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hd F)
  choose g hsg hgc hgd using hs
  have hnorm (n : ℕ) : eLpNorm (g n) p volume = ‖s n‖ₑ :=
    (eLpNorm_congr_ae (hsg n).symm).trans (Lp.eNorm_def _).symm
  have hF : eLpNorm f p volume = ‖F‖ₑ :=
    (eLpNorm_congr_ae hf.coeFn_toLp.symm).trans (Lp.eNorm_def _).symm
  refine ⟨g, hgc, fun n => (hgd n).continuous, ?_, ?_⟩
  · have H := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' s F).mp hlim
    refine H.congr fun n => ?_
    exact eLpNorm_congr_ae ((hsg n).sub hf.coeFn_toLp)
  · simpa only [hnorm, hF] using hlim.eNorm

private lemma conjugatePoissonIntegral_tendsto_of_approximation {p q : ℝ}
    (hpq : p.HolderConjugate q) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p))
    {g : ℕ → ℝ → ℂ} (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p))
    (hlim : Tendsto (fun n => eLpNorm (g n - f) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun n => conjugatePoissonIntegral y (g n) x) atTop
      (𝓝 (conjugatePoissonIntegral y f x)) := by
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  let K (t : ℝ) : ℂ := (Real.conjugatePoissonKernelLine x y t : ℂ)
  have hk : MemLp K (ENNReal.ofReal q) := memLp_conjugatePoissonKernelLine x hy hpq.symm.lt
  rw [tendsto_iff_edist_tendsto_0]
  have H := ENNReal.Tendsto.const_mul (a := eLpNorm K (ENNReal.ofReal q) volume)
    hlim (Or.inr hk.eLpNorm_ne_top)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => edist (conjugatePoissonIntegral y (g n) x) (conjugatePoissonIntegral y f x))
    (g := fun _ => (0 : ℝ≥0∞)) tendsto_const_nhds H (fun _ => bot_le) fun n => ?_
  dsimp only
  rw [eDist_eq_eNorm_sub, ← conjugatePoissonIntegral_sub hpq (hg n) hf hy x]
  exact TauCeti.enorm_integral_mul_le (u := K) (v := g n - f)
    (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)

private lemma conjugatePoisson_bound_extend {p A : ℝ} (hp : 1 < p)
    {y : ℝ} (hy : 0 < y)
    (h : ∀ g : ℝ → ℂ, Continuous g → HasCompactSupport g →
      eLpNorm (conjugatePoissonIntegral y g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm g (ENNReal.ofReal p) volume)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p)) :
    MemLp (conjugatePoissonIntegral y f) (ENNReal.ofReal p) ∧
      eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨g, hgc, hgd, hlim, hnorm⟩ :=
    exists_compactSupport_approximation hp₁ ENNReal.ofReal_ne_top hf
  have hgp (n : ℕ) : MemLp (g n) (ENNReal.ofReal p) :=
    (hgd n).memLp_of_hasCompactSupport (hgc n)
  have ht := conjugatePoissonIntegral_tendsto_of_approximation
    (Real.HolderConjugate.conjExponent hp) hf hgp hlim hy
  have hm := aestronglyMeasurable_conjugatePoissonIntegral hf.aestronglyMeasurable y
  have hu (n : ℕ) := aestronglyMeasurable_conjugatePoissonIntegral
    (hgp n).aestronglyMeasurable y
  have hn := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hnorm
    (Or.inr ENNReal.ofReal_ne_top)
  have hbound : eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm hu _ hm (ae_of_all _ ht)).trans
      ((Filter.liminf_le_liminf (Eventually.of_forall fun n => h (g n) (hgd n) (hgc n))).trans_eq
        hn.liminf_eq)
  have hmem : MemLp (conjugatePoissonIntegral y f) (ENNReal.ofReal p) :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨hmem, hbound⟩

private lemma continuous_conjugatePoissonIntegral {f : ℝ → ℂ} (hf : Integrable f)
    {y : ℝ} (hy : 0 < y) : Continuous (conjugatePoissonIntegral y f) := by
  let M := (1 + y⁻¹) / π
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine continuous_of_dominated
    (F := fun x t : ℝ => (Real.conjugatePoissonKernelLine x y t : ℂ) * f t)
    (bound := fun t => M * ‖f t‖) (fun x => (conjugatePoissonKernel_mul_integrable hf x hy).1)
    (fun x => ae_of_all _ fun t => ?_) (hf.norm.const_mul M) (ae_of_all _ fun t => ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((conjugatePoissonKernelLine_abs_le x t hy).trans
      (div_le_self hM (le_add_of_nonneg_right (norm_nonneg _)))) (norm_nonneg _)
  · have hc : Continuous (fun x : ℝ => (Real.conjugatePoissonKernelLine x y t : ℂ)) :=
      continuous_cast_conjugatePoissonKernel_of_continuous_sub
        (d := fun x : ℝ => t - x) (continuous_const.sub continuous_id) hy
    exact hc.mul_const _

private lemma conjugatePoissonIntegral_memLp_of_compactSupport {f : ℝ → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    MemLp (conjugatePoissonIntegral y f) (ENNReal.ofReal p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hcont := continuous_conjugatePoissonIntegral hf hy
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp₀.le]
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let S := max R 0
  have hS : 0 ≤ S := le_max_right _ _
  let M := (1 + y⁻¹) / π
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L := M * (1 + S)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb (x t : ℝ) : ‖(Real.conjugatePoissonKernelLine x y t : ℂ) * f t‖ ≤
      (L / (1 + ‖x‖)) * ‖f t‖ := by
    by_cases hz : f t = 0
    · simp [hz]
    have ht : ‖t‖ ≤ S := (hR t (subset_tsupport _ (Function.mem_support.mpr hz))).trans
      (le_max_left _ _)
    have htri := norm_add_le t (x-t)
    rw [add_sub_cancel, norm_sub_rev x t] at htri
    have H : 1 + ‖x‖ ≤ (1 + S) * (1 + ‖t-x‖) := by
      nlinarith [mul_nonneg hS (norm_nonneg (t-x))]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (conjugatePoissonKernelLine_abs_le x t hy).trans ?_
    dsimp only [L]
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left H hM
  let C := L * ∫ t, ‖f t‖
  have hC : 0 ≤ C := mul_nonneg hL (integral_nonneg (fun _ => norm_nonneg _))
  have hb' (x : ℝ) : ‖conjugatePoissonIntegral y f x‖ ≤ C / (1 + ‖x‖) := by
    let g (t : ℝ) := (Real.conjugatePoissonKernelLine x y t : ℂ) * f t
    have hmajor := hf.norm.const_mul (L / (1 + ‖x‖))
    have hg : Integrable g := conjugatePoissonKernel_mul_integrable hf x hy
    calc
      ‖conjugatePoissonIntegral y f x‖ ≤ ∫ t, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (L / (1 + ‖x‖)) * ‖f t‖ := integral_mono hg.norm hmajor (hb x)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  have H : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-p)) :=
    integrable_one_add_norm (by simpa using hp)
  have hm : Continuous (fun x => ‖conjugatePoissonIntegral y f x‖ ^ p) :=
    hcont.norm.rpow_const (fun _ => Or.inr hp₀.le)
  refine (H.const_mul (C ^ p)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have he := Real.rpow_le_rpow (norm_nonneg _) (hb' x) hp₀.le
  rwa [Real.div_rpow hC (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at he

private lemma conjugatePoissonIntegral_realPart {f : ℝ → ℂ} (hf : Integrable f)
    {y : ℝ} (hy : 0 < y) (θ x : ℝ) :
    rotatedRealPart θ (conjugatePoissonIntegral y f x) =
      ∫ t : ℝ, Real.conjugatePoissonKernelLine x y t * rotatedRealPart θ (f t) := by
  let a := Complex.exp ((θ : ℂ) * I)
  let K (t : ℝ) := Real.conjugatePoissonKernelLine x y t
  let G (t : ℝ) := (K t : ℂ) * f t
  have hi : Integrable G := conjugatePoissonKernel_mul_integrable hf x hy
  change (a * ∫ t, G t).re = _
  rw [← integral_const_mul]
  refine (Complex.reCLM.integral_comp_comm (hi.const_mul a)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (a * ((K t : ℂ) * f t)).re = K t * (a * f t).re
  rw [mul_left_comm a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma cauchy_im_eq_neg_conjugatePoisson {f : ℝ → ℝ} (hf : Integrable f)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).im =
      -(∫ t, Real.conjugatePoissonKernelLine x y t * f t) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hre : z.re = x := by simp [z, Complex.mul_re]
  have him : z.im = y := by simp [z, Complex.mul_im]
  have h := halfPlaneCauchy_im hf (him.symm ▸ hy)
  change (halfPlaneCauchy f z).im = _
  rw [h, hre, him, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Real.conjugatePoissonKernelLine, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma conjugatePoisson_eLpNorm_low_compact {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {y : ℝ} (hy : 0 < y) {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Real.tan (π / (2 * p))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpi : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hcf
  have hfp : MemLp f (ENNReal.ofReal p) := hf.memLp_of_hasCompactSupport hcf
  have hgp := conjugatePoissonIntegral_memLp_of_compactSupport hfi hcf hp hy
  have hgc := continuous_conjugatePoissonIntegral hfi hy
  have hfi' := (integrable_norm_rpow_iff hfp.aestronglyMeasurable hpi ENNReal.ofReal_ne_top).mpr hfp
  have hgi' := (integrable_norm_rpow_iff hgp.aestronglyMeasurable hpi ENNReal.ofReal_ne_top).mpr hgp
  rw [ENNReal.toReal_ofReal hp₀.le] at hfi' hgi'
  have hangle : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  apply eLpNorm_le_of_rpow_integral_le hp₀
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hangle).le hfp hgp
  refine integral_norm_rpow_le_of_rotations hp₀.le hf hgc hfi' hgi' fun θ => ?_
  let g (t : ℝ) := rotatedRealPart θ (f t)
  have hg : Continuous g := Complex.continuous_re.comp (hf.const_mul _)
  have hcg : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hcf fun t ht =>
    subset_tsupport _ (Function.mem_support.mpr fun h => ht (by simp [g, rotatedRealPart, h]))
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hcg
  have H := (cauchy_horizontal_rpow_bound hp hp₂ hg hcg hy).2
  have he (x : ℝ) : (halfPlaneCauchy g ((x : ℂ) + (y : ℂ) * I)).im =
      -(rotatedRealPart θ (conjugatePoissonIntegral y f x)) :=
    (cauchy_im_eq_neg_conjugatePoisson hgi hy x).trans
      (congrArg Neg.neg (conjugatePoissonIntegral_realPart hfi hy θ x)).symm
  simpa only [he, abs_neg, g] using H

private lemma conjugatePoisson_eLpNorm_low {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {y : ℝ} (hy : 0 < y) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p)) :
    MemLp (conjugatePoissonIntegral y f) (ENNReal.ofReal p) ∧
      eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (Real.tan (π / (2 * p))) * eLpNorm f (ENNReal.ofReal p) volume := by
  exact conjugatePoisson_bound_extend hp hy
    (fun g hg hcg => conjugatePoisson_eLpNorm_low_compact hp hp₂ hy hg hcg) hf

private lemma conjugatePoissonIntegral_skew {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    {y : ℝ} (hy : 0 < y) :
    (∫ x, conjugatePoissonIntegral y f x * g x) = -(∫ t, f t * conjugatePoissonIntegral y g t) := by
  let K (z : ℝ × ℝ) : ℂ := (Real.conjugatePoissonKernelLine z.1 y z.2 : ℂ)
  let G (z : ℝ × ℝ) : ℂ := K z * (f z.2 * g z.1)
  let M := (1 + y⁻¹) / π
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : Continuous K :=
    Complex.continuous_ofReal.comp (continuous_conjugatePoissonKernelLine hy)
  have hKmeas : AEStronglyMeasurable K ((volume : Measure ℝ).prod volume) :=
    hK.aestronglyMeasurable
  have hfm : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2) ((volume : Measure ℝ).prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hgm : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1) ((volume : Measure ℝ).prod volume) :=
    hg.aestronglyMeasurable.comp_fst
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine ((hg.norm.mul_prod hf.norm).const_mul M).mono' (hKmeas.mul (hfm.mul hgm))
      (ae_of_all _ fun z => ?_)
    change ‖K z * (f z.2 * g z.1)‖ ≤ M * (‖g z.1‖ * ‖f z.2‖)
    rw [norm_mul, norm_mul, mul_comm ‖g z.1‖]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [K]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (conjugatePoissonKernelLine_abs_le z.1 z.2 hy).trans
      (div_le_self hM (le_add_of_nonneg_right (norm_nonneg _)))
  have hs (x t : ℝ) : K (x,t) = -K (t,x) := by
    have h : Real.conjugatePoissonKernelLine x y t = -Real.conjugatePoissonKernelLine t y x := by
      unfold Real.conjugatePoissonKernelLine
      rw [show t - x = -(x - t) by ring, neg_sq, neg_div, mul_neg]
    simpa only [K, Complex.ofReal_neg] using congrArg Complex.ofReal h
  calc
    (∫ x, conjugatePoissonIntegral y f x * g x) = ∫ x, ∫ t, G (x,t) := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [conjugatePoissonIntegral, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun t => mul_assoc _ _ _)
    _ = ∫ t, ∫ x, G (x,t) := integral_integral_swap hG
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      rw [conjugatePoissonIntegral, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change K (x,t) * (f t * g x) = -(f t * (K (t,x) * g x))
      rw [hs]
      ring

private lemma tan_conjugateExponent_eq_cot {p q : ℝ} (hpq : p.HolderConjugate q) :
    Real.tan (π / (2 * q)) = Real.cot (π / (2 * p)) := by
  have he : π / (2 * q) = π / 2 - π / (2 * p) := by
    have H := congrArg (fun r : ℝ => π / 2 * r) hpq.inv_add_inv_eq_one
    rw [mul_add, mul_one] at H
    calc
      π / (2 * q) = π / 2 * q⁻¹ := by ring
      _ = π / 2 - π / 2 * p⁻¹ := by linarith
      _ = _ := by ring
  rw [he, Real.tan_pi_div_two_sub, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

private lemma conjugatePoisson_eLpNorm_high_compact {p : ℝ} (hp₂ : 2 < p)
    {y : ℝ} (hy : 0 < y) {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Real.cot (π / (2 * p))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp : 1 < p := one_lt_two.trans hp₂
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq := hpq.symm.lt
  have hq₂ : q < 2 := by
    rw [hpq.conjugate_eq, div_lt_iff₀ (sub_pos.mpr hp)]
    linarith
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hcf
  have h := conjugatePoissonIntegral_memLp_of_compactSupport hfi hcf hp hy
  refine h.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
    (q' := ENNReal.ofReal q) ENNReal.ofReal_ne_top fun g hg => ?_
  have hgi := (SimpleFunc.memLp_iff_integrable
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne' ENNReal.ofReal_ne_top).mp hg
  rw [conjugatePoissonIntegral_skew hfi hgi hy, eNorm_neg]
  obtain ⟨_, hb⟩ := conjugatePoisson_eLpNorm_low hq hq₂ hy hg
  rw [tan_conjugateExponent_eq_cot hpq] at hb
  calc
    ‖∫ t, f t * conjugatePoissonIntegral y g t‖ₑ ≤
        eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (conjugatePoissonIntegral y g) (ENNReal.ofReal q) volume :=
      TauCeti.enorm_integral_mul_le
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal (Real.cot (π / (2 * p))) *
          eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal q) volume) := by
      gcongr
    _ = _ := by ac_rfl

private lemma conjugatePoisson_eLpNorm_high {p : ℝ} (hp₂ : 2 < p)
    {y : ℝ} (hy : 0 < y) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p)) :
    MemLp (conjugatePoissonIntegral y f) (ENNReal.ofReal p) ∧
      eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (Real.cot (π / (2 * p))) * eLpNorm f (ENNReal.ofReal p) volume := by
  exact conjugatePoisson_bound_extend (one_lt_two.trans hp₂) hy
    (fun g hg hcg => conjugatePoisson_eLpNorm_high_compact hp₂ hy hg hcg) hf

private lemma ofReal_integral_norm_rpow_eq {f : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p)) :
    ENNReal.ofReal (∫ t, ‖f t‖ ^ p) = (eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfi := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp₀ ENNReal.ofReal_ne_top).mpr hf
  rw [ENNReal.toReal_ofReal hp.le] at hfi
  rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => by positivity)]
  have H (t : ℝ) : ENNReal.ofReal (‖f t‖ ^ p) = ‖f t‖ₑ ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le).symm.trans (by rw [ofReal_norm])
  simp_rw [H]
  simpa only [ENNReal.toReal_ofReal hp.le] using
    (MeasureTheory.lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable)

private lemma integral_norm_rpow_le_of_eLpNorm_le {f g : ℝ → ℂ} {p A : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p))
    (h : eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) :
    (∫ t, ‖g t‖ ^ p) ≤ A ^ p * ∫ t, ‖f t‖ ^ p := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_rpow_eq hp hg,
    ofReal_integral_norm_rpow_eq hp hf, ← ENNReal.ofReal_rpow_of_nonneg hA hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow h hp.le

/-- The sharp `L^p` bound passes to an almost-everywhere boundary limit of the conjugate
Poisson integral. The range `p = 2` also admits a direct Fourier isometry argument. -/
theorem integral_norm_rpow_le_of_ae_tendsto_conjugatePoisson {f g : ℝ → ℂ} {p : ℝ}
    (hp : 1 < p) (hp₂ : p ≠ 2) (hf : MemLp f (ENNReal.ofReal p))
    (ht : ∀ᵐ x, Tendsto (fun y : ℝ => conjugatePoissonIntegral y f x) (𝓝[>] 0) (𝓝 (g x))) :
    MemLp g (ENNReal.ofReal p) ∧
      (∫ x, ‖g x‖ ^ p) ≤
        (if p ≤ 2 then Real.tan (π / (2 * p)) else Real.cot (π / (2 * p))) ^ p *
          ∫ t, ‖f t‖ ^ p := by
  have hp₀ := zero_lt_one.trans hp
  let A : ℝ := if p ≤ 2 then Real.tan (π / (2 * p)) else Real.cot (π / (2 * p))
  have hangle : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have htan := (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hangle).le
  have hA : 0 ≤ A := by
    rcases lt_or_gt_of_ne hp₂ with h | h
    · simpa only [A, ite_eq_left h.le] using htan
    · dsimp only [A]
      rw [ite_eq_right h.not_ge, Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
      exact inv_nonneg.mpr htan
  have hb (y : ℝ) (hy : 0 < y) :
      eLpNorm (conjugatePoissonIntegral y f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
    rcases lt_or_gt_of_ne hp₂ with h | h
    · simpa only [A, ite_eq_left h.le] using
        (conjugatePoisson_eLpNorm_low hp h hy hf).2
    · simpa only [A, ite_eq_right h.not_ge] using
        (conjugatePoisson_eLpNorm_high h hy hf).2
  have hm := aestronglyMeasurable_conjugatePoissonIntegral hf.aestronglyMeasurable
  have hgm := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hm ht
  have hby : ∀ᶠ y in 𝓝[>] (0 : ℝ), eLpNorm (conjugatePoissonIntegral y f)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact hb y hy
  have hge := Lp.eLpNorm_le_of_ae_tendsto hby hm hgm ht
  have hg : MemLp g (ENNReal.ofReal p) :=
    hge.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨hg, integral_norm_rpow_le_of_eLpNorm_le hp₀ hA hf hg hge⟩


end Real
