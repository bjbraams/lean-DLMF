/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.Basic
import DLMF.AlgebraicAnalytic.Transforms.Fourier
import DLMF.AlgebraicAnalytic.Fourier.Series
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import DLMF.Coulomb.Energy.Basic
public import DLMF.Legendre.Basic.Harmonics
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.SphericalKernel
public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.SchwartzKernel
import DLMFMathlib.Analysis.Fourier.DirichletKernel
import Mathlib.Tactic.NormNum.RealSqrt
import DLMF.OrthogonalPolynomials.LegendreSeries
import Mathlib.Analysis.PSeries
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.AlgebraicAnalytic.Calculus.VectorIntegrals
public import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Classical
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
/-!
# Integral and series representations of the Dirac delta (DLMF §1.17)

Representations of the Dirac delta by delta sequences, Fourier integrals, Bessel, Coulomb and
Airy kernels, Fourier series and orthogonal-polynomial expansions.

## Main results

* `delta_apply_eq_zero_of_notMem_tsupport`: `δ(x) = 0` for `x ≠ 0` (DLMF 1.17.1); see also
  Mathlib's `Distribution.delta`.
* `tendsto_gaussian_integral`, `isDeltaSequence_gaussian`, `tendsto_gaussian_integral_of_growth`,
  `tendsto_gaussian_integral_jump`: the Gaussian delta sequence (DLMF 1.17.3–1.17.7).
* `fourierTransform_inversion_integral`, `gaussian_fourier_eq`, `isDeltaSequence_gaussian_fourier`,
  `tendsto_fourier_kernel`: Fourier inversion and `δ(x-a) = (2π)⁻¹ ∫ e^{i(x-a)t} dt`
  (DLMF 1.17.8–1.17.12).
* `tendsto_cos_kernel`, `tendsto_sin_kernel`, `tendsto_bessel_kernel`,
  `tendsto_sphericalBessel_kernel`, `tendsto_coulomb_kernel`, `tendsto_airy_kernel`:
  DLMF 1.17.12_1–1.17.16.
* `tendsto_fourier_series`, `dirichletKernel_eq`, `tendsto_dirichletKernel_integral`: Fourier
  series and the Dirichlet kernel (DLMF 1.17.17–1.17.21).
* `tendsto_legendre_kernel`, `tendsto_laguerre_kernel`, `tendsto_hermite_kernel`,
  `tendsto_sphericalHarmonic_kernel`: DLMF 1.17.22–1.17.25.

## Implementation notes

DLMF writes the Dirac delta as a symbolic function `δ(x)` (1.17.1–1.17.2). Following the
rigorous reading of DLMF §1.17(i) and §1.17(iv), every representation here is stated as a
weak limit against test functions: a family `δ_R(x, a)` represents `δ(x - a)` when
`lim ∫ δ_R(x, a) φ(x) dx = φ(a)` for every smooth compactly supported `φ` (on the stated
interval), or for the class of functions DLMF names. Nothing is stated pointwise.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions

namespace DLMF.AlgebraicAnalytic

/-! ## §1.17(i): delta sequences -/

/-- DLMF 1.17.1: `δ(x) = 0` for `x ≠ 0`, in the sense of distributions: `⟨δ, φ⟩ = 0` for
every test function whose support avoids `0`. -/
@[dlmf 1.17.E1]
theorem delta_apply_eq_zero_of_notMem_tsupport {Ω : TopologicalSpace.Opens ℝ}
    (φ : 𝓓(Ω, ℝ)) (h : (0 : ℝ) ∉ tsupport φ) :
    (Distribution.delta 0 : 𝓓'(Ω, ℝ)) φ = 0 := by
  rw [Distribution.delta_apply]
  exact image_eq_zero_of_notMem_tsupport h

/-- The normalized Gaussian `π^{-1/2} e^{-x²}` has total integral `1`. -/
private lemma integral_normalizedGaussian : ∫ x, normalizedGaussian x = 1 := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  simp only [normalizedGaussian, integral_div, h]
  exact div_self (by positivity)

/-- The map `(fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * normalizedGaussian x)` tends to `(𝓝 0)`
along `(Bornology.cobounded ℝ)`. -/
private lemma tendsto_norm_pow_mul_normalizedGaussian :
    Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * normalizedGaussian x) (Bornology.cobounded ℝ)
      (𝓝 0) := by
  rw [Metric.cobounded_eq_cocompact, cocompact_eq_atBot_atTop, ← comap_abs_atTop]
  have key : Tendsto (fun r : ℝ => r * Real.exp (-r ^ 2) / Real.sqrt Real.pi) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 1 * Real.exp (-r)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun r : ℝ => r * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with r hr
        positivity
      · filter_upwards [eventually_ge_atTop 1] with r hr
        rw [pow_one]
        gcongr
        nlinarith
    simpa using h2.div_const (Real.sqrt Real.pi)
  have : (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * normalizedGaussian x) =
      (fun r : ℝ => r * Real.exp (-r ^ 2) / Real.sqrt Real.pi) ∘ abs := by
    ext x
    simp [normalizedGaussian, Real.norm_eq_abs, sq_abs, mul_div_assoc]
  rw [this]
  exact key.comp tendsto_comap

/-- DLMF 1.17.5–1.17.6: `lim_{n→∞} √(n/π) ∫ e^{-n(x-a)²} φ(x) dx = φ(a)`, here for `φ`
integrable and continuous at `a` (proved from Mathlib's peak-function theorem
`tendsto_integral_comp_smul_smul_of_integrable'`). The general DLMF hypothesis (absolute
convergence for large `n`) is `tendsto_gaussian_integral_of_growth`. -/
@[dlmf 1.17.E5, dlmf 1.17.E6]
theorem tendsto_gaussian_integral {φ : ℝ → ℂ} {a : ℝ} (hφ : Integrable φ)
    (ha : ContinuousAt φ a) :
    Tendsto (fun n : ℕ => ∫ x, gaussianDeltaSeq n (x - a) * φ x) atTop (𝓝 (φ a)) := by
  have hmain := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (fun x => by unfold normalizedGaussian; positivity) integral_normalizedGaussian
        tendsto_norm_pow_mul_normalizedGaussian hφ ha
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (hmain.comp hs).congr fun n => ?_
  simp only [Function.comp_apply, Module.finrank_self, pow_one]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianDeltaSeq, normalizedGaussian, smul_eq_mul, Complex.real_smul]
  congr 1
  rw [Real.sqrt_div' _ Real.pi_pos.le, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  push_cast
  ring_nf

/-- The Gaussian sequence is a delta sequence (DLMF 1.17.3 for 1.17.5). -/
@[dlmf 1.17.E3, dlmf 1.17.E5]
theorem isDeltaSequence_gaussian : IsDeltaSequence gaussianDeltaSeq := fun _ hφ hcs _ =>
  tendsto_gaussian_integral (hφ.continuous.integrable_of_hasCompactSupport hcs)
    hφ.continuous.continuousAt

/-- DLMF 1.17.6: `φ` continuous at `a` and `∫ e^{-n(x-a)²} φ(x) dx` absolutely convergent for
some (hence all larger) `n`; this covers `φ(x) = O(e^{αx²})`. DLMF also assumes `φ` locally
integrable, which is not needed (stronger than DLMF). -/
@[dlmf 1.17.E6]
theorem tendsto_gaussian_integral_of_growth {φ : ℝ → ℂ} {a : ℝ} (n₀ : ℕ)
    (hφ : Integrable fun x => (Real.exp (-(n₀ * (x - a) ^ 2)) : ℂ) * φ x)
    (ha : ContinuousAt φ a) :
    Tendsto (fun n : ℕ => ∫ x, gaussianDeltaSeq n (x - a) * φ x) atTop (𝓝 (φ a)) := by
  let ψ : ℝ → ℂ := fun x => (Real.exp (-(n₀ * (x - a) ^ 2)) : ℂ) * φ x
  have hψ : ContinuousAt ψ a := by
    exact (by fun_prop : Continuous fun x : ℝ =>
      (Real.exp (-(n₀ * (x - a) ^ 2)) : ℂ)).continuousAt.mul ha
  have hbase := tendsto_gaussian_integral (φ := ψ) hφ hψ
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => (n₀ : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hratio : Tendsto (fun n : ℕ => Real.sqrt ((n + n₀ : ℝ) / n)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + n₀) / n) atTop (𝓝 1) := by
      have h := tendsto_const_nhds.add hdiv (a := (1 : ℝ))
      simp only [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    convert hlim.sqrt using 1
    norm_num
  have hmul := ((Complex.continuous_ofReal.tendsto 1).comp hratio).mul hbase
  simp only [ψ, sub_self, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, ofReal_one,
    one_mul] at hmul
  rw [← tendsto_add_atTop_iff_nat n₀]
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have he : Real.exp (-(((n : ℝ) + n₀) * (x - a) ^ 2)) =
      Real.exp (-((n : ℝ) * (x - a) ^ 2)) * Real.exp (-(n₀ * (x - a) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : Real.sqrt (((n : ℝ) + n₀) / n) * Real.sqrt ((n : ℝ) / Real.pi) =
      Real.sqrt (((n : ℝ) + n₀) / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  simp only [gaussianDeltaSeq, Nat.cast_add, he, Function.comp_apply]
  have hsc := congrArg (fun t : ℝ => (t : ℂ)) hs
  simp only [ofReal_mul] at hsc ⊢
  linear_combination (↑(Real.exp (-((n : ℝ) * (x - a) ^ 2))) *
    ↑(Real.exp (-(n₀ * (x - a) ^ 2))) * φ x) * hsc

/-- A Gaussian weight `e^{-m(x-a)²}` can be replaced by a stronger one `e^{-n(x-a)²}`, `m ≤ n`. -/
private lemma integrable_gaussian_weight_mono {h : ℝ → ℂ} {a : ℝ} {m n : ℝ} (hmn : m ≤ n)
    (hh : Integrable fun x => (Real.exp (-(m * (x - a) ^ 2)) : ℂ) * h x) :
    Integrable fun x => (Real.exp (-(n * (x - a) ^ 2)) : ℂ) * h x := by
  have hb := hh.bdd_mul (c := 1)
    (f := fun x => (Real.exp (-((n - m) * (x - a) ^ 2)) : ℂ))
    (by fun_prop) (Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have := sq_nonneg (x - a)
      nlinarith)
  refine hb.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- `∫ gaussianDeltaSeq n = 1` and `∫_{x>0} gaussianDeltaSeq n = 1/2` for `n ≥ 1`. -/
private lemma integral_gaussianDeltaSeq {n : ℕ} (hn : 1 ≤ n) :
    ∫ y, gaussianDeltaSeq n y = 1 ∧ ∫ y in Ioi (0 : ℝ), gaussianDeltaSeq n y = 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : Real.sqrt (n / Real.pi) * Real.sqrt (Real.pi / n) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), Real.sqrt_one]
  simp only [gaussianDeltaSeq]
  constructor
  · rw [integral_complex_ofReal, integral_const_mul]
    have h := integral_gaussian (n : ℝ)
    simp only [neg_mul] at h
    rw [h, hprod, ofReal_one]
  · rw [integral_complex_ofReal, integral_const_mul]
    have h := integral_gaussian_Ioi (n : ℝ)
    simp only [neg_mul] at h
    rw [h, mul_div_assoc', hprod]
    push_cast; ring

/-- DLMF 1.17.7, stronger than DLMF, which also assumes `φ` locally integrable (piecewise
continuous): if the Gaussian integrals converge absolutely for large `n` and `φ` has one-sided
limits `φ(a±)` at `a`, then `lim √(n/π) ∫ e^{-n(x-a)²} φ(x) dx = ½ φ(a-) + ½ φ(a+)`. -/
@[dlmf 1.17.E7]
theorem tendsto_gaussian_integral_jump' {φ : ℝ → ℂ} {a : ℝ} {φm φp : ℂ} (n₀ : ℕ)
    (hφ : Integrable fun x => (Real.exp (-(n₀ * (x - a) ^ 2)) : ℂ) * φ x)
    (hm : Tendsto φ (𝓝[<] a) (𝓝 φm))
    (hp : Tendsto φ (𝓝[>] a) (𝓝 φp)) :
    Tendsto (fun n : ℕ => ∫ x, gaussianDeltaSeq n (x - a) * φ x) atTop
      (𝓝 ((1 / 2 : ℂ) * φm + (1 / 2 : ℂ) * φp)) := by
  set J : ℝ → ℂ := fun x => if a < x then φp else φm with hJ
  set ψ : ℝ → ℂ := fun x => if x = a then 0 else φ x - J x with hψ
  have hJm : Measurable J := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hJb : ∀ x, ‖J x‖ ≤ ‖φm‖ + ‖φp‖ := fun x => by
    simp only [hJ]; split_ifs <;> simp
  have hψae : (fun x => φ x) =ᵐ[volume] fun x => ψ x + J x := by
    filter_upwards [Measure.ae_ne volume a] with x hx
    simp [hψ, hx]
  have hψa : ContinuousAt ψ a := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hJl : Tendsto J (𝓝[<] a) (𝓝 φm) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
        simp [hJ, not_lt.2 hx.le])
      have h := hm.sub hJl
      rw [sub_self] at h
      simp only [ContinuousWithinAt, hψ, ↓reduceIte]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
      simp [hx.ne]
    · have hJr : Tendsto J (𝓝[>] a) (𝓝 φp) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
        simp [hJ, hx])
      have h := hp.sub hJr
      rw [sub_self] at h
      simp only [ContinuousWithinAt, hψ, ↓reduceIte]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      simp [hx.ne']
  have hGJ : ∀ n : ℕ, 1 ≤ n →
      Integrable fun x => (Real.exp (-((n : ℝ) * (x - a) ^ 2)) : ℂ) * J x := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hg : Integrable fun x => (Real.exp (-((n : ℝ) * (x - a) ^ 2)) : ℂ) := by
      have := (integrable_exp_neg_mul_sq hn0).comp_sub_right a
      simpa only [neg_mul, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp this
    have := hg.bdd_mul (c := ‖φm‖ + ‖φp‖) hJm.aestronglyMeasurable
      (Eventually.of_forall hJb)
    simpa only [mul_comm] using this
  have hn₁ : (1 : ℕ) ≤ n₀ + 1 := by omega
  have hψint : Integrable fun x =>
      (Real.exp (-(((n₀ + 1 : ℕ) : ℝ) * (x - a) ^ 2)) : ℂ) * ψ x := by
    have h1 := integrable_gaussian_weight_mono (m := (n₀ : ℝ)) (n := ((n₀ + 1 : ℕ) : ℝ))
      (by push_cast; linarith) hφ
    refine (h1.sub (hGJ _ hn₁)).congr ?_
    filter_upwards [hψae] with x hx
    simp only [Pi.sub_apply]
    rw [hx]; ring
  have hlim := tendsto_gaussian_integral_of_growth (n₀ + 1) hψint hψa
  simp only [hψ, ↓reduceIte] at hlim
  rw [show (1 / 2 : ℂ) * φm + (1 / 2 : ℂ) * φp = 0 + ((1 / 2 : ℂ) * φm + (1 / 2 : ℂ) * φp)
    by ring]
  refine (hlim.add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
  have hn1 : 1 ≤ n := by omega
  have hgauss : ∀ x, gaussianDeltaSeq n (x - a) =
      (Real.sqrt (n / Real.pi) : ℂ) * (Real.exp (-((n : ℝ) * (x - a) ^ 2)) : ℂ) := fun x => by
    simp [gaussianDeltaSeq]
  have hiψ : Integrable fun x => gaussianDeltaSeq n (x - a) * ψ x := by
    have := (integrable_gaussian_weight_mono (n := (n : ℝ)) (by exact_mod_cast hn)
      hψint).const_mul (Real.sqrt (n / Real.pi) : ℂ)
    simpa only [hgauss, mul_assoc] using this
  have hiJ : Integrable fun x => gaussianDeltaSeq n (x - a) * J x := by
    have := (hGJ n hn1).const_mul (Real.sqrt (n / Real.pi) : ℂ)
    simpa only [hgauss, mul_assoc] using this
  have hsplit : ∫ x, gaussianDeltaSeq n (x - a) * φ x =
      (∫ x, gaussianDeltaSeq n (x - a) * ψ x) + ∫ x, gaussianDeltaSeq n (x - a) * J x := by
    rw [← integral_add hiψ hiJ]
    refine integral_congr_ae ?_
    filter_upwards [hψae] with x hx
    rw [hx]; ring
  have hJint : ∫ x, gaussianDeltaSeq n (x - a) * J x = (1 / 2 : ℂ) * φm + (1 / 2 : ℂ) * φp := by
    obtain ⟨h1, h2⟩ := integral_gaussianDeltaSeq hn1
    have hgi : Integrable (gaussianDeltaSeq n) := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have := (Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq hn0)).const_mul
        (Real.sqrt (n / Real.pi) : ℂ)
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp [gaussianDeltaSeq]
    have ht := integral_sub_right_eq_self (μ := volume)
      (fun y => gaussianDeltaSeq n y * J (y + a)) a
    simp only [sub_add_cancel] at ht
    rw [ht]
    have hiJ' : Integrable fun y => gaussianDeltaSeq n y * J (y + a) :=
      hgi.mul_bdd (c := ‖φm‖ + ‖φp‖) (hJm.comp (measurable_add_const a)).aestronglyMeasurable
        (Eventually.of_forall fun y => hJb _)
    rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hiJ']
    have hc := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hgi
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y => gaussianDeltaSeq n y * φp)
        (fun y (hy : 0 < y) => by simp [hJ, hy]),
      setIntegral_congr_fun measurableSet_Ioi.compl (g := fun y => gaussianDeltaSeq n y * φm)
        (fun y (hy : ¬ 0 < y) => by simp [hJ, hy]),
      integral_mul_const, integral_mul_const]
    rw [h1, h2] at hc
    have hc' : ∫ y in (Ioi (0 : ℝ))ᶜ, gaussianDeltaSeq n y = 1 / 2 := by
      linear_combination hc
    rw [h2, hc']
    ring
  rw [hsplit, hJint]

/-- DLMF 1.17.7: for `φ` piecewise continuous with one-sided limits `φ(a±)` at `a`, and the
Gaussian integrals absolutely convergent for large `n`,
`lim √(n/π) ∫ e^{-n(x-a)²} φ(x) dx = ½ φ(a-) + ½ φ(a+)`. -/
@[dlmf 1.17.E7]
theorem tendsto_gaussian_integral_jump {φ : ℝ → ℂ} {a : ℝ} {φm φp : ℂ} (n₀ : ℕ)
    (hφ : Integrable fun x => (Real.exp (-(n₀ * (x - a) ^ 2)) : ℂ) * φ x)
    (_hloc : LocallyIntegrable φ) (hm : Tendsto φ (𝓝[<] a) (𝓝 φm))
    (hp : Tendsto φ (𝓝[>] a) (𝓝 φp)) :
    Tendsto (fun n : ℕ => ∫ x, gaussianDeltaSeq n (x - a) * φ x) atTop
      (𝓝 ((1 / 2 : ℂ) * φm + (1 / 2 : ℂ) * φp)) :=
  tendsto_gaussian_integral_jump' n₀ hφ hm hp

/-! ## §1.17(ii): integral representations -/

/-- DLMF 1.17.8 (Fourier inversion in the normalization of 1.14.1, 1.14.4):
`(2π)⁻¹ ∫ e^{-iat} (∫ φ(x) e^{itx} dx) dt = φ(a)` for `φ` integrable, continuous, with
integrable Fourier transform. -/
@[dlmf 1.17.E8]
theorem fourierTransform_inversion_integral {φ : ℝ → ℂ} (hφ : Integrable φ) (hc : Continuous φ)
    (hF : Integrable fun t : ℝ => ∫ x, φ x * exp (I * t * x)) (a : ℝ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, exp (-(I * a * t)) * ∫ x, φ x * exp (I * t * x) =
      φ a := by
  have hFT : Integrable (fourierTransform φ) := hF.const_mul _
  have hi := (fourierTransform_inversion hc hφ hFT a).symm
  simp only [fourierTransform] at hi
  simp_rw [mul_assoc] at hi
  rw [integral_const_mul] at hi
  have hnorm : (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) = (1 / (2 * Real.pi) : ℂ) := by
    rw [← mul_inv, ← pow_two, ← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [← mul_assoc, hnorm] at hi
  convert hi using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mul_comm (cexp _)]
  congr 2 <;> ring

/-- DLMF 1.17.10: `(2π)⁻¹ ∫ e^{-t²/(4n)} e^{i(x-a)t} dt = √(n/π) e^{-n(x-a)²}` for `n > 0`. -/
@[dlmf 1.17.E10]
theorem gaussian_fourier_eq {n : ℝ} (hn : 0 < n) (x a : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * (x - a) * t) =
      ((Real.sqrt (n / Real.pi) * Real.exp (-(n * (x - a) ^ 2)) : ℝ) : ℂ) := by
  have hb : (-(1 / (4 * n : ℂ))).re < 0 := by
    have : (1 / (4 * n : ℂ)) = ((1 / (4 * n) : ℝ) : ℂ) := by push_cast; ring
    rw [this, neg_re, ofReal_re]
    have : 0 < 1 / (4 * n) := by positivity
    linarith
  have h := integral_cexp_quadratic hb (I * (x - a)) 0
  have e : (fun t : ℝ => (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * (x - a) * t)) =
      fun t : ℝ => cexp (-(1 / (4 * n : ℂ)) * t ^ 2 + I * (x - a) * t + 0) := by
    ext t
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, h]
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have h1 : ((Real.pi : ℂ) / -(-(1 / (4 * (n : ℂ))))) = ((4 * Real.pi * n : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : (0 : ℂ) - (I * (x - a)) ^ 2 / (4 * -(1 / (4 * (n : ℂ)))) =
      ((-(n * (x - a) ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [I_sq]
    ring
  have h4 : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, h4, ← ofReal_cpow (by positivity), ← ofReal_exp, ← Real.sqrt_eq_rpow]
  have hπ : 0 < Real.pi := Real.pi_pos
  have h5 : Real.sqrt (4 * Real.pi * n) = 2 * Real.pi * Real.sqrt (n / Real.pi) := by
    rw [show 4 * Real.pi * n = (2 * Real.pi) ^ 2 * (n / Real.pi) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h5]
  push_cast
  field_simp

/-- DLMF 1.17.11 (with 1.17.10 and 1.17.5): `δₙ(x - a) = (2π)⁻¹ ∫ e^{-t²/(4n)} e^{i(x-a)t} dt`
is the Gaussian delta sequence, hence a delta sequence. -/
@[dlmf 1.17.E11]
theorem isDeltaSequence_gaussian_fourier :
    IsDeltaSequence fun n y => if n = 0 then 0 else (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * y * t) := by
  intro φ hφ hcs a
  refine (isDeltaSequence_gaussian φ hφ hcs a).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ite_false]
  have := gaussian_fourier_eq (n := (n : ℝ)) (by positivity) (x - a) 0
  push_cast at this ⊢
  simp only [sub_zero] at this
  rw [this]
  simp [gaussianDeltaSeq]

/-- `(2/π) ∫₀^R cos(xt) cos(at) dt` as a sum of two Dirichlet kernels, `x ≠ ±a`. -/
private lemma two_div_pi_integral_cos_mul_cos {x a : ℝ} (h1 : x - a ≠ 0) (h2 : x + a ≠ 0)
    (R : ℝ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..R, Real.cos (x * t) * Real.cos (a * t) =
      Real.sin (R * (a - x)) / (Real.pi * (a - x)) +
        Real.sin (R * (-a - x)) / (Real.pi * (-a - x)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin ((x - a) * t) / (2 * (x - a)) +
      Real.sin ((x + a) * t) / (2 * (x + a))) (Real.cos (x * t) * Real.cos (a * t)) t := by
    intro t _
    have e1 := ((hasDerivAt_id t).const_mul (x - a)).sin.div_const (2 * (x - a))
    have e2 := ((hasDerivAt_id t).const_mul (x + a)).sin.div_const (2 * (x + a))
    convert e1.add e2 using 1
    · rfl
    simp only [id]
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun t => Real.cos (x * t) *
      Real.cos (a * t)).intervalIntegrable _ _)]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : a - x ≠ 0 := fun h => h1 (by linarith)
  have h4 : -a - x ≠ 0 := fun h => h2 (by linarith)
  rw [show Real.sin (R * (a - x)) = -Real.sin ((x - a) * R) by rw [← Real.sin_neg]; ring_nf,
    show Real.sin (R * (-a - x)) = -Real.sin ((x + a) * R) by rw [← Real.sin_neg]; ring_nf]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  field_simp
  ring

/-- `(2/π) ∫₀^R sin(xt) sin(at) dt` as a difference of two Dirichlet kernels, `x ≠ ±a`. -/
private lemma two_div_pi_integral_sin_mul_sin {x a : ℝ} (h1 : x - a ≠ 0) (h2 : x + a ≠ 0)
    (R : ℝ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..R, Real.sin (x * t) * Real.sin (a * t) =
      Real.sin (R * (a - x)) / (Real.pi * (a - x)) -
        Real.sin (R * (-a - x)) / (Real.pi * (-a - x)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin ((x - a) * t) / (2 * (x - a)) -
      Real.sin ((x + a) * t) / (2 * (x + a))) (Real.sin (x * t) * Real.sin (a * t)) t := by
    intro t _
    have e1 := ((hasDerivAt_id t).const_mul (x - a)).sin.div_const (2 * (x - a))
    have e2 := ((hasDerivAt_id t).const_mul (x + a)).sin.div_const (2 * (x + a))
    convert e1.sub e2 using 1
    · rfl
    simp only [id]
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun t => Real.sin (x * t) *
      Real.sin (a * t)).intervalIntegrable _ _)]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : a - x ≠ 0 := fun h => h1 (by linarith)
  have h4 : -a - x ≠ 0 := fun h => h2 (by linarith)
  rw [show Real.sin (R * (a - x)) = -Real.sin ((x - a) * R) by rw [← Real.sin_neg]; ring_nf,
    show Real.sin (R * (-a - x)) = -Real.sin ((x + a) * R) by rw [← Real.sin_neg]; ring_nf]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  field_simp
  ring

/-- Integrability of a test function against the Dirichlet kernel. -/
private lemma integrable_mul_dirichlet {φ : ℝ → ℂ} (hi : Integrable φ) (R b : ℝ) :
    Integrable fun x => φ x * ((Real.sin (R * (b - x)) / (Real.pi * (b - x)) : ℝ) : ℂ) := by
  refine hi.mul_bdd (c := |R| / Real.pi) (by fun_prop : Measurable fun x : ℝ =>
    ((Real.sin (R * (b - x)) / (Real.pi * (b - x)) : ℝ) : ℂ)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  rcases eq_or_ne (b - x) 0 with h | h
  · rw [h]; simp only [abs_zero, mul_zero, div_zero]; positivity
  rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
  have := Real.abs_sin_le_abs (x := R * (b - x))
  rw [abs_mul] at this
  nlinarith [Real.pi_pos, abs_nonneg (b - x), abs_nonneg R]

/-- DLMF 1.17.9 and 1.17.12: `δ(x - a) = (2π)⁻¹ ∫ e^{i(x-a)t} dt`, in the sense
`lim_{R→∞} ∫ ((2π)⁻¹ ∫_{-R}^{R} e^{i(x-a)t} dt) φ(x) dx = φ(a)` for test functions `φ`. -/
@[dlmf 1.17.E9, dlmf 1.17.E12]
theorem tendsto_fourier_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ x : ℝ, ((1 / (2 * Real.pi) : ℂ) *
      ∫ t in -R..R, exp (I * (x - a) * t)) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  refine (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi
    ((hφ.1.differentiable (by simp)) a)).congr fun R => ?_
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.2 hx
  have h := intervalIntegral_cexp_mul_I_symm hxa R
  rw [show (fun t : ℝ => cexp (((x - a : ℝ) : ℂ) * I * t)) =
    fun t : ℝ => cexp (I * (x - a) * t) from funext fun t => by push_cast; ring_nf] at h
  rw [h]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (a : ℂ) - x ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hx)
  have h2 : (x : ℂ) - a ≠ 0 := by exact_mod_cast hxa
  rw [show Real.sin (R * (a - x)) = -Real.sin (R * (x - a)) by
    rw [← Real.sin_neg]; ring_nf]
  push_cast
  field_simp
  ring

/-- DLMF 1.17.12_1: `δ(x - a) = (2/π) ∫_0^∞ cos(xt) cos(at) dt` for `x, a > 0`. -/
@[dlmf 1.17.E12_1]
theorem tendsto_cos_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, Real.cos (x * t) * Real.cos (a * t) : ℝ) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφa : φ (-a) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hφ.2.2 h; simp only [mem_Ioi] at this; linarith
  have h := (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd a)).add
    (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd (-a)))
  rw [hφa, add_zero] at h
  refine h.congr fun R => ?_
  rw [← integral_add (integrable_mul_dirichlet hi R a) (integrable_mul_dirichlet hi R (-a)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume (-a)] with x hx1 hx2
  rw [two_div_pi_integral_cos_mul_cos (sub_ne_zero.2 hx1) (fun h => hx2 (by linarith)) R]
  push_cast
  ring

/-- DLMF 1.17.12_2: `δ(x - a) = (2/π) ∫_0^∞ sin(xt) sin(at) dt` for `x, a > 0`. -/
@[dlmf 1.17.E12_2]
theorem tendsto_sin_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, Real.sin (x * t) * Real.sin (a * t) : ℝ) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφa : φ (-a) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hφ.2.2 h; simp only [mem_Ioi] at this; linarith
  have h := (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd a)).sub
    (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd (-a)))
  rw [hφa, sub_zero] at h
  refine h.congr fun R => ?_
  rw [← integral_sub (integrable_mul_dirichlet hi R a) (integrable_mul_dirichlet hi R (-a)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume (-a)] with x hx1 hx2
  rw [two_div_pi_integral_sin_mul_sin (sub_ne_zero.2 hx1) (fun h => hx2 (by linarith)) R]
  push_cast
  ring

/-- DLMF 1.17.13: `δ(x - a) = x ∫_0^∞ t J_ν(xt) J_ν(at) dt` for `ℜν > -1`, `x, a > 0`
(Hankel inversion), with Mathlib's `Complex.besselJ`. -/
@[dlmf 1.17.E13]
theorem tendsto_bessel_kernel {ν : ℂ} (hν : -1 < ν.re) {φ : ℝ → ℂ}
    (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((x : ℂ) *
      ∫ t in (0 : ℝ)..R, (t : ℂ) * Complex.besselJ ν (x * t) * Complex.besselJ ν (a * t)) *
        φ x) atTop (𝓝 (φ a)) := by
  sorry

/-- DLMF 1.17.14: `δ(x - a) = (2xa/π) ∫_0^∞ t² 𝗃_ℓ(xt) 𝗃_ℓ(at) dt` for `x, a > 0`, with the
spherical Bessel function `sphericalJ` of `DLMF.Core.Basic`. -/
@[dlmf 1.17.E14]
theorem tendsto_sphericalBessel_kernel (ℓ : ℕ) {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 * x * a / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, (t : ℂ) ^ 2 * Bessel.sphericalJ ℓ (x * t) * Bessel.sphericalJ ℓ (a * t)) *
        φ x) atTop (𝓝 (φ a)) := by
  exact Bessel.tendsto_sphericalBessel_kernel_of_sin
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn ha ℓ
    (tendsto_sin_kernel hφ ha)

/-- DLMF 1.17.15: `δ(x - a) = ∫_0^∞ s(x, ℓ; r) s(a, ℓ; r) dr` for energies `x, a > 0`, with the
energy-normalized Coulomb function `coulombEnergyS` (DLMF 33.14.9). Its amplitude
`(π x^{1/2})^{-1/2}` at large `r` (the energy normalization of DLMF §33.14) makes the kernel
represent `δ(x - a)` in the energy variable. The limit is tested against a test function `φ`
on `(0, ∞)`. -/
@[dlmf 1.17.E15]
theorem tendsto_coulomb_kernel (ℓ : ℕ) {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), (∫ r in (0 : ℝ)..R,
      DLMF.Coulomb.coulombEnergyS x ℓ r * DLMF.Coulomb.coulombEnergyS a ℓ r) * φ x) atTop
      (𝓝 (φ a)) := by
  sorry

/-- DLMF 1.17.16: `δ(x - a) = ∫_{-∞}^{∞} Ai(t - x) Ai(t - a) dt`, in the weak sense: the
truncated kernels `∫_{-R}^{R} Ai(t - x) Ai(t - a) dt`, tested against a test function `φ` on `ℝ`,
tend to `φ(a)` as `R → ∞`. For `x ≠ a` the truncated kernel itself oscillates boundedly as
`R → ∞` and has no limit, so only the tested limit is asserted. -/
@[dlmf 1.17.E16]
theorem tendsto_airy_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ x : ℝ, (∫ t in -R..R,
      DLMF.Airy.airyAi (t - x) * DLMF.Airy.airyAi (t - a)) * φ x) atTop (𝓝 (φ a)) := by
  simpa [Complex.ofReal_sub] using Airy.tendsto_airy_kernel_schwartz (hφ.2.1.toSchwartzMap hφ.1) a

/-! ## §1.17(iii): series representations -/

/-- `∑_{k=-n}^{n} e^{ikθ} = 1 + 2 ∑_{k=1}^{n} cos(kθ)`. -/
private lemma sum_exp_Icc_eq_cos (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ) =
      1 + 2 * ∑ k ∈ Finset.range n, (Real.cos ((k + 1 : ℕ) * θ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    have hc : (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℂ) =
        (exp (I * ((n + 1 : ℕ) : ℤ) * θ) + exp (I * (-((n + 1 : ℕ) : ℤ) : ℤ) * θ)) / 2 := by
      rw [ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    rw [hc]
    ring

/-- The finite Dirichlet kernel equals its cosine-series expression. -/
private lemma dirichletKernel_eq_cos (n : ℕ) (θ : ℝ) :
    dirichletKernel n θ = (1 / Real.pi : ℂ) *
      ((1 / 2 + ∑ k ∈ Finset.range n, Real.cos ((k + 1 : ℕ) * θ) : ℝ) : ℂ) := by
  rw [dirichletKernel, sum_exp_Icc_eq_cos, ofReal_add, ofReal_sum]
  generalize (∑ k ∈ Finset.range n, (Real.cos ((k + 1 : ℕ) * θ) : ℂ)) = S
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- Pointwise convergence of the Dirichlet-kernel integrals for `C¹` periodic functions. -/
private theorem tendsto_integral_dirichletKernel_mul {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in -Real.pi..Real.pi, dirichletKernel n (x - a) * φ x) atTop
      (𝓝 (φ a)) := by
  have hd : HasDerivAt φ (deriv φ a) a := (hφ.differentiable one_ne_zero a).hasDerivAt
  have hslope := hd.tendsto_slope_zero
  have hL : Tendsto (fun h : ℝ => (φ (a + h) - φ a) / h) (𝓝[<] 0) (𝓝 (deriv φ a)) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun h hh =>
      Set.mem_compl_singleton_iff.2 (ne_of_lt (Set.mem_Iio.1 hh)))).congr fun h => ?_
    rw [Complex.real_smul, div_eq_inv_mul, ofReal_inv]
  have hR : Tendsto (fun h : ℝ => (φ (a + h) - φ a) / h) (𝓝[>] 0) (𝓝 (deriv φ a)) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun h hh =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (Set.mem_Ioi.1 hh)))).congr fun h => ?_
    rw [Complex.real_smul, div_eq_inv_mul, ofReal_inv]
  have h := tendsto_integral_mul_cosineKernel_of_oneSidedDeriv
    (hφ.continuous.intervalIntegrable _ _) hper hL hR
  rw [add_halves] at h
  refine h.congr fun N => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [dirichletKernel_eq_cos]
  ring

/-- DLMF 1.17.17 (Fourier series at a point): for `φ` smooth and `2π`-periodic,
`(2π)⁻¹ Σ_k e^{-ika} ∫_{-π}^{π} φ(x) e^{ikx} dx = φ(a)`, as the limit of the symmetric partial
sums. -/
@[dlmf 1.17.E17]
theorem tendsto_fourier_series {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi) : ℂ) * ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      exp (-(I * k * a)) * ∫ x in -Real.pi..Real.pi, φ x * exp (I * k * x)) atTop
      (𝓝 (φ a)) := by
  refine (tendsto_integral_dirichletKernel_mul (hφ.of_le (by exact_mod_cast le_top)) hper
    a).congr fun n => ?_
  have hi : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => exp (I * k * (x - a)) * φ x) volume
      (-Real.pi) Real.pi := fun k =>
    (Continuous.mul (by fun_prop) hφ.continuous).intervalIntegrable _ _
  have hpt : ∀ x : ℝ, dirichletKernel n (x - a) * φ x = (1 / (2 * Real.pi) : ℂ) *
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * ((x : ℂ) - a)) * φ x := by
    intro x
    simp only [dirichletKernel, Finset.sum_mul, mul_assoc]
    push_cast
    rfl
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ => hi k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [show I * k * ((x : ℂ) - a) = -(I * k * a) + I * k * x by ring, Complex.exp_add]
  ring

/-- DLMF 1.17.20 (closed form): `(2π)⁻¹ Σ_{k=-n}^{n} e^{ikθ} = sin((n+½)θ) / (2π sin(θ/2))`
when `sin(θ/2) ≠ 0`. -/
@[dlmf 1.17.E20]
theorem dirichletKernel_eq {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    dirichletKernel n θ =
      ((Real.sin ((n + 1 / 2) * θ) / (2 * Real.pi * Real.sin (θ / 2)) : ℝ) : ℂ) := by
  have hsum (n : ℕ) :
      (Real.sin (θ / 2) : ℂ) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ)) =
        (Real.sin ((n + 1 / 2) * θ) : ℂ) := by
    induction n with
    | zero => simp; congr 1; ring
    | succ n ih =>
      rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints]
      have he : exp (I * ((n : ℤ) + 1) * θ) + exp (I * (-((n : ℤ) + 1)) * θ) =
          (2 * Real.cos (((n : ℝ) + 1) * θ) : ℝ) := by
        have h₁ : I * (((n : ℤ) + 1) : ℂ) * θ = (((n : ℝ) + 1) * θ : ℝ) * I := by
          push_cast; ring
        have h₂ : I * ((-((n : ℤ) + 1)) : ℂ) * θ = -((((n : ℝ) + 1) * θ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [h₁, h₂, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
        simp only [← ofReal_cos, ← ofReal_sin]
        push_cast
        ring
      simp only [Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_natCast, Nat.cast_add,
        Nat.cast_one] at he ⊢
      rw [he, mul_add, ih]
      have hs := Real.sin_sub_sin (((n : ℝ) + 1 + 1 / 2) * θ)
        (((n : ℝ) + 1 / 2) * θ)
      rw [show ((((n : ℝ) + 1 + 1 / 2) * θ - ((n : ℝ) + 1 / 2) * θ) / 2) = θ / 2 by ring,
        show ((((n : ℝ) + 1 + 1 / 2) * θ + ((n : ℝ) + 1 / 2) * θ) / 2) =
          ((n : ℝ) + 1) * θ by ring] at hs
      exact_mod_cast (by linarith : Real.sin (θ / 2) *
        (2 * Real.cos (((n : ℝ) + 1) * θ)) + Real.sin (((n : ℝ) + 1 / 2) * θ) =
          Real.sin (((n : ℝ) + 1 + 1 / 2) * θ))
  have hθ' : (Real.sin (θ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hθ
  have hsum' : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ)) =
      (Real.sin ((n + 1 / 2) * θ) : ℂ) / Real.sin (θ / 2) :=
    (eq_div_iff hθ').mpr (by simpa only [mul_comm] using hsum n)
  rw [dirichletKernel, hsum']
  push_cast
  ring

/-- DLMF 1.17.18–1.17.21: `lim_{n→∞} ∫_{-π}^{π} δₙ(x - a) φ(x) dx = φ(a)` with the Dirichlet
kernel `δₙ` (1.17.20), the meaning of the formal `2π`-periodic series
`δ(x - a) = (2π)⁻¹ Σ_k e^{ik(x-a)}` (1.17.21).

DLMF asks only that `φ` be continuous and `2π`-periodic; that is not sufficient (by du
Bois-Reymond there are continuous periodic functions whose Fourier series diverge at a point,
and the integral here is the `n`-th symmetric partial sum of the Fourier series of `φ` at `a`).
The statement is made for continuously differentiable `φ` (any Dini-type condition of
§1.8(ii) would do). -/
@[dlmf 1.17.E18, dlmf 1.17.E19, dlmf 1.17.E21]
theorem tendsto_dirichletKernel_integral {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in -Real.pi..Real.pi, dirichletKernel n (x - a) * φ x) atTop
      (𝓝 (φ a)) :=
  tendsto_integral_dirichletKernel_mul hφ hper a

/-- Green's identity on `[a, b]`: if `F = w f'` and `G = w g'` (so that `f' G = g' F`) and the
boundary terms agree, then `∫ₐᵇ f G' = ∫ₐᵇ g F'`. -/
theorem integral_mul_deriv_flux_eq {a b : ℝ} {f g f' g' F G F' G' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hf' : Continuous f') (hg' : Continuous g') (hF' : Continuous F') (hG' : Continuous G')
    (hsym : ∀ x, f' x * G x = g' x * F x)
    (hbd : f b * G b - f a * G a = g b * F b - g a * F a) :
    ∫ x in a..b, f x * G' x = ∫ x in a..b, g x * F' x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hG x)
      (hf'.intervalIntegrable _ _) (hG'.intervalIntegrable _ _),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hg x) (fun x _ => hF x)
      (hg'.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  simp_rw [hsym]
  linear_combination hbd

/-! ### Legendre series of test functions

Helpers for DLMF 1.17.22: Legendre coefficients of a smooth function decay like `k⁻²`
(integrate by parts against Legendre's equation), so its Legendre series converges uniformly. -/

namespace LegendreKernel

open DLMF.OrthogonalPolynomials

/-- Legendre's operator `(Lψ)(x) = (1 - x²) ψ''(x) - 2x ψ'(x) = ((1 - x²) ψ')'(x)`. -/
def legendreOperator (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 - (x : ℂ) ^ 2) * deriv (deriv ψ) x - 2 * x * deriv ψ x

/-- Legendre's operator maps smooth functions to smooth functions. -/
theorem contDiff_legendreOperator {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (legendreOperator ψ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := by
    simpa [Function.iterate_succ_apply'] using hψ.iterate_deriv 2
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold legendreOperator
  exact ((contDiff_const.sub (hc.pow 2)).mul h2).sub ((contDiff_const.mul hc).mul h1)

/-- `P_k` is entire. -/
theorem analyticOnNhd_legendrePolynomialP (k : ℕ) :
    AnalyticOnNhd ℂ (legendrePolynomialP k) univ :=
  analyticOnNhd_jacobiPolynomialP 0 0 k

/-- The real derivative of `x ↦ P_k(x)`. -/
theorem hasDerivAt_legendrePolynomialP (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => legendrePolynomialP k y) (deriv (legendrePolynomialP k) x) x :=
  ((analyticOnNhd_legendrePolynomialP k) x (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal

/-- `x ↦ P_k'(x)` is continuous on `ℝ`. -/
theorem continuous_deriv_legendrePolynomialP (k : ℕ) :
    Continuous fun x : ℝ => deriv (legendrePolynomialP k) x :=
  (differentiableOn_univ.mp
    (analyticOnNhd_legendrePolynomialP k).deriv.differentiableOn).continuous.comp
      continuous_ofReal

/-- The derivative of `(1 - x²) P_k'(x)` (Legendre's equation in self-adjoint form). -/
theorem hasDerivAt_legendreFlux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * deriv (legendrePolynomialP k) y)
      (-((k : ℂ) * (k + 1)) * legendrePolynomialP k x) x := by
  have hd := ((analyticOnNhd_legendrePolynomialP k).deriv x
    (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal
  have hw : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (((hasDerivAt_id (x : ℂ)).pow 2).const_sub 1).comp_ofReal
    simpa using this
  convert hw.mul hd using 1
  linear_combination (-1 : ℂ) * legendre_differential_equation k x

/-- The derivative of `(1 - x²) ψ'(x)` is `Lψ`. -/
theorem hasDerivAt_flux {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * deriv ψ y) (legendreOperator ψ x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have hd := (h1.differentiable (by simp) x).hasDerivAt
  have hw : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (((hasDerivAt_id (x : ℂ)).pow 2).const_sub 1).comp_ofReal
    simpa using this
  convert hw.mul hd using 1
  unfold legendreOperator
  ring

/-- Self-adjointness of Legendre's operator against `P_k`:
`k (k + 1) ∫₋₁¹ ψ P_k = -∫₋₁¹ (Lψ) P_k`. -/
theorem integral_legendreOperator_mul {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : ℕ) :
    ((k : ℂ) * (k + 1)) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x =
      -∫ x in (-1 : ℝ)..1, legendreOperator ψ x * legendrePolynomialP k x := by
  have h := integral_mul_deriv_flux_eq (a := -1) (b := 1)
    (fun x => (hψ.differentiable (by simp) x).hasDerivAt) (hasDerivAt_legendrePolynomialP k)
    (hasDerivAt_flux hψ) (hasDerivAt_legendreFlux k) (hψ.continuous_deriv (by simp))
    (continuous_deriv_legendrePolynomialP k) (contDiff_legendreOperator hψ).continuous
    (continuous_const.mul (continuous_legendrePolynomialP_ofReal k)) (fun x => by ring)
    (by simp)
  have e1 : ∫ x in (-1 : ℝ)..1, ψ x * (-((k : ℂ) * (k + 1)) * legendrePolynomialP k x) =
      -((k : ℂ) * (k + 1)) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x in (-1 : ℝ)..1, legendrePolynomialP k x * legendreOperator ψ x =
      ∫ x in (-1 : ℝ)..1, legendreOperator ψ x * legendrePolynomialP k x := by
    congr 1; ext x; ring
  rw [e1, e2] at h
  linear_combination -h

/-- `|∫₋₁¹ g P_k| ≤ ∫₋₁¹ |g|`, from `|P_k| ≤ 1` on `[-1, 1]`. -/
theorem norm_integral_mul_legendrePolynomialP_le {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) :
    ‖∫ x in (-1 : ℝ)..1, g x * legendrePolynomialP k x‖ ≤ ∫ x in (-1 : ℝ)..1, ‖g x‖ := by
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
    (hg.norm.intervalIntegrable _ _)
  filter_upwards [] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_legendrePolynomialP_le_one k (abs_le.mpr ⟨hx.1.le, hx.2⟩))

/-- The Legendre coefficients of a smooth function decay like `k⁻²` and are absolutely
summable. -/
theorem summable_norm_legendreCoeff {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Summable fun k : ℕ =>
      ‖((k : ℂ) + 1 / 2) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x‖ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left
      (∫ x in (-1 : ℝ)..1, ‖legendreOperator (legendreOperator ψ) x‖)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [norm_norm]
  set A := ∫ x in (-1 : ℝ)..1, ‖legendreOperator (legendreOperator ψ) x‖
  set I := ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x
  have hL := contDiff_legendreOperator hψ
  have h2 : ((k : ℂ) * (k + 1)) ^ 2 * I =
      ∫ x in (-1 : ℝ)..1, legendreOperator (legendreOperator ψ) x * legendrePolynomialP k x := by
    rw [sq, mul_assoc, integral_legendreOperator_mul hψ, mul_neg,
      integral_legendreOperator_mul hL, neg_neg]
  have hb := norm_integral_mul_legendrePolynomialP_le (contDiff_legendreOperator hL).continuous k
  rw [← h2, norm_mul, norm_pow, norm_mul] at hb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1 : ‖((k : ℂ) + 1)‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [Complex.norm_natCast, hn1] at hb
  have hc : ‖((k : ℂ) + 1 / 2) * I‖ = (k + 1 / 2) * ‖I‖ := by
    rw [norm_mul]
    congr 1
    have : ((k : ℂ) + 1 / 2) = ((k + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  have hpos : 0 < ((k : ℝ) * (k + 1)) ^ 2 := by positivity
  have hI : ‖I‖ ≤ A / ((k : ℝ) * (k + 1)) ^ 2 := by
    rw [le_div_iff₀ hpos]
    linarith
  calc (k + 1 / 2) * ‖I‖ ≤ (k + 1 / 2) * (A / ((k : ℝ) * (k + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ A * ((k : ℝ) ^ 2)⁻¹ := by
        rw [mul_div_assoc', div_le_iff₀ hpos]
        have hk2 : (k + 1 / 2 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (k + 1)) ^ 2 := by
          rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          nlinarith
        calc (k + 1 / 2) * A ≤ (((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (k + 1)) ^ 2) * A :=
              mul_le_mul_of_nonneg_right hk2 hA
          _ = _ := by ring

/-- The tested Legendre kernel is the partial sum of the Legendre series at `a`. -/
theorem integral_legendre_kernel_mul {φ : ℝ → ℂ} (hφ : Continuous φ) (a : ℝ) (N : ℕ) :
    ∫ x in Ioo (-1 : ℝ) 1, (∑ k ∈ Finset.range N,
      ((k : ℂ) + 1 / 2) * legendrePolynomialP k x * legendrePolynomialP k a) * φ x =
      ∑ k ∈ Finset.range N,
        ((k : ℂ) + 1 / 2) * (∫ x in (-1 : ℝ)..1, φ x * legendrePolynomialP k x) *
          legendrePolynomialP k a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    exact (((continuous_const.mul (continuous_legendrePolynomialP_ofReal k)).mul
      continuous_const).mul hφ).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_comm, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  congr 1; ext x; ring

end LegendreKernel

/-- DLMF 1.17.22: `δ(x - a) = Σ_k (k + ½) P_k(x) P_k(a)` on `(-1, 1)` (Legendre polynomials
`legendrePolynomialP`), as the limit of the partial sums tested against test functions. -/
@[dlmf 1.17.E22]
theorem tendsto_legendre_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioo (-1) 1) φ) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∫ x in Ioo (-1 : ℝ) 1, (∑ k ∈ Finset.range N,
      ((k : ℂ) + 1 / 2) * DLMF.OrthogonalPolynomials.legendrePolynomialP k x *
        DLMF.OrthogonalPolynomials.legendrePolynomialP k a) * φ x) atTop (𝓝 (φ a)) := by
  simp_rw [LegendreKernel.integral_legendre_kernel_mul hφ.1.continuous a]
  have hs := LegendreKernel.summable_norm_legendreCoeff hφ.1
  simp only [← DLMF.OrthogonalPolynomials.legendreCoeff_def] at hs ⊢
  exact (DLMF.OrthogonalPolynomials.tendstoUniformlyOn_sum_legendreCoeff_of_summable_norm
    hφ.1.continuous.continuousOn hs).tendsto_at (Ioo_subset_Icc_self ha)

/-! ### Laguerre series of test functions

Helpers for DLMF 1.17.23: Laguerre coefficients of a smooth function supported in `(0, ∞)`
decay like `k⁻²`, and completeness of the Laguerre polynomials identifies the sum. -/

namespace LaguerreKernel

open DLMF.OrthogonalPolynomials Polynomial

/-- `e^{-x/2} |L_k(x)| ≤ 1` for `x ≥ 0`, for the real Laguerre polynomial. -/
theorem abs_eval_laguerreRealPolynomial_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(laguerreRealPolynomial 0 k).eval x| ≤ Real.exp (x / 2) := by
  have h := laguerrePolynomialL_zero_parameter_bound k hx
  rw [← Complex.ofReal_zero, ← eval_laguerreRealPolynomial, Complex.norm_real,
    Real.norm_eq_abs] at h
  have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (x / 2), Real.exp_pos (-x / 2),
    abs_nonneg ((laguerreRealPolynomial 0 k).eval x)]

/-- Orthonormality of the Laguerre polynomials `L_k = L_k^{(0)}` for `e^{-x} dx` on `(0, ∞)`. -/
theorem integral_exp_mul_laguerreReal_mul (j k : ℕ) :
    ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 j).eval x : ℝ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    have h := laguerrePolynomialL_norm (α := 0) (by norm_num) j
    simp only [Complex.ofReal_zero, cpow_zero, mul_one, add_zero] at h
    rw [Complex.Gamma_nat_eq_factorial,
      div_self (by exact_mod_cast (Nat.factorial_pos j).ne')] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp only [eval_laguerreRealPolynomial, Complex.ofReal_zero, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring
  · have h := laguerrePolynomialL_orthogonal (α := 0) (by norm_num) hjk
    simp only [Complex.ofReal_zero, cpow_zero, mul_one] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp only [eval_laguerreRealPolynomial, Complex.ofReal_zero, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring

/-- The Laguerre operator `(Tψ)(x) = -(x ψ''(x) + (1 - x) ψ'(x))`, so that
`(x e^{-x} ψ')' = -e^{-x} Tψ`. -/
def laguerreOperator (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((x : ℂ) * deriv (deriv ψ) x + (1 - x) * deriv ψ x)

/-- The Laguerre operator maps smooth functions to smooth functions. -/
theorem contDiff_laguerreOperator {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (laguerreOperator ψ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := by
    simpa [Function.iterate_succ_apply'] using hψ.iterate_deriv 2
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold laguerreOperator
  exact ((hc.mul h2).add ((contDiff_const.sub hc).mul h1)).neg

/-- The Laguerre operator preserves vanishing near a point. -/
theorem laguerreOperator_eventuallyEq_zero {ψ : ℝ → ℂ} {x : ℝ} (h : ψ =ᶠ[𝓝 x] 0) :
    laguerreOperator ψ =ᶠ[𝓝 x] 0 := by
  have h1 : deriv ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  have h2 : deriv (deriv ψ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  filter_upwards [h1, h2] with y hy1 hy2
  simp [laguerreOperator, hy1, hy2]

/-- The real derivative of `x ↦ (x e^{-x} L_k'(x) : ℂ)` is `-k e^{-x} L_k(x)`
(Laguerre's equation in self-adjoint form). -/
theorem hasDerivAt_laguerreFlux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (((y * Real.exp (-y) *
        (derivative (laguerreRealPolynomial 0 k)).eval y : ℝ)) : ℂ))
      (-(k : ℂ) * Real.exp (-x) * ((laguerreRealPolynomial 0 k).eval x : ℝ)) x := by
  set p := laguerreRealPolynomial 0 k
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hode := laguerreRealPolynomial_ode (α := 0) (by norm_num) k x
  have h' : HasDerivAt (fun y : ℝ => y * Real.exp (-y) * (derivative p).eval y)
      (-(k : ℝ) * Real.exp (-x) * p.eval x) x := by
    refine (((hasDerivAt_id' x).mul he).mul ((derivative p).hasDerivAt x)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination Real.exp (-x) * hode
  convert h'.ofReal_comp using 1
  push_cast
  ring

/-- The real derivative of `x ↦ x e^{-x} ψ'(x)` is `-e^{-x} (Tψ)(x)`. -/
theorem hasDerivAt_flux {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * Real.exp (-y) * deriv ψ y)
      (-(Real.exp (-x) : ℂ) * laguerreOperator ψ x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have hd := (h1.differentiable (by simp) x).hasDerivAt
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  convert (hc.mul he.ofReal_comp).mul hd using 1
  simp only [Pi.mul_apply]
  unfold laguerreOperator
  push_cast
  ring

/-- Self-adjointness of the Laguerre operator against `L_k` on `[0, R]`, for `ψ` vanishing near
`0` and near `R`: `k ∫₀^R e^{-x} L_k ψ = ∫₀^R e^{-x} L_k Tψ`. -/
theorem integral_laguerreOperator_mul {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R : ℝ}
    (h0 : ψ =ᶠ[𝓝 0] 0) (hR : ψ =ᶠ[𝓝 R] 0) (k : ℕ) :
    (k : ℂ) * ∫ x in (0 : ℝ)..R,
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x =
      ∫ x in (0 : ℝ)..R,
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * laguerreOperator ψ x := by
  set p := laguerreRealPolynomial 0 k
  have hdR : deriv ψ R = 0 := by rw [hR.deriv_eq]; simp
  have h := integral_mul_deriv_flux_eq (a := 0) (b := R)
    (fun x => (hψ.differentiable (by simp) x).hasDerivAt)
    (fun x => (p.hasDerivAt x).ofReal_comp) (hasDerivAt_flux hψ) (hasDerivAt_laguerreFlux k)
    (hψ.continuous_deriv (by simp)) (by fun_prop)
    (by have := (contDiff_laguerreOperator hψ).continuous; fun_prop) (by fun_prop)
    (fun x => by push_cast; ring) (by simp [h0.self_of_nhds, hR.self_of_nhds, hdR])
  have e1 : ∫ x in (0 : ℝ)..R, ψ x * (-(k : ℂ) * Real.exp (-x) * ((p.eval x : ℝ) : ℂ)) =
      -(k : ℂ) * ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((p.eval x : ℝ) : ℂ) * ψ x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x in (0 : ℝ)..R, ((p.eval x : ℝ) : ℂ) *
      (-(Real.exp (-x) : ℂ) * laguerreOperator ψ x) =
      -∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((p.eval x : ℝ) : ℂ) * laguerreOperator ψ x := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [e1, e2] at h
  linear_combination -h

/-- `|∫₀^R e^{-x} L_k F| ≤ ∫₀^R e^{-x/2} |F|`, from `e^{-x/2} |L_k(x)| ≤ 1` on `[0, ∞)`. -/
theorem norm_integral_exp_mul_laguerre_le {F : ℝ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) :
    ‖∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * F x‖ ≤
      ∫ x in (0 : ℝ)..R, Real.exp (-x / 2) * ‖F x‖ := by
  refine intervalIntegral.norm_integral_le_of_norm_le hR ?_
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2) * ‖F x‖).intervalIntegrable _ _)
  filter_upwards [] with x hx
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hb := abs_eval_laguerreRealPolynomial_le k hx.1.le
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-x) * |(laguerreRealPolynomial 0 k).eval x| ≤
      Real.exp (-x) * Real.exp (x / 2) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := he

/-- The coefficients `∫₀^R e^{-x} L_k ψ` decay like `k⁻²` and are absolutely summable. -/
theorem summable_norm_integral_exp_mul_laguerre {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : 0 ≤ R) (h0 : ψ =ᶠ[𝓝 0] 0) (hR' : ψ =ᶠ[𝓝 R] 0) :
    Summable fun k : ℕ => ‖∫ x in (0 : ℝ)..R,
      (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x‖ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left
      (∫ x in (0 : ℝ)..R, Real.exp (-x / 2) * ‖laguerreOperator (laguerreOperator ψ) x‖)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [norm_norm]
  set I := ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) *
    ψ x
  have hT := contDiff_laguerreOperator hψ
  have h2 : (k : ℂ) ^ 2 * I = ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) * laguerreOperator (laguerreOperator ψ) x := by
    rw [sq, mul_assoc, integral_laguerreOperator_mul hψ h0 hR' k,
      integral_laguerreOperator_mul hT (laguerreOperator_eventuallyEq_zero h0)
        (laguerreOperator_eventuallyEq_zero hR') k]
  have hb := norm_integral_exp_mul_laguerre_le (contDiff_laguerreOperator hT).continuous hR k
  rw [← h2, norm_mul, norm_pow, Complex.norm_natCast] at hb
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hk0, mul_comm]
  exact hb

/-- The Laguerre series `∑ c_k L_k(x)`. -/
def laguerreSeries (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' k, c k * ((laguerreRealPolynomial 0 k).eval x : ℝ)

section Series

variable {c : ℕ → ℂ}

/-- `|c_k L_k(x)| ≤ |c_k| e^{x/2}` for `x ≥ 0`. -/
theorem norm_laguerre_term_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖c k * ((laguerreRealPolynomial 0 k).eval x : ℝ)‖ ≤ ‖c k‖ * Real.exp (x / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_eval_laguerreRealPolynomial_le k hx) (norm_nonneg _)

/-- `|∑ c_k L_k(x)| ≤ (∑ |c_k|) e^{x/2}` for `x ≥ 0`. -/
theorem norm_laguerreSeries_le (hc : Summable fun k => ‖c k‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖laguerreSeries c x‖ ≤ (∑' k, ‖c k‖) * Real.exp (x / 2) := by
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (hc.mul_right _).hasSum fun k => norm_laguerre_term_le k hx

/-- The Laguerre series of absolutely summable coefficients is continuous on `(0, ∞)`. -/
theorem continuousOn_laguerreSeries (hc : Summable fun k => ‖c k‖) :
    ContinuousOn (laguerreSeries c) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have hT : ContinuousOn (laguerreSeries c) (Ioo 0 (x + 1)) := by
    refine continuousOn_tsum (fun k => by fun_prop) (hc.mul_right (Real.exp ((x + 1) / 2)))
      fun k y hy => (norm_laguerre_term_le k hy.1.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.2])) (norm_nonneg _))
  exact hT.continuousAt (Ioo_mem_nhds hx (lt_add_one x))

end Series

/-- The finite measure `e^{-x/2} dx` on `(0, ∞)`. -/
def halfExpMeasure : Measure ℝ :=
  weightMeasure (Ioi 0) fun x => Real.exp (-x / 2)

/-- The measure `e^{-x/2} dx` on `(0, ∞)` has an exponential moment. -/
theorem exists_integrable_exp_halfExpMeasure :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) halfExpMeasure := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [halfExpMeasure, integrable_weightMeasure_iff measurableSet_Ioi (by fun_prop)
    (fun x _ => (Real.exp_pos _).le)]
  refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 4)).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  rw [abs_of_pos (show (0 : ℝ) < x from hx), ← Real.exp_add]
  ring_nf

/-- Integration against `e^{-x/2} dx` on `(0, ∞)` for complex integrands. -/
theorem integral_halfExpMeasure (f : ℝ → ℂ) :
    ∫ x, f x ∂halfExpMeasure = ∫ x in Ioi 0, (Real.exp (-x / 2) : ℂ) * f x := by
  rw [halfExpMeasure, weightMeasure_def, integral_withDensity_eq_integral_smul (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul]

/-- A polynomial times `e^{-x/2}` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_eval (q : ℝ[X]) :
    IntegrableOn (fun x => Real.exp (-x / 2) * q.eval x) (Ioi 0) := by
  have hexp := exists_integrable_exp_halfExpMeasure
  obtain ⟨a, ha, hi⟩ := hexp
  have : IsFiniteMeasure halfExpMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hm := TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) ⟨a, ha, hi⟩ q
  have hint := hm.integrable (by norm_num)
  rw [halfExpMeasure] at hint
  rw [← integrable_weightMeasure_iff measurableSet_Ioi (by fun_prop)
    (fun x _ => (Real.exp_pos _).le)]
  simpa using hint

/-- Termwise integration of a Laguerre series against `e^{-x} L_j`. -/
theorem integral_exp_mul_laguerre_mul_laguerreSeries {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c k‖) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 j).eval x : ℝ) *
      laguerreSeries c x = c j := by
  set pj := laguerreRealPolynomial 0 j
  set F : ℕ → ℝ → ℂ := fun k x => (Real.exp (-x) : ℂ) * ((pj.eval x : ℝ) : ℂ) *
    (c k * ((laguerreRealPolynomial 0 k).eval x : ℝ))
  have hg := (integrableOn_exp_mul_eval pj).norm
  have hb (k : ℕ) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ‖F k x‖ ≤ ‖c k‖ * ‖Real.exp (-x / 2) * pj.eval x‖ := by
    have h1 := norm_laguerre_term_le (c := c) k (le_of_lt hx)
    have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h1 ⊢
    calc Real.exp (-x) * |pj.eval x| * (‖c k‖ * |(laguerreRealPolynomial 0 k).eval x|)
        ≤ Real.exp (-x) * |pj.eval x| * (‖c k‖ * Real.exp (x / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖c k‖ * (Real.exp (-x / 2) * |pj.eval x|) := by rw [← he]; ring
  have hInt (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) :=
    (hg.const_mul ‖c k‖).mono' (by fun_prop : Continuous (F k)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (hb k)))
  have hsum : Summable fun k => ∫ x in Ioi (0 : ℝ), ‖F k x‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
      (fun k => ?_) (hc.mul_right (∫ x in Ioi (0 : ℝ), ‖Real.exp (-x / 2) * pj.eval x‖))
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hInt k).norm (hg.const_mul _) measurableSet_Ioi (hb k)
  have hF : ∀ x, (Real.exp (-x) : ℂ) * ((pj.eval x : ℝ) : ℂ) * laguerreSeries c x =
      ∑' k, F k x := fun x => by
    rw [laguerreSeries, ← tsum_mul_left]
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  have hk (k : ℕ) : ∫ x in Ioi (0 : ℝ), F k x = c k * if j = k then 1 else 0 := by
    rw [← integral_exp_mul_laguerreReal_mul j k, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F]
    ring
  simp_rw [hk, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single j fun k hk => by simp [Ne.symm hk]]
  simp

/-- `e^{-x} L_n(x) ∑ c_k L_k(x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_laguerre_mul_laguerreSeries {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c k‖) (n : ℕ) :
    IntegrableOn (fun x => (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) *
      laguerreSeries c x) (Ioi 0) := by
  set pn := laguerreRealPolynomial 0 n
  refine ((integrableOn_exp_mul_eval pn).norm.const_mul (∑' k, ‖c k‖)).mono'
    (ContinuousOn.aestronglyMeasurable (by
      have := continuousOn_laguerreSeries hc
      fun_prop) measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => ?_))
  have h1 := norm_laguerreSeries_le hc (le_of_lt (show (0 : ℝ) < x from hx))
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-x) * |pn.eval x| * ‖laguerreSeries c x‖ ≤
      Real.exp (-x) * |pn.eval x| * ((∑' k, ‖c k‖) * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [← he]; ring

/-- The Laguerre polynomials `L_n^{(0)}` span all real polynomials. -/
theorem span_range_laguerreRealPolynomial :
    Submodule.span ℝ (Set.range (laguerreRealPolynomial 0)) = ⊤ :=
  Polynomial.Sequence.span (⟨laguerreRealPolynomial 0, fun n => by
      rw [degree_eq_natDegree (laguerreRealPolynomial_ne_zero (by norm_num) n),
        laguerreRealPolynomial_natDegree (by norm_num) n]⟩ : Polynomial.Sequence ℝ) fun i =>
    isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <|
      laguerreRealPolynomial_ne_zero (by norm_num) i

/-- A function in `L²(ν)` orthogonal to every `L_n^{(0)}` vanishes `ν`-almost everywhere, when
`ν` has a finite exponential moment. -/
theorem ae_eq_zero_of_forall_integral_mul_laguerre_eq_zero {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {f : ℝ → ℂ} (hf : MemLp f 2 ν)
    (hcoeff : ∀ n, ∫ x, f x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ) ∂ν = 0) :
    f =ᵐ[ν] 0 := by
  have hint (q : ℝ[X]) : Integrable (fun x => f x * ((q.eval x : ℝ) : ℂ)) ν := by
    simpa [Pi.mul_def] using
      hf.integrable_mul (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℂ) hexp q)
  have hall (q : ℝ[X]) : ∫ x, f x * ((q.eval x : ℝ) : ℂ) ∂ν = 0 := by
    have hq : q ∈ Submodule.span ℝ (Set.range (laguerreRealPolynomial 0)) := by
      rw [span_range_laguerreRealPolynomial]; trivial
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hcoeff n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, Complex.ofReal_add, mul_add]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul r x _ hx =>
      simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul]
      have : (fun a => f a * ((r : ℂ) * ((x.eval a : ℝ) : ℂ))) =
          fun a => (r : ℂ) * (f a * ((x.eval a : ℝ) : ℂ)) := funext fun a => by ring
      rw [this, integral_const_mul, hx, mul_zero]
  refine TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hf
    fun n => ?_
  have := hall (X ^ n)
  simpa [mul_comm] using this

/-- **Completeness step.** If a continuous `ψ` on `(0, ∞)` with `e^{-x/2} |ψ|` bounded has the
Laguerre coefficients `c_j`, and `∑ |c_j| < ∞`, then `ψ` is the sum of its Laguerre series on
`(0, ∞)`. -/
theorem eqOn_laguerreSeries {c : ℕ → ℂ} (hc : Summable fun k => ‖c k‖) {ψ : ℝ → ℂ}
    (hψc : ContinuousOn ψ (Ioi 0)) {B : ℝ}
    (hψb : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x / 2) * ‖ψ x‖ ≤ B)
    (hψi : ∀ j, IntegrableOn (fun x => (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x) (Ioi 0))
    (hψj : ∀ j, ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x = c j) :
    EqOn ψ (laguerreSeries c) (Ioi 0) := by
  set G := laguerreSeries c
  set S := ∑' k, ‖c k‖
  set g : ℝ → ℂ := fun x => (Real.exp (-x / 2) : ℂ) * (ψ x - G x)
  have hexp := exists_integrable_exp_halfExpMeasure
  obtain ⟨a, ha, hi⟩ := hexp
  have : IsFiniteMeasure halfExpMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hac : halfExpMeasure ≪ volume.restrict (Ioi 0) := by
    rw [halfExpMeasure, weightMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hgc : ContinuousOn g (Ioi 0) := by
    have := continuousOn_laguerreSeries hc
    fun_prop
  have hbound : ∀ᵐ x ∂halfExpMeasure, ‖g x‖ ≤ B + S := by
    filter_upwards [hac.ae_le (ae_restrict_mem measurableSet_Ioi)] with x hx
    have h1 := norm_laguerreSeries_le hc (le_of_lt (show (0 : ℝ) < x from hx))
    have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-x / 2) * ‖ψ x - G x‖ ≤ Real.exp (-x / 2) * (‖ψ x‖ + ‖G x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ B + Real.exp (-x / 2) * (S * Real.exp (x / 2)) := by
          rw [mul_add]
          exact add_le_add (hψb x hx) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ = B + S := by rw [mul_left_comm, he, mul_one]
  have hL2 : MemLp g 2 halfExpMeasure :=
    MemLp.of_bound ((hgc.aestronglyMeasurable measurableSet_Ioi).mono_ac hac) (B + S) hbound
  have hcoeff (n : ℕ) : ∫ x, g x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ)
      ∂halfExpMeasure = 0 := by
    rw [integral_halfExpMeasure]
    have hpt : ∀ x : ℝ, (Real.exp (-x / 2) : ℂ) *
        (g x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ)) =
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) * ψ x -
          (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) * G x := fun x => by
      have he : (Real.exp (-x / 2) : ℂ) * Real.exp (-x / 2) = Real.exp (-x) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      simp only [g]
      linear_combination (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ) * (ψ x - G x) * he
    simp_rw [hpt]
    rw [integral_sub (hψi n) (integrableOn_exp_mul_laguerre_mul_laguerreSeries hc n), hψj n,
      integral_exp_mul_laguerre_mul_laguerreSeries hc n, sub_self]
  have h0 := ae_eq_zero_of_forall_integral_mul_laguerre_eq_zero ⟨a, ha, hi⟩ hL2 hcoeff
  have h1 := ae_of_ae_weightMeasure measurableSet_Ioi (by fun_prop)
    (fun x _ => Real.exp_pos (-x / 2)) h0
  have h2 : ψ =ᵐ[volume.restrict (Ioi 0)] G := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [h1] with x hx hxI
    have := hx hxI
    simp only [g, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
      (Real.exp_pos _).ne', false_or, sub_eq_zero] at this
    exact this
  exact Measure.eqOn_open_of_ae_eq h2 isOpen_Ioi hψc (continuousOn_laguerreSeries hc)

/-- An integral over `(0, ∞)` of a function vanishing beyond `R ≥ 0` is an integral over
`[0, R]`. -/
theorem setIntegral_Ioi_eq_intervalIntegral {F : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ x, R < x → F x = 0) : ∫ x in Ioi 0, F x = ∫ x in (0 : ℝ)..R, F x := by
  rw [intervalIntegral.integral_of_le hR,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
  intro x hx
  exact hF x (lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩)

/-- `L_k^{(0)}(x)` at a real point is the real Laguerre polynomial. -/
theorem laguerrePolynomialL_zero_ofReal (k : ℕ) (x : ℝ) :
    laguerrePolynomialL 0 k x = ((laguerreRealPolynomial 0 k).eval x : ℝ) := by
  simpa using (eval_laguerreRealPolynomial 0 k x).symm

/-- The tested Laguerre kernel is `e^{-a/2}` times the partial sum of the Laguerre series of
`e^{x/2} φ` at `a`, for `φ` vanishing beyond `R ≥ 0`. -/
theorem integral_laguerre_kernel_mul {φ : ℝ → ℂ} (hφ : Continuous φ) {R : ℝ} (hR0 : 0 ≤ R)
    (hzero : ∀ x, R < x → φ x = 0) (a : ℝ) (N : ℕ) :
    ∫ x in Ioi (0 : ℝ), ((Real.exp (-(x + a) / 2) : ℂ) *
      ∑ k ∈ Finset.range N, laguerrePolynomialL 0 k x * laguerrePolynomialL 0 k a) * φ x =
      (Real.exp (-a / 2) : ℂ) * ∑ k ∈ Finset.range N, (∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
        ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)) *
          ((laguerreRealPolynomial 0 k).eval a : ℝ) := by
  rw [setIntegral_Ioi_eq_intervalIntegral hR0 fun x hx => by simp [hzero x hx], Finset.mul_sum]
  have hterm (k : ℕ) : (Real.exp (-a / 2) : ℂ) * ((∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)) *
        ((laguerreRealPolynomial 0 k).eval a : ℝ)) =
      ∫ x in (0 : ℝ)..R, ((Real.exp (-a / 2) : ℂ) * ((laguerreRealPolynomial 0 k).eval a : ℝ)) *
        ((Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) *
          ((Real.exp (x / 2) : ℂ) * φ x)) := by
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
      ((by fun_prop : Continuous fun x : ℝ => (Real.exp (-x) : ℂ) *
        ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)).const_mul
          _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [laguerrePolynomialL_zero_ofReal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Real.exp (-(x + a) / 2) : ℂ) =
      Real.exp (-a / 2) * Real.exp (-x) * Real.exp (x / 2) := by
    simp only [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [he]
  ring

end LaguerreKernel

/-- DLMF 1.17.23: `δ(x - a) = e^{-(x+a)/2} Σ_k L_k(x) L_k(a)` on `(0, ∞)` (Laguerre polynomials
`laguerrePolynomialL 0`). -/
@[dlmf 1.17.E23]
theorem tendsto_laguerre_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∫ x in Ioi (0 : ℝ), ((Real.exp (-(x + a) / 2) : ℂ) *
      ∑ k ∈ Finset.range N, DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 k x *
        DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 k a) * φ x) atTop (𝓝 (φ a)) := by
  open LaguerreKernel DLMF.OrthogonalPolynomials in
  obtain ⟨M, hM⟩ := (hφ.2.1 : IsCompact (tsupport φ)).bddAbove
  set R := max M a + 1
  have hR0 : 0 ≤ R := by positivity
  have hzero : ∀ x, M < x → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hM h) (not_le.mpr hx)
  have hMR : M < R := by simp only [R]; linarith [le_max_left M a]
  have hφR : φ =ᶠ[𝓝 R] 0 := by filter_upwards [Ioi_mem_nhds hMR] with x hx using hzero x hx
  have hφ0 : φ =ᶠ[𝓝 0] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl (0 : ℝ) (hφ.2.2 h)
  set ψ : ℝ → ℂ := fun x => (Real.exp (x / 2) : ℂ) * φ x
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul hφ.1
  have hψ0 : ψ =ᶠ[𝓝 0] 0 := by filter_upwards [hφ0] with x hx; simp [ψ, hx]
  have hψR : ψ =ᶠ[𝓝 R] 0 := by filter_upwards [hφR] with x hx; simp [ψ, hx]
  set c : ℕ → ℂ := fun k => ∫ x in (0 : ℝ)..R,
    (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x
  have hc : Summable fun k => ‖c k‖ :=
    summable_norm_integral_exp_mul_laguerre hψ hR0 hψ0 hψR
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hψcs : HasCompactSupport ψ := hφ.2.1.mul_left
  have hψi (j : ℕ) : IntegrableOn (fun x => (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport (by have := hψ.continuous; fun_prop)
      hψcs.mul_left).integrableOn
  have hψj (j : ℕ) : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x = c j :=
    setIntegral_Ioi_eq_intervalIntegral hR0 fun x hx => by
      simp [ψ, hzero x (hMR.trans hx)]
  have hψb : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x / 2) * ‖ψ x‖ ≤ C := fun x _ => by
    have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, he, one_mul]
    exact hC x
  have heq := eqOn_laguerreSeries hc hψ.continuous.continuousOn hψb hψi hψj
  have hsa : Summable fun k => c k * ((laguerreRealPolynomial 0 k).eval a : ℝ) :=
    Summable.of_norm_bounded (hc.mul_right (Real.exp (a / 2)))
      fun k => norm_laguerre_term_le k ha.le
  have hlim := (hsa.hasSum.tendsto_sum_nat).const_mul (Real.exp (-a / 2) : ℂ)
  have hA : ∑' k, c k * (((laguerreRealPolynomial 0 k).eval a : ℝ) : ℂ) = ψ a := (heq ha).symm
  rw [hA] at hlim
  have hφa : (Real.exp (-a / 2) : ℂ) * ψ a = φ a := by
    simp only [ψ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf; simp
  rw [hφa] at hlim
  exact hlim.congr fun N =>
    (integral_laguerre_kernel_mul hφ.1.continuous hR0 (fun x hx => hzero x (hMR.trans hx)) a N).symm

/-- DLMF 1.17.24: `δ(x - a) = π^{-1/2} e^{-(x²+a²)/2} Σ_k H_k(x) H_k(a) / (2^k k!)` on `ℝ`
(physicists' Hermite polynomials `hermitePolynomialH`). -/
@[dlmf 1.17.E24]
theorem tendsto_hermite_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, ((Real.exp (-(x ^ 2 + a ^ 2) / 2) / Real.sqrt Real.pi : ℝ) *
      ∑ k ∈ Finset.range N,
        (((DLMF.OrthogonalPolynomials.hermitePolynomialH k).map (Int.castRingHom ℝ)).eval x *
          ((DLMF.OrthogonalPolynomials.hermitePolynomialH k).map (Int.castRingHom ℝ)).eval a /
            (2 ^ k * k.factorial) : ℝ) : ℂ) * φ x) atTop (𝓝 (φ a)) := by
  exact HermiteKernel.tendsto_integral_hermite_kernel_mul hφ.1 hφ.2.1 a

/-- DLMF 1.17.25: `δ(cos θ₁ - cos θ₂) δ(φ₁ - φ₂) = Σ_ℓ Σ_{m=-ℓ}^{ℓ} Y_{ℓ,m}(θ₁, φ₁)
conj(Y_{ℓ,m}(θ₂, φ₂))`, tested against smooth functions `f(θ, φ)` on the sphere with the
surface measure `sin θ dθ dφ`, at a point with `0 < θ₂ < π`. Smoothness on the sphere is
expressed through the degree-zero homogeneous extension `p ↦ f(arccos(p₃/‖p‖), arg(p₁ + i p₂))`,
which is required to be smooth on `ℝ³ \ {0}`; it is never continuous at `0` unless `f` is
constant. The function `f` is `2π`-periodic in `φ`. -/
@[dlmf 1.17.E25]
theorem tendsto_sphericalHarmonic_kernel {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 3) =>
      f (Real.arccos (p 2 / ‖p‖), Complex.arg (p 0 + p 1 * I))) {p | p ≠ 0})
    (hper : ∀ θ φ, f (θ, φ + 2 * Real.pi) = f (θ, φ)) {θ₂ φ₂ : ℝ}
    (hθ₂ : θ₂ ∈ Ioo 0 Real.pi) (hφ₂ : φ₂ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun L : ℕ => ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ φ₁ in -Real.pi..Real.pi,
      (∑ ℓ ∈ Finset.range L, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        DLMF.Legendre.sphericalHarmonic ℓ m θ₁ φ₁ *
          starRingEnd ℂ (DLMF.Legendre.sphericalHarmonic ℓ m θ₂ φ₂)) *
        f (θ₁, φ₁) * Real.sin θ₁) atTop (𝓝 (f (θ₂, φ₂))) := by
  sorry

end DLMF.AlgebraicAnalytic
