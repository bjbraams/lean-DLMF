/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.Basic
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Gaussian delta sequences

Gaussian kernels recover a test function at continuity points and the mean of its
one-sided limits at a jump. These are the delta sequences of DLMF §1.17(i).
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

end DLMF.AlgebraicAnalytic
