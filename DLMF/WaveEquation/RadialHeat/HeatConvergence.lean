/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.GreenOperator
import all DLMF.WaveEquation.RadialHeat.BesselEigenmodes
import all DLMF.WaveEquation.RadialHeat.BesselEigenbasis
import DLMF.WaveEquation.Helmholtz
import DLMF.Bessel.FourierBessel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mean-square convergence of the cooled-cylinder solution

The heat expansion multiplies each Fourier–Bessel coefficient by `exp(-jₙ² t)`. These
multipliers are bounded by one and tend to one, so dominated convergence in `ℓ²` gives strong
convergence to the initial data. At positive times, the pointwise heat series represents the
same `L²` element, by uniqueness of the almost-everywhere limit along a subsequence.
-/

noncomputable section

open Complex MeasureTheory Set Filter DLMF.Bessel
open scoped Real Topology ENNReal InnerProductSpace

namespace DLMF.WaveEquation

/-- Modal heat multiplier with time truncated below at zero. -/
private def radialHeatFactor (a t : ℝ) : ℂ := (Real.exp (-(a ^ 2) * max t 0) : ℂ)

/-- Heat multipliers have norm at most one. -/
private theorem norm_radialHeatFactor_le (a t : ℝ) : ‖radialHeatFactor a t‖ ≤ 1 := by
  rw [radialHeatFactor, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_max_right _ _)

/-- Each heat multiplier tends to one as time tends to zero. -/
private theorem radialHeatFactor_tendsto_zero (a : ℝ) :
    Tendsto (radialHeatFactor a) (𝓝 0) (𝓝 1) := by
  have h : Continuous (radialHeatFactor a) := by unfold radialHeatFactor; fun_prop
  simpa only [radialHeatFactor, max_self, mul_zero, Real.exp_zero, ofReal_one] using h.tendsto 0

/-- Square-summable complex sequences of radial mode coefficients. -/
private abbrev RadialCoefficients := lp (fun _ : ℕ => ℂ) 2

/-- Coefficient sequence obtained by applying the heat multipliers. -/
private def radialHeatCoefficients (j : ℕ → ℝ) (x : RadialCoefficients) (t : ℝ) :
    RadialCoefficients :=
  ⟨fun n => radialHeatFactor (j n) t * x n, by
    change Memℓp (fun n => radialHeatFactor (j n) t * x n) 2
    rw [memℓp_gen_iff (by norm_num)]
    have h := (lp.hasSum_norm (p := 2) (by norm_num) x).summable
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h ⊢
    exact h.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_radialHeatFactor_le _ _)⟩

/-- The damped coefficient sequence tends in norm to the initial sequence. -/
private theorem radialHeatCoefficients_tendsto (j : ℕ → ℝ) (x : RadialCoefficients) :
    Tendsto (radialHeatCoefficients j x) (𝓝 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let d (t : ℝ) (n : ℕ) := ‖radialHeatFactor (j n) t * x n - x n‖ ^ 2
  have hs : Summable (fun n => 4 * ‖x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).summable.mul_left 4
  have hT (n : ℕ) : Tendsto (fun t => d t n) (𝓝 0) (𝓝 0) := by
    have h := (((radialHeatFactor_tendsto_zero (j n)).mul_const (x n)).sub_const (x n)).norm.pow 2
    simpa only [d, one_mul, sub_self, norm_zero, zero_pow two_ne_zero] using h
  have hb (t : ℝ) (n : ℕ) : ‖d t n‖ ≤ 4 * ‖x n‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖radialHeatFactor (j n) t * x n - x n‖ ≤ 2 * ‖x n‖ :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, two_mul]
        have hn : ‖radialHeatFactor (j n) t‖ * ‖x n‖ ≤ ‖x n‖ :=
          mul_le_of_le_one_left (norm_nonneg (x n)) (norm_radialHeatFactor_le _ _)
        linarith)
    calc
      _ ≤ (2 * ‖x n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  have he (t : ℝ) : (∑' n, d t n) = ‖radialHeatCoefficients j x t - x‖ ^ 2 := by
    have h := (lp.hasSum_norm (p := 2) (by norm_num)
      (radialHeatCoefficients j x t - x)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h]
    congr 1
  have h := tendsto_tsum_of_dominated_convergence hs hT (Eventually.of_forall hb)
  simp only [tsum_zero] at h
  have hh := (Real.continuous_sqrt.tendsto 0).comp (h.congr he)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hh

/-- Heat evolution obtained by synthesis in the radial Hilbert basis. -/
private def radialHeatLp (B : HilbertBasis ℕ ℂ RadialL2) (j : ℕ → ℝ) (f : RadialL2)
    (t : ℝ) : RadialL2 :=
  B.repr.symm (radialHeatCoefficients j (B.repr f) t)

/-- The heat evolution tends in norm to its initial data. -/
private theorem radialHeatLp_tendsto (B : HilbertBasis ℕ ℂ RadialL2)
    (j : ℕ → ℝ) (f : RadialL2) : Tendsto (radialHeatLp B j f) (𝓝 0) (𝓝 f) := by
  have h := (B.repr.symm.continuous.tendsto (B.repr f)).comp
    (radialHeatCoefficients_tendsto j (B.repr f))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Hilbert-space expansion of the evolved data as a sum of damped modes. -/
private theorem hasSum_radialHeatLp (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    {B : HilbertBasis ℕ ℂ RadialL2} (hB : ⇑B = fun n => normalizedRadialBesselMode (j n))
    {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume) (t : ℝ) :
    HasSum (fun n => (radialHeatFactor (j n) t * fourierBesselCoefficient 0 j f n) •
      radialBesselMode (j n)) (radialHeatLp B j (hf.toLp f) t) := by
  have h := B.hasSum_repr_symm (radialHeatCoefficients j (B.repr (hf.toLp f)) t)
  have he (n : ℕ) : radialHeatCoefficients j (B.repr (hf.toLp f)) t n • B n =
      (radialHeatFactor (j n) t * fourierBesselCoefficient 0 j f n) • radialBesselMode (j n) := by
    change (radialHeatFactor (j n) t * B.repr (hf.toLp f) n) • B n = _
    rw [mul_smul, radialBesselHilbertBasis_repr_smul j hj hB hf, smul_smul]
  rw [funext he] at h
  exact h

/-- The vector of one heat mode agrees almost everywhere with the pointwise mode. -/
private theorem radialHeatMode_ae (j : ℕ → ℝ) (f : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ((radialHeatFactor (j n) t * fourierBesselCoefficient 0 j f n) •
      radialBesselMode (j n) : RadialL2) =ᵐ[radialVolume] fun r =>
      fourierBesselCoefficient 0 j f n * heatMode (j n) r t := by
  filter_upwards [Lp.coeFn_smul (radialHeatFactor (j n) t * fourierBesselCoefficient 0 j f n)
    (radialBesselMode (j n)), radialBesselMode_ae (j n)] with r hs hJ
  rw [hs, Pi.smul_apply, smul_eq_mul, hJ]
  simp only [heatMode, radialBesselFun, radialHeatFactor, max_eq_left ht, ofReal_exp,
    ofReal_mul, ofReal_neg, ofReal_pow]
  ring

/-- The Hilbert-space heat vector is represented by the Fourier–Bessel series. -/
private theorem radialHeatLp_ae_eq_series (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    {B : HilbertBasis ℕ ℂ RadialL2} (hB : ⇑B = fun n => normalizedRadialBesselMode (j n))
    {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume) {t : ℝ} (ht : 0 ≤ t) {u : ℝ → ℂ}
    (hU : ∀ r, HasSum (fun n => fourierBesselCoefficient 0 j f n * heatMode (j n) r t) (u r)) :
    radialHeatLp B j (hf.toLp f) t =ᵐ[radialVolume] u := by
  let v (n : ℕ) := (radialHeatFactor (j n) t * fourierBesselCoefficient 0 j f n) •
    radialBesselMode (j n)
  have hT : Tendsto (fun N => ∑ n ∈ Finset.range N, v n) atTop
      (𝓝 (radialHeatLp B j (hf.toLp f) t)) := (hasSum_radialHeatLp j hj hB hf t).tendsto_sum_nat
  obtain ⟨S, hS, hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hSum : ∀ᵐ r ∂radialVolume, ∀ N : ℕ, (∑ n ∈ Finset.range N, v n : RadialL2) r =
      ∑ n ∈ Finset.range N, fourierBesselCoefficient 0 j f n * heatMode (j n) r t := by
    apply ae_all_iff.mpr
    intro N
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) v,
      ae_all_iff.mpr (fun n => radialHeatMode_ae j f ht n)] with r h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ => h2 n
  filter_upwards [hAe, hSum] with r hr hSumr
  have htr := (hU r).tendsto_sum_nat.comp hS.tendsto_atTop
  exact tendsto_nhds_unique hr (htr.congr (fun n => (hSumr (S n)).symm))

/-- The integrated squared error tends to zero at the initial time. -/
private theorem tendsto_radialBesselHeat_mean_sq (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume)
    {u : ℝ → ℝ → ℂ}
    (hU : ∀ t > 0, ∀ r, HasSum (fun n => fourierBesselCoefficient 0 j f n * heatMode (j n) r t)
      (u r t)) :
    Tendsto (fun t : ℝ => ∫ r, ‖u r t - f r‖ ^ 2 ∂radialVolume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_radialBesselHilbertBasis j hj
  let F := hf.toLp f
  let U := radialHeatLp B j F
  have hlim : Tendsto (fun t : ℝ => U t - F) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using
      ((radialHeatLp_tendsto B j F).mono_left nhdsWithin_le_nhds).sub_const F
  have hquad : Tendsto (fun t => ‖U t - F‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_pow two_ne_zero] using hlim.norm.pow 2
  refine hquad.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (U t) F, hf.coeFn_toLp,
    radialHeatLp_ae_eq_series j hj hB hf ht.le (hU t ht)] with r hr hφ hu
  rw [hr, Pi.sub_apply, hφ, hu]

end DLMF.WaveEquation
