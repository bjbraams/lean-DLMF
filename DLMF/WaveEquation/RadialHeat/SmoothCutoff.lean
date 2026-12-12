module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.WaveEquation.RadialHeat.KernelOrder
import all DLMF.WaveEquation.RadialHeat.SmoothExpansion
import all DLMF.WaveEquation.RadialHeat.SmoothGenerator
import all DLMF.WaveEquation.RadialHeat.Order
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Quadratic heat approximation of radial cutoffs

A smooth interior cutoff constant near the evaluation point has zero radial Laplacian there.
Its heat evolution therefore changes the value at that point by at most a multiple of (t^2).
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped Real ContDiff Topology

namespace DLMF.WaveEquation

/-- Quadratic remainder estimate for the exponential at a nonpositive argument. -/
private theorem exp_neg_sub_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x ^ 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have hpos : 0 < 1 + x := by linarith
    have h : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hpos]
      linarith [Real.add_one_le_exp x]
    calc
      _ ≤ (1 + x)⁻¹ - 1 + x := by linarith
      _ = x ^ 2 / (1 + x) := by field_simp; ring
      _ ≤ _ := div_le_self (sq_nonneg _) (by linarith)

/-- Bound for a single mode in the first-order time expansion of the heat series. -/
private theorem norm_radialHeatTaylorSummand_le (c : ℂ) {a t r : ℝ} (ht : 0 ≤ t) :
    ‖c * heatMode a r t - c * besselJ 0 (a * r : ℝ) +
      (t : ℂ) * (((a ^ 2 : ℝ) : ℂ) * c * besselJ 0 (a * r : ℝ))‖ ≤
      t ^ 2 * (‖c‖ * a ^ 4) := by
  let x := a ^ 2 * t
  have he : c * heatMode a r t - c * besselJ 0 (a * r : ℝ) +
      (t : ℂ) * (((a ^ 2 : ℝ) : ℂ) * c * besselJ 0 (a * r : ℝ)) =
      (c * besselJ 0 (a * r : ℝ)) * ((Real.exp (-x) - 1 + x : ℝ) : ℂ) := by
    simp only [heatMode, x, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_neg,
      ofReal_one, ofReal_exp, neg_mul]
    ring
  obtain ⟨hl, hu⟩ := exp_neg_sub_one_add_le_sq (mul_nonneg (sq_nonneg a) ht)
  rw [he, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hl]
  calc
    _ ≤ ‖c‖ * 1 * x ^ 2 := by
      gcongr
      exact norm_besselJ_zero_real_le_one (a * r)
    _ = _ := by dsimp only [x]; ring

/-- The radial heat series has a quadratic time remainder after the Laplacian correction. -/
private theorem norm_radialHeatSeries_sub_taylor_le (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      ‖radialHeatSeries j φ r t - φ r + (t : ℂ) * negativeRadialLaplacian φ r‖ ≤ C * t ^ 2 := by
  let A := negativeRadialLaplacian φ
  let m (n : ℕ) := ‖fourierBesselCoefficient 0 j φ n‖ * j n ^ 4
  have hA := contDiff_negativeRadialLaplacian ha hφ hs
  have hAS := negativeRadialLaplacian_eqOn_radialComplement hs
  have hφL := memLp_radialVolume_of_continuous hφ.continuous 2
  have hAL := memLp_radialVolume_of_continuous hA.continuous 2
  have hm : Summable m := summable_weighted_fourierBesselCoefficient j hj ha hb hφ hs le_rfl
  have hC (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hfs : EqOn f 0 (Icc a b)ᶜ) :=
    hasSum_fourierBessel_of_summable_norm j hj hf.continuous
      (by simpa only [pow_zero, mul_one] using
        summable_weighted_fourierBesselCoefficient j hj ha hb hf hfs (k := 0) (by decide)) hr
  refine ⟨∑' n, m n, tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (hj.pos n).le _)),
    fun t ht => ?_⟩
  have hu := (summable_radialHeatSeries j hj φ hφL r ht).hasSum
  have HH := (hu.sub (hC φ hφ hs)).add ((hC A hA hAS).mul_left (t : ℂ))
  have he (n : ℕ) : fourierBesselCoefficient 0 j A n =
      ((j n ^ 2 : ℝ) : ℂ) * fourierBesselCoefficient 0 j φ n :=
    fourierBesselCoefficient_negativeRadialLaplacian j hj ha hb hφ hs hφL hAL n
  let v (n : ℕ) := fourierBesselCoefficient 0 j φ n * heatMode (j n) r t -
    fourierBesselCoefficient 0 j φ n * besselJ 0 (j n * r : ℝ) +
    (t : ℂ) * (fourierBesselCoefficient 0 j A n * besselJ 0 (j n * r : ℝ))
  have hv : HasSum v (radialHeatSeries j φ r t - φ r + (t : ℂ) * A r) := HH
  have hbnd (n : ℕ) : ‖v n‖ ≤ t ^ 2 * m n := by
    dsimp only [v, m]
    rw [he]
    exact norm_radialHeatTaylorSummand_le _ ht.le
  have hsV := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbnd (hm.mul_left _)
  rw [← hv.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsV).trans ((hsV.tsum_le_tsum hbnd (hm.mul_left _)).trans_eq
    (by rw [tsum_mul_left, mul_comm]))

/-- A continuous local cutoff has heat-kernel average within a constant times t² of one. -/
private theorem exists_radialHeat_cutoff (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    {r δ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hδ₀ : δ < r) (hδ₁ : r + δ < 1) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      EqOn ψ 0 (Metric.ball r δ)ᶜ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
        |(∫ s, radialHeatKernel j r t s * ψ s ∂radialVolume) - 1| ≤ C * t ^ 2 := by
  let ψ : ContDiffBump r :=
    { rIn := δ / 2, rOut := δ, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let φ (s : ℝ) : ℂ := ψ s
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hφL := memLp_radialVolume_of_continuous hφ.continuous 2
  have hsupport : EqOn (⇑ψ) 0 (Metric.ball r δ)ᶜ := by
    intro s hs
    apply Function.notMem_support.mp
    rw [ψ.support_eq]
    exact hs
  have hs : EqOn φ 0 (Icc (r - δ) (r + δ))ᶜ := by
    intro s hs
    have hn : s ∉ Metric.ball r δ := fun hm => hs (by
      have hh := abs_lt.mp (Real.dist_eq s r ▸ Metric.mem_ball.mp hm)
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    simp only [φ, hsupport hn, Pi.zero_apply, ofReal_zero]
  have hnear : φ =ᶠ[𝓝 r] fun _ => (1 : ℂ) := by
    filter_upwards [Metric.closedBall_mem_nhds r (half_pos hδ)] with s hs
    simp only [φ, ψ.one_of_mem_closedBall hs, ofReal_one]
  have hder : deriv φ =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [hnear.deriv] with s hs
    simpa only [deriv_const, Pi.zero_apply] using hs
  have hz : negativeRadialLaplacian φ r = 0 := by
    rw [negativeRadialLaplacian, hder.deriv_eq, hder.eq_of_nhds]
    simp
  obtain ⟨C, hC, hrate⟩ := norm_radialHeatSeries_sub_taylor_le j hj (sub_pos.mpr hδ₀) hδ₁ hφ hs hr
  refine ⟨ψ, ψ.continuous, fun s => ⟨ψ.nonneg, ψ.le_one⟩, hsupport, C, hC, fun t ht => ?_⟩
  have h := hrate t ht
  change ‖radialHeatSeries j (fun s => (ψ s : ℂ)) r t - φ r +
    (t : ℂ) * negativeRadialLaplacian φ r‖ ≤ _ at h
  rw [integral_ofReal_mul_radialHeatKernel j hj hφL r ht, hz, hnear.eq_of_nhds,
    mul_zero, add_zero, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
  exact h

end DLMF.WaveEquation
