/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

import DLMF.AlgebraicAnalytic.Complex.NumbersAndMappings
import DLMFMathlib.Analysis.Complex.GreatPicard
import DLMFMathlib.Analysis.Complex.ArgumentFilledHull
import TauCeti.Analysis.Complex.Laurent.Expansion
import DLMFMathlib.Analysis.Complex.ContinuousPhase
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Interval

public import DLMF.AlgebraicAnalytic.Complex.Basic
public import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
public import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.CrossRefAttribute
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Residue.Theorem
public import DLMFMathlib.Analysis.Complex.RoucheFilledHull
public import DLMFMathlib.Analysis.Complex.LaurentAnnulus
public import DLMFMathlib.Analysis.Complex.LagrangeInversion
public import DLMFMathlib.Analysis.Complex.MittagLeffler
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Taylor and Laurent series and the residue theorem (DLMF §1.10(i)–(iv))

Taylor and Laurent series, removable singularities, residues and the argument principle.

## Main results

* `hasSum_exp_series`: the exponential series (DLMF 1.10.2).
* `hasSum_laurentSeries`: Laurent's theorem (DLMF 1.10.6–1.10.7).
* `removable_iff_laurentCoeff_neg_eq_zero`, `meromorphicOrderAt_eq_neg_iff_laurentCoeff`,
  `residueAt_eq_residue`, `picard_great`: singularities and residues (§1.10(iii)).
* `IsSimpleClosedContour.residue_theorem`, `IsSimpleClosedContour.argument_principle`,
  `IsSimpleClosedContour.argumentPrinciple_mul_id`, `IsSimpleClosedContour.rouche`:
  DLMF 1.10.8–1.10.10 and Rouché's theorem (§1.10(iv)).

## Implementation notes

The weighted argument principle uses TauCeti's null-homologous residue theorem and
logarithmic-derivative principal-part APIs through
`Complex.integral_deriv_smul_mul_logDeriv_eq_sum`.
-/

public noncomputable section

open Complex Filter Set Metric MeasureTheory
open scoped ENNReal Interval Real Topology

namespace DLMF.AlgebraicAnalytic

/-! ## §1.10(i) Taylor's theorem -/

/-- DLMF 1.10.2: `e^z = 1 + z/1! + z²/2! + ⋯`, `|z| < ∞`. From Mathlib's
`NormedSpace.expSeries_div_hasSum_exp`. -/
@[dlmf 1.10.E2]
theorem hasSum_exp_series (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial) (exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-! ## §1.10(iii) Laurent series -/

/-- The open annulus `r₁ < ‖z - z₀‖ < r₂` is open. -/
private lemma isOpen_annulus (z₀ : ℂ) (r₁ r₂ : ℝ) :
    IsOpen {z : ℂ | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- The closed annulus `ρ ≤ ‖z - z₀‖ ≤ ρ'` lies in the open annulus `r₁ < ‖z - z₀‖ < r₂`. -/
private lemma closedAnnulus_subset {z₀ : ℂ} {r₁ r₂ ρ ρ' : ℝ} (hρ : r₁ < ρ) (hρ' : ρ' < r₂) :
    closedBall z₀ ρ' \ ball z₀ ρ ⊆ {z : ℂ | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} := by
  intro z hz
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, not_lt] at hz
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- Radius independence of Laurent coefficients, for radii `ρ ≤ ρ'`. -/
private lemma laurentCoeff_eq_of_le {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁)
    (hf : DifferentiableOn ℂ f {z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hρ : ρ ∈ Ioo r₁ r₂)
    (hρ' : ρ' ∈ Ioo r₁ r₂) (hle : ρ ≤ ρ') (n : ℤ) :
    laurentCoeff f z₀ ρ' n = laurentCoeff f z₀ ρ n := by
  unfold laurentCoeff
  congr 1
  have hsub := closedAnnulus_subset (z₀ := z₀) hρ.1 hρ'.2
  have hA := isOpen_annulus z₀ r₁ r₂
  have hdiff : ∀ z ∈ closedBall z₀ ρ' \ ball z₀ ρ,
      DifferentiableAt ℂ (fun z => f z * (z - z₀) ^ (-n - 1)) z := by
    intro z hz
    have hzA := hsub hz
    have hz0 : z - z₀ ≠ 0 := by
      intro h
      have h1 : r₁ < ‖z - z₀‖ := hzA.1
      rw [h, norm_zero] at h1; linarith
    exact (hf.differentiableAt (hA.mem_nhds hzA)).mul
      ((differentiableAt_id.sub_const z₀).zpow (Or.inl hz0))
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (hr₁.trans_lt hρ.1) hle
    countable_empty (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
    (fun z hz => hdiff z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2
      (ball_subset_closedBall h)⟩)

/-- Laurent coefficients do not depend on the radius within the annulus of holomorphy. -/
private lemma laurentCoeff_eq_of_mem {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁)
    (hf : DifferentiableOn ℂ f {z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hρ : ρ ∈ Ioo r₁ r₂)
    (hρ' : ρ' ∈ Ioo r₁ r₂) (n : ℤ) :
    laurentCoeff f z₀ ρ' n = laurentCoeff f z₀ ρ n := by
  rcases le_total ρ ρ' with h | h
  · exact laurentCoeff_eq_of_le hr₁ hf hρ hρ' h n
  · exact (laurentCoeff_eq_of_le hr₁ hf hρ' hρ h n).symm

/-- The nonnegative part of the Laurent series sums to the outer Cauchy integral. -/
private lemma hasSum_laurent_outer {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (hf : DifferentiableOn ℂ f {z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo r₁ r₂)
    (hρ : ρ ∈ Ioo r₁ r₂) {z : ℂ} (hzρ : ‖z - z₀‖ < ρ) :
    HasSum (fun n : ℕ => laurentCoeff f z₀ r (n : ℤ) * (z - z₀) ^ (n : ℤ))
      ((2 * Real.pi * I)⁻¹ * ∮ w in C(z₀, ρ), (w - z)⁻¹ * f w) := by
  have hρ0 : 0 < ρ := hr₁.trans_lt hρ.1
  have hsph : sphere z₀ ρ ⊆ {z : ℂ | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} := fun w hw => by
    rw [mem_sphere, dist_eq_norm] at hw
    change r₁ < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₂
    rw [hw]; exact hρ
  have hint : CircleIntegrable f z₀ ρ := (hf.continuousOn.mono hsph).circleIntegrable hρ0.le
  have hout := hasSum_two_pi_I_cauchyPowerSeries_integral (f := f) (w := z - z₀) hint hzρ
  have := hout.mul_left (2 * Real.pi * I)⁻¹
  simp only [add_sub_cancel, smul_eq_mul] at this
  refine this.congr_fun fun n => ?_
  rw [laurentCoeff_eq_of_mem hr₁ hf hρ hr, laurentCoeff, zpow_natCast, mul_assoc]
  congr 1
  rw [mul_comm _ ((z - z₀) ^ n), ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hρ0.le fun w hw => ?_
  have hw0 : w - z₀ ≠ 0 := by
    intro h; rw [mem_sphere, dist_eq_norm, h, norm_zero] at hw; linarith
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    div_pow, pow_succ]
  field_simp

/-- DLMF 1.10.6–1.10.7 (Laurent's theorem): if `f` is analytic in the annulus
`r₁ < |z - z₀| < r₂` (`0 ≤ r₁ < r₂ ≤ ∞`; here `r₂` finite or the statement is applied for every
finite `r₂`) and `r₁ < r < r₂`, then `f(z) = ∑_{n ∈ ℤ} aₙ (z - z₀)ⁿ` in the annulus, with
`aₙ = laurentCoeff f z₀ r n`; the series converges absolutely (and uniformly on compact
subsets). -/
@[dlmf 1.10.E6]
theorem hasSum_laurentSeries {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r : ℝ} (hr₁ : 0 ≤ r₁)
    (hf : DifferentiableOn ℂ f {z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo r₁ r₂)
    {z : ℂ} (hz : r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂) :
    HasSum (fun n : ℤ => laurentCoeff f z₀ r n * (z - z₀) ^ n) (f z) := by
  set d := ‖z - z₀‖
  set ρ₁ := (r₁ + d) / 2
  set ρ₂ := (d + r₂) / 2
  have hρ₁ : ρ₁ ∈ Ioo r₁ r₂ := ⟨by simp only [ρ₁]; linarith, by simp only [ρ₁]; linarith⟩
  have hρ₂ : ρ₂ ∈ Ioo r₁ r₂ := ⟨by simp only [ρ₂]; linarith, by simp only [ρ₂]; linarith⟩
  have hρ₁0 : 0 < ρ₁ := hr₁.trans_lt hρ₁.1
  have hρ₁d : ρ₁ < d := by simp only [ρ₁]; linarith
  have hdρ₂ : d < ρ₂ := by simp only [ρ₂]; linarith
  have hA := isOpen_annulus z₀ r₁ r₂
  have hsub := closedAnnulus_subset (z₀ := z₀) hρ₁.1 hρ₂.2
  have hcont : ContinuousOn f (closedBall z₀ ρ₂ \ ball z₀ ρ₁) :=
    hf.continuousOn.mono hsub
  have hsph : ∀ ρ ∈ Ioo r₁ r₂, sphere z₀ ρ ⊆ {z : ℂ | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} :=
    fun ρ hρ w hw => by
      rw [mem_sphere, dist_eq_norm] at hw
      change r₁ < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₂
      rw [hw]; exact hρ
  have hint : ∀ ρ ∈ Ioo r₁ r₂, CircleIntegrable f z₀ ρ := fun ρ hρ =>
    (hf.continuousOn.mono (hsph ρ hρ)).circleIntegrable (hr₁.trans hρ.1.le)
  have hcauchy := Complex.circleIntegral_sub_inv_mul_annulus hρ₁0 hρ₁d hdρ₂ hcont
    (fun w hw => hf.differentiableAt (hA.mem_nhds (hsub ⟨ball_subset_closedBall hw.1,
      fun h => hw.2 (ball_subset_closedBall h)⟩)))
  have hin := Complex.hasSum_circleIntegral_inner (w := z - z₀) hρ₁0 (hint ρ₁ hρ₁) hρ₁d
  have hz0 : z - z₀ ≠ 0 := fun h => by
    have : d = 0 := by simp only [d, h, norm_zero]
    linarith
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hA' := hasSum_laurent_outer hr₁ hf hr hρ₂ hdρ₂
  have hB' : HasSum (fun n : ℕ => laurentCoeff f z₀ r (-((n : ℤ) + 1)) *
      (z - z₀) ^ (-((n : ℤ) + 1)))
      (-((2 * Real.pi * I)⁻¹ * ∮ w in C(z₀, ρ₁), (w - z)⁻¹ * f w)) := by
    have := hin.mul_left (2 * Real.pi * I)⁻¹
    rw [show (∮ w in C(z₀, ρ₁), -((w - (z₀ + (z - z₀)))⁻¹ * f w)) =
        ∮ w in C(z₀, ρ₁), (-1) * ((w - z)⁻¹ * f w) by
          simp only [add_sub_cancel, neg_one_mul],
      circleIntegral.integral_const_mul] at this
    convert this using 1
    · funext n
      rw [laurentCoeff_eq_of_mem hr₁ hf hρ₁ hr, laurentCoeff,
        show -(-((n : ℤ) + 1)) - 1 = (n : ℤ) by ring, mul_assoc]
      congr 1
      rw [mul_comm, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ₁0.le fun w _ => ?_
      rw [zpow_neg, zpow_natCast, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, div_pow, pow_succ]
      field_simp
    · ring
  have key := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => laurentCoeff f z₀ r n * (z - z₀) ^ n)
    hA' hB'
  rw [← sub_eq_add_neg, ← mul_sub, hcauchy, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at key
  exact key

/-- If all negative Laurent coefficients vanish, `f` agrees off `z₀` with the Cauchy integral
over `C(z₀, r)`, which is analytic at `z₀` with value `a₀` there. -/
private lemma exists_analyticAt_of_laurentCoeff_neg {f : ℂ → ℂ} {z₀ : ℂ} {r₂ r : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo 0 r₂)
    (h : ∀ n : ℤ, n < 0 → laurentCoeff f z₀ r n = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ G z₀ = laurentCoeff f z₀ r 0 ∧ f =ᶠ[𝓝[≠] z₀] G := by
  have hsph : sphere z₀ r ⊆ {z : ℂ | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} := fun w hw => by
    rw [mem_sphere, dist_eq_norm] at hw
    change 0 < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₂
    rw [hw]; exact hr
  have hint : CircleIntegrable f z₀ r := (hf.continuousOn.mono hsph).circleIntegrable hr.1.le
  refine ⟨fun z => (2 * Real.pi * I)⁻¹ * ∮ w in C(z₀, r), (w - z)⁻¹ * f w, ?_, ?_, ?_⟩
  · have := (hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr.1.le⟩) hint
      (by exact_mod_cast hr.1)).analyticAt
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    rfl
  · beta_reduce
    rw [laurentCoeff]
    congr 1
    refine circleIntegral.integral_congr hr.1.le fun w _ => ?_
    simp only [neg_zero, zero_sub, zpow_neg_one, mul_comm]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hr.1)] with z hz hb
    rw [mem_ball, dist_eq_norm] at hb
    have hz' : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hL := hasSum_laurentSeries le_rfl hf hr ⟨hz', hb.trans hr.2⟩
    have hA := hasSum_laurent_outer le_rfl hf hr hr hb
    have hB : HasSum (fun n : ℕ => laurentCoeff f z₀ r (-((n : ℤ) + 1)) *
        (z - z₀) ^ (-((n : ℤ) + 1))) 0 := by
      have : (fun n : ℕ => laurentCoeff f z₀ r (-((n : ℤ) + 1)) *
          (z - z₀) ^ (-((n : ℤ) + 1))) = fun _ => 0 := by
        funext n; rw [h _ (by omega), zero_mul]
      rw [this]; exact hasSum_zero
    have := HasSum.of_nat_of_neg_add_one
      (f := fun n : ℤ => laurentCoeff f z₀ r n * (z - z₀) ^ n) hA hB
    rw [add_zero] at this
    exact hL.unique this

/-- Laurent coefficients of an analytic germ at negative indices vanish. -/
private lemma laurentCoeff_neg_eq_zero_of_analyticAt {f g : ℂ → ℂ} {z₀ : ℂ} {r₂ r : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo 0 r₂)
    (hg : AnalyticAt ℂ g z₀) (hfg : f =ᶠ[𝓝[≠] z₀] g) {n : ℤ} (hn : n < 0) :
    laurentCoeff f z₀ r n = 0 := by
  obtain ⟨ε₁, hε₁, hg'⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨ε₂, hε₂, hfg'⟩ := Metric.mem_nhdsWithin_iff.mp hfg
  set ρ := min (min (ε₁ / 2) (ε₂ / 2)) (r / 2)
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith [hr.1])
  have hρ1 : ρ < ε₁ := by
    have := min_le_left (min (ε₁ / 2) (ε₂ / 2)) (r / 2)
    have := min_le_left (ε₁ / 2) (ε₂ / 2); linarith
  have hρ2 : ρ < ε₂ := by
    have := min_le_left (min (ε₁ / 2) (ε₂ / 2)) (r / 2)
    have := min_le_right (ε₁ / 2) (ε₂ / 2); linarith
  have hρr : ρ < r := by have := min_le_right (min (ε₁ / 2) (ε₂ / 2)) (r / 2); linarith
  rw [laurentCoeff_eq_of_mem le_rfl hf ⟨hρ0, hρr.trans hr.2⟩ hr, laurentCoeff]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
  have hgd : DifferentiableOn ℂ (fun w => g w * (w - z₀) ^ k) (closedBall z₀ ρ) := fun w hw =>
    ((hg' w (closedBall_subset_ball hρ1 hw)).differentiableAt.mul
      ((differentiableAt_id.sub_const z₀).pow k)).differentiableWithinAt
  rw [circleIntegral.integral_congr hρ0.le (g := fun w => g w * (w - z₀) ^ k),
    circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le countable_empty
      hgd.continuousOn (fun w hw => hgd.differentiableAt (closedBall_mem_nhds_of_mem hw.1)),
    mul_zero]
  intro w hw
  have hw0 : w ≠ z₀ := by
    intro h; rw [h, mem_sphere, dist_self] at hw; linarith
  beta_reduce
  rw [hk, zpow_natCast, hfg' ⟨sphere_subset_closedBall.trans
    (closedBall_subset_ball hρ2) hw, hw0⟩]

/-- DLMF §1.10(iii) (removable singularities): if `f` is analytic in the punctured disc
`0 < |z - z₀| < r₂`, then `z₀` is removable (`f` agrees near `z₀`, off `z₀`, with a function
analytic at `z₀`) iff all Laurent coefficients `aₙ`, `n < 0`, vanish; the Laurent series is
then the Taylor series. -/
@[dlmf 1.10.iii]
theorem removable_iff_laurentCoeff_neg_eq_zero {f : ℂ → ℂ} {z₀ : ℂ} {r₂ r : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo 0 r₂) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ f =ᶠ[𝓝[≠] z₀] g) ↔
      ∀ n : ℤ, n < 0 → laurentCoeff f z₀ r n = 0 := by
  constructor
  · rintro ⟨g, hg, hfg⟩ n hn
    exact laurentCoeff_neg_eq_zero_of_analyticAt hf hr hg hfg hn
  · intro h
    obtain ⟨G, hG, -, hfG⟩ := exists_analyticAt_of_laurentCoeff_neg hf hr h
    exact ⟨G, hG, hfG⟩

/-- DLMF §1.10(iii) (poles): for `f` analytic in a punctured disc, `z₀` is a pole of order `m ≥ 1`
(`f` is meromorphic at `z₀` of order `-m`) iff `a_{-m} ≠ 0` and `aₙ = 0` for `n < -m`. An
isolated singularity with infinitely many nonzero `aₙ`, `n < 0`, is essential.
Stronger than DLMF, which additionally assumes `1 ≤ m`. -/
@[dlmf 1.10.iii "stronger than DLMF: redundant hypotheses omitted"]
theorem meromorphicOrderAt_eq_neg_iff_laurentCoeff' {f : ℂ → ℂ} {z₀ : ℂ} {r₂ r : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo 0 r₂)
    {m : ℕ}  :
    (MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ = (-(m : ℤ) : ℤ)) ↔
      laurentCoeff f z₀ r (-(m : ℤ)) ≠ 0 ∧ ∀ n : ℤ, n < -(m : ℤ) → laurentCoeff f z₀ r n = 0 := by
  set h : ℂ → ℂ := fun z => (z - z₀) ^ m * f z with hh
  have hhd : DifferentiableOn ℂ h {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂} :=
    ((differentiableOn_id.sub_const z₀).pow m).mul hf
  have hcoeff : ∀ k : ℤ, laurentCoeff h z₀ r k = laurentCoeff f z₀ r (k - m) := by
    intro k
    rw [laurentCoeff, laurentCoeff]
    congr 1
    refine circleIntegral.integral_congr hr.1.le fun w hw => ?_
    have hw0 : w - z₀ ≠ 0 := by
      intro h0; rw [mem_sphere, dist_eq_norm, h0, norm_zero] at hw; linarith [hr.1]
    rw [show -(k - (m : ℤ)) - 1 = (m : ℤ) + (-k - 1) by ring, zpow_add₀ hw0, zpow_natCast, hh]
    ring
  have hfe : ∀ G : ℂ → ℂ, h =ᶠ[𝓝[≠] z₀] G →
      ∀ᶠ z in 𝓝[≠] z₀, f z = (z - z₀) ^ (-(m : ℤ)) • G z := by
    intro G hG
    filter_upwards [hG, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
    rw [← hz, hh, smul_eq_mul, zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hz0'), one_mul]
  constructor
  · rintro ⟨hM, hord⟩
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hM).mp hord
    have hhg : h =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [hfg, self_mem_nhdsWithin] with z hz hz0
      have hz0' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
      rw [hh]; simp only
      rw [hz, smul_eq_mul, zpow_neg, zpow_natCast, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hz0'), one_mul]
    have hneg : ∀ k : ℤ, k < 0 → laurentCoeff h z₀ r k = 0 := fun k hk =>
      laurentCoeff_neg_eq_zero_of_analyticAt hhd hr hg hhg hk
    obtain ⟨G, hG, hG0, hhG⟩ := exists_analyticAt_of_laurentCoeff_neg hhd hr hneg
    have hGg : G z₀ = g z₀ := by
      have h1 : Tendsto G (𝓝[≠] z₀) (𝓝 (G z₀)) :=
        hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[≠] z₀) (𝓝 (g z₀)) :=
        (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hhG.symm.trans hhg).symm
      exact tendsto_nhds_unique h1 h2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [show -(m : ℤ) = 0 - m by ring, ← hcoeff 0, ← hG0, hGg]
      exact hg0
    · have := hneg (n + m) (by omega)
      rwa [hcoeff, add_sub_cancel_right] at this
  · rintro ⟨hne, hzero⟩
    have hneg : ∀ k : ℤ, k < 0 → laurentCoeff h z₀ r k = 0 := fun k hk => by
      rw [hcoeff]; exact hzero _ (by omega)
    obtain ⟨G, hG, hG0, hhG⟩ := exists_analyticAt_of_laurentCoeff_neg hhd hr hneg
    have hG0' : G z₀ ≠ 0 := by rwa [hG0, hcoeff, zero_sub]
    have hfe' := hfe G hhG
    have hM : MeromorphicAt f z₀ := by
      have : MeromorphicAt (fun z => (z - z₀) ^ (-(m : ℤ)) • G z) z₀ := by fun_prop
      exact this.congr (hfe'.mono fun z hz => hz.symm)
    exact ⟨hM, (meromorphicOrderAt_eq_int_iff hM).mpr ⟨G, hG, hG0', hfe'⟩⟩

-- `_hm` is a hypothesis of the source statement (DLMF 1.10.iii); the proof does not use it.
/-- DLMF §1.10(iii) (poles): for `f` analytic in a punctured disc, `z₀` is a pole of order
`m ≥ 1` (`f` is meromorphic at `z₀` of order `-m`) iff `a_{-m} ≠ 0` and `aₙ = 0` for `n < -m`.
An isolated singularity with infinitely many nonzero `aₙ`, `n < 0`, is essential. -/
@[dlmf 1.10.iii]
theorem meromorphicOrderAt_eq_neg_iff_laurentCoeff {f : ℂ → ℂ} {z₀ : ℂ} {r₂ r : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hr : r ∈ Ioo 0 r₂)
    {m : ℕ} (_hm : 1 ≤ m) :
    (MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ = (-(m : ℤ) : ℤ)) ↔
      laurentCoeff f z₀ r (-(m : ℤ)) ≠ 0 ∧ ∀ n : ℤ, n < -(m : ℤ) → laurentCoeff f z₀ r n = 0 := by
  exact meromorphicOrderAt_eq_neg_iff_laurentCoeff' (f := f) (z₀ := z₀) (r₂ := r₂) (r := r) (hf :=
    hf) (hr := hr) (m := m)

/-- The Laurent and contour residues of a meromorphic function at `z₀` agree.
Stronger than DLMF §1.10(iii), which additionally supplies differentiability on a chosen
punctured disk: meromorphy already gives the needed local analytic data. -/
@[dlmf 1.10.iii "stronger than DLMF: redundant hypotheses omitted"]
theorem residueAt_eq_residue' {f : ℂ → ℂ} {z₀ : ℂ} (hm : MeromorphicAt f z₀) :
    residueAt f z₀ = TauCeti.Contour.residue f z₀ := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hm.eventually_analyticAt
  have key : ∀ r ∈ Ioo 0 ε, laurentCoeff f z₀ r (-1) = TauCeti.Contour.residue f z₀ := by
    intro r hr
    have han : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → AnalyticAt ℂ f z := fun z hz hzz =>
      hεs ⟨closedBall_subset_ball hr.2 hz, hzz⟩
    have hmo : MeromorphicOn f (closedBall z₀ r) := fun z hz => by
      by_cases h : z = z₀
      · exact h ▸ hm
      · exact (han z hz h).meromorphicAt
    have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hr.1
      {z₀} hmo (by simp [hr.1]) fun z hz hneg => by
        by_contra h
        rw [Finset.mem_singleton] at h
        exact (not_le.mpr hneg) (han z hz h).meromorphicOrderAt_nonneg
    rw [laurentCoeff, show -(-1 : ℤ) - 1 = 0 by norm_num]
    simp only [zpow_zero, mul_one]
    rw [hres, Finset.sum_singleton]
    field_simp
  unfold residueAt
  exact Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq (by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr using key r hr))

-- `_hf` is a hypothesis of the source statement (DLMF 1.10.iii); the proof does not use it.
/-- DLMF §1.10(iii) (residue): at a pole, the Laurent residue `residueAt f z₀` (the coefficient
`a_{-1}`) is Tau Ceti's `TauCeti.Contour.residue f z₀`. -/
@[dlmf 1.10.iii]
theorem residueAt_eq_residue {f : ℂ → ℂ} {z₀ : ℂ} {r₂ : ℝ}
    (_hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hm : MeromorphicAt f z₀) :
    residueAt f z₀ = TauCeti.Contour.residue f z₀ := by
  exact residueAt_eq_residue' (f := f) (z₀ := z₀) (hm := hm)

/-- DLMF §1.10(iii) (Picard's theorem): in any neighbourhood of an isolated essential
singularity (`f` analytic in a punctured disc of positive radius and not meromorphic at `z₀`),
`f` assumes every
value in `ℂ` with at most one exception. -/
@[dlmf 1.10.iii]
theorem picard_great {f : ℂ → ℂ} {z₀ : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hf : DifferentiableOn ℂ f {z | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂}) (hess : ¬ MeromorphicAt f z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℂ, ∀ w : ℂ, w ≠ w₀ → ∃ z, 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < ε ∧ f z = w := by
  let missing (w : ℂ) := ¬ ∃ z, 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < ε ∧ f z = w
  by_cases h : ∃ w, missing w
  · obtain ⟨w₀, hw₀⟩ := h
    refine ⟨w₀, fun w hw => ?_⟩
    by_contra hw'
    let R := min r₂ ε
    let g : ℂ → ℂ := fun z => (f z - w₀) / (w - w₀)
    have hR : 0 < R := lt_min hr₂ hε
    have hx (z : ℂ) (hz : z ∈ ball z₀ R \ {z₀}) :
        0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₂ ∧ ‖z - z₀‖ < ε := by
      have hb : ‖z - z₀‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
      exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hz.2), hb.trans_le (min_le_left _ _),
        hb.trans_le (min_le_right _ _)⟩
    have hg : DifferentiableOn ℂ g (ball z₀ R \ {z₀}) :=
      ((hf.mono (fun z hz => ⟨(hx z hz).1, (hx z hz).2.1⟩)).sub_const w₀).div_const _
    have hne := sub_ne_zero.mpr hw
    have h0 (z : ℂ) (hz : z ∈ ball z₀ R \ {z₀}) : g z ≠ 0 := by
      apply div_ne_zero _ hne
      exact sub_ne_zero.mpr fun he => hw₀ ⟨z, (hx z hz).1, (hx z hz).2.2, he⟩
    have h1 (z : ℂ) (hz : z ∈ ball z₀ R \ {z₀}) : g z ≠ 1 := by
      intro he
      change (f z - w₀) / (w - w₀) = 1 at he
      rw [div_eq_iff hne, one_mul] at he
      exact hw' ⟨z, (hx z hz).1, (hx z hz).2.2, sub_left_inj.mp he⟩
    have hmg := meromorphicAt_of_omits_zero_one hR hg h0 h1
    have hm := ((MeromorphicAt.const (w - w₀) z₀).mul hmg).add (MeromorphicAt.const w₀ z₀)
    exact hess (hm.congr (Eventually.of_forall fun z => by
      change (w - w₀) * ((f z - w₀) / (w - w₀)) + w₀ = f z
      field_simp [hne]
      ring))
  · refine ⟨0, fun w _ => ?_⟩
    by_contra hw
    exact h ⟨w, hw⟩

/-! ## §1.10(iv) Residue theorem -/

/-- TauCeti’s circular coefficient agrees with the Laurent coefficient at the same radius. -/
private lemma circleLaurentCoeff_eq_laurentCoeff (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (n : ℤ) :
    TauCeti.circleLaurentCoeff f c r n = laurentCoeff f c r n := by
  simp only [TauCeti.circleLaurentCoeff_def, laurentCoeff_def, smul_eq_mul]
  congr 1
  simp only [mul_comm]

/-- At each isolated singularity the negative Laurent coefficient agrees with the residue. -/
private lemma exists_laurentSeriesOn_puncturedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) :
    ∃ A : ℤ → ℂ, TauCeti.HasLaurentSeriesOnAnnulus f A c 0 (ENNReal.ofReal R) ∧
      A (-1) = residueAt f c := by
  have ha : DifferentiableOn ℂ f (eball c (ENNReal.ofReal R) \ closedBall c 0) := by
    simpa only [Metric.eball_ofReal, closedBall_zero] using hf
  let ρ := R / 2
  have hρ : ρ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  let A := TauCeti.circleLaurentCoeff f c ρ
  have hLaur : TauCeti.HasLaurentSeriesOnAnnulus f A c 0 (ENNReal.ofReal R) :=
    ha.hasLaurentSeriesOnAnnulus le_rfl hρ.1 ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hρ.2)
  refine ⟨A, hLaur, ?_⟩
  rw [residueAt_def]
  symm
  apply Tendsto.limUnder_eq
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [← circleLaurentCoeff_eq_laurentCoeff]
  exact hLaur.circleLaurentCoeff_eq hr.1 ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hr.2) (-1)

/-- A finite singular set admits punctured neighborhoods avoiding every other singularity. -/
private lemma exists_laurentSeries_off_finite {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hU : IsOpen U) (hS : ↑S ⊆ U) (hf : DifferentiableOn ℂ f (U \ ↑S))
    (s : (↑S : Set ℂ)) :
    ∃ (R : ℝ) (A : ℤ → ℂ), 0 < R ∧ ball (s : ℂ) R ⊆ U \ ↑(S.erase s) ∧
      TauCeti.HasLaurentSeriesOnAnnulus f A s 0 (ENNReal.ofReal R) ∧ A (-1) = residueAt f s := by
  classical
  have hOpen : IsOpen (U \ (↑(S.erase s) : Set ℂ)) :=
    hU.sdiff (S.erase s).finite_toSet.isClosed
  have hs : (s : ℂ) ∈ U \ (↑(S.erase s) : Set ℂ) := ⟨hS s.property, by simp⟩
  obtain ⟨R, hR, hsR⟩ := Metric.isOpen_iff.mp hOpen _ hs
  have hl : DifferentiableOn ℂ f (ball (s : ℂ) R \ {(s : ℂ)}) := by
    refine hf.mono fun z hz => ⟨(hsR hz.1).1, ?_⟩
    intro hzS
    exact (hsR hz.1).2 (Finset.mem_erase.mpr ⟨hz.2, hzS⟩)
  obtain ⟨A, hA, hres⟩ := exists_laurentSeriesOn_puncturedBall hR hl
  exact ⟨R, A, hR, hsR, hA, hres⟩


/-- Uniform convergence on the trace gives convergence of its contour integrals. -/
private lemma tendsto_contourIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoUniformlyOn F f l (γ '' uIcc a b))
    (hF : ∀ i, ContinuousOn (F i) (γ '' uIcc a b))
    (hf : ContinuousOn f (γ '' uIcc a b)) :
    Tendsto (fun i => contourIntegral γ a b (F i)) l (𝓝 (contourIntegral γ a b f)) := by
  let L := ∫ t in a..b, ‖deriv γ t‖
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  have hd := hγ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional
  have hmaps : MapsTo γ (uIcc a b) (γ '' uIcc a b) := fun _ hz => mem_image_of_mem γ hz
  have hFint (i : ι) : IntervalIntegrable (fun t => deriv γ t * F i (γ t)) volume a b :=
    hd.mul_continuousOn ((hF i).comp hγ.continuousOn hmaps)
  have hfint : IntervalIntegrable (fun t => deriv γ t * f (γ t)) volume a b :=
    hd.mul_continuousOn (hf.comp hγ.continuousOn hmaps)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (L + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h η hη] with i hi
  rw [dist_eq_norm, contourIntegral_def, contourIntegral_def]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_sub (hFint i) hfint]
  simp_rw [← mul_sub]
  have hleft : IntervalIntegrable (fun t => ‖deriv γ t * (F i (γ t) - f (γ t))‖) volume a b := by
    simpa only [mul_sub] using ((hFint i).sub hfint).norm
  calc
    ‖∫ t in a..b, deriv γ t * (F i (γ t) - f (γ t))‖
        ≤ ∫ t in a..b, ‖deriv γ t * (F i (γ t) - f (γ t))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, η * ‖deriv γ t‖ := by
      refine intervalIntegral.integral_mono_on hab hleft (hd.norm.const_mul η) fun t ht => ?_
      rw [norm_mul, mul_comm η]
      have htd := hi _ (mem_image_of_mem γ (Icc_subset_uIcc ht))
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm, norm_sub_rev] using htd.le)
        (norm_nonneg _)
    _ = η * L := intervalIntegral.integral_const_mul _ _
    _ < ε := by
      have he : η * (L + 1) = ε := div_mul_cancel₀ _ (by linarith)
      linarith

/-- Contour integration commutes with finite sums of integrable terms. -/
private lemma contourIntegral_finsetSum {ι : Type*} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (s : Finset ι) (V : ι → ℂ → ℂ)
    (hV : ∀ i ∈ s, ContinuousOn (V i) (γ '' uIcc a b)) :
    contourIntegral γ a b (fun z => ∑ i ∈ s, V i z) = ∑ i ∈ s, contourIntegral γ a b (V i) := by
  simp only [contourIntegral_def, smul_eq_mul, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi =>
    hγ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional.mul_continuousOn
      ((hV i hi).comp hγ.continuousOn (fun _ hz => mem_image_of_mem γ hz))

/-- A complex scalar factors out of a contour integral. -/
private lemma contourIntegral_const_mul {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (c : ℂ) :
    contourIntegral γ a b (fun z => c * f z) = c * contourIntegral γ a b f := by
  simp only [contourIntegral_def, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- The winding number evaluates the first negative Laurent term. -/
private lemma contourIntegral_inv_sub_eq_two_pi_I {γ : ℝ → ℂ} {a b : ℝ} {c : ℂ}
    (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hc : c ∈ contourInterior γ a b) (hnot : c ∉ γ '' uIcc a b) :
    contourIntegral γ a b (fun z => (z - c)⁻¹) = 2 * π * I := by
  have hw := hγ.2.1.absolutelyContinuousOnInterval.windingNumber_eq_integral hnot
  rw [hpos c hc] at hw
  have hker : (2 * π * I)⁻¹ * contourIntegral γ a b (fun z => (z - c)⁻¹) = 1 := by
    simpa only [contourIntegral_def, smul_eq_mul, mul_comm (deriv γ _)] using hw.symm
  have hker' : contourIntegral γ a b (fun z => (z - c)⁻¹) = (2 * π * I) := by
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (inv_mul_eq_iff_eq_mul₀ hπ).mp hker |>.trans (mul_one _)
  exact hker'

/-- The non-residue terms of the negative Laurent series integrate to zero. -/
private lemma contourIntegral_laurentNegPart {f : ℂ → ℂ} {A : ℤ → ℂ} {c : ℂ} {R : ℝ≥0∞}
    (hA : TauCeti.HasLaurentSeriesOnAnnulus f A c 0 R)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsSimpleClosedContour γ a b)
    (hc : c ∈ contourInterior γ a b) (hpos : IsPositivelyOriented γ a b) :
    contourIntegral γ a b (TauCeti.laurentNegPart A c) = (2 * π * I) * A (-1) := by
  let C := γ '' uIcc a b
  have hnot : c ∉ C := by
    simpa only [C, uIcc_of_le hγ.1.le, contourInterior] using hc.2
  have hC : IsCompact C := isCompact_uIcc.image_of_continuousOn hγ.2.1.continuousOn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl c hnot
  have hsub : C ⊆ (ball c r)ᶜ := fun z hz hzb => hball hzb hz
  let V (n : ℕ) (z : ℂ) := A (-((n : ℤ) + 1)) * ((z - c) ^ (n + 1))⁻¹
  have hV (n : ℕ) : ContinuousOn (V n) C := by
    have hc' : ContinuousOn (fun z : ℂ => z - c) C :=
      (continuous_id.sub continuous_const).continuousOn
    exact continuousOn_const.mul ((hc'.pow (n + 1)).inv₀
      (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hnot))))
  have hcoeff : TendstoUniformlyOn (fun s : Finset ℕ => fun z => ∑ n ∈ s, V n z)
      (TauCeti.laurentNegPart A c) atTop C := by
    have hu := (hA.tendstoUniformlyOn_laurentNegPart hr).mono hsub
    convert hu using 1
    funext s z
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [V, smul_eq_mul, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    exact mul_comm _ _
  have hL : ContinuousOn (TauCeti.laurentNegPart A c) C :=
    hA.analyticOnNhd_laurentNegPart.continuousOn.mono (by
      rw [closedBall_zero]
      exact fun _ hz => ne_of_mem_of_not_mem hz hnot)
  have hlim := tendsto_contourIntegral_of_tendstoUniformlyOn hγ.1.le hγ.2.1 hcoeff
    (fun s => continuousOn_finsetSum _ fun i _ => hV i) hL
  have hzero (n : ℕ) (hn : n ≠ 0) : contourIntegral γ a b (V n) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    dsimp only [V]
    rw [contourIntegral_const_mul,
      contourIntegral_inv_pow_succ_eq_zero hγ.2.1 hγ.2.2.1 hnot m, mul_zero]
  have hfirst : contourIntegral γ a b (V 0) = (2 * π * I) * A (-1) := by
    have he : V 0 = fun z => A (-1) * (z - c)⁻¹ := by funext z; simp [V]
    rw [he, contourIntegral_const_mul, contourIntegral_inv_sub_eq_two_pi_I hγ hpos hc hnot,
      mul_comm]
  have he : ∀ᶠ s : Finset ℕ in atTop,
      contourIntegral γ a b (fun z => ∑ n ∈ s, V n z) = (2 * π * I) * A (-1) := by
    filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with s hs
    rw [contourIntegral_finsetSum hγ.2.1 s V (fun n _ => hV n),
      Finset.sum_eq_single_of_mem 0 (hs (Finset.mem_singleton_self _)) (fun n _ hn => hzero n hn),
      hfirst]
  exact tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq he)


/-- The nonnegative Laurent part at one singularity, with the other principal parts subtracted. -/
private def regularPartNear {S : Finset ℂ} (A : (↑S : Set ℂ) → ℤ → ℂ)
    [DecidableEq (↑S : Set ℂ)] (s : (↑S : Set ℂ)) (z : ℂ) : ℂ :=
  TauCeti.laurentPosPart (A s) s z -
    ∑ j ∈ (Finset.univ : Finset (↑S : Set ℂ)).erase s, TauCeti.laurentNegPart (A j) j z

/-- Subtract all the principal parts and assign the removable values at their centers. -/
private def removeLaurentPrincipalParts {S : Finset ℂ} (f : ℂ → ℂ)
    (A : (↑S : Set ℂ) → ℤ → ℂ) [DecidableEq ℂ] (z : ℂ) : ℂ :=
  if hz : z ∈ S then regularPartNear A ⟨z, hz⟩ z
  else f z - ∑ j : (↑S : Set ℂ), TauCeti.laurentNegPart (A j) j z

/-- The negative Laurent series is analytic away from its center. -/
private lemma analyticAt_laurentNegPart_of_ne {S : Finset ℂ} {f : ℂ → ℂ}
    {A : (↑S : Set ℂ) → ℤ → ℂ} {r : (↑S : Set ℂ) → ℝ}
    (hA : ∀ s, TauCeti.HasLaurentSeriesOnAnnulus f (A s) s 0 (ENNReal.ofReal (r s)))
    (s : (↑S : Set ℂ)) {z : ℂ} (hz : z ≠ (s : ℂ)) :
    AnalyticAt ℂ (TauCeti.laurentNegPart (A s) s) z :=
  (hA s).analyticOnNhd_laurentNegPart z (by rwa [closedBall_zero, mem_compl_iff, mem_singleton_iff])

/-- Subtracting all principal parts gives an analytic extension at each listed singularity. -/
private lemma analyticAt_removeLaurentPrincipalParts_mem {S : Finset ℂ} {f : ℂ → ℂ}
    {A : (↑S : Set ℂ) → ℤ → ℂ} {r : (↑S : Set ℂ) → ℝ} {U : Set ℂ}
    [DecidableEq ℂ] (hr : ∀ s, 0 < r s)
    (hnbhd : ∀ s : (↑S : Set ℂ), ball (s : ℂ) (r s) ⊆ U \ ↑(S.erase s))
    (hA : ∀ s, TauCeti.HasLaurentSeriesOnAnnulus f (A s) s 0 (ENNReal.ofReal (r s)))
    (s : (↑S : Set ℂ)) :
    AnalyticAt ℂ (removeLaurentPrincipalParts f A) s := by
  have hp := (hA s).analyticOnNhd_laurentPosPart (s : ℂ)
    (mem_eball_self (ENNReal.ofReal_pos.mpr (hr s)))
  have hn : AnalyticAt ℂ (fun z => ∑ j ∈ (Finset.univ : Finset (↑S : Set ℂ)).erase s,
      TauCeti.laurentNegPart (A j) j z) s := by
    refine Finset.analyticAt_fun_sum _ ?_
    intro j hj
    have hne : (s : ℂ) ≠ (j : ℂ) := fun h =>
      (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
    exact analyticAt_laurentNegPart_of_ne hA j hne
  refine (hp.sub hn).congr ?_
  filter_upwards [ball_mem_nhds (s : ℂ) (hr s)] with z hz
  by_cases hzS : z ∈ S
  · have hzs : z = (s : ℂ) := by
      by_contra h
      exact (hnbhd s hz).2 (Finset.mem_erase.mpr ⟨h, hzS⟩)
    subst z
    simp [removeLaurentPrincipalParts, regularPartNear]
  · have hLaur := (hA s).eq_laurentPosPart_add_laurentNegPart (w := z) (by
      simp only [Metric.eball_ofReal, closedBall_zero]
      exact ⟨hz, fun he => hzS (he.symm ▸ s.property)⟩)
    rw [removeLaurentPrincipalParts, dite_eq_right hzS, hLaur,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    simp only [Pi.sub_apply]
    ring

/-- Off the listed poles, subtraction of the principal parts preserves relative continuity. -/
private lemma continuousWithinAt_removeLaurentPrincipalParts_of_notMem {S : Finset ℂ}
    {f : ℂ → ℂ} {A : (↑S : Set ℂ) → ℤ → ℂ} {r : (↑S : Set ℂ) → ℝ} {K : Set ℂ}
    [DecidableEq ℂ] (hA : ∀ s, TauCeti.HasLaurentSeriesOnAnnulus f (A s) s 0 (ENNReal.ofReal (r s)))
    {z : ℂ} (hz : z ∉ S) (hf : ContinuousWithinAt f K z) :
    ContinuousWithinAt (removeLaurentPrincipalParts f A) K z := by
  have hn : AnalyticAt ℂ (fun z => ∑ j : (↑S : Set ℂ), TauCeti.laurentNegPart (A j) j z) z :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_laurentNegPart_of_ne hA j (ne_of_mem_of_not_mem j.property hz).symm
  have he : removeLaurentPrincipalParts f A =ᶠ[𝓝 z]
      fun z => f z - ∑ j : (↑S : Set ℂ), TauCeti.laurentNegPart (A j) j z := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds (show z ∈ (↑S : Set ℂ)ᶜ from hz)]
      with w hw
    exact dite_eq_right (show w ∉ S from hw)
  exact (hf.sub hn.continuousAt.continuousWithinAt).congr_of_eventuallyEq
    (he.filter_mono nhdsWithin_le_nhds) (by simp [removeLaurentPrincipalParts, hz])

/-- Subtracting the principal parts preserves differentiability away from their centers. -/
private lemma differentiableAt_removeLaurentPrincipalParts_of_notMem {S : Finset ℂ}
    {f : ℂ → ℂ} {A : (↑S : Set ℂ) → ℤ → ℂ} {r : (↑S : Set ℂ) → ℝ}
    [DecidableEq ℂ] (hA : ∀ s, TauCeti.HasLaurentSeriesOnAnnulus f (A s) s 0 (ENNReal.ofReal (r s)))
    {z : ℂ} (hz : z ∉ S) (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (removeLaurentPrincipalParts f A) z := by
  have hn : AnalyticAt ℂ (fun z => ∑ j : (↑S : Set ℂ), TauCeti.laurentNegPart (A j) j z) z :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_laurentNegPart_of_ne hA j (ne_of_mem_of_not_mem j.property hz).symm
  refine (hf.sub hn.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds (show z ∈ (↑S : Set ℂ)ᶜ from hz)]
    with w hw
  exact dite_eq_right (show w ∉ S from hw)

/-- The regular part is continuous up to the boundary and holomorphic inside. -/
private lemma removeLaurentPrincipalParts_regular {S : Finset ℂ} {f : ℂ → ℂ}
    {A : (↑S : Set ℂ) → ℤ → ℂ} {r : (↑S : Set ℂ) → ℝ} {U C : Set ℂ}
    [DecidableEq ℂ] (hU : IsOpen U) (hr : ∀ s, 0 < r s)
    (hnbhd : ∀ s : (↑S : Set ℂ), ball (s : ℂ) (r s) ⊆ U \ ↑(S.erase s))
    (hA : ∀ s, TauCeti.HasLaurentSeriesOnAnnulus f (A s) s 0 (ENNReal.ofReal (r s)))
    (hc : ContinuousOn f ((U ∪ C) \ ↑S)) (hd : DifferentiableOn ℂ f (U \ ↑S)) :
    ContinuousOn (removeLaurentPrincipalParts f A) (U ∪ C) ∧
      DifferentiableOn ℂ (removeLaurentPrincipalParts f A) U := by
  let G := removeLaurentPrincipalParts f A
  have hUS : IsOpen (U \ (↑S : Set ℂ)) := hU.sdiff S.finite_toSet.isClosed
  have hGc : ContinuousOn G (U ∪ C) := by
    intro z hz
    by_cases hzS : z ∈ S
    · have h := analyticAt_removeLaurentPrincipalParts_mem hr hnbhd hA ⟨z, hzS⟩
      exact h.continuousAt.continuousWithinAt
    · have hnot : (↑S : Set ℂ)ᶜ ∈ 𝓝 z := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hzS
      have hset : (U ∪ C) \ (↑S : Set ℂ) ∈ 𝓝[U ∪ C] z :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnot)
      exact continuousWithinAt_removeLaurentPrincipalParts_of_notMem hA hzS
        ((hc z ⟨hz, hzS⟩).mono_of_mem_nhdsWithin hset)
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    by_cases hzS : z ∈ S
    · have h := analyticAt_removeLaurentPrincipalParts_mem hr hnbhd hA ⟨z, hzS⟩
      exact h.differentiableAt.differentiableWithinAt
    · exact (differentiableAt_removeLaurentPrincipalParts_of_notMem hA hzS
        (hd.differentiableAt (hUS.mem_nhds ⟨hz, hzS⟩))).differentiableWithinAt
  exact ⟨hGc, hGd⟩

/-- DLMF 1.10.8 (residue theorem): if `f` is analytic within a simple closed contour `C` and
continuous within and on `C`, except at finitely many singularities `S` within `C`, and `C` is
described in the positive sense, then `(2πi)⁻¹ ∫_C f(z) dz` is the sum of the residues of `f`
within `C`. (Tau Ceti's `TauCeti.Contour.classicalResidueTheorem_nullHomologous` is the homology
form for meromorphic `f`.) -/
@[dlmf 1.10.E8]
theorem IsSimpleClosedContour.residue_theorem {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {S : Finset ℂ}
    (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hS : ↑S ⊆ contourInterior γ a b)
    (hc : ContinuousOn f ((contourInterior γ a b ∪ γ '' Icc a b) \ ↑S))
    (hd : DifferentiableOn ℂ f (contourInterior γ a b \ ↑S)) :
    (2 * Real.pi * I)⁻¹ * contourIntegral γ a b f = ∑ s ∈ S, residueAt f s := by
  classical
  let U := contourInterior γ a b
  let C := γ '' Icc a b
  have hU : IsOpen U := (IsSimpleClosedContour.jordan hγ).1
  have hCS : Disjoint C (↑S : Set ℂ) := by
    refine Set.disjoint_left.mpr fun _ hz hzs => ?_
    exact (hS hzs).2 hz
  choose r A hr hnbhd hA hres using exists_laurentSeries_off_finite hU hS hd
  let G := removeLaurentPrincipalParts f A
  obtain ⟨hGc, hGd⟩ := removeLaurentPrincipalParts_regular hU hr hnbhd hA hc hd
  have hGI : contourIntegral γ a b G = 0 := IsSimpleClosedContour.contourIntegral_eq_zero hγ hGc hGd
  let V (s : (↑S : Set ℂ)) := TauCeti.laurentNegPart (A s) s
  have hV (s : (↑S : Set ℂ)) : ContinuousOn (V s) (γ '' uIcc a b) := by
    rw [uIcc_of_le hγ.1.le]
    exact (hA s).analyticOnNhd_laurentNegPart.continuousOn.mono
      fun _ hz => by simpa [closedBall_zero] using (show _ ≠ (s : ℂ) from
        fun he => Set.disjoint_left.mp hCS (he ▸ hz) s.property)
  have heq : contourIntegral γ a b f = contourIntegral γ a b G +
      ∑ s : (↑S : Set ℂ), contourIntegral γ a b (V s) := by
    rw [← contourIntegral_finsetSum hγ.2.1 _ V (fun s _ => hV s)]
    simp only [contourIntegral_def, smul_eq_mul]
    have hγac := hγ.2.1.absolutelyContinuousOnInterval
    have hd := hγac.intervalIntegrable_deriv_of_finiteDimensional
    have hmaps : MapsTo γ (uIcc a b) C := by
      rw [uIcc_of_le hγ.1.le]
      exact fun _ ht => mem_image_of_mem γ ht
    have hG' : IntervalIntegrable (fun t => deriv γ t * G (γ t)) volume a b :=
      hd.mul_continuousOn (hGc.comp hγac.continuousOn (fun _ ht => Or.inr (hmaps ht)))
    have hV' : IntervalIntegrable (fun t => deriv γ t * ∑ s : (↑S : Set ℂ), V s (γ t)) volume a b :=
      hd.mul_continuousOn ((continuousOn_finsetSum _ fun s _ => hV s).comp hγac.continuousOn
        (fun _ ht => mem_image_of_mem γ ht))
    rw [← intervalIntegral.integral_add hG' hV']
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hnt : γ t ∉ S := fun hs => Set.disjoint_left.mp hCS (hmaps ht) hs
    rw [← mul_add]
    congr 1
    simp [G, removeLaurentPrincipalParts, hnt, V]
  rw [heq, hGI, zero_add]
  have hI (s : (↑S : Set ℂ)) : contourIntegral γ a b (V s) = (2 * π * I) * residueAt f s := by
    change contourIntegral γ a b (TauCeti.laurentNegPart (A s) s) = _
    rw [contourIntegral_laurentNegPart (hA s) hγ (hS s.property) hpos, hres s]
  simp_rw [hI]
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  exact Finset.sum_attach S (residueAt f)

/-- The weighted argument principle, stronger than DLMF, which uses the identity weight:
any analytic weight may multiply the logarithmic derivative, and its values weight the
meromorphic orders in the resulting sum. -/
@[dlmf 1.10.E10 "stronger than DLMF: any analytic weight replaces the identity"]
theorem IsSimpleClosedContour.argumentPrinciple_mul_id' {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {S : Finset ℂ} (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hS : ↑S ⊆ contourInterior γ a b)
    (hf : ∀ z ∈ (contourInterior γ a b ∪ γ '' Icc a b) \ ↑S, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hm : ∀ s ∈ S, MeromorphicAt f s ∧ meromorphicOrderAt f s ≠ ⊤)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (contourInterior γ a b ∪ γ '' Icc a b)) :
    (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (fun z => g z * logDeriv f z) =
      ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ) * g s := by
  have hC := TauCeti.isJordanCurve_image_Icc hγ.1
    (by simpa only [uIcc_of_le hγ.1.le] using hγ.2.1.continuousOn)
    hγ.2.2.1 hγ.2.2.2
  have hK : contourInterior γ a b ∪ γ '' Icc a b = TauCeti.filledHull (γ '' Icc a b) :=
    sdiff_union_of_subset TauCeti.subset_filledHull
  have hS' : (S : Set ℂ) ⊆ interior (TauCeti.filledHull (γ '' uIcc a b)) := by
    simpa only [uIcc_of_le hγ.1.le, hC.interior_filledHull, contourInterior] using hS
  have hoff : ∀ t ∈ uIcc a b, γ t ∉ (S : Set ℂ) := by
    intro t ht hs
    exact (hS hs).2 ⟨t, by simpa only [uIcc_of_le hγ.1.le] using ht, rfl⟩
  have hf' : ∀ z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (S : Set ℂ),
      AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    simpa only [uIcc_of_le hγ.1.le, hK] using hf
  have h := Complex.integral_deriv_smul_mul_logDeriv_eq_sum hγ.2.1 hγ.2.2.1 hS' hoff hf' hm
    (by simpa only [uIcc_of_le hγ.1.le, hK] using hg)
  rw [contourIntegral]
  rw [h]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hpos z (hS hz), one_mul, mul_comm]

/-- DLMF 1.10.9 (phase or argument principle): if the singularities of `f` within the simple
closed contour `C` are poles, the zeros and poles within `C` lie in the finite set `S`, `f` is
analytic and nonvanishing on `C` (and elsewhere within `C` off `S`), and `C` is described in the
positive sense, then `N - P = (2πi)⁻¹ ∫_C f'(z)/f(z) dz = (2π)⁻¹ Δ_C(ph f(z))`, where
`N - P = ∑_{s ∈ S} ord_s f` counts zeros and poles with multiplicity and `Δ_C(ph f)` is the
change of any continuous phase `θ(t)` of `f(γ(t))` along `C`. -/
@[dlmf 1.10.E9]
theorem IsSimpleClosedContour.argument_principle {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {S : Finset ℂ} (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hS : ↑S ⊆ contourInterior γ a b)
    (hf : ∀ z ∈ (contourInterior γ a b ∪ γ '' Icc a b) \ ↑S, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hm : ∀ s ∈ S, MeromorphicAt f s ∧ meromorphicOrderAt f s ≠ ⊤) :
    (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (logDeriv f) =
        ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ) ∧
      ∀ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) →
        (∀ t ∈ Icc a b, IsPhase (f (γ t)) (θ t)) →
        (θ b - θ a) / (2 * Real.pi) = ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℝ) := by
  have hcount : (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (logDeriv f) =
      ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ) := by
    simpa only [one_mul, mul_one] using
      hγ.argumentPrinciple_mul_id' hpos hS hf hm
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) _)
  refine ⟨hcount, ?_⟩
  intro θ hθ hphase
  have hcurve (t : ℝ) (ht : t ∈ uIcc a b) : AnalyticAt ℂ f (γ t) ∧ f (γ t) ≠ 0 := by
    have hi : γ t ∈ γ '' Icc a b := ⟨t, by simpa only [uIcc_of_le hγ.1.le] using ht, rfl⟩
    exact hf (γ t) ⟨Or.inr hi, fun hs => (hS hs).2 hi⟩
  have hσ : AbsolutelyContinuousOnInterval (f ∘ γ) a b :=
    hγ.2.1.absolutelyContinuousOnInterval.comp_of_contDiffAt (by
      rintro _ ⟨t, ht, rfl⟩
      exact ((hcurve t ht).1.contDiffAt).restrict_scalars ℝ)
  have hσne : (0 : ℂ) ∉ (f ∘ γ) '' uIcc a b := by
    rintro ⟨t, ht, he⟩
    exact (hcurve t ht).2 he
  have hw := TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ.2.1
    (fun t ht => (hcurve t ht).1) (fun t ht => (hcurve t ht).2)
  rw [hσ.windingNumber_eq_integral hσne] at hw
  have hJ : (∫ t in a..b, deriv (f ∘ γ) t / (f ∘ γ) t) =
      contourIntegral γ a b (logDeriv f) := by
    apply mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero)
    simpa only [contourIntegral, sub_zero, div_eq_mul_inv, mul_comm] using hw
  have him := Complex.integral_deriv_div_im_eq_phase_sub hσ
    (fun t ht => (hcurve t ht).2)
    (by simpa only [uIcc_of_le hγ.1.le] using hθ)
    (by simpa only [uIcc_of_le hγ.1.le, IsPhase, Function.comp_apply] using hphase)
  rw [hJ] at him
  have hI : contourIntegral γ a b (logDeriv f) =
      (2 * Real.pi * I) * ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ) := by
    rw [← hcount]
    field_simp
  rw [hI] at him
  have hcast : (∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ)) =
      ((∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast] at him
  norm_num [mul_im, mul_re] at him
  apply (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
  nlinarith [him]

/-- DLMF 1.10.10: under the hypotheses of 1.10.9,
`(2πi)⁻¹ ∫_C z f'(z)/f(z) dz = (sum of locations of zeros) - (sum of locations of poles)`, each
location counted with multiplicity. -/
@[dlmf 1.10.E10]
theorem IsSimpleClosedContour.argumentPrinciple_mul_id {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {S : Finset ℂ} (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hS : ↑S ⊆ contourInterior γ a b)
    (hf : ∀ z ∈ (contourInterior γ a b ∪ γ '' Icc a b) \ ↑S, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hm : ∀ s ∈ S, MeromorphicAt f s ∧ meromorphicOrderAt f s ≠ ⊤) :
    (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (fun z => z * logDeriv f z) =
      ∑ s ∈ S, ((meromorphicOrderAt f s).untop₀ : ℂ) * s := by
  exact hγ.argumentPrinciple_mul_id' hpos hS hf hm analyticOnNhd_id

/-- DLMF §1.10(iv) (Rouché's theorem): if `f` and `g` are analytic on and inside a simple closed
contour `C` and `|g(z)| < |f(z)|` on `C`, then `f` and `f + g` have the same number of zeros
inside `C`, counted with multiplicity. (Tau Ceti's `TauCeti.rouche_add` is the case of a
circle.) -/
@[dlmf 1.10.iv]
theorem IsSimpleClosedContour.rouche {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → ℂ}
    (hγ : IsSimpleClosedContour γ a b)
    (hf : AnalyticOnNhd ℂ f (contourInterior γ a b ∪ γ '' Icc a b))
    (hg : AnalyticOnNhd ℂ g (contourInterior γ a b ∪ γ '' Icc a b))
    (hlt : ∀ z ∈ γ '' Icc a b, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ contourInterior γ a b, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ contourInterior γ a b, analyticOrderNatAt (fun w => f w + g w) z := by
  have hC : IsCompact (γ '' Icc a b) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    have := hγ.2.1.continuousOn
    rwa [uIcc_of_le hγ.1.le] at this
  have hK : contourInterior γ a b ∪ γ '' Icc a b = TauCeti.filledHull (γ '' Icc a b) :=
    sdiff_union_of_subset TauCeti.subset_filledHull
  rw [hK] at hf hg
  exact Complex.rouche_filledHull hC hf hg hlt

end DLMF.AlgebraicAnalytic
