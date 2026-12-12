/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.LargeQEigenvalues
import all DLMF.Mathieu.LargeQQuasimodes
import all DLMF.Mathieu.LargeQEigenvalueCoefficients
import all DLMF.Mathieu.OscillatorLimit
import all DLMF.Mathieu.LargeQHermiteProfiles
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.IntegralEquationKernels
import DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMFMathlib.Analysis.ODE.SturmGrowth
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Comparing Mathieu modes and their Hermite quasimodes

The exact and approximate modes have matching midpoint data. On a fixed compact
interval the forced equation gives an order-seven error. On the remainder of
the angular half-well the potential exceeds the energy. Its integrated energy
identity controls the squared error and hence the modal normalization.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.SipsComparison

open OscillatorLimit OscillatorExpansion

/-- The nonzero midpoint datum used to normalize the Mathieu wave of this parity. -/
private def midpointDatum (m : ℕ) (u : ℝ → ℝ) : ℝ :=
  if Even m then u 0 else deriv u 0

/-- The midpoint datum of the exact initial-value solution is one. -/
private theorem midpointDatum_exactWave (sine : Bool) (m : ℕ) (h : ℝ) :
    midpointDatum m (exactWave sine m h) = 1 := by
  by_cases hm : Even m
  · simpa [midpointDatum, exactWave, leftDirichlet, hm, basicInitValue] using
      (basic_data false (parameter sine m h)).1
  · simpa [midpointDatum, exactWave, leftDirichlet, hm, basicInitSlope] using
      (basic_data true (parameter sine m h)).2.1

/-- The quasimode normalization which matches the midpoint data. -/
private def amplitude (m : ℕ) (h : ℝ) : ℝ := midpointDatum m (approximateWave m h)

/-- The midpoint amplitude tends to the corresponding Hermite datum. -/
private theorem tendsto_amplitude (m : ℕ) :
    Tendsto (amplitude m) atTop (𝓝 (midpointDatum m (profile m))) := by
  rw [midpointDatum]
  split_ifs with hm
  · have H : amplitude m = fun h => approximateWave m h 0 := by
      funext h
      simp [amplitude, midpointDatum, hm]
    rw [H]
    exact tendsto_approximateWave m 0
  · have H := tendsto_finsetSum (Finset.range 7) (fun k _ =>
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow k).mul_const
        (deriv (waveCoefficient m k : ℝ → ℝ) 0))
    have hS : ∑ k ∈ Finset.range 7, (0 : ℝ) ^ k *
        deriv (waveCoefficient m k : ℝ → ℝ) 0 = deriv (profile m) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp only [waveCoefficient_zero, pow_zero, one_mul]
        congr 1
        exact funext (profileSchwartz_apply m)
      · intro k _ hk
        simp [hk]
      · simp
    rw [hS] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [amplitude, midpointDatum, ite_eq_right hm,
      (hasDerivAt_approximateWave m hh 0).deriv, coordinate_zero, zero_div, Real.cos_zero, mul_one]
    exact ((hasDerivAt_waveApproximation m h⁻¹ 0).deriv).symm

/-- The limiting midpoint amplitude is nonzero. -/
private theorem midpointDatum_profile_ne_zero (m : ℕ) :
    midpointDatum m (profile m) ≠ 0 := by
  obtain ⟨c, hc, he⟩ := profile_eq_mul_limitWave m
  have H := congrFun he 0
  by_cases hm : Even m
  · have hu : limitWave m 0 = 1 := by
      simpa [limitWave, leftDirichlet, hm, basicInitValue] using
        (basic_data false (0, (m : ℝ) + 1 / 2)).1
    rwa [midpointDatum, ite_eq_left hm, H, hu, mul_one]
  · have hu : deriv (limitWave m) 0 = 1 := by
      simpa [limitWave, leftDirichlet, hm, basicInitSlope] using
        (basic_data true (0, (m : ℝ) + 1 / 2)).2.1
    have hu' : HasDerivAt (limitWave m) 1 0 := by
      rw [← hu]
      exact ((basic_data (leftDirichlet m) (0, (m : ℝ) + 1 / 2)).2.2.1 0).hasDerivAt
    rw [midpointDatum, ite_eq_right hm, he, (hu'.const_mul c).deriv, mul_one]
    exact hc

/-- The difference between the true Mathieu mode scaled at the midpoint and the quasimode. -/
private def difference (sine : Bool) (m : ℕ) (h x : ℝ) : ℝ :=
  amplitude m h * exactWave sine m h x - approximateWave m h x

/-- Both midpoint data agree exactly for the scaled true mode and the quasimode. -/
private theorem difference_left (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    difference sine m h 0 = 0 ∧ deriv (difference sine m h) 0 = 0 := by
  have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2
  have hD (x : ℝ) : deriv (difference sine m h) x =
      amplitude m h * deriv (exactWave sine m h) x - deriv (approximateWave m h) x :=
    (((hE.hasDerivAt x).const_mul (amplitude m h)).sub
      (hasDerivAt_approximateWave m hh x).differentiableAt.hasDerivAt).deriv
  have ha := midpointDatum_exactWave sine m h
  have h₀ := exactWave_left sine m h
  have h₁ := approximateWave_left m hh
  by_cases hm : Even m
  · simp only [midpointDatum, ite_eq_left hm] at ha
    rw [ite_eq_left hm] at h₀ h₁
    simp [difference, hD, amplitude, midpointDatum, hm, h₀, h₁, ha]
  · simp only [midpointDatum, ite_eq_right hm] at ha
    rw [ite_eq_right hm] at h₀ h₁
    simp [difference, hD, amplitude, midpointDatum, hm, h₀, h₁, ha]

/-- The forcing is the difference of the energy parameters times the quasimode
plus its residual. -/
private def forcing (sine : Bool) (m : ℕ) (h x : ℝ) : ℝ :=
  (energyApproximation m h⁻¹ - energy sine m h) * approximateWave m h x +
    h⁻¹ ^ 7 * residualWave m h⁻¹ (coordinate h x)

/-- The difference satisfies the inhomogeneous equation with the true parameter. -/
private theorem difference_equation (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (deriv (difference sine m h))
      ((potential (inverseRadius h) x - energy sine m h) * difference sine m h x +
        forcing sine m h x) x := by
  have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2
  have hD (y : ℝ) : deriv (difference sine m h) y =
      amplitude m h * deriv (exactWave sine m h) y - deriv (approximateWave m h) y :=
    (((hE.hasDerivAt y).const_mul (amplitude m h)).sub
      (hasDerivAt_approximateWave m hh y).differentiableAt.hasDerivAt).deriv
  rw [funext hD]
  apply (((hE.2 x).const_mul (amplitude m h)).sub
    (approximateWave_hasDerivAt_deriv m hh x).differentiableAt.hasDerivAt).congr_deriv
  simp only [exactWave, parameter, difference, forcing]
  linear_combination approximateWave_residual m hh x

/-- The forcing is uniformly dominated by an integrable function of the scaled angle. -/
private theorem forcing_bound (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop, ∀ x ∈ Icc 0 (length h),
      |forcing sine m h x| ≤ C * h⁻¹ ^ 7 * (1 + x ^ 2)⁻¹ := by
  obtain ⟨C, hC, hE⟩ := (energy_sub_isBigO sine m).exists_pos
  obtain ⟨D, hD, hQ⟩ := approximateWave_bound m
  obtain ⟨M, hM, hR⟩ := residualWave_bound m
  refine ⟨C * D + M, by positivity, ?_⟩
  filter_upwards [hE.bound, eventually_ge_atTop (1 : ℝ)] with h hE' hh
  have hb : 0 ≤ h⁻¹ ^ 7 := by positivity
  intro x hx
  rw [forcing]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm (energyApproximation _ _), abs_of_nonneg hb]
  simp only [Real.norm_eq_abs, abs_of_nonneg hb] at hE'
  calc
    |energy sine m h - energyApproximation m h⁻¹| * |approximateWave m h x| +
        h⁻¹ ^ 7 * |residualWave m h⁻¹ (coordinate h x)| ≤
        (C * h⁻¹ ^ 7) * (D * (1 + x ^ 2)⁻¹) +
          h⁻¹ ^ 7 * (M * (1 + x ^ 2)⁻¹) :=
      add_le_add (mul_le_mul hE' (hQ hh x hx) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (hR hh x hx) hb)
    _ = _ := by ring1

/-- On any fixed compact interval, the difference and its derivative are of order seven. -/
private theorem difference_compact_bound (sine : Bool) (m : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop, ∀ x ∈ Icc 0 L,
      ‖(difference sine m h x, deriv (difference sine m h) x)‖ ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨C, hC, hF⟩ := forcing_bound sine m
  let B : ℝ := 1 + (((m / 2 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2
  let K := 1 + B + L ^ 2 / 4
  have hK : 1 ≤ K := by
    have hB : 0 ≤ B := by dsimp [B]; positivity
    dsimp [K]
    linarith [sq_nonneg L]
  refine ⟨C * Real.exp (K * L), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), energy_bounded sine m, hF,
    tendsto_length.eventually_ge_atTop L] with h hh hE hF' hLen
  have hh' := zero_lt_one.trans_le hh
  have hd := difference_left sine m hh'
  have hv (x : ℝ) (hx : x ∈ Icc 0 L) :
      |potential (inverseRadius h) x - energy sine m h| ≤ K := by
    have hp := potential_le_quadratic (inverseRadius h) x
    have hp' := potential_nonneg (inverseRadius h) x
    have hX := pow_le_pow_left₀ hx.1 hx.2 2
    have h₀ : 0 ≤ energy sine m h := hE.1
    have h₁ : energy sine m h ≤ B := hE.2
    exact abs_le.mpr ⟨by dsimp [K]; linarith [sq_nonneg L], by
      dsimp [K, B]
      linarith [sq_nonneg L]⟩
  have hf (x : ℝ) (hx : x ∈ Icc 0 L) : |forcing sine m h x| ≤ C * h⁻¹ ^ 7 := by
    refine (hF' x ⟨hx.1, hx.2.trans hLen⟩).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x)))
  intro x hx
  have hu (x : ℝ) (_ : x ∈ Icc 0 L) :
      HasDerivAt (difference sine m h) (deriv (difference sine m h) x) x := by
    have hE' := (basic_data (leftDirichlet m) (parameter sine m h)).2.2
    exact (((hE'.hasDerivAt x).const_mul (amplitude m h)).sub
      (hasDerivAt_approximateWave m hh' x)).differentiableAt.hasDerivAt
  have H := ODE.norm_prod_le_mul_exp_of_hasDerivAt_of_zero hK (show 0 ≤ C * h⁻¹ ^ 7 by positivity)
    hu (fun x _ => difference_equation sine m hh' x) hv hf hd.1 hd.2 hx
  simpa only [sub_zero, mul_right_comm C] using H

/-- For large `h`, the potential exceeds the true energy beyond a fixed scaled angle. -/
private theorem exists_forbiddenInterval (sine : Bool) (m : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in atTop, R < length h ∧
      ∀ x ∈ Icc R (length h), 1 ≤ potential (inverseRadius h) x - energy sine m h := by
  let B : ℝ := 1 + (((m / 2 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2
  let R : ℝ := 2 * (|B| + 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hb : B + 1 < potential 0 R := by
    rw [potential_zero]
    dsimp [R]
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]
  have hVR : Tendsto (fun h => potential (inverseRadius h) R) atTop (𝓝 (potential 0 R)) :=
    ((continuous_potential.comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
      tendsto_inverseRadius
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), energy_bounded sine m,
    hVR.eventually (eventually_gt_nhds hb), tendsto_length.eventually_gt_atTop R]
      with h hh hE hV hL
  refine ⟨hL, fun x hx => ?_⟩
  have hM := (potential_monoOn hh) ⟨hR.le, hL.le⟩ ⟨hR.le.trans hx.1, hx.2⟩ hx.1
  have hB : energy sine m h ≤ B := hE.2
  linarith

/-- The first derivative of the wave difference is the difference of the derivatives. -/
private theorem deriv_difference (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    deriv (difference sine m h) x =
      amplitude m h * deriv (exactWave sine m h) x - deriv (approximateWave m h) x := by
  have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2
  exact (((hE.hasDerivAt x).const_mul (amplitude m h)).sub
    (hasDerivAt_approximateWave m hh x).differentiableAt.hasDerivAt).deriv

/-- The difference of the waves is uniformly bounded on the growing interval. -/
private theorem difference_bounded (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop, ∀ x ∈ Icc 0 (length h), |difference sine m h x| ≤ C := by
  obtain ⟨C, hC, hE⟩ := exactWave_bounded sine m
  obtain ⟨D, hD, hQ⟩ := approximateWave_bound m
  obtain ⟨M, hM, hA⟩ := (isBigO_const_of_tendsto
    (tendsto_amplitude m) (one_ne_zero : (1 : ℝ) ≠ 0)).exists_pos
  refine ⟨M * C + D, by positivity, ?_⟩
  filter_upwards [hA.bound, hE, eventually_ge_atTop (1 : ℝ)] with h hA' hE' hh
  intro x hx
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have hi : (1 + x ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x))
  have hq := (hQ hh x hx).trans (mul_le_of_le_one_right hD.le hi)
  have ha : |amplitude m h| ≤ M := by simpa [Real.norm_eq_abs] using hA'
  exact add_le_add (mul_le_mul ha (hE' x hx).1 (abs_nonneg _) hM.le) hq

/-- The product of the difference and its derivative is small at the far endpoint. -/
private theorem difference_endpoint_product_bound (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop, |difference sine m h (length h) *
      deriv (difference sine m h) (length h)| ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨C, hC, hE⟩ := exactWave_bounded sine m
  obtain ⟨D, hD, hQ⟩ := approximateWave_bound_at_length m
  obtain ⟨M, hM, hA⟩ := (isBigO_const_of_tendsto
    (tendsto_amplitude m) (one_ne_zero : (1 : ℝ) ≠ 0)).exists_pos
  refine ⟨D * (M * C), by positivity, ?_⟩
  filter_upwards [hA.bound, hE, eventually_ge_atTop (1 : ℝ)] with h hA' he hh
  have hh' := zero_lt_one.trans_le hh
  have hL : length h ∈ Icc 0 (length h) := ⟨by unfold length; positivity, le_rfl⟩
  obtain ⟨-, hbc, -⟩ := rescaled_mode sine m hh'
  rw [deriv_difference sine m hh', approximateWave_deriv_length m hh', sub_zero]
  have ha : |amplitude m h| ≤ M := by simpa [Real.norm_eq_abs] using hA'
  cases sine
  · have H : deriv (exactWave false m h) (length h) = 0 := hbc.2
    rw [H, mul_zero, mul_zero, abs_zero]
    positivity
  · have H : exactWave true m h (length h) = 0 := hbc.2
    rw [difference, H, mul_zero, zero_sub, abs_mul, abs_neg, abs_mul]
    exact (mul_le_mul (hQ hh) (mul_le_mul ha (he _ hL).2 (abs_nonneg _) hM.le)
      (by positivity) (by positivity)).trans_eq (by ring1)

/-- The absolute integral of the forcing times the difference remains of order seven. -/
private theorem difference_forcing_integral_bound (sine : Bool) (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in atTop,
      |∫ x in R..length h, difference sine m h x * forcing sine m h x| ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨C, hC, hD⟩ := difference_bounded sine m
  obtain ⟨D, hD', hF⟩ := forcing_bound sine m
  let K (x : ℝ) := (1 + x ^ 2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_sq
  have hKpos (x : ℝ) : 0 ≤ K x := by dsimp [K]; positivity
  refine ⟨C * D * ∫ x, K x, mul_nonneg (by positivity) (integral_nonneg hKpos), ?_⟩
  filter_upwards [hD, hF, eventually_gt_atTop (0 : ℝ), tendsto_length.eventually_ge_atTop R]
    with h hD hF hh hL
  let f (x : ℝ) := difference sine m h x * forcing sine m h x
  have hc : Continuous (coordinate h) := by unfold coordinate; fun_prop
  have hq : Continuous (approximateWave m h) := (waveApproximation m h⁻¹).continuous.comp hc
  have he := (basic_data (leftDirichlet m) (parameter sine m h)).2.2.1.continuous
  have hd : Continuous (difference sine m h) := (he.const_mul _).sub hq
  have hf : Continuous f := hd.mul ((hq.const_mul _).add
    (((residualWave m h⁻¹).continuous.comp hc).const_mul _))
  let p := C * D * h⁻¹ ^ 7
  have hp : 0 ≤ p := by dsimp [p]; positivity
  calc
    |∫ x in R..length h, f x| ≤ ∫ x in R..length h, ‖f x‖ := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := f) (μ := volume) hL
    _ ≤ ∫ x in R..length h, p * K x :=
      intervalIntegral.integral_mono_on hL (hf.norm.intervalIntegrable _ _)
        (hK.const_mul p).intervalIntegrable (fun x hx => by
          have hx' : x ∈ Icc 0 (length h) := ⟨hR.trans hx.1, hx.2⟩
          simp only [Real.norm_eq_abs, f, abs_mul]
          exact (mul_le_mul (hD x hx') (hF x hx') (abs_nonneg _) hC.le).trans_eq
            (by dsimp only [p, K]; ring1))
    _ ≤ p * ∫ x, K x := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hL]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hK (ae_of_all _ hKpos)) hp
    _ = _ := by dsimp only [p]; ring1

/-- The composed residual forcing is continuous in the scaled coordinate. -/
private theorem continuous_forcing (sine : Bool) (m : ℕ) (h : ℝ) :
    Continuous (forcing sine m h) := by
  have hc : Continuous (coordinate h) := by unfold coordinate; fun_prop
  have hq : Continuous (approximateWave m h) := (waveApproximation m h⁻¹).continuous.comp hc
  exact (hq.const_mul _).add (((residualWave m h⁻¹).continuous.comp hc).const_mul _)

/-- The difference between the true and approximate waves is differentiable. -/
private theorem differentiable_difference (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Differentiable ℝ (difference sine m h) := by
  intro x
  have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2
  exact (((hE.hasDerivAt x).const_mul (amplitude m h)).sub
    (hasDerivAt_approximateWave m hh x)).differentiableAt

/-- On the forbidden interval, the difference has small integral of the squared
function and derivative. -/
private theorem difference_tail_norm_bound (sine : Bool) (m : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop,
      R ≤ length h ∧ ∫ x in R..length h,
        difference sine m h x ^ 2 + deriv (difference sine m h) x ^ 2 ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨R, hR, hTail⟩ := exists_forbiddenInterval sine m
  obtain ⟨B, hB, hDB⟩ := difference_bounded sine m
  obtain ⟨C, hC, hLocal⟩ := difference_compact_bound sine m R
  obtain ⟨D, hD, hFar⟩ := difference_endpoint_product_bound sine m
  obtain ⟨E, hE, hForced⟩ := difference_forcing_integral_bound sine m hR.le
  refine ⟨R, hR, D + B * C + E, by positivity, ?_⟩
  filter_upwards [hTail, hDB, hLocal, hFar, hForced, eventually_ge_atTop (1 : ℝ)]
    with h hTail' hBd hLc hFr hFo hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hL := hTail'.1.le
  let u := difference sine m h
  let V (x : ℝ) := potential (inverseRadius h) x - energy sine m h
  let f := forcing sine m h
  have hf : Continuous f := continuous_forcing sine m h
  have hV : Continuous V := (continuous_potential' _).sub continuous_const
  have hu (x : ℝ) : HasDerivAt u (deriv u x) x :=
    (differentiable_difference sine m hh' x).hasDerivAt
  have hu' (x : ℝ) : HasDerivAt (deriv u) (V x * u x + f x) x :=
    difference_equation sine m hh' x
  have hId := ODE.integral_sq_deriv_add_potential_mul_sq
    (a := R) (b := length h) (fun x _ => hu x) (fun x _ => hu' x)
      hV.continuousOn hf.continuousOn
  have huc : Continuous u := (differentiable_difference sine m hh').continuous
  have hudc : Continuous (deriv u) := (show Differentiable ℝ (deriv u) from
    fun x => (hu' x).differentiableAt).continuous
  have hlt : |deriv u R| ≤ C * h⁻¹ ^ 7 := by
    refine le_trans ?_ (hLc R ⟨hR.le, le_rfl⟩)
    rw [Prod.norm_def, ← Real.norm_eq_abs]
    exact le_max_right _ _
  have hRm : |u R * deriv u R| ≤ B * (C * h⁻¹ ^ 7) := by
    rw [abs_mul]
    exact mul_le_mul (hBd R ⟨hR.le, hL⟩) hlt (abs_nonneg _) hB.le
  refine ⟨hL, ?_⟩
  calc
    (∫ x in R..length h, u x ^ 2 + deriv u x ^ 2) ≤
        ∫ x in R..length h, deriv u x ^ 2 + V x * u x ^ 2 :=
      intervalIntegral.integral_mono_on hL
        (((huc.pow 2).add (hudc.pow 2)).intervalIntegrable R (length h))
        (((hudc.pow 2).add (hV.mul (huc.pow 2))).intervalIntegrable R (length h)) (fun x hx => by
          have H := mul_le_mul_of_nonneg_right (hTail'.2 x hx) (sq_nonneg (u x))
          linarith)
    _ = _ := hId
    _ ≤ (D + B * C + E) * h⁻¹ ^ 7 := by
      have h₁ := (le_abs_self _).trans hFr
      have h₂ := (neg_le_abs _).trans hRm
      have h₃ := (neg_le_abs _).trans hFo
      change u (length h) * deriv u (length h) ≤ D * h⁻¹ ^ 7 at h₁
      change -(u R * deriv u R) ≤ B * (C * h⁻¹ ^ 7) at h₂
      change -(∫ x in R..length h, u x * f x) ≤ E * h⁻¹ ^ 7 at h₃
      linarith

/-- The wave difference has squared integral of order seven on the full scaled interval. -/
private theorem difference_sq_integral_bound (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop,
      ∫ x in (0 : ℝ)..length h, difference sine m h x ^ 2 ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨R, hR, C, hC, hTail⟩ := difference_tail_norm_bound sine m
  obtain ⟨D, hD, hLocal⟩ := difference_compact_bound sine m R
  obtain ⟨B, hB, hBound⟩ := difference_bounded sine m
  refine ⟨C + R * (B * D), by positivity, ?_⟩
  filter_upwards [hTail, hLocal, hBound, eventually_ge_atTop (1 : ℝ)] with h hT hLoc hB' hh
  let u := difference sine m h
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hu : Continuous u := by
    have hc : Continuous (coordinate h) := by unfold coordinate; fun_prop
    exact (((basic_data (leftDirichlet m) (parameter sine m h)).2.2.1.continuous).const_mul _).sub
      ((waveApproximation m h⁻¹).continuous.comp hc)
  have hu' : Continuous (deriv u) := (show Differentiable ℝ (deriv u) from
    fun x => (difference_equation sine m hh' x).differentiableAt).continuous
  have hsmall : (∫ x in (0 : ℝ)..R, u x ^ 2) ≤ R * (B * D) * h⁻¹ ^ 7 := by
    have hint : IntervalIntegrable (fun x => u x ^ 2) volume 0 R :=
      (hu.pow 2).intervalIntegrable 0 R
    have H := intervalIntegral.integral_mono_on hR.le hint
      (intervalIntegrable_const (μ := volume) (c := B * (D * h⁻¹ ^ 7))) (fun x hx => by
        have hx' : x ∈ Icc 0 (length h) := ⟨hx.1, hx.2.trans hT.1⟩
        have hb : |u x| ≤ D * h⁻¹ ^ 7 := by
          refine le_trans ?_ (hLoc x hx)
          rw [Prod.norm_def, ← Real.norm_eq_abs]
          exact le_max_left _ _
        change u x ^ 2 ≤ _
        rw [← sq_abs, pow_two]
        exact mul_le_mul (hB' x hx') hb (abs_nonneg _) hB.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
    exact H.trans_eq (by ring1)
  have hlarge : (∫ x in R..length h, u x ^ 2) ≤ C * h⁻¹ ^ 7 := by
    refine (intervalIntegral.integral_mono_on hT.1 ((hu.pow 2).intervalIntegrable _ _)
      (((hu.pow 2).add (hu'.pow 2)).intervalIntegrable R (length h))
      (fun x _ => le_add_of_nonneg_right (sq_nonneg (deriv u x)))).trans hT.2
  have hI₀ : IntervalIntegrable (fun x => u x ^ 2) volume 0 R :=
    (hu.pow 2).intervalIntegrable 0 R
  have hI₁ : IntervalIntegrable (fun x => u x ^ 2) volume R (length h) :=
    (hu.pow 2).intervalIntegrable R (length h)
  change (∫ x in (0 : ℝ)..length h, u x ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
  exact (add_le_add hsmall hlarge).trans_eq (by ring1)

/-- The angular Mathieu mode on the real axis. -/
private def angularMode (sine : Bool) (m : ℕ) (h z : ℝ) : ℝ :=
  (mode sine m (h ^ 2) z).re

/-- The angular Mathieu mode in the linear coordinate centered at the well. -/
private def scaledAngularMode (sine : Bool) (m : ℕ) (h x : ℝ) : ℝ :=
  angularMode sine m h (angle h x)

/-- The square of each angular Mathieu mode is π-periodic. -/
private theorem mode_sq_add_pi (sine : Bool) (m : ℕ) (q x : ℝ) :
    mode sine m q ((x + π : ℝ) : ℂ) ^ 2 = mode sine m q x ^ 2 := by
  push_cast
  cases sine with
  | false =>
    simp only [mode, Bool.false_eq_true, ite_false]
    rw [mathieuCe_add_pi, mul_pow, ← pow_mul,
      mul_comm m 2, pow_mul]
    norm_num
  | true =>
    simp only [mode, ite_true]
    rw [mathieuSe_add_pi (Nat.succ_ne_zero _), mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
    norm_num

/-- The square of each angular Mathieu mode is even. -/
private theorem mode_sq_neg (sine : Bool) (m : ℕ) (q x : ℝ) :
    mode sine m q ((-x : ℝ) : ℂ) ^ 2 = mode sine m q x ^ 2 := by
  cases sine <;> simp [mode, mathieuCe_neg, mathieuSe_neg]

/-- The normalization integral on a quarter of the Mathieu period. -/
private theorem integral_angularMode_sq_quarter (sine : Bool) (m : ℕ) (h : ℝ) :
    (∫ x in (0 : ℝ)..(π / 2), angularMode sine m h x ^ 2) = π / 4 := by
  obtain ⟨hreal, hode, -, -, -⟩ := mode_data sine m (h ^ 2)
  have hc : Continuous (fun x : ℝ => mode sine m (h ^ 2) x ^ 2) := by
    have H := hode.1.continuous
    have he : (fun x : ℝ => mode sine m (h ^ 2) x) =
        fun x => ((angularMode sine m h x : ℝ) : ℂ) := funext fun x => (hreal x).symm
    rw [show (fun x : ℝ => mode sine m (h ^ 2) x ^ 2) =
      fun x => ((angularMode sine m h x : ℝ) : ℂ) ^ 2 by
        funext x; exact (congrArg (· ^ 2) (congrFun he x))]
    exact (Complex.continuous_ofReal.comp H).pow 2
  have H := integral_two_pi_eq_four_mul_integral_pi_div_two hc
    (mode_sq_add_pi sine m (h ^ 2)) (mode_sq_neg sine m (h ^ 2))
  have hl : (∫ x in (0 : ℝ)..(2 * π), mode sine m (h ^ 2) x ^ 2) = π := by
    cases sine <;> simp [mode, integral_mathieuCe_sq, integral_mathieuSe_sq]
  have hr : (fun x : ℝ => mode sine m (h ^ 2) x ^ 2) =
      fun x => ((angularMode sine m h x ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.ofReal_pow]
    exact congrArg (· ^ 2) (hreal x).symm
  rw [hl, hr, intervalIntegral.integral_ofReal] at H
  have H' := congrArg Complex.re H
  simp at H'
  linarith

/-- The normalization integral after scaling the angular coordinate. -/
private theorem integral_scaledAngularMode_sq (sine : Bool) (m : ℕ) {h : ℝ}
    (hh : 0 < h) :
    (∫ x in (0 : ℝ)..length h, scaledAngularMode sine m h x ^ 2) = π * Real.sqrt h / 2 := by
  have hCont := (mode_data sine m (h ^ 2)).2.1.1.continuous
  have H := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := length h) (g := fun z => angularMode sine m h z ^ 2)
    (fun x _ => hasDerivAt_angle h x) continuousOn_const (hCont.pow 2)
  have hInt : (∫ x in (0 : ℝ)..length h,
      (fun z => angularMode sine m h z ^ 2) (angle h x) * -(2 * Real.sqrt h)⁻¹) =
      -(2 * Real.sqrt h)⁻¹ * ∫ x in (0 : ℝ)..length h, scaledAngularMode sine m h x ^ 2 := by
    change (∫ x in (0 : ℝ)..length h,
      scaledAngularMode sine m h x ^ 2 * -(2 * Real.sqrt h)⁻¹) = _
    exact (intervalIntegral.integral_mul_const _ _).trans (mul_comm _ _)
  rw [Function.comp_def, hInt, angle_zero, angle_length hh,
    intervalIntegral.integral_symm (a := 0) (b := π / 2),
    integral_angularMode_sq_quarter sine m h] at H
  have hh' : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  field_simp [hh'] at H
  linarith

/-- The scaled angular mode is a real multiple of the fixed-data solution. -/
private theorem scaledAngularMode_eq_mul_exactWave (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℝ, c ≠ 0 ∧ scaledAngularMode sine m h = fun x => c * exactWave sine m h x := by
  obtain ⟨⟨c, hc, hmode⟩, -, -⟩ := rescaled_mode sine m hh
  refine ⟨c, hc, funext fun x => ?_⟩
  simpa only [scaledAngularMode, angularMode, exactWave, ← Complex.ofReal_mul, Complex.ofReal_re]
    using congrArg Complex.re (hmode x)

/-- The scaled angular mode is positive just before the right endpoint, by the
normalizations at the original angle zero. -/
private theorem eventually_scaledAngularMode_pos_near_length (sine : Bool) (m : ℕ) {h : ℝ}
    (hh : 0 < h) : ∀ᶠ x in 𝓝[<] (length h), 0 < scaledAngularMode sine m h x := by
  cases sine with
  | false =>
    have hPos : 0 < scaledAngularMode false m h (length h) := by
      simpa [scaledAngularMode, angularMode, mode, angle_length hh, mathieuCe_zero]
        using mathieuCeZero_pos m (h ^ 2)
    have hCont : Continuous (scaledAngularMode false m h) :=
      (mode_data false m (h ^ 2)).2.1.1.continuous.comp
        (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angle h x).continuousAt)
    exact (hCont.continuousAt.eventually (eventually_gt_nhds hPos)).filter_mono nhdsWithin_le_nhds
  | true =>
    have hz : scaledAngularMode true m h (length h) = 0 := by
      simp [scaledAngularMode, angularMode, mode, angle_length hh, mathieuSe_zero]
    have hn' := (isMathieuSolution_mathieuSe (m + 1) (h ^ 2)).differentiable (0 : ℂ)
    have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hn'.hasDerivAt.comp_ofReal
    have hSlope : HasDerivAt (angularMode true m h) (mathieuSeDerivZero (m + 1) (h ^ 2)) 0 := by
      exact H.congr_deriv (by rw [deriv_mathieuSe_zero]; rfl)
    rw [← angle_length hh] at hSlope
    have hd := (hSlope.comp (length h) (hasDerivAt_angle h _)).deriv
    have hNeg : deriv (scaledAngularMode true m h) (length h) < 0 := by
      rw [show scaledAngularMode true m h =
        angularMode true m h ∘ angle h by rfl, hd]
      have h := mathieuSeDerivZero_pos (m + 1) (h ^ 2)
      exact mul_neg_of_pos_of_neg h (neg_neg_of_pos (by positivity))
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg hNeg hz).filter_mono
      nhdsWithin_le_nhds, show Iio (length h) ∈ 𝓝[<] (length h) from self_mem_nhdsWithin]
        with x hSign hx
    rwa [sign_pos (sub_pos.mpr hx), sign_eq_one_iff] at hSign

/-- Squared norm of the quasimode on the scaled Mathieu interval. -/
private def approximateNormSq (m : ℕ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..length h, approximateWave m h x ^ 2

/-- Squared norm of the true mode with matching midpoint data. -/
private def matchedNormSq (sine : Bool) (m : ℕ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..length h, (amplitude m h * exactWave sine m h x) ^ 2

/-- The quasimode's squared norm is bounded independently of the parameter. -/
private theorem approximateNormSq_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in atTop, approximateNormSq m h ≤ C := by
  obtain ⟨C, hC, hBound⟩ := approximateWave_bound m
  let k (x : ℝ) := C ^ 2 * (1 + x ^ 2)⁻¹
  have hk : Integrable k := integrable_inv_one_add_sq.const_mul _
  have hk₀ (x : ℝ) : 0 ≤ k x := by dsimp [k]; positivity
  refine ⟨∫ x, k x, integral_nonneg hk₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  have hL : 0 ≤ length h := by unfold length; positivity
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hqc : Continuous (approximateWave m h) := (show Differentiable ℝ (approximateWave m h)
    from fun x => (hasDerivAt_approximateWave m hh' x).differentiableAt).continuous
  have hI : IntervalIntegrable (fun x => approximateWave m h x ^ 2) volume 0 (length h) :=
    (hqc.pow 2).intervalIntegrable 0 (length h)
  calc
    approximateNormSq m h ≤ ∫ x in (0 : ℝ)..length h, k x :=
      intervalIntegral.integral_mono_on hL hI hk.intervalIntegrable (fun x hx => by
        have hK₁ : (1 + x ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x))
        have hq := (hBound hh x hx).trans (mul_le_of_le_one_right hC.le hK₁)
        rw [← sq_abs, pow_two]
        exact (mul_le_mul (hBound hh x hx) hq (abs_nonneg _) (by positivity)).trans_eq
          (by dsimp only [k]; ring1))
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hL]
      exact setIntegral_le_integral hk (ae_of_all _ hk₀)

/-- Young’s inequality for the difference of the two squared modes. -/
private theorem normDifference_pointwise (a b t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    t * |(a + b) ^ 2 - b ^ 2| ≤ 2 * a ^ 2 + t ^ 2 * b ^ 2 := by
  have h := sq_nonneg (|a| - t * |b|)
  rw [show (a + b) ^ 2 - b ^ 2 = a ^ 2 + 2 * (a * b) by ring1]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) ht).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg a)]
  have hab := mul_le_mul_of_nonneg_right ht₁ (sq_nonneg a)
  nlinarith only [h, hab, sq_abs a, sq_abs b]

/-- A quadratic pointwise bound controls the integrated difference of squared wave amplitudes. -/
private theorem integral_matchedWave_sq_difference_le (sine : Bool) (m : ℕ) {h t : ℝ}
    (hh' : 0 < h) (ht : 0 < t) (ht₁ : t ≤ 1) :
    t * |∫ x in (0 : ℝ)..length h,
      (difference sine m h x + approximateWave m h x) ^ 2 - approximateWave m h x ^ 2| ≤
        2 * (∫ x in (0 : ℝ)..length h, difference sine m h x ^ 2) +
          t ^ 2 * (∫ x in (0 : ℝ)..length h, approximateWave m h x ^ 2) := by
  have hL : 0 ≤ length h := by unfold length; positivity
  let u := difference sine m h
  let v := approximateWave m h
  have hv : Continuous v := (show Differentiable ℝ v from fun x =>
    (hasDerivAt_approximateWave m hh' x).differentiableAt).continuous
  have hu : Continuous u := (differentiable_difference sine m hh').continuous
  have h₁ := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => (u x + v x) ^ 2 - v x ^ 2) (μ := volume) hL
  have hI : IntervalIntegrable (fun x => t * |(u x + v x) ^ 2 - v x ^ 2|)
      volume 0 (length h) := (((hu.add hv).pow 2).sub (hv.pow 2)).abs.const_mul t
        |>.intervalIntegrable 0 (length h)
  have hI₀ : IntervalIntegrable (fun x => 2 * u x ^ 2) volume 0 (length h) :=
    ((hu.pow 2).const_mul 2).intervalIntegrable 0 (length h)
  have hI₁ : IntervalIntegrable (fun x => t ^ 2 * v x ^ 2) volume 0 (length h) :=
    ((hv.pow 2).const_mul (t ^ 2)).intervalIntegrable 0 (length h)
  have hmono := intervalIntegral.integral_mono_on hL hI (hI₀.add hI₁)
    (fun x _ => normDifference_pointwise (u x) (v x) t ht.le ht₁)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI₀ hI₁,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  simp only [Real.norm_eq_abs] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ ht.le).trans hmono

/-- Matching the midpoint data changes the quasimode's squared norm by order three. -/
private theorem matchedNormSq_sub_isBigO (sine : Bool) (m : ℕ) :
    (fun h => matchedNormSq sine m h - approximateNormSq m h) =O[atTop]
      (fun h : ℝ => h⁻¹ ^ 3) := by
  obtain ⟨C, hC, hD⟩ := difference_sq_integral_bound sine m
  obtain ⟨B, -, hQ⟩ := approximateNormSq_bound m
  refine IsBigO.of_bound (2 * C + B) ?_
  filter_upwards [hD, hQ, eventually_ge_atTop (1 : ℝ)] with h hD' hQ' hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  let t := h⁻¹ ^ 3
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hh'.le) (inv_le_one_of_one_le₀ hh)
  let u := difference sine m h
  let v := approximateWave m h
  have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2.1.continuous
  have hv : Continuous v := (show Differentiable ℝ v from fun x =>
    (hasDerivAt_approximateWave m hh' x).differentiableAt).continuous
  have hvc : Continuous (fun x => (amplitude m h * exactWave sine m h x) ^ 2) :=
    (hE.const_mul _).pow 2
  have hdiff : (fun x => (amplitude m h * exactWave sine m h x) ^ 2 - v x ^ 2) =
      fun x => (u x + v x) ^ 2 - v x ^ 2 := by
    funext x
    simp [u, v, difference]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < h⁻¹ ^ 3 from ht)]
  change |matchedNormSq sine m h - approximateNormSq m h| ≤ (2 * C + B) * t
  apply (mul_le_mul_iff_right₀ ht).mp
  have hvI : IntervalIntegrable (fun x => v x ^ 2) volume 0 (length h) :=
    (hv.pow 2).intervalIntegrable 0 (length h)
  change t * |matchedNormSq sine m h - (∫ x in (0 : ℝ)..length h, v x ^ 2)| ≤ _
  rw [matchedNormSq, ← intervalIntegral.integral_sub
    (hvc.intervalIntegrable 0 (length h)) hvI]
  rw [hdiff]
  have hPow : h⁻¹ ^ 7 ≤ t ^ 2 := by
    have H := pow_le_pow_of_le_one (inv_nonneg.mpr hh'.le) (inv_le_one_of_one_le₀ hh)
      (by decide : (6 : ℕ) ≤ 7)
    simpa [t, ← pow_mul] using H
  have hProduct := integral_matchedWave_sq_difference_le sine m hh' ht ht₁
  have h₀ : ∫ x in (0 : ℝ)..length h, u x ^ 2 ≤ C * t ^ 2 :=
    hD'.trans (mul_le_mul_of_nonneg_left hPow hC.le)
  calc
    t * |∫ x in (0 : ℝ)..length h, (u x + v x) ^ 2 - v x ^ 2| ≤
        2 * (∫ x in (0 : ℝ)..length h, u x ^ 2) +
          t ^ 2 * (∫ x in (0 : ℝ)..length h, v x ^ 2) := hProduct
    _ ≤ 2 * (C * t ^ 2) + t ^ 2 * B :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num))
        (mul_le_mul_of_nonneg_left hQ' (sq_nonneg t))
    _ = _ := by ring1

/-- The angular mode retains its positive sign throughout the forbidden interval. -/
private theorem scaledAngularMode_pos_on_forbidden (sine : Bool) (m : ℕ) {h R : ℝ}
    (hh : 0 < h) (hR : R < length h)
    (hForbid : ∀ x ∈ Icc R (length h), 1 ≤ potential (inverseRadius h) x - energy sine m h) :
    0 < scaledAngularMode sine m h R := by
  let u := exactWave sine m h
  let p := parameter sine m h
  let odd := leftDirichlet m
  have hU := (basic_data odd p).2.2
  obtain ⟨-, hbc, -⟩ := rescaled_mode sine m hh
  have hEnd : u (length h) = 0 ∨ deriv u (length h) = 0 := by
    cases sine
    · exact Or.inr hbc.2
    · exact Or.inl hbc.2
  have hP : ∀ x ∈ Icc R (length h), u x * deriv u x ≤ 0 :=
    mul_deriv_nonpos_of_nonneg_coefficient (fun x _ => hU.hasDerivAt x)
      (fun x _ => hU.2 x)
      (fun x hx => zero_le_one.trans (hForbid x (Ioo_subset_Icc_self hx))) hEnd
  have hmono := basic_sq_antitoneOn odd p (convex_Icc R (length h)) hP
  obtain ⟨c, hc, hmode⟩ := scaledAngularMode_eq_mul_exactWave sine m hh
  have hne (x : ℝ) (hx : x ∈ Ico R (length h)) : scaledAngularMode sine m h x ≠ 0 := by
    have H := basic_ne_zero_of_sq_antitoneOn odd p hmono ⟨hx.1, hx.2.le⟩ hx.2
      (fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩)
    rw [hmode]
    exact mul_ne_zero hc H
  have hNear : ∀ᶠ x in 𝓝[<] (length h),
      x ∈ Ioo R (length h) ∧ 0 < scaledAngularMode sine m h x := by
    filter_upwards [eventually_scaledAngularMode_pos_near_length sine m hh,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR),
      show Iio (length h) ∈ 𝓝[<] (length h) from self_mem_nhdsWithin] with x h₁ h₂ h₃
    exact ⟨⟨h₂, h₃⟩, h₁⟩
  obtain ⟨x, hx, hp⟩ := hNear.exists
  by_contra hn
  have hCont : Continuous (scaledAngularMode sine m h) :=
    (mode_data sine m (h ^ 2)).2.1.1.continuous.comp
      (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angle h x).continuousAt)
  obtain ⟨y, hy, hzero⟩ := intermediate_value_Icc hx.1.le hCont.continuousOn
    (show (0 : ℝ) ∈ Icc (scaledAngularMode sine m h R) (scaledAngularMode sine m h x) from
      ⟨not_lt.mp hn, hp.le⟩)
  exact hne y ⟨hy.1, hy.2.trans_lt hx.2⟩ hzero

/-- At sufficiently large parameter, the angular mode is a positive multiple
of the solution matched to the quasimode. -/
private theorem eventually_scaledAngularMode_eq_pos_mul (sine : Bool) (m : ℕ) :
    ∀ᶠ h in atTop, ∃ d : ℝ, 0 < d ∧ scaledAngularMode sine m h =
      fun x => d * (amplitude m h * exactWave sine m h x) := by
  obtain ⟨R, hR, hForbid⟩ := exists_forbiddenInterval sine m
  obtain ⟨S, hS, hPos⟩ := ((eventually_profile_pos m).and (eventually_gt_atTop R)).exists
  have hPosS : 0 < profile m S := hS
  have hRS : R < S := hPos
  obtain ⟨C, -, hLoc⟩ := difference_compact_bound sine m S
  have hG : (fun h => difference sine m h S) =O[atTop] (fun h : ℝ => h⁻¹ ^ 7) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hLoc, eventually_gt_atTop (0 : ℝ)] with h hD hh
    have hD' := hD S ⟨hR.le.trans hRS.le, le_rfl⟩
    rw [Prod.norm_def] at hD'
    rw [Real.norm_of_nonneg (show 0 ≤ h⁻¹ ^ 7 by positivity)]
    exact
      (le_max_left (‖difference sine m h S‖) _).trans
        hD'
  have ht := (hG.trans_tendsto (by simpa using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 7)).add (tendsto_approximateWave m S)
  have hMatched : ∀ᶠ h in atTop, 0 < amplitude m h * exactWave sine m h S := by
    have H := ht.eventually (eventually_gt_nhds (show 0 < 0 + profile m S by simpa using hPosS))
    simpa [difference] using H
  filter_upwards [eventually_gt_atTop (0 : ℝ), hMatched, hForbid,
    tendsto_length.eventually_gt_atTop S] with h hh hM hF hL
  have hAngular := scaledAngularMode_pos_on_forbidden sine m hh hL
    (fun x hx => hF.2 x ⟨hRS.le.trans hx.1, hx.2⟩)
  obtain ⟨c, -, hmode⟩ := scaledAngularMode_eq_mul_exactWave sine m hh
  have ha : amplitude m h ≠ 0 := (mul_ne_zero_iff.mp hM.ne').1
  let d := c / amplitude m h
  have he : scaledAngularMode sine m h = fun x => d * (amplitude m h * exactWave sine m h x) := by
    funext x
    rw [hmode]
    dsimp [d]
    field_simp [ha]
  refine ⟨d, ?_, he⟩
  have hPos' : 0 < d * (amplitude m h * exactWave sine m h S) :=
    (congrFun he S) ▸ hAngular
  exact pos_of_mul_pos_left hPos' hM.le

/-- The matched solution can be normalized by its positive squared norm. -/
private theorem eventually_scaledAngularMode_eq_sqrt_norm (sine : Bool) (m : ℕ) :
    ∀ᶠ h in atTop, 0 < matchedNormSq sine m h ∧
      scaledAngularMode sine m h = fun x =>
        Real.sqrt (π * Real.sqrt h / 2 / matchedNormSq sine m h) *
        (amplitude m h * exactWave sine m h x) := by
  filter_upwards [eventually_scaledAngularMode_eq_pos_mul sine m, eventually_gt_atTop (0 : ℝ)]
    with h he hh
  obtain ⟨d, hd, he⟩ := he
  have H := integral_scaledAngularMode_sq sine m hh
  rw [he] at H
  simp only [mul_pow d] at H
  rw [intervalIntegral.integral_const_mul] at H
  change d ^ 2 * matchedNormSq sine m h = π * Real.sqrt h / 2 at H
  have hN : 0 < matchedNormSq sine m h := by
    have hP : 0 < d ^ 2 * matchedNormSq sine m h := by rw [H]; positivity
    exact pos_of_mul_pos_right hP (sq_nonneg d)
  have hd' : d = Real.sqrt (π * Real.sqrt h / 2 / matchedNormSq sine m h) := by
    rw [← H, mul_div_cancel_right₀ _ hN.ne', Real.sqrt_sq hd.le]
  exact ⟨hN, by rw [← hd', he]⟩

end DLMF.Mathieu.SipsComparison
