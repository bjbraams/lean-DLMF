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
import all DLMF.Mathieu.LargeQModeComparison
import all DLMF.Mathieu.LargeQModeNormalization
import all DLMF.Mathieu.LargeQModeProfiles
import DLMF.Mathieu.SipsData

/-!
# Sips' large-parameter Mathieu expansions

The cosine and sine mode errors are uniform on each bounded interval of the
Hermite coordinate. The squared normalization and coordinate factors have
quadratic expansions, and the finite Hermite coefficients give the explicit
formulas in DLMF 28.8.3–28.8.7.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.SipsComparison

open OscillatorLimit OscillatorExpansion

/-- The higher-degree residual in the quadratic normalization ratio. -/
private def normalizationRatioResidual (m : ℕ) (t : ℝ) : ℝ := by
  let a := linearNormCorrection m
  let c := quadraticRootCorrection m
  let b := ((m : ℝ) ^ 4 + 2 * m ^ 3 + 263 * m ^ 2 + 262 * m + 108) / 2048
  exact a ^ 3 - 2 * a * b +
    (c ^ 2 - 2 * a ^ 2 * c + b * (a ^ 2 + 2 * c)) * t +
    (a * c ^ 2 - 2 * a * b * c) * t ^ 2 + b * c ^ 2 * t ^ 3
/-- Squaring the quadratic ratio recovers the sine normalization through quadratic order. -/
private theorem normalizationRatioPolynomial_sq_sub (m : ℕ) (t : ℝ) :
    cosineNormFactor m t * normalizationRatioPolynomial m t ^ 2 -
      sineNormFactor m t = t ^ 3 * normalizationRatioResidual m t := by
  dsimp [cosineNormFactor, normalizationRatioPolynomial, sineNormFactor,
    normalizationRatioResidual, linearNormCorrection, quadraticRootCorrection]
  ring1

/-- The normalization ratio through quadratic order. -/
private theorem normalizationRatio_sub_isBigO (m : ℕ) :
    (fun h => Real.sqrt (sineNormFactor m h⁻¹ / cosineNormFactor m h⁻¹) -
      normalizationRatioPolynomial m h⁻¹) =O[atTop] (fun h : ℝ => h⁻¹ ^ 3) := by
  let residual := normalizationRatioResidual m
  have hResidual : Continuous residual := by
    unfold residual normalizationRatioResidual
    fun_prop
  have ht := (hResidual.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨C, hCpos, hC⟩ := (isBigO_const_of_tendsto ht (one_ne_zero : (1 : ℝ) ≠ 0)).exists_pos
  have hc : Tendsto (fun h : ℝ => normalizationRatioPolynomial m h⁻¹) atTop (𝓝 1) := by
    have H : Continuous (normalizationRatioPolynomial m) := by
      unfold normalizationRatioPolynomial
      fun_prop
    simpa [normalizationRatioPolynomial, Function.comp_def] using
      (H.tendsto 0).comp tendsto_inv_atTop_zero
  have hh := eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)
  have hx := (tendsto_cosineNormFactor m).eventually hh
  have hy := (tendsto_sineNormFactor m).eventually hh
  have hz := hc.eventually hh
  refine IsBigO.of_bound (4 * C) ?_
  filter_upwards [hx, hy, hz, hC.bound, eventually_gt_atTop (0 : ℝ)] with h hx hy hz hC' hh
  let x := cosineNormFactor m h⁻¹
  let y := sineNormFactor m h⁻¹
  let z := normalizationRatioPolynomial m h⁻¹
  let r := Real.sqrt (y / x)
  let d := x * (r + z)
  have hx' : 0 < x := by dsimp only [x]; linarith
  have hy' : 0 ≤ y := by dsimp only [y]; linarith
  have hz' : 1 / 2 ≤ z := hz
  have hr : r ^ 2 = y / x := Real.sq_sqrt (div_nonneg hy' hx'.le)
  have hr' : r ^ 2 * x = y := (eq_div_iff hx'.ne').mp hr
  have hd : 1 / 4 ≤ d := by
    have H := mul_le_mul (show 1 / 2 ≤ x from hx) hz' (by norm_num) hx'.le
    have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
    calc
      (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ x * z := H
      _ ≤ d := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr₀) hx'.le
  have hd' : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have H := normalizationRatioPolynomial_sq_sub m h⁻¹
  have heq : r - z = - (h⁻¹ ^ 3 * residual h⁻¹) / d := by
    rw [eq_div_iff hd'.ne']
    change x * z ^ 2 - y = h⁻¹ ^ 3 * residual h⁻¹ at H
    dsimp only [d]
    linear_combination hr' - H
  simp only [Real.norm_eq_abs, norm_one, mul_one, Function.comp_apply] at hC'
  change |r - z| ≤ (4 * C) * ‖h⁻¹ ^ 3‖
  rw [Real.norm_of_nonneg (by positivity), heq, abs_div, abs_neg, abs_mul,
    abs_of_pos hd', abs_of_nonneg (by positivity : 0 ≤ h⁻¹ ^ 3), div_le_iff₀ hd']
  have hb : h⁻¹ ^ 3 * |residual h⁻¹| ≤ h⁻¹ ^ 3 * C :=
    mul_le_mul_of_nonneg_left hC' (by positivity)
  have hD := mul_le_mul_of_nonneg_left hd (show 0 ≤ (4 * C) * h⁻¹ ^ 3 by positivity)
  linarith

/-- The sine factor is the positive coordinate square root. -/
private theorem angularArgument_sin_eq_sqrt {h y : ℝ} (hh : 0 < h)
    (hy : |y| ≤ 2 * Real.sqrt h) :
    Real.sin (Sips.argument h y) = Real.sqrt (1 - h⁻¹ * y ^ 2 / 4) := by
  have H := coordinate_cos_sq hh (scaledArgument h y)
  rw [coordinate_scaledArgument hh hy] at H
  have hc : Real.cos (scaledArgument h y / (2 * Real.sqrt h)) =
      Real.sin (Sips.argument h y) := by
    rw [← Real.sin_pi_div_two_sub, scaledArgument,
      mul_div_cancel_left₀ _ (by positivity : 0 < 2 * Real.sqrt h).ne']
    congr 1
    ring1
  rw [hc] at H
  have hp : 0 ≤ Real.sin (Sips.argument h y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rw [← H, Real.sqrt_sq hp]

/-- A bounded cubic remainder for the square-root expansion. -/
private theorem sqrt_sub_quadratic_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 4) :
    |Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)| ≤ u ^ 3 := by
  let r := Real.sqrt (1 - u)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ 1 := by simpa [r] using Real.sqrt_le_sqrt (show 1 - u ≤ 1 by linarith)
  have hr : r ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hd : 1 - r ≤ u := by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr₁)]
  have hre : r - (1 - u / 2 - u ^ 2 / 8) = -(1 - r) ^ 3 * (r + 3) / 8 := by
    rw [show u = 1 - r ^ 2 by linarith]
    ring1
  change |r - _| ≤ _
  rw [hre]
  simp only [abs_div, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hr₁), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
    abs_of_nonneg (show 0 ≤ r + 3 by positivity)]
  calc
    (1 - r) ^ 3 * (r + 3) / 8 ≤ u ^ 3 * 4 / 8 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hr₁) hd 3)
          (by linarith) (by positivity) (pow_nonneg hu₀ 3)) (by norm_num)
    _ ≤ _ := by nlinarith [pow_nonneg hu₀ 3]

/-- Bounded Hermite coordinates give a small sine correction. -/
private theorem eventually_small_sine_parameter (R : ℝ) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 (Icc (-R) R),
      0 < p.1 ∧ |p.2| ≤ 2 * Real.sqrt p.1 ∧ p.1⁻¹ * p.2 ^ 2 / 4 ≤ 1 / 4 := by
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_fst.eventually (eventually_ge_atTop (R ^ 2)),
    tendsto_snd.eventually (show Icc (-R) R ∈ 𝓟 (Icc (-R) R) from mem_principal_self _)]
      with p hh hR hy
  have hAbs : |p.2| ≤ R := abs_le.mpr hy
  have hSq : p.2 ^ 2 ≤ p.1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hAbs 2).trans hR
  have hY : |p.2| ≤ Real.sqrt p.1 := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hSq
  refine ⟨hh, hY.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)), ?_⟩
  have H := mul_le_mul_of_nonneg_left hSq (inv_nonneg.mpr hh.le)
  rw [inv_mul_cancel₀ hh.ne'] at H
  linarith

/-- The quadratic expansion of the sine factor in the Hermite coordinate. -/
private def polynomialSine (t y : ℝ) : ℝ := 1 - t * y ^ 2 / 8 - t ^ 2 * y ^ 4 / 128

/-- The sine factor agrees uniformly with its quadratic expansion. -/
private theorem sin_angularArgument_sub_isBigO (R : ℝ) :
    (fun p : ℝ × ℝ => Real.sin (Sips.argument p.1 p.2) - polynomialSine p.1⁻¹ p.2)
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  refine IsBigO.of_bound ((max R 0) ^ 6 / 64) ?_
  filter_upwards [eventually_small_sine_parameter R,
    tendsto_snd.eventually (show Icc (-R) R ∈ 𝓟 (Icc (-R) R) from mem_principal_self _)]
      with p ⟨hh, hy, hU⟩ hR
  let u := p.1⁻¹ * p.2 ^ 2 / 4
  have hP : polynomialSine p.1⁻¹ p.2 = 1 - u / 2 - u ^ 2 / 8 := by
    dsimp [polynomialSine, u]
    ring1
  have H := sqrt_sub_quadratic_le (show 0 ≤ u by dsimp [u]; positivity) hU
  simp only [Real.norm_eq_abs, angularArgument_sin_eq_sqrt hh hy, hP,
    Real.norm_of_nonneg (show 0 ≤ p.1⁻¹ ^ 3 by positivity)]
  have hX : p.2 ^ 6 ≤ max R 0 ^ 6 := by
    rw [show p.2 ^ 6 = |p.2| ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_le.mpr hR).trans (le_max_left R 0)) 6
  refine H.trans ?_
  calc
    u ^ 3 = p.2 ^ 6 * (p.1⁻¹ ^ 3 / 64) := by dsimp [u]; ring1
    _ ≤ max R 0 ^ 6 * (p.1⁻¹ ^ 3 / 64) := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = _ := by ring1

/-- The sine factor is bounded away from zero at bounded Hermite coordinate. -/
private theorem eventually_sin_angularArgument_lb (R : ℝ) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 (Icc (-R) R), 1 / 2 ≤ Real.sin (Sips.argument p.1 p.2) := by
  filter_upwards [eventually_small_sine_parameter R] with p ⟨hh, hy, hu⟩
  rw [angularArgument_sin_eq_sqrt hh hy,
    show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Uniform boundedness of the reflected Hermite truncation. -/
private theorem sineQuadraticWave_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : ℝ, |sineQuadraticWave m t y| ≤ C := by
  let w (k : ℕ) := if k = 0 then waveCoefficient m 0 else reflectedWaveCoefficient m k
  obtain ⟨C, hC, HC⟩ := schwartzPartialSum_weighted 0 3 w
  refine ⟨C, hC, fun t ht ht₁ y => ?_⟩
  have H := HC t (by rwa [abs_of_nonneg ht]) y
  have he : (∑ k ∈ Finset.range 3, t ^ k • w k) = sineQuadraticWave m t := by
    simp [Finset.sum_range_succ, sineQuadraticWave, w, add_assoc]
  rw [he, pow_zero] at H
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 1 + 1)).trans H

/-- The two quadratic wave polynomials differ at cubic order after matching the amplitudes. -/
private theorem sineQuadraticWave_polynomial_relation_isBigO (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => polynomialSine p.1⁻¹ p.2 * sineQuadraticWave m p.1⁻¹ p.2 -
      normalizationRatioPolynomial m p.1⁻¹ * quadraticWave m p.1⁻¹ p.2)
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  let t (p : ℝ × ℝ) := p.1⁻¹
  let A (y : ℝ) := linearNormCorrection m * waveCoefficient m 2 y -
    quadraticRootCorrection m * waveCoefficient m 1 y - y ^ 2 / 8 * reflectedWaveCoefficient m 2 y -
    y ^ 4 / 128 * reflectedWaveCoefficient m 1 y
  let B (y : ℝ) := quadraticRootCorrection m * waveCoefficient m 2 y +
    y ^ 4 / 128 * reflectedWaveCoefficient m 2 y
  have hA : Continuous A := by
    dsimp [A]
    have h₁ := (waveCoefficient m 2).continuous
    have h₂ := (waveCoefficient m 1).continuous
    have h₃ := (reflectedWaveCoefficient m 2).continuous
    have h₄ := (reflectedWaveCoefficient m 1).continuous
    fun_prop
  have hB : Continuous B := by
    dsimp [B]
    have h₁ := (waveCoefficient m 2).continuous
    have h₂ := (reflectedWaveCoefficient m 2).continuous
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (hA.abs.add hB.abs)).bddAbove
  refine IsBigO.of_bound M ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_snd.eventually (show Icc (-R) R ∈ 𝓟 (Icc (-R) R) from mem_principal_self _)]
      with p hp hR
  have hM' := hM (mem_image_of_mem (fun y => |A y| + |B y|) hR)
  have ht : 0 ≤ t p := inv_nonneg.mpr (zero_le_one.trans hp)
  have ht' : t p ≤ 1 := inv_le_one_of_one_le₀ hp
  change ‖polynomialSine (t p) p.2 * sineQuadraticWave m (t p) p.2 -
    normalizationRatioPolynomial m (t p) * quadraticWave m (t p) p.2‖ ≤ _
  rw [polynomialSine, sine_wave_residual]
  rw [Real.norm_eq_abs]
  change |t p ^ 3 * A p.2 - t p ^ 4 * B p.2| ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg ht _)]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht 3), abs_of_nonneg (pow_nonneg ht 4)]
  have hp' : t p ^ 4 ≤ t p ^ 3 := pow_le_pow_of_le_one ht ht' (by decide)
  calc
    t p ^ 3 * |A p.2| + t p ^ 4 * |B p.2| ≤ t p ^ 3 * |A p.2| + t p ^ 3 * |B p.2| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hp' (abs_nonneg _))
    _ = t p ^ 3 * (|A p.2| + |B p.2|) := by ring1
    _ ≤ t p ^ 3 * M := mul_le_mul_of_nonneg_left hM' (pow_nonneg ht _)
    _ = _ := mul_comm _ _

/-- After inserting the sine factor, the reflected profile agrees up to order
three with the common angular profile rescaled by the normalization ratio. -/
private theorem sineQuadraticWave_relation_isBigO (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => Real.sin (Sips.argument p.1 p.2) * sineQuadraticWave m p.1⁻¹ p.2 -
      Real.sqrt (sineNormFactor m p.1⁻¹ / cosineNormFactor m p.1⁻¹) * quadraticWave m p.1⁻¹ p.2)
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (Icc (-R) R)
  let t (p : ℝ × ℝ) := p.1⁻¹
  let r (p : ℝ × ℝ) := Real.sqrt (sineNormFactor m (t p) / cosineNormFactor m (t p))
  let p₀ (p : ℝ × ℝ) := normalizationRatioPolynomial m (t p)
  let q (p : ℝ × ℝ) := quadraticWave m (t p) p.2
  let s (p : ℝ × ℝ) := sineQuadraticWave m (t p) p.2
  let sin₀ (p : ℝ × ℝ) := Real.sin (Sips.argument p.1 p.2)
  let sin₁ (p : ℝ × ℝ) := polynomialSine (t p) p.2
  obtain ⟨C, -, HC⟩ := sineQuadraticWave_bound m
  obtain ⟨D, -, HD⟩ := quadraticWave_bound m
  have hs : s =O[l] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ))] with p hh
    simpa [Real.norm_eq_abs, s, t] using
      HC p.1⁻¹ (inv_nonneg.mpr (zero_le_one.trans hh)) (inv_le_one_of_one_le₀ hh) p.2
  have hq : q =O[l] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound D ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ))] with p hh
    simpa [Real.norm_eq_abs, q, t] using
      HD p.1⁻¹ (inv_nonneg.mpr (zero_le_one.trans hh)) (inv_le_one_of_one_le₀ hh) p.2
  have hSin : (fun p => (sin₀ p - sin₁ p) * s p) =O[l] (fun p => t p ^ 3) := by
    simpa [sin₀, sin₁, t] using (sin_angularArgument_sub_isBigO R).mul hs
  have hr : (fun p => (r p - p₀ p) * q p) =O[l] (fun p => t p ^ 3) := by
    simpa [r, p₀, t] using ((normalizationRatio_sub_isBigO m).comp_tendsto tendsto_fst).mul hq
  have hCoeff : (fun p => sin₁ p * s p - p₀ p * q p) =O[l] (fun p => t p ^ 3) :=
    sineQuadraticWave_polynomial_relation_isBigO m R
  apply ((hSin.add hCoeff).sub hr).congr_left
  intro p
  dsimp only [sin₀, sin₁, s, r, p₀, q, t]
  ring1

/-- Both square-root normalization factors remain bounded. -/
private theorem sqrt_normFactor_isBigO (sine : Bool) (m : ℕ) :
    (fun h => Real.sqrt ((if sine then sineNormFactor else cosineNormFactor) m h⁻¹))
      =O[atTop] (fun _ => (1 : ℝ)) := by
  have H (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 1)) :
      (fun h => Real.sqrt (g h)) =O[atTop] (fun _ => (1 : ℝ)) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hg
    exact isBigO_const_of_tendsto (by simpa [Function.comp_def] using h) (one_ne_zero : (1 : ℝ) ≠ 0)
  cases sine
  · simpa using H (fun h => cosineNormFactor m h⁻¹) (tendsto_cosineNormFactor m)
  · simpa using H (fun h => sineNormFactor m h⁻¹) (tendsto_sineNormFactor m)

/-- The normalized error in the cosine mode. -/
private theorem cosine_error_isBigO (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => normalizedAngular false m p.1 p.2 *
      Real.sqrt (cosineNormFactor m p.1⁻¹) - quadraticWave m p.1⁻¹ p.2)
        =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  have H := (normalizedAngular_sub_quadratic_isBigO false m R).mul
    ((sqrt_normFactor_isBigO false m).comp_tendsto tendsto_fst)
  refine H.congr' ?_ (Filter.Eventually.of_forall fun _ => mul_one _)
  have hp := (tendsto_cosineNormFactor m).eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [tendsto_fst.eventually hp] with p hp
  have hs : Real.sqrt (cosineNormFactor m p.1⁻¹) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  simp only [Bool.false_eq_true, ite_false, Function.comp_apply]
  field_simp [hs]

/-- The normalized error in the sine mode after dividing out its sine factor. -/
private theorem sine_error_isBigO (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => normalizedAngular true m p.1 p.2 * Real.sqrt (sineNormFactor m p.1⁻¹) /
      Real.sin (Sips.argument p.1 p.2) - sineQuadraticWave m p.1⁻¹ p.2)
        =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (Icc (-R) R)
  let g (p : ℝ × ℝ) := Real.sin (Sips.argument p.1 p.2)
  let f (p : ℝ × ℝ) := normalizedAngular true m p.1 p.2 * Real.sqrt (sineNormFactor m p.1⁻¹)
  let qₛ (p : ℝ × ℝ) := sineQuadraticWave m p.1⁻¹ p.2
  let q (p : ℝ × ℝ) := quadraticWave m p.1⁻¹ p.2
  let r (p : ℝ × ℝ) := Real.sqrt (sineNormFactor m p.1⁻¹ / cosineNormFactor m p.1⁻¹)
  have h₁ : (fun p => f p - r p * q p) =O[l] (fun p => p.1⁻¹ ^ 3) := by
    have H := (normalizedAngular_sub_quadratic_isBigO true m R).mul
      ((sqrt_normFactor_isBigO true m).comp_tendsto tendsto_fst)
    refine H.congr' ?_ (Filter.Eventually.of_forall fun _ => mul_one _)
    have hp := (tendsto_sineNormFactor m).eventually (eventually_ge_nhds zero_lt_one)
    filter_upwards [tendsto_fst.eventually hp] with p hp
    simp only [f, q, r, ite_true, Function.comp_apply]
    rw [Real.sqrt_div (show 0 ≤ sineNormFactor m p.1⁻¹ from hp)]
    simp only [div_eq_mul_inv]
    ring1
  have h₂ : (fun p => g p * qₛ p - r p * q p) =O[l] (fun p => p.1⁻¹ ^ 3) :=
    sineQuadraticWave_relation_isBigO m R
  have hS : (fun p => (g p)⁻¹) =O[l] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_sin_angularArgument_lb R] with p hp
    have hp' : 0 < g p := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp'.le), norm_one, mul_one]
    have H := (inv_le_inv₀ hp' (by norm_num : (0 : ℝ) < 1 / 2)).mpr hp
    norm_num at H
    exact H
  have H := ((h₁.sub h₂).mul hS)
  refine H.congr' ?_ (Filter.Eventually.of_forall fun _ => mul_one _)
  filter_upwards [eventually_sin_angularArgument_lb R] with p hp
  have hp' : g p ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hp)
  change ((f p - r p * q p) - (g p * qₛ p - r p * q p)) * (g p)⁻¹ = f p / g p - qₛ p
  field_simp [hp']
  ring1

/-- The Sips profile agrees with the unnormalized Hermite mode. -/
private theorem sipsProfile_eq_profile (m : ℕ) (y : ℝ) :
    Sips.profile m y = profile m y := by
  rw [Sips.profile, profile_of_nonneg (Int.natCast_nonneg m), Int.toNat_natCast]
  rw [show -(y ^ 2 / 4) = -y ^ 2 / 4 by ring1]
  exact mul_comm _ _

/-- The common part of the two Sips profile expansions. -/
private def commonProfile (m : ℕ) (h y : ℝ) : ℝ :=
  let D k := Sips.profile k y
  D m - (D (m + 4) - 24 * (m.choose 4 : ℝ) * D (m - 4)) / (2 ^ 6 * h) +
    (D (m + 8) - 2 ^ 5 * (m + 2 : ℝ) * D (m + 4) +
      24 * 2 ^ 5 * ((m : ℝ) - 1) * (m.choose 4 : ℝ) * D (m - 4) +
      (Nat.factorial 8 : ℝ) * (m.choose 8 : ℝ) * D (m - 8)) / (2 ^ 13 * h ^ 2)

/-- The terms which enter Sips' two expansions with opposite signs. -/
private def oppositeProfile (m : ℕ) (h y : ℝ) : ℝ :=
  let D k := Sips.profile k y
  (-D (m + 2) - (m : ℝ) * (m - 1) * D (m - 2)) / (2 ^ 4 * h) +
    (D (m + 6) + ((m : ℝ) ^ 2 - 25 * m - 36) * D (m + 2) -
      (m : ℝ) * (m - 1) * ((m : ℝ) ^ 2 + 27 * m - 10) * D (m - 2) -
      (Nat.factorial 6 : ℝ) * (m.choose 6 : ℝ) * D (m - 6)) / (2 ^ 10 * h ^ 2)

/-- A lower shift times its descending coefficient agrees at natural indices. -/
private theorem lowerProfile_formula (m r : ℕ) (y : ℝ) :
    falling m r * profile ((m : ℤ) - r) y =
      (r.factorial : ℝ) * (m.choose r : ℝ) * Sips.profile (m - r) y := by
  rw [falling_mul_profile, sipsProfile_eq_profile, falling_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- The common angular quasimode gives the displayed cosine terms. -/
private theorem quadraticWave_canonical (m : ℕ) (h y : ℝ) :
    quadraticWave m h⁻¹ y = commonProfile m h y + oppositeProfile m h y := by
  simp only [quadraticWave, add_apply, smul_apply, smul_eq_mul]
  rw [waveCoefficient_zero]
  simp only [commonProfile, oppositeProfile, add_apply, smul_apply, smul_eq_mul,
    sipsProfile_eq_profile, profileSchwartz_apply, waveCoefficient,
    modeVector_one, modeVector_two, firstModeVector, secondModeVector, map_add, wave_single,
    Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, mul_inv, inv_pow]
  have h₂ := falling_mul_profile m 2 y
  have h₄ := lowerProfile_formula m 4 y
  have h₆ := lowerProfile_formula m 6 y
  have h₈ := lowerProfile_formula m 8 y
  simp only [sipsProfile_eq_profile, falling_two, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_ofNat, sub_eq_add_neg] at h₂ h₄ h₆ h₈
  simp only [falling_two, sub_eq_add_neg]
  linear_combination
    (-h⁻¹ / 16 - h⁻¹ ^ 2 * ((m : ℝ) ^ 2 + 27 * m - 10) / 1024) * h₂ +
    (h⁻¹ / 64 + h⁻¹ ^ 2 * ((m : ℝ) - 1) / 256) * h₄ -
    h⁻¹ ^ 2 / 1024 * h₆ + h⁻¹ ^ 2 / 8192 * h₈

/-- The reflected quasimode gives the displayed sine terms. -/
private theorem sineQuadraticWave_canonical (m : ℕ) (h y : ℝ) :
    sineQuadraticWave m h⁻¹ y = commonProfile m h y - oppositeProfile m h y := by
  simp only [sineQuadraticWave, commonProfile, oppositeProfile, add_apply, smul_apply, smul_eq_mul,
    sipsProfile_eq_profile, waveCoefficient_zero, profileSchwartz_apply,
    reflectedWaveCoefficient, modeVector_one, modeVector_two, firstModeVector, secondModeVector,
    map_add, reflection_single, wave_single, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv,
    mul_inv, inv_pow]
  have h₂ := falling_mul_profile m 2 y
  have h₄ := lowerProfile_formula m 4 y
  have h₆ := lowerProfile_formula m 6 y
  have h₈ := lowerProfile_formula m 8 y
  simp only [sipsProfile_eq_profile, falling_two, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_ofNat, sub_eq_add_neg] at h₂ h₄ h₆ h₈
  norm_num [reflectedOffset]
  simp only [falling_two, sub_eq_add_neg]
  linear_combination
    (h⁻¹ / 16 + h⁻¹ ^ 2 * ((m : ℝ) ^ 2 + 27 * m - 10) / 1024) * h₂ +
    (h⁻¹ / 64 + h⁻¹ ^ 2 * ((m : ℝ) - 1) / 256) * h₄ +
    h⁻¹ ^ 2 / 1024 * h₆ + h⁻¹ ^ 2 / 8192 * h₈

/-- The cosine norm polynomial in the original positive parameter. -/
private theorem cosineNormFactor_inv (m : ℕ) (h : ℝ) :
    cosineNormFactor m h⁻¹ = 1 + (2 * m + 1 : ℝ) / (8 * h) +
      ((m : ℝ) ^ 4 + 2 * m ^ 3 + 263 * m ^ 2 + 262 * m + 108) / (2048 * h ^ 2) := by
  unfold cosineNormFactor
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring1

/-- The sine norm polynomial in the original positive parameter. -/
private theorem sineNormFactor_inv (m : ℕ) (h : ℝ) :
    sineNormFactor m h⁻¹ = 1 - (2 * m + 1 : ℝ) / (8 * h) +
      ((m : ℝ) ^ 4 + 2 * m ^ 3 - 121 * m ^ 2 - 122 * m - 84) / (2048 * h ^ 2) := by
  unfold sineNormFactor
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring1

/-- The normalization factors in Sips' cosine and sine expansions. -/
private def cosineScale (m : ℕ) (h : ℝ) : ℝ :=
  Sips.scale m h * (cosineNormFactor m h⁻¹) ^ (-(1 / 2 : ℝ))

/-- The corrected normalization scale of the sine mode. -/
private def sineScale (m : ℕ) (h : ℝ) : ℝ :=
  Sips.scale m h * (sineNormFactor m h⁻¹) ^ (-(1 / 2 : ℝ))

/-- The bounded-coordinate expansion errors in the two angular Mathieu modes. -/
private theorem exists_errors (m : ℕ) (R : ℝ) :
    ∃ ε₁ ε₂ : ℝ × ℝ → ℂ, ε₁ =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) ∧
      ε₂ =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) ∧
      ∀ᶠ p in atTop ×ˢ 𝓟 (Icc (-R) R),
        mathieuCe m (Sips.argument p.1 p.2) (p.1 ^ 2) =
          cosineScale m p.1 * ((commonProfile m p.1 p.2 + oppositeProfile m p.1 p.2 : ℝ) + ε₁ p) ∧
        mathieuSe (m + 1) (Sips.argument p.1 p.2) (p.1 ^ 2) / Real.sin (Sips.argument p.1 p.2) =
          sineScale m p.1 * ((commonProfile m p.1 p.2 - oppositeProfile m p.1 p.2 : ℝ) + ε₂ p) := by
  let e₁ (p : ℝ × ℝ) : ℝ := normalizedAngular false m p.1 p.2 *
    Real.sqrt (cosineNormFactor m p.1⁻¹) - quadraticWave m p.1⁻¹ p.2
  let e₂ (p : ℝ × ℝ) : ℝ := normalizedAngular true m p.1 p.2 *
    Real.sqrt (sineNormFactor m p.1⁻¹) / Real.sin (Sips.argument p.1 p.2) -
    sineQuadraticWave m p.1⁻¹ p.2
  obtain ⟨C₁, -, h₁⟩ := (cosine_error_isBigO m R).exists_pos
  obtain ⟨C₂, -, h₂⟩ := (sine_error_isBigO m R).exists_pos
  refine ⟨fun p => (e₁ p : ℂ), fun p => (e₂ p : ℂ), IsBigO.of_bound C₁ ?_,
    IsBigO.of_bound C₂ ?_, ?_⟩
  · simpa only [Complex.norm_real, e₁] using h₁.bound
  · simpa only [Complex.norm_real, e₂] using h₂.bound
  have hp₁ := (tendsto_cosineNormFactor m).eventually (eventually_gt_nhds zero_lt_one)
  have hp₂ := (tendsto_sineNormFactor m).eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_fst.eventually hp₁, tendsto_fst.eventually hp₂,
    eventually_sin_angularArgument_lb R] with p hh hp₁ hp₂ hSin
  let x := Sips.argument p.1 p.2
  have hScale : Sips.scale m p.1 ≠ 0 := by unfold Sips.scale; positivity
  have hS₁ : Real.sqrt (cosineNormFactor m p.1⁻¹) ≠ 0 := (Real.sqrt_pos.mpr hp₁).ne'
  have hS₂ : Real.sqrt (sineNormFactor m p.1⁻¹) ≠ 0 := (Real.sqrt_pos.mpr hp₂).ne'
  have hSine : Real.sin x ≠ 0 := by change Real.sin (Sips.argument _ _) ≠ 0; linarith
  have hc : ((angularMode false m p.1 x : ℝ) : ℂ) = mathieuCe m x (p.1 ^ 2) :=
    (mode_data false m (p.1 ^ 2)).1 x
  have hs : ((angularMode true m p.1 x : ℝ) : ℂ) = mathieuSe (m + 1) x (p.1 ^ 2) :=
    (mode_data true m (p.1 ^ 2)).1 x
  constructor
  · have H : angularMode false m p.1 x =
        cosineScale m p.1 * (commonProfile m p.1 p.2 + oppositeProfile m p.1 p.2 + e₁ p) := by
      simp only [cosineScale, e₁, Real.rpow_neg hp₁.le, ← Real.sqrt_eq_rpow,
        quadraticWave_canonical, normalizedAngular]
      dsimp only [x]
      field_simp [hScale, hS₁]
      ring1
    rw [← hc]
    exact_mod_cast H
  · have H : angularMode true m p.1 x / Real.sin x =
        sineScale m p.1 * (commonProfile m p.1 p.2 - oppositeProfile m p.1 p.2 + e₂ p) := by
      simp only [sineScale, e₂, Real.rpow_neg hp₂.le, ← Real.sqrt_eq_rpow,
        sineQuadraticWave_canonical, normalizedAngular]
      dsimp only [x]
      field_simp [hScale, hS₂, hSine]
      ring1
    rw [← hs]
    exact_mod_cast H

end DLMF.Mathieu.SipsComparison
