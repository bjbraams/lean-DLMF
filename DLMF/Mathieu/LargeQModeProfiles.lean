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
import DLMF.Mathieu.SipsData
import Mathlib.Tactic.IntervalCases

/-!
# Local Hermite profiles of the large-parameter Mathieu modes

The linear and Hermite coordinates identify the same bounded part of the well.
The leading profile is common to the cosine and sine modes. The sine
normalization reverses the signs on shifts congruent to two modulo four.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.SipsComparison

open OscillatorLimit OscillatorExpansion

/-- The linearly scaled angle corresponding to a fixed Hermite coordinate. -/
private def scaledArgument (h y : ℝ) : ℝ := 2 * Real.sqrt h * (π / 2 - Sips.argument h y)

/-- Returning from the linear coordinate recovers the Sips angle. -/
private theorem angle_scaledArgument {h : ℝ} (hh : 0 < h) (y : ℝ) :
    angle h (scaledArgument h y) = Sips.argument h y := by
  rw [angle, scaledArgument, mul_div_cancel_left₀ _ (by positivity : 0 < 2 * Real.sqrt h).ne']
  ring1

/-- The real angle is always within the symmetric scaled interval. -/
private theorem abs_scaledArgument_le_length {h : ℝ} (hh : 0 < h) (y : ℝ) :
    |scaledArgument h y| ≤ length h := by
  have H := Real.arccos_nonneg (y / (2 * Real.sqrt h))
  have J := Real.arccos_le_pi (y / (2 * Real.sqrt h))
  have hroot : 0 ≤ 2 * Real.sqrt h := by positivity
  rw [scaledArgument, length, abs_mul, abs_of_nonneg hroot]
  have h : |π / 2 - Sips.argument h y| ≤ π / 2 := by
    unfold Sips.argument
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_left h hroot).trans_eq (by ring1)

/-- The two coordinate changes invert each other on a half-well. -/
private theorem coordinate_scaledArgument {h y : ℝ} (hh : 0 < h)
    (hy : |y| ≤ 2 * Real.sqrt h) : coordinate h (scaledArgument h y) = y := by
  have hd : 0 < 2 * Real.sqrt h := by positivity
  have hy' := (abs_div y (2 * Real.sqrt h)).trans_le
    (by rw [abs_of_pos hd, div_le_iff₀ hd, one_mul]; exact hy)
  have hy₀ := abs_le.mp hy'
  rw [coordinate, scaledArgument, mul_div_cancel_left₀ _ hd.ne', Sips.argument,
    Real.sin_pi_div_two_sub, Real.cos_arccos hy₀.1 hy₀.2, mul_div_cancel₀ _ hd.ne']

/-- The scaled Hermite coordinate is odd. -/
private theorem coordinate_neg (h x : ℝ) : coordinate h (-x) = -coordinate h x := by
  simp [coordinate, neg_div, Real.sin_neg, mul_neg]

/-- A bounded Hermite coordinate gives a bounded scaled angle. -/
private theorem abs_scaledArgument_bound {h y : ℝ} (hh : 0 < h)
    (hy : |y| ≤ 2 * Real.sqrt h) : |scaledArgument h y| ≤ π / 2 * |y| := by
  let x := scaledArgument h y
  have hx : |x| ∈ Icc 0 (length h) := ⟨abs_nonneg _, abs_scaledArgument_le_length hh y⟩
  have H := coordinate_lower hh hx
  have hχ : coordinate h |x| = |y| := by
    rcases le_or_gt 0 x with hx' | hx'
    · have hY : 0 ≤ y := by
        rw [← coordinate_scaledArgument hh hy]
        exact (mul_nonneg (by positivity : 0 ≤ 2 / π) hx').trans (by rwa [abs_of_nonneg hx'] at H)
      rw [abs_of_nonneg hx', coordinate_scaledArgument hh hy, abs_of_nonneg hY]
    · have hY : y ≤ 0 := by
        have hK : 0 ≤ coordinate h |x| := (by positivity : 0 ≤ 2 / π * |x|).trans H
        rwa [abs_of_neg hx', coordinate_neg, coordinate_scaledArgument hh hy, neg_nonneg] at hK
      rw [abs_of_neg hx', coordinate_neg, coordinate_scaledArgument hh hy, abs_of_nonpos hY]
  rw [hχ] at H
  have h₀ := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ π / 2)
  rwa [show π / 2 * (2 / π * |x|) = |x| by field_simp [Real.pi_ne_zero]] at h₀

/-- Every Hermite correction has the same parity as the central mode. -/
private theorem waveCoefficient_neg (m k : ℕ) (x : ℝ) :
    waveCoefficient m k (-x) = (-1 : ℝ) ^ m * waveCoefficient m k x := by
  rw [waveCoefficient, wave_apply, wave_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hN := modeVector_nonneg m k i hi
  have hp : i % 2 = 0 := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (modeCoefficient_eq_zero_of_odd m k hn)
  have hEq : (-1 : ℝ) ^ ((m : ℤ) + i).toNat = (-1 : ℝ) ^ m := by
    by_cases hm : Even m
    · have H : Even ((m : ℤ) + i).toNat := by rw [Nat.even_iff] at hm ⊢; omega
      rw [H.neg_one_pow, hm.neg_one_pow]
    · have H : Odd ((m : ℤ) + i).toNat := by
        rw [Nat.not_even_iff_odd.symm, Nat.even_iff] at ⊢
        rw [Nat.even_iff] at hm
        omega
      rw [H.neg_one_pow, (Nat.not_even_iff_odd.mp hm).neg_one_pow]
  rw [profile_neg_of_nonneg hN, hEq]
  ring1

/-- The quasimode has the parity of the central Hermite mode. -/
private theorem approximateWave_neg (m : ℕ) (h x : ℝ) :
    approximateWave m h (-x) = (-1 : ℝ) ^ m * approximateWave m h x := by
  simp only [approximateWave, coordinate_neg, waveApproximation, sum_apply, smul_apply, smul_eq_mul,
    waveCoefficient_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring1

/-- The exact wave has the parity of the central Hermite mode. -/
private theorem exactWave_neg (sine : Bool) (m : ℕ) (h x : ℝ) :
    exactWave sine m h (-x) = (-1 : ℝ) ^ m * exactWave sine m h x := by
  have he (y : ℝ) : potential (inverseRadius h) (-y) = potential (inverseRadius h) y := by
    simp only [potential, neg_sq, mul_neg, neg_div, Real.sinc_neg]
  have H := (basicSolution_neg_of_even (continuous_potential' (inverseRadius h)) he
    (leftDirichlet m) (energy sine m h) x).1
  by_cases hm : Even m
  · simpa [exactWave, parameter, basic, leftDirichlet, hm, paritySign, hm.neg_one_pow] using H
  · simpa [exactWave, parameter, basic, leftDirichlet, hm, paritySign,
      (Nat.not_even_iff_odd.mp hm).neg_one_pow] using H

/-- The absolute difference is even. -/
private theorem abs_difference_abs (sine : Bool) (m : ℕ) (h x : ℝ) :
    |difference sine m h (|x|)| = |difference sine m h x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, difference, exactWave_neg, approximateWave_neg,
      show amplitude m h * ((-1 : ℝ) ^ m * exactWave sine m h x) =
        (-1 : ℝ) ^ m * (amplitude m h * exactWave sine m h x) by ring1,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rfl

/-- Uniform local comparison in the Hermite coordinate. -/
private theorem difference_scaledArgument_isBigO (sine : Bool) (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => difference sine m p.1 (scaledArgument p.1 p.2))
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 7) := by
  let L : ℝ := π / 2 * max R 0
  obtain ⟨C, -, hLocal⟩ := difference_compact_bound sine m L
  have hRadius := (Real.tendsto_sqrt_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop R
  refine IsBigO.of_bound C ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_fst.eventually hLocal, tendsto_fst.eventually hRadius,
    tendsto_snd.eventually (show Icc (-R) R ∈ 𝓟 (Icc (-R) R) from mem_principal_self _)]
      with p hh hLoc hRad hp
  have hx : |p.2| ≤ R := abs_le.mpr hp
  have hX : |scaledArgument p.1 p.2| ≤ L :=
    (abs_scaledArgument_bound hh (hx.trans hRad)).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_max_left R 0)) (by positivity))
  have H := hLoc _ ⟨abs_nonneg _, hX⟩
  rw [Prod.norm_def] at H
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ p.1⁻¹ ^ 7 by positivity),
    ← abs_difference_abs]
  have hMax : ‖difference sine m p.1 (|scaledArgument p.1 p.2|)‖ ≤ C * p.1⁻¹ ^ 7 :=
    (le_max_left _ _).trans H
  simpa only [Real.norm_eq_abs] using hMax

/-- The degree-two truncation of the Hermite wave. -/
private def quadraticWave (m : ℕ) (t : ℝ) : 𝓢(ℝ, ℝ) :=
  waveCoefficient m 0 + t • waveCoefficient m 1 + t ^ 2 • waveCoefficient m 2

/-- The omitted Hermite terms give a uniform cubic error. -/
private theorem waveApproximation_sub_quadratic_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : ℝ,
      |waveApproximation m t y - quadraticWave m t y| ≤ C * t ^ 3 := by
  obtain ⟨C, hC, HC⟩ := schwartzPartialSum_weighted 0 4 (fun k => waveCoefficient m (3 + k))
  refine ⟨C, hC, ?_⟩
  intro t ht ht₁ y
  let w (k : ℕ) := t ^ k * waveCoefficient m k y
  have h := HC t (by rwa [abs_of_nonneg ht]) y
  have hQ : waveApproximation m t y - quadraticWave m t y =
      t ^ 3 * ∑ k ∈ Finset.range 4, t ^ k * waveCoefficient m (3 + k) y := by
    simp only [waveApproximation, quadraticWave, sum_apply, smul_apply, add_apply, smul_eq_mul]
    change (∑ k ∈ Finset.range (3 + 4), w k) - _ = _
    rw [Finset.sum_range_add, Finset.mul_sum]
    simp only [w, pow_add, mul_assoc]
    simp [Finset.sum_range_succ, ← add_assoc]
    ring1
  rw [hQ, abs_mul, abs_pow, abs_of_nonneg ht]
  simp only [pow_zero, one_add_one_eq_two, sum_apply, smul_apply, smul_eq_mul] at h
  have h' := (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans h
  exact (mul_le_mul_of_nonneg_left h' (pow_nonneg ht _)).trans_eq (mul_comm _ _)

/-- The matched wave differs from the quadratic Hermite profile uniformly at bounded coordinate. -/
private theorem matched_sub_quadratic_isBigO (sine : Bool) (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => amplitude m p.1 * exactWave sine m p.1 (scaledArgument p.1 p.2) -
      quadraticWave m p.1⁻¹ p.2) =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  obtain ⟨C, -, HC⟩ := waveApproximation_sub_quadratic_bound m
  have h₂ : (fun p : ℝ × ℝ => waveApproximation m p.1⁻¹ p.2 - quadraticWave m p.1⁻¹ p.2)
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ))] with p hp
    have hh := zero_lt_one.trans_le hp
    simpa only [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ p.1⁻¹ ^ 3 by positivity)]
      using HC p.1⁻¹ (inv_nonneg.mpr hh.le) (inv_le_one_of_one_le₀ hp) p.2
  have hP : (fun p : ℝ × ℝ => p.1⁻¹ ^ 7) =O[atTop ×ˢ 𝓟 (Icc (-R) R)]
      (fun p => p.1⁻¹ ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ))] with p hp
    have hh := zero_lt_one.trans_le hp
    simp only [one_mul, Real.norm_of_nonneg (show 0 ≤ p.1⁻¹ ^ 3 by positivity),
      Real.norm_of_nonneg (show 0 ≤ p.1⁻¹ ^ 7 by positivity)]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr hh.le) (inv_le_one_of_one_le₀ hp) (by decide)
  have h₁ := (difference_scaledArgument_isBigO sine m R).trans hP
  refine (h₁.add h₂).congr' ?_ (EventuallyEq.rfl)
  have hRadius := (Real.tendsto_sqrt_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop R
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_fst.eventually hRadius,
    tendsto_snd.eventually (show Icc (-R) R ∈ 𝓟 (Icc (-R) R) from mem_principal_self _)]
      with p hh hRad hR
  simp only [difference, approximateWave, coordinate_scaledArgument hh ((abs_le.mpr hR).trans hRad)]
  ring1

/-- Uniform boundedness of the quadratic Hermite profile as a function of its coordinate. -/
private theorem quadraticWave_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : ℝ, |quadraticWave m t y| ≤ C := by
  obtain ⟨C, hC, HC⟩ := schwartzPartialSum_weighted 0 3 (waveCoefficient m)
  refine ⟨C, hC, fun t ht ht₁ y => ?_⟩
  have H := HC t (by rwa [abs_of_nonneg ht]) y
  have hEq : (∑ k ∈ Finset.range 3, t ^ k • waveCoefficient m k) = quadraticWave m t := by
    simp [Finset.sum_range_succ, quadraticWave, add_assoc]
  rw [hEq, pow_zero] at H
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 1 + 1)).trans H

/-- The angular mode divided by its common leading scale, expressed at the Hermite coordinate. -/
private def normalizedAngular (sine : Bool) (m : ℕ) (h y : ℝ) : ℝ :=
  angularMode sine m h (Sips.argument h y) / Sips.scale m h

/-- The exact inverse-square-root normalization tends to one. -/
private theorem inverseRelativeNorm_atTop (sine : Bool) (m : ℕ) :
    Tendsto (fun h => (Real.sqrt (relativeNormSq sine m h))⁻¹) atTop (𝓝 1) := by
  have H : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) 1 :=
    (Real.continuous_sqrt.continuousAt).inv₀ (by norm_num)
  simpa [Function.comp_def] using H.tendsto.comp (tendsto_relativeNormSq sine m)

/-- Both angular modes are approximated by the same normalized Hermite profile,
uniformly on a bounded interval of its argument. -/
private theorem normalizedAngular_sub_quadratic_isBigO (sine : Bool) (m : ℕ) (R : ℝ) :
    (fun p : ℝ × ℝ => normalizedAngular sine m p.1 p.2 -
      (Real.sqrt (cosineNormFactor m p.1⁻¹))⁻¹ * quadraticWave m p.1⁻¹ p.2)
      =O[atTop ×ˢ 𝓟 (Icc (-R) R)] (fun p => p.1⁻¹ ^ 3) := by
  let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (Icc (-R) R)
  let a (p : ℝ × ℝ) := (Real.sqrt (relativeNormSq sine m p.1))⁻¹
  let b (p : ℝ × ℝ) := (Real.sqrt (cosineNormFactor m p.1⁻¹))⁻¹
  let W (p : ℝ × ℝ) := amplitude m p.1 * exactWave sine m p.1 (scaledArgument p.1 p.2)
  let q (p : ℝ × ℝ) := quadraticWave m p.1⁻¹ p.2
  let t (p : ℝ × ℝ) := p.1⁻¹ ^ 3
  have hA : a =O[l] (fun _ => (1 : ℝ)) :=
    (isBigO_const_of_tendsto (inverseRelativeNorm_atTop sine m)
      (one_ne_zero : (1 : ℝ) ≠ 0)).comp_tendsto tendsto_fst
  obtain ⟨C, -, HC⟩ := quadraticWave_bound m
  have hQ : q =O[l] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ))] with p hp
    have hh := zero_lt_one.trans_le hp
    simpa [Real.norm_eq_abs, q] using HC p.1⁻¹ (inv_nonneg.mpr hh.le) (inv_le_one_of_one_le₀ hp) p.2
  have h₁ : (fun p => a p * (W p - q p)) =O[l] t := by
    simpa [t] using hA.mul (matched_sub_quadratic_isBigO sine m R)
  have h₂ : (fun p => (a p - b p) * q p) =O[l] t := by
    simpa [a, b, t] using ((inverseNorm_sub_isBigO sine m).comp_tendsto tendsto_fst).mul hQ
  refine (h₁.add h₂).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [tendsto_fst.eventually (eventually_scaledAngularMode_div_leadingScale sine m),
    tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with p hh hp
  have he := hh (scaledArgument p.1 p.2)
  rw [scaledAngularMode, angle_scaledArgument hp] at he
  rw [show normalizedAngular sine m p.1 p.2 = a p * W p from he]
  ring1

/-- Pointwise leading asymptotic profile of both integer-order angular Mathieu modes. -/
private theorem tendsto_normalizedAngular (sine : Bool) (m : ℕ) {R y : ℝ}
    (hy : y ∈ Icc (-R) R) :
    Tendsto (fun h => normalizedAngular sine m h y) atTop (𝓝 (profile m y)) := by
  have hk : Tendsto (fun h : ℝ => (h, y)) atTop (atTop ×ˢ 𝓟 (Icc (-R) R)) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => hy))
  have he := ((normalizedAngular_sub_quadratic_isBigO sine m R).comp_tendsto hk).trans_tendsto
    (by simpa [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3)
  have hQ : Tendsto (fun h : ℝ => quadraticWave m h⁻¹ y) atTop (𝓝 (profile m y)) := by
    have hI : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h := ((tendsto_const_nhds (x := waveCoefficient m 0 y)).add
      (hI.mul_const (waveCoefficient m 1 y))).add
      ((hI.pow 2).mul_const (waveCoefficient m 2 y))
    simpa [quadraticWave, smul_eq_mul] using h
  have H := he.add ((cosineNormFactor_atTop m).mul hQ)
  simpa [Function.comp_def, zero_add, one_mul, sub_add_cancel] using H

/-- Reversal of the sign on shifts congruent to two modulo four. -/
private def reflectedOffset (s : ℤ) : ℝ := if s % 4 = 0 then 1 else -1

/-- The linear sign reversal on the Hermite coefficients. -/
private def reflection : (ℤ →₀ ℝ) →ₗ[ℝ] (ℤ →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.single i (reflectedOffset i))

/-- The sign reversal acts pointwise on the Hermite coefficients. -/
@[simp] private theorem reflection_apply (v : ℤ →₀ ℝ) (s : ℤ) :
    reflection v s = reflectedOffset s * v s := by
  simp only [reflection, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  simpa only [add_zero, sub_zero, mul_comm] using sum_mul_single_apply v reflectedOffset 0 s

/-- A shifted singleton receives its corresponding sign. -/
@[simp] private theorem reflection_single (s : ℤ) (a : ℝ) :
    reflection (Finsupp.single s a) = Finsupp.single s (reflectedOffset s * a) := by
  ext i
  simp only [reflection_apply, Finsupp.single_apply]
  by_cases h : s = i <;> simp [h]

/-- The coefficient column for multiplication by the squared coordinate. -/
private def squareModeColumn (m : ℕ) (s : ℤ) : ℤ →₀ ℝ :=
  let n := (m : ℝ) + s
  Finsupp.single (s + 2) 1 + Finsupp.single s (2 * n + 1) +
    Finsupp.single (s + (-2)) (n * (n - 1))

/-- The Hermite representation of multiplication by the squared coordinate. -/
private def squareModeOperator (m : ℕ) : (ℤ →₀ ℝ) →ₗ[ℝ] (ℤ →₀ ℝ) :=
  Finsupp.linearCombination ℝ (squareModeColumn m)

/-- The three diagonals of the squared-coordinate operator. -/
private theorem squareModeOperator_apply (m : ℕ) (v : ℤ →₀ ℝ) (s : ℤ) :
    squareModeOperator m v s = v (s - 2) + (2 * ((m : ℝ) + s) + 1) * v s +
      (((m : ℝ) + s) + 2) * (((m : ℝ) + s) + 1) * v (s + 2) := by
  simp only [squareModeOperator, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, squareModeColumn, Finsupp.add_apply,
    mul_add, Finset.sum_add_distrib]
  rw [sum_mul_single_apply v (fun _ => 1) 2 s]
  have h₀ := sum_mul_single_apply v (fun i => 2 * (m : ℝ) + 2 * (i : ℝ) + 1) 0 s
  simp only [add_zero, sub_zero] at h₀
  rw [h₀, sum_mul_single_apply v _ (-2) s, show s - (-2) = s + 2 by omega]
  push_cast
  ring1

/-- The coefficient operator represents multiplication by the squared coordinate. -/
private theorem wave_squareModeOperator (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ)
    (hv : ∀ i ∈ v.support, 0 ≤ (m : ℤ) + i) :
    wave m (squareModeOperator m v) x = x ^ 2 * wave m v x := by
  rw [squareModeOperator, Finsupp.linearCombination_apply, map_finsuppSum, wave_apply]
  simp only [Finsupp.sum, sum_apply, map_smul, squareModeColumn, map_add, wave_single,
    add_apply, smul_apply, smul_eq_mul, profileSchwartz_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have H := sq_mul_profile ((m : ℤ) + i) (hv i hi) x
  push_cast at H
  simp only [sub_eq_add_neg, add_assoc] at H ⊢
  linear_combination -(v i) * H

/-- The squared coordinate applied to the central Hermite mode. -/
private theorem squareModeOperator_zero (m : ℕ) :
    squareModeOperator m (modeVector m 0) =
      Finsupp.single 2 1 + Finsupp.single 0 (2 * (m : ℝ) + 1) +
        Finsupp.single (-2) (falling m 2) := by
  simp [squareModeOperator, squareModeColumn, falling_two]

/-- The squared central mode only uses nonnegative indices. -/
private theorem squareModeOperator_zero_support_nonneg (m : ℕ) (i : ℤ)
    (hi : i ∈ (squareModeOperator m (modeVector m 0)).support) : 0 ≤ (m : ℤ) + i := by
  by_contra hn
  have H := Finsupp.mem_support_iff.mp hi
  rw [squareModeOperator_zero] at H
  have h₂ : (2 : ℤ) ≠ i := by omega
  have h₀ : (0 : ℤ) ≠ i := by omega
  by_cases he : (-2 : ℤ) = i
  · have hm : m < 2 := by omega
    rw [falling_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hm] at H
    simp [h₂, h₀, he] at H
  · simp [h₂, h₀, he] at H

/-- The reflected first correction only uses nonnegative indices. -/
private theorem reflected_first_support_nonneg (m : ℕ) (i : ℤ)
    (hi : i ∈ (reflection (modeVector m 1)).support) : 0 ≤ (m : ℤ) + i := by
  apply modeVector_nonneg m 1 i
  rw [Finsupp.mem_support_iff, reflection_apply, mul_ne_zero_iff] at hi
  exact Finsupp.mem_support_iff.mpr hi.2

/-- The first relative correction in the normalization ratio. -/
private def linearNormCorrection (m : ℕ) : ℝ := (2 * (m : ℝ) + 1) / 8

/-- The second relative correction in the normalization ratio. -/
private def quadraticRootCorrection (m : ℕ) : ℝ := -(8 * (m : ℝ) ^ 2 + 8 * m + 5) / 128

/-- The first reflected-vector identity after inserting the sine factor. -/
private theorem sine_first_vector (m : ℕ) :
    reflection (modeVector m 1) - (1 / 8 : ℝ) • squareModeOperator m (modeVector m 0) =
      modeVector m 1 - (linearNormCorrection m) • modeVector m 0 := by
  rw [squareModeOperator_zero]
  ext s
  by_cases hs : s ∈ Finset.Icc (-4 : ℤ) 4
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    interval_cases s <;>
      simp [modeVector_one, firstModeVector, reflectedOffset,
        linearNormCorrection, falling, Finset.prod_range_succ] <;> ring1
  · rw [Finset.mem_Icc] at hs
    have H (i : ℤ) (hi : -4 ≤ i ∧ i ≤ 4) : i ≠ s := by omega
    simp [modeVector_one, firstModeVector,
      H 4 (by norm_num), H 2 (by norm_num), H 0 (by norm_num), H (-2) (by norm_num),
      H (-4) (by norm_num)]

/-- The second reflected-vector identity after inserting the sine factor. -/
private theorem sine_second_vector (m : ℕ) :
    reflection (modeVector m 2) - (1 / 8 : ℝ) • squareModeOperator m (reflection (modeVector m 1)) -
        (1 / 128 : ℝ) • squareModeOperator m (squareModeOperator m (modeVector m 0)) =
      modeVector m 2 - (linearNormCorrection m) • modeVector m 1 +
        quadraticRootCorrection m • modeVector m 0 := by
  ext s
  by_cases hs : s ∈ Finset.Icc (-8 : ℤ) 8
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    interval_cases s <;>
      simp [modeVector_one, modeVector_two, firstModeVector, secondModeVector, reflectedOffset,
        squareModeOperator_apply, linearNormCorrection, quadraticRootCorrection,
        falling, Finset.prod_range_succ] <;> ring1
  · rw [Finset.mem_Icc] at hs
    have h₀ (i : ℤ) (hi : -8 ≤ i ∧ i ≤ 8) : i ≠ s := by omega
    have hL (i : ℤ) (hi : -6 ≤ i ∧ i ≤ 6) : i ≠ s - 2 := by omega
    have hR (i : ℤ) (hi : -6 ≤ i ∧ i ≤ 6) : i ≠ s + 2 := by omega
    have hLL : (0 : ℤ) ≠ s - 2 - 2 := by omega
    have hRR : (0 : ℤ) ≠ s + 2 + 2 := by omega
    simp [modeVector_one, modeVector_two, firstModeVector, secondModeVector,
      squareModeOperator_apply, hLL, hRR,
      h₀ 8 (by norm_num), h₀ 6 (by norm_num), h₀ 4 (by norm_num), h₀ 2 (by norm_num),
      h₀ 0 (by norm_num), h₀ (-2) (by norm_num), h₀ (-4) (by norm_num),
      h₀ (-6) (by norm_num), h₀ (-8) (by norm_num),
      hL 4 (by norm_num), hL 2 (by norm_num), hL 0 (by norm_num),
      hL (-2) (by norm_num), hL (-4) (by norm_num),
      hR 4 (by norm_num), hR 2 (by norm_num), hR 0 (by norm_num),
      hR (-2) (by norm_num), hR (-4) (by norm_num)]

/-- The Hermite correction after reversing signs on alternating shifts. -/
private def reflectedWaveCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) :=
  wave m (reflection (modeVector m k))

/-- The first pointwise coefficient identity in the sine comparison. -/
private theorem sine_first_relation (m : ℕ) (y : ℝ) :
    reflectedWaveCoefficient m 1 y - y ^ 2 / 8 * waveCoefficient m 0 y =
      waveCoefficient m 1 y - linearNormCorrection m * waveCoefficient m 0 y := by
  have H := congrArg (fun v => wave m v y) (sine_first_vector m)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    wave_squareModeOperator m _ y (modeVector_nonneg m 0), reflectedWaveCoefficient,
    waveCoefficient] at H ⊢
  linear_combination H

/-- The second pointwise coefficient identity in the sine comparison. -/
private theorem sine_second_relation (m : ℕ) (y : ℝ) :
    reflectedWaveCoefficient m 2 y - y ^ 2 / 8 * reflectedWaveCoefficient m 1 y -
        y ^ 4 / 128 * waveCoefficient m 0 y =
      waveCoefficient m 2 y - linearNormCorrection m * waveCoefficient m 1 y +
        quadraticRootCorrection m * waveCoefficient m 0 y := by
  have H := congrArg (fun v => wave m v y) (sine_second_vector m)
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    wave_squareModeOperator m _ y (modeVector_nonneg m 0),
    wave_squareModeOperator m _ y (squareModeOperator_zero_support_nonneg m),
    wave_squareModeOperator m _ y (reflected_first_support_nonneg m), reflectedWaveCoefficient,
    waveCoefficient] at H ⊢
  linear_combination H

/-- The reflected quadratic Hermite profile for the sine mode. -/
private def sineQuadraticWave (m : ℕ) (t : ℝ) : 𝓢(ℝ, ℝ) :=
  waveCoefficient m 0 + t • reflectedWaveCoefficient m 1 + t ^ 2 • reflectedWaveCoefficient m 2

/-- The quadratic expansion of the ratio of square-root norm factors. -/
private def normalizationRatioPolynomial (m : ℕ) (t : ℝ) : ℝ :=
  1 - linearNormCorrection m * t + quadraticRootCorrection m * t ^ 2

/-- The polynomial sine-profile comparison has a cubic residual. -/
private theorem sine_wave_residual (m : ℕ) (t y : ℝ) :
    (1 - t * y ^ 2 / 8 - t ^ 2 * y ^ 4 / 128) * sineQuadraticWave m t y -
      normalizationRatioPolynomial m t * quadraticWave m t y =
    t ^ 3 * (linearNormCorrection m * waveCoefficient m 2 y -
      quadraticRootCorrection m * waveCoefficient m 1 y -
      y ^ 2 / 8 * reflectedWaveCoefficient m 2 y -
      y ^ 4 / 128 * reflectedWaveCoefficient m 1 y) -
    t ^ 4 * (quadraticRootCorrection m * waveCoefficient m 2 y +
      y ^ 4 / 128 * reflectedWaveCoefficient m 2 y) := by
  simp only [sineQuadraticWave, quadraticWave, normalizationRatioPolynomial,
    add_apply, smul_apply, smul_eq_mul]
  linear_combination t * sine_first_relation m y + t ^ 2 * sine_second_relation m y

end DLMF.Mathieu.SipsComparison
