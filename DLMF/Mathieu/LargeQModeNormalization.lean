/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.LargeQEigenvalues
import all DLMF.Mathieu.LargeQQuasimodes
import all DLMF.Mathieu.OscillatorLimit
import all DLMF.Mathieu.LargeQHermiteProfiles
import all DLMF.Mathieu.LargeQModeComparison
import DLMF.Mathieu.SipsData
import DLMFMathlib.Analysis.Distribution.SchwartzBounds
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Normalization of the large-parameter Mathieu modes

Changing to the Hermite coordinate on a fixed fraction of the interval
expands the inverse Jacobian. Schwartz decay controls the tails. The first
three squared-norm coefficients then follow from the half-line Hermite moments.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.SipsComparison

open OscillatorLimit OscillatorExpansion

/-- A fixed fraction of the interval on which the coordinate Jacobian is regular. -/
private def cutoff (h : ℝ) : ℝ := length h / 3

/-- The cutoff lies in the angular half-well. -/
private theorem cutoff_mem {h : ℝ} (hh : 0 < h) : cutoff h ∈ Icc 0 (length h) := by
  have H : 0 ≤ length h := by unfold length; positivity
  dsimp [cutoff]
  exact ⟨by positivity, by linarith⟩

/-- The cutoff corresponds to angle π/6 in the scaled coordinate. -/
private theorem cutoff_scaled {h : ℝ} (hh : 0 < h) :
    cutoff h / (2 * Real.sqrt h) = π / 6 := by
  dsimp [cutoff, length]
  field_simp [Real.sqrt_ne_zero'.mpr hh]
  ring1

/-- The Hermite coordinate at the cutoff is √h. -/
private theorem coordinate_cutoff {h : ℝ} (hh : 0 < h) : coordinate h (cutoff h) = Real.sqrt h := by
  rw [coordinate, cutoff_scaled hh, Real.sin_pi_div_six]
  ring1

/-- The Hermite coordinate is increasing on the Mathieu half-well. -/
private theorem coordinate_monoOn {h : ℝ} (hh : 0 < h) :
    MonotoneOn (coordinate h) (Icc 0 (length h)) := by
  have hs : 0 < 2 * Real.sqrt h := by positivity
  have hL : length h / (2 * Real.sqrt h) = π / 2 := by
    unfold length
    field_simp [hs.ne']
  have hm (x : ℝ) (hx : x ∈ Icc 0 (length h)) :
      x / (2 * Real.sqrt h) ∈ Icc (-(π / 2)) (π / 2) := by
    have hu := (div_le_div_iff_of_pos_right hs).mpr hx.2
    rw [hL] at hu
    exact ⟨(by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans (div_nonneg hx.1 hs.le), hu⟩
  intro x hx y hy hxy
  unfold coordinate
  exact mul_le_mul_of_nonneg_left (Real.strictMonoOn_sin.monotoneOn (hm x hx) (hm y hy)
    ((div_le_div_iff_of_pos_right hs).mpr hxy)) hs.le

/-- The square-root Jacobian is uniformly regular through the cutoff. -/
private theorem sqrt_coordinate_jacobian {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Icc 0 (cutoff h)) :
    Real.sqrt (1 - h⁻¹ * coordinate h x ^ 2 / 4) =
      Real.cos (x / (2 * Real.sqrt h)) ∧ 0 < Real.cos (x / (2 * Real.sqrt h)) := by
  have hs : 0 < 2 * Real.sqrt h := by positivity
  have ht := (div_le_div_iff_of_pos_right hs).mpr hx.2
  rw [cutoff_scaled hh] at ht
  have hpos : 0 < Real.cos (x / (2 * Real.sqrt h)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_nonneg hx.1 hs.le, Real.pi_pos],
      lt_of_le_of_lt ht (by linarith [Real.pi_pos])⟩
  rw [← coordinate_cos_sq hh, Real.sqrt_sq hpos.le]
  exact ⟨rfl, hpos⟩

/-- The inverse Jacobian in the Hermite coordinate, before expanding it. -/
private def jacobian (t y : ℝ) : ℝ := (Real.sqrt (1 - t * y ^ 2 / 4))⁻¹

/-- The first three powers of the inverse Jacobian. -/
private def jacobianPolynomial (t y : ℝ) : ℝ := 1 + t * y ^ 2 / 8 + 3 * t ^ 2 * y ^ 4 / 128

/-- An inverse-square-root remainder bound for the quadratic Taylor polynomial. -/
private theorem inv_sqrt_sub_quadratic_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 4) :
    |(Real.sqrt (1 - u))⁻¹ - (1 + u / 2 + 3 * u ^ 2 / 8)| ≤ 5 * u ^ 3 := by
  let r := Real.sqrt (1 - u)
  have hr₀ : 1 / 2 ≤ r := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr₁ : r ≤ 1 := by
    simpa [r] using Real.sqrt_le_sqrt (show 1 - u ≤ 1 by linarith)
  have hr : r ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hd : 1 - r ≤ u := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.mpr hr₁)]
  have hre : r⁻¹ - (1 + u / 2 + 3 * u ^ 2 / 8) =
      (1 - r) ^ 3 * (3 * r ^ 2 + 9 * r + 8) / (8 * r) := by
    rw [show u = 1 - r ^ 2 by linarith]
    field_simp [(by linarith : r ≠ 0)]
    ring1
  change |r⁻¹ - _| ≤ _
  rw [hre, abs_of_nonneg (by positivity)]
  have hFace : (3 * r ^ 2 + 9 * r + 8) / (8 * r) ≤ 5 := by
    apply (div_le_iff₀ (by linarith : 0 < 8 * r)).mpr
    have hSq : r ^ 2 ≤ 1 := by linarith [hr]
    nlinarith only [hSq, hr₀]
  rw [mul_div_assoc]
  calc
    (1 - r) ^ 3 * ((3 * r ^ 2 + 9 * r + 8) / (8 * r)) ≤ u ^ 3 * 5 :=
      mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hr₁) hd 3) hFace
        (by positivity) (by positivity)
    _ = _ := mul_comm _ _

/-- The cubic inverse-Jacobian error on the inner part of the interval. -/
private theorem jacobian_sub_bound {h y : ℝ} (hh : 0 < h) (hy : y ∈ Icc 0 (Real.sqrt h)) :
    |jacobian h⁻¹ y - jacobianPolynomial h⁻¹ y| ≤ h⁻¹ ^ 3 * y ^ 6 := by
  let u := h⁻¹ * y ^ 2 / 4
  have hp : u ≤ 1 / 4 := by
    have hu := pow_le_pow_left₀ hy.1 hy.2 2
    rw [Real.sq_sqrt hh.le] at hu
    dsimp [u]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    simpa [hh.ne'] using mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hh.le)
  have H := inv_sqrt_sub_quadratic_le (show 0 ≤ u by dsimp [u]; positivity) hp
  have hEq : jacobianPolynomial h⁻¹ y = 1 + u / 2 + 3 * u ^ 2 / 8 := by
    dsimp [jacobianPolynomial, u]
    ring1
  rw [jacobian, hEq]
  calc
    |(Real.sqrt (1 - u))⁻¹ - (1 + u / 2 + 3 * u ^ 2 / 8)| ≤ 5 * u ^ 3 := H
    _ = (5 / 64) * (h⁻¹ ^ 3 * y ^ 6) := by dsimp only [u]; ring1
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- Away from the far endpoint, substitution gives the weighted Hermite norm. -/
private theorem integral_approximateWave_sq_cutoff (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ x in (0 : ℝ)..cutoff h, approximateWave m h x ^ 2) =
      ∫ y in (0 : ℝ)..Real.sqrt h, waveApproximation m h⁻¹ y ^ 2 * jacobian h⁻¹ y := by
  let g (y : ℝ) := waveApproximation m h⁻¹ y ^ 2 * jacobian h⁻¹ y
  have hcut : 0 ≤ cutoff h := (cutoff_mem hh).1
  have hRange : coordinate h '' uIcc 0 (cutoff h) ⊆ Icc 0 (Real.sqrt h) := by
    rintro y ⟨x, hx, rfl⟩
    rw [uIcc_of_le hcut] at hx
    have hM := coordinate_monoOn hh
    have hx' : x ∈ Icc 0 (length h) := ⟨hx.1, hx.2.trans (cutoff_mem hh).2⟩
    rw [← coordinate_zero h, ← coordinate_cutoff hh]
    exact ⟨hM ⟨le_rfl, (cutoff_mem hh).1.trans (cutoff_mem hh).2⟩ hx' hx.1,
      hM hx' (cutoff_mem hh) hx.2⟩
  have hJac : ContinuousOn (jacobian h⁻¹) (Icc 0 (Real.sqrt h)) := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro y hy
      have hy' := pow_le_pow_left₀ hy.1 hy.2 2
      rw [Real.sq_sqrt hh.le] at hy'
      have hi := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hh.le)
      rw [inv_mul_cancel₀ hh.ne'] at hi
      exact Real.sqrt_ne_zero'.mpr (by linarith)
  have hg : ContinuousOn g (coordinate h '' uIcc 0 (cutoff h)) :=
    (((waveApproximation m h⁻¹).continuous.pow 2).continuousOn.mul hJac).mono hRange
  have H := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => coordinate_hasDerivAt hh x) (by fun_prop) hg
  rw [coordinate_zero, coordinate_cutoff hh] at H
  refine Eq.trans ?_ H
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hcut] at hx
  have hJ := sqrt_coordinate_jacobian hh hx
  simp only [approximateWave, g, Function.comp_apply, jacobian, hJ.1, mul_assoc,
    inv_mul_cancel₀ hJ.2.ne', mul_one]

/-- Squared Hermite quasimode with the quadratic inverse Jacobian. -/
private def weightedWaveSq (m : ℕ) (t y : ℝ) : ℝ :=
  waveApproximation m t y ^ 2 * jacobianPolynomial t y

/-- The weighted squared quasimode is integrable on the real line. -/
private theorem integrable_weightedWaveSq (m : ℕ) (t : ℝ) :
    Integrable (weightedWaveSq m t) := by
  let q := waveApproximation m t
  have H (r : ℕ) : Integrable (fun y : ℝ => y ^ r * q y * q y) :=
    SchwartzMap.integrable_pow_mul_mul r q q
  have H' := ((H 0).add ((H 2).const_mul (t / 8))).add ((H 4).const_mul (3 * t ^ 2 / 128))
  apply H'.congr
  exact ae_of_all _ fun x => by
    simp only [Pi.add_apply, weightedWaveSq, jacobianPolynomial, q]
    ring1

/-- Uniform weighted bounds for the polynomial family of Hermite waves. -/
private theorem waveApproximation_weighted (p m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ y : ℝ,
      (1 + |y| ^ p) * |waveApproximation m t y| ≤ C :=
  schwartzPartialSum_weighted p 7 (waveCoefficient m)

/-- The three-factor weighted bound used for the cubic Jacobian remainder. -/
private theorem waveApproximation_sq_weighted (r m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ y : ℝ,
      |y| ^ r * |waveApproximation m t y| ^ 2 ≤ C * (1 + y ^ 2)⁻¹ := by
  obtain ⟨C, hC, HC⟩ := waveApproximation_weighted r m
  obtain ⟨D, hD, HD⟩ := waveApproximation_weighted 2 m
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro t ht y
  let a := |waveApproximation m t y|
  have H := HC t ht y
  have H' := HD t ht y
  have h₀ : |y| ^ r * a ≤ C := by
    dsimp only [a]
    rw [add_mul, one_mul] at H
    linarith [abs_nonneg (waveApproximation m t y)]
  have h₁ : a ≤ D * (1 + y ^ 2)⁻¹ := by
    rw [sq_abs] at H'
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [a, mul_comm] using H')
  rw [pow_two, ← mul_assoc]
  exact (mul_le_mul h₀ h₁ (abs_nonneg _) hC.le).trans_eq (by ring1)

/-- The angular-coordinate tail beyond the cutoff is of order at most three. -/
private theorem approximateWave_tail_sq_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 1 ≤ h →
      |∫ x in cutoff h..length h, approximateWave m h x ^ 2| ≤ C * h⁻¹ ^ 3 := by
  obtain ⟨C, hC, H⟩ := waveApproximation_weighted 6 m
  obtain ⟨D, hD, HD⟩ := approximateWave_bound m
  let J := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
  refine ⟨C * D * J, mul_nonneg (by positivity) hJ, ?_⟩
  intro h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hInv : |h⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hh')]; exact inv_le_one_of_one_le₀ hh
  have hcut := cutoff_mem hh'
  have hBound (x : ℝ) (hx : x ∈ Icc (cutoff h) (length h)) :
      |approximateWave m h x ^ 2| ≤ C * D * h⁻¹ ^ 3 * (1 + x ^ 2)⁻¹ := by
    have hx' : x ∈ Icc 0 (length h) := ⟨hcut.1.trans hx.1, hx.2⟩
    let y := coordinate h x
    have hy : Real.sqrt h ≤ y := by
      rw [← coordinate_cutoff hh']
      exact coordinate_monoOn hh' hcut hx' hx.1
    have hy₀ : 0 ≤ y := (Real.sqrt_nonneg h).trans hy
    have hpow : h ^ 3 ≤ y ^ 6 := by
      simpa only [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul (Real.sqrt h),
        Real.sq_sqrt hh'.le] using pow_le_pow_left₀ (Real.sqrt_nonneg h) hy 6
    have hL := H h⁻¹ hInv y
    rw [abs_of_nonneg hy₀] at hL
    have hb : |approximateWave m h x| ≤ C * h⁻¹ ^ 3 := by
      have hPow' : h ^ 3 ≤ 1 + y ^ 6 := hpow.trans
        (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num))
      have hB := (mul_le_mul_of_nonneg_right hPow'
        (abs_nonneg (waveApproximation m h⁻¹ y))).trans hL
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa [approximateWave, y, mul_comm] using hB
    rw [abs_pow, pow_two]
    exact (mul_le_mul hb (HD hh x hx') (abs_nonneg _) (by positivity)).trans_eq (by ring1)
  have HB := intervalIntegral.norm_integral_le_mul_pi_of_norm_le_inv_one_add_sq
    (f := fun x => approximateWave m h x ^ 2) (C := C * D * h⁻¹ ^ 3) hcut.2 (by positivity)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hBound x hx)
  simpa only [Real.norm_eq_abs, J, integral_univ_inv_one_add_sq, mul_comm, mul_assoc,
    mul_left_comm] using HB

/-- A tenth-order Schwartz estimate supplies a cubic tail factor beyond the cutoff. -/
private theorem waveApproximation_weighted_tail_le (m : ℕ) {h y C : ℝ} (hh : 0 < h)
    (hy : Real.sqrt h ≤ y) (hy₁ : 1 ≤ y)
    (hH : (1 + y ^ 10) * |waveApproximation m h⁻¹ y| ≤ C) :
    (1 + y ^ 4) * |waveApproximation m h⁻¹ y| ≤ 2 * C * h⁻¹ ^ 3 := by
  have hysq : h ^ 3 ≤ y ^ 6 := by
    have H' := pow_le_pow_left₀ (Real.sqrt_nonneg h) hy 6
    simpa only [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul (Real.sqrt h),
      Real.sq_sqrt hh.le] using H'
  let q := |waveApproximation m h⁻¹ y|
  change (1 + y ^ 4) * q ≤ 2 * C * h⁻¹ ^ 3
  have hB : h ^ 3 * (1 + y ^ 4) ≤ 2 * (1 + y ^ 10) := by
    apply (mul_le_mul_of_nonneg_right hysq (by positivity)).trans
    have hPow := pow_le_pow_right₀ hy₁ (by decide : (6 : ℕ) ≤ 10)
    rw [mul_add, mul_one, ← pow_add]
    norm_num
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    ((1 + y ^ 4) * q) * h ^ 3 = (h ^ 3 * (1 + y ^ 4)) * q := by ring1
    _ ≤ (2 * (1 + y ^ 10)) * q := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    _ = 2 * ((1 + y ^ 10) * q) := by ring1
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left hH (by norm_num)

/-- The Hermite-coordinate tail of the weighted norm is of order at most three. -/
private theorem weightedWaveSq_tail_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 1 ≤ h →
      |∫ x in Ioi (Real.sqrt h), weightedWaveSq m h⁻¹ x| ≤ C * h⁻¹ ^ 3 := by
  obtain ⟨C, hC, H⟩ := waveApproximation_weighted 10 m
  obtain ⟨D, hD, HD⟩ := waveApproximation_weighted 2 m
  let J := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
  refine ⟨C * D * 4 * J, mul_nonneg (by positivity) hJ, ?_⟩
  intro h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hI : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
  have hI' : |h⁻¹| ≤ 1 := by rwa [abs_of_pos (inv_pos.mpr hh')]
  let K := C * D * 4 * h⁻¹ ^ 3
  have hBound (y : ℝ) (hy : y ∈ Ioi (Real.sqrt h)) :
      |weightedWaveSq m h⁻¹ y| ≤ K * (1 + y ^ 2)⁻¹ := by
    have hy₁ : 1 ≤ y := (show 1 ≤ Real.sqrt h by simpa using Real.sqrt_le_sqrt hh).trans
      (mem_Ioi.mp hy).le
    have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
    have hy₂ : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy₁ (by decide)
    have hJ : 0 ≤ jacobianPolynomial h⁻¹ y := by dsimp [jacobianPolynomial]; positivity
    have hJle : jacobianPolynomial h⁻¹ y ≤ 2 * (1 + y ^ 4) := by
      have t2 := pow_le_one₀ (inv_nonneg.mpr hh'.le) hI (n := 2)
      dsimp [jacobianPolynomial]
      nlinarith [mul_le_mul_of_nonneg_right hI (sq_nonneg y),
        mul_le_mul_of_nonneg_right t2 (show 0 ≤ y ^ 4 by positivity)]
    let q := |waveApproximation m h⁻¹ y|
    have hW := H h⁻¹ hI' y
    rw [abs_of_nonneg hy₀] at hW
    have hP : (1 + y ^ 4) * q ≤ 2 * C * h⁻¹ ^ 3 :=
      waveApproximation_weighted_tail_le m hh' hy.le hy₁ hW
    have hQ : q ≤ D * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa [q, sq_abs, mul_comm] using HD h⁻¹ hI' y
    rw [weightedWaveSq, abs_mul, abs_pow, abs_of_nonneg hJ, pow_two]
    calc
      q * q * jacobianPolynomial h⁻¹ y ≤ 2 * ((1 + y ^ 4) * q) * q := by
        have hq : 0 ≤ q := abs_nonneg _
        have H' := mul_le_mul_of_nonneg_left hJle (mul_nonneg hq hq)
        exact H'.trans_eq (by ring1)
      _ ≤ 2 * (2 * C * h⁻¹ ^ 3) * (D * (1 + y ^ 2)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hQ (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [K]; ring1
  have hfn : Integrable (fun y : ℝ => K * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have HE := MeasureTheory.norm_integral_le_of_norm_le (f := weightedWaveSq m h⁻¹)
    (μ := volume.restrict (Ioi (Real.sqrt h)))
    hfn.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun y hy => by simpa [Real.norm_eq_abs] using hBound y hy))
  simp only [Real.norm_eq_abs] at HE
  have hIS := setIntegral_le_integral hfn (ae_of_all _ fun y => by positivity)
    (s := Ioi (Real.sqrt h))
  exact HE.trans (hIS.trans_eq (by rw [integral_const_mul]; dsimp only [K, J]; ring1))

/-- The inverse Jacobian and its quadratic Taylor polynomial give close cutoff norms. -/
private theorem cutoffNormSq_sub_weighted_bound (m : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {h : ℝ}, 1 ≤ h →
      |(∫ y in (0 : ℝ)..Real.sqrt h, waveApproximation m h⁻¹ y ^ 2 * jacobian h⁻¹ y) -
        ∫ y in (0 : ℝ)..Real.sqrt h, weightedWaveSq m h⁻¹ y| ≤ E * h⁻¹ ^ 3 := by
  obtain ⟨E, hE, HE⟩ := waveApproximation_sq_weighted 6 m
  let J := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
  refine ⟨E * J, mul_nonneg hE.le hJ, ?_⟩
  intro h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hInv : |h⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hh')]; exact inv_le_one_of_one_le₀ hh
  let q := waveApproximation m h⁻¹
  let t := h⁻¹
  let f (y : ℝ) := q y ^ 2 * jacobian t y
  let w := weightedWaveSq m t
  have hF : IntervalIntegrable f volume 0 (Real.sqrt h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (Real.sqrt_nonneg h)
    have hJ : ContinuousOn (jacobian t) (Icc 0 (Real.sqrt h)) := by
      apply ContinuousOn.inv₀
      · fun_prop
      · intro y hy
        have hp := pow_le_pow_left₀ hy.1 hy.2 2
        rw [Real.sq_sqrt hh'.le] at hp
        have hb := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hh'.le)
        rw [inv_mul_cancel₀ hh'.ne'] at hb
        exact Real.sqrt_ne_zero'.mpr (by dsimp [t]; linarith)
    exact (q.continuous.pow 2).continuousOn.mul hJ
  have hWint : IntervalIntegrable w volume 0 (Real.sqrt h) :=
    (integrable_weightedWaveSq m t).intervalIntegrable
  have hInner := intervalIntegral.norm_integral_le_mul_pi_of_norm_le_inv_one_add_sq
    (f := fun y => f y - w y) (Real.sqrt_nonneg h) (show 0 ≤ E * h⁻¹ ^ 3 by positivity)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      have H := HE t hInv y
      rw [abs_of_nonneg hy.1] at H
      dsimp only [f, w, weightedWaveSq]
      rw [← mul_sub, abs_mul, abs_pow]
      have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ h⁻¹ ^ 3 by positivity)
      exact (mul_le_mul_of_nonneg_left (jacobian_sub_bound hh' hy) (by positivity)).trans
        (by simpa [q, t, mul_comm, mul_assoc, mul_left_comm] using H'))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hF hWint,
    ← integral_univ_inv_one_add_sq] at hInner

  exact hInner.trans_eq (by unfold J; ring1)

/-- The quasimode norm differs by order three from the positive-half-line
Hermite norm with the polynomial inverse Jacobian. -/
private theorem approximateNormSq_sub_weighted_isBigO (m : ℕ) :
    (fun h => approximateNormSq m h - ∫ y in Ioi (0 : ℝ), weightedWaveSq m h⁻¹ y)
      =O[atTop] (fun h : ℝ => h⁻¹ ^ 3) := by
  obtain ⟨C, -, HC⟩ := approximateWave_tail_sq_bound m
  obtain ⟨D, -, HD⟩ := weightedWaveSq_tail_bound m
  obtain ⟨E, _, HE⟩ := cutoffNormSq_sub_weighted_bound m
  refine IsBigO.of_bound (C + D + E) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  let q := waveApproximation m h⁻¹
  let t := h⁻¹
  let f (y : ℝ) := q y ^ 2 * jacobian t y
  let w := weightedWaveSq m t
  have hCtn : Continuous (approximateWave m h) := q.continuous.comp
    (continuous_iff_continuousAt.mpr fun x => (coordinate_hasDerivAt hh' x).continuousAt)
  have hc : ∫ x in (0 : ℝ)..length h, approximateWave m h x ^ 2 =
      (∫ y in (0 : ℝ)..Real.sqrt h, f y) +
      (∫ x in cutoff h..length h, approximateWave m h x ^ 2) := by
    have hI : IntervalIntegrable (fun x => approximateWave m h x ^ 2) volume 0 (cutoff h) :=
      (hCtn.pow 2).intervalIntegrable 0 (cutoff h)
    have hI' : IntervalIntegrable (fun x => approximateWave m h x ^ 2)
        volume (cutoff h) (length h) := (hCtn.pow 2).intervalIntegrable (cutoff h) (length h)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI hI',
      integral_approximateWave_sq_cutoff m hh']
  have hW : (∫ y in Ioi (0 : ℝ), w y) =
      (∫ y in (0 : ℝ)..Real.sqrt h, w y) + ∫ y in Ioi (Real.sqrt h), w y := by
    have H := intervalIntegral.integral_Ioi_sub_Ioi (integrable_weightedWaveSq m t).integrableOn
      (Real.sqrt_nonneg h)
    linarith
  have hInner := HE hh
  simp only [Real.norm_eq_abs, approximateNormSq, hc,
    abs_of_nonneg (show 0 ≤ h⁻¹ ^ 3 by positivity)]
  change |((∫ y in (0 : ℝ)..Real.sqrt h, f y) +
    ∫ x in cutoff h..length h, approximateWave m h x ^ 2) - ∫ y in Ioi (0 : ℝ), w y| ≤ _
  rw [hW]
  have hOuter := abs_sub (∫ x in cutoff h..length h, approximateWave m h x ^ 2)
    (∫ y in Ioi (Real.sqrt h), w y)
  have hFun : (∫ y in (0 : ℝ)..Real.sqrt h, f y) +
      (∫ x in cutoff h..length h, approximateWave m h x ^ 2) -
      ((∫ y in (0 : ℝ)..Real.sqrt h, w y) + ∫ y in Ioi (Real.sqrt h), w y) =
      ((∫ y in (0 : ℝ)..Real.sqrt h, f y) - ∫ y in (0 : ℝ)..Real.sqrt h, w y) +
      ((∫ x in cutoff h..length h, approximateWave m h x ^ 2) -
        ∫ y in Ioi (Real.sqrt h), w y) := by ring1
  rw [hFun]
  exact ((abs_add_le ..).trans (add_le_add hInner (hOuter.trans (add_le_add (HC hh)
    (HD hh))))).trans_eq (by ring1)

/-- The two correction terms in the cosine normalization. -/
private def cosineNormFactor (m : ℕ) (t : ℝ) : ℝ :=
  1 + (2 * (m : ℝ) + 1) / 8 * t +
    ((m : ℝ) ^ 4 + 2 * m ^ 3 + 263 * m ^ 2 + 262 * m + 108) / 2048 * t ^ 2

/-- The two correction terms in the sine normalization. -/
private def sineNormFactor (m : ℕ) (t : ℝ) : ℝ :=
  1 - (2 * (m : ℝ) + 1) / 8 * t +
    ((m : ℝ) ^ 4 + 2 * m ^ 3 - 121 * m ^ 2 - 122 * m - 84) / 2048 * t ^ 2

/-- The three coefficients of the polynomial inverse Jacobian. -/
private def jacobianWeightCoefficient (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 1 / 8
  | 2 => 3 / 128
  | _ => 0

/-- The three finite index ranges in the weighted squared norm. -/
private def normSupport : Finset (ℕ × ℕ × ℕ) :=
  Finset.range 7 ×ˢ (Finset.range 7 ×ˢ Finset.range 3)

/-- The inverse-parameter degree of a term in the norm expansion. -/
private def normDegree (a : ℕ × ℕ × ℕ) : ℕ := a.1 + a.2.1 + a.2.2

/-- The coefficient of one triple of indices in the squared norm. -/
private def normCoefficient (m : ℕ) (a : ℕ × ℕ × ℕ) : ℝ :=
  jacobianWeightCoefficient a.2.2 * ∫ x in Ioi (0 : ℝ),
    x ^ (2 * a.2.2) * waveCoefficient m a.1 x * waveCoefficient m a.2.1 x

/-- The integral of the weighted quasimode norm is a finite polynomial in the perturbation. -/
private theorem integral_weightedWaveSq_eq_sum (m : ℕ) (t : ℝ) :
    (∫ y in Ioi (0 : ℝ), weightedWaveSq m t y) =
      ∑ a ∈ normSupport, t ^ normDegree a * normCoefficient m a := by
  let w (a : ℕ × ℕ × ℕ) (y : ℝ) := t ^ normDegree a *
    (jacobianWeightCoefficient a.2.2 * (y ^ (2 * a.2.2) *
      waveCoefficient m a.1 y * waveCoefficient m a.2.1 y))
  have hJac (y : ℝ) : jacobianPolynomial t y =
      ∑ k ∈ Finset.range 3, t ^ k * (jacobianWeightCoefficient k * y ^ (2 * k)) := by
    simp [jacobianPolynomial, jacobianWeightCoefficient, Finset.sum_range_succ]
    ring1
  have he (y : ℝ) : weightedWaveSq m t y = ∑ a ∈ normSupport, w a y := by
    rw [weightedWaveSq, hJac, pow_two]
    simp only [waveApproximation, sum_apply, smul_apply, smul_eq_mul, normSupport,
      Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range 3) (t := Finset.range 7)]
    simp_rw [Finset.sum_comm (s := Finset.range 3) (t := Finset.range 7)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [w, normDegree, pow_add]
    ring1
  have hint (a : ℕ × ℕ × ℕ) : IntegrableOn (w a) (Ioi (0 : ℝ)) :=
    (((SchwartzMap.integrable_pow_mul_mul _ (waveCoefficient m _) (waveCoefficient m _)).const_mul
      (jacobianWeightCoefficient a.2.2)).const_mul (t ^ normDegree a)).integrableOn
  simp_rw [he, integral_finsetSum normSupport (fun a _ => hint a)]
  apply Finset.sum_congr rfl
  intro a _
  simp [w, normCoefficient, integral_const_mul]

/-- Interchanging two wave indices preserves the norm coefficient. -/
private theorem normCoefficient_swap (m i j k : ℕ) :
    normCoefficient m (i, j, k) = normCoefficient m (j, i, k) := by
  unfold normCoefficient
  congr 2
  funext x
  ring1

/-- The triples contributing to terms of degree at most two. -/
private def normSupportLow : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0),
    (0, 2, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (0, 0, 2)}

/-- The explicit low-degree triples exhaust the filtered support. -/
private theorem normSupport_filter :
    normSupport.filter (fun a => normDegree a < 3) = normSupportLow := by
  decide +kernel

/-- The constant, linear, and quadratic terms of the squared normalization. -/
private theorem normSupportLow_sum (m : ℕ) (t : ℝ) :
    (∑ a ∈ normSupportLow, t ^ normDegree a * normCoefficient m a) =
      hermiteMass m * cosineNormFactor m t := by
  have h₀ : normCoefficient m (0, 0, 0) = hermiteMass m := by
    simpa [normCoefficient, jacobianWeightCoefficient, pow_two] using integral_profile_sq m
  have h₁ (k : ℕ) (hk : k = 1 ∨ k = 2) : normCoefficient m (0, k, 0) = 0 := by
    simpa [normCoefficient, jacobianWeightCoefficient] using
      integral_profile_mul_waveCoefficient m k hk
  have h₂ : normCoefficient m (0, 0, 1) = (2 * (m : ℝ) + 1) * hermiteMass m / 8 := by
    have H : (∫ x in Ioi (0 : ℝ), x ^ 2 * waveCoefficient m 0 x * waveCoefficient m 0 x) =
        (2 * (m : ℝ) + 1) * hermiteMass m := by
      simpa only [pow_two, mul_assoc] using integral_mul_sq_profile_sq m
    norm_num only [normCoefficient, jacobianWeightCoefficient, Nat.reduceMul]
    rw [H]
    ring1
  have h₃ : normCoefficient m (1, 1, 0) =
      hermiteMass m * ((((m : ℝ) + 1) * ((m : ℝ) + 2) + falling m 2) / 256 +
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) + falling m 4) / 4096) := by
    simpa [normCoefficient, jacobianWeightCoefficient, pow_two] using
      integral_waveCoefficient_one_sq m
  have h₄ : normCoefficient m (0, 1, 1) =
      -hermiteMass m * (((m : ℝ) + 1) * ((m : ℝ) + 2) + falling m 2) / 128 := by
    norm_num only [normCoefficient, jacobianWeightCoefficient, Nat.reduceMul]
    rw [integral_mul_sq_profile_mul_waveCoefficient_one]
    ring1
  have h₅ : normCoefficient m (0, 0, 2) =
      3 / 128 * (hermiteMass m * (((m : ℝ) + 1) * ((m : ℝ) + 2) +
        (2 * (m : ℝ) + 1) ^ 2 + falling m 2)) := by
    simp only [normCoefficient, jacobianWeightCoefficient]
    have H := integral_mul_quartic_profile_sq m
    simp only [pow_two, mul_assoc] at H ⊢
    rw [H]
  simp only [normSupportLow]
  norm_num [Finset.sum_insert, h₀, h₁ 1 (by decide), h₁ 2 (by decide), h₂, h₃, h₄, h₅,
    normDegree, normCoefficient_swap m 1 0 0, normCoefficient_swap m 2 0 0,
    normCoefficient_swap m 1 0 1, cosineNormFactor, falling, Finset.prod_range_succ]
  ring1

/-- The full weighted norm has the quadratic cosine normalization polynomial. -/
private theorem weightedWaveSq_sub_normFactor_isBigO (m : ℕ) :
    (fun h => (∫ y in Ioi (0 : ℝ), weightedWaveSq m h⁻¹ y) -
      hermiteMass m * cosineNormFactor m h⁻¹) =O[atTop] (fun h : ℝ => h⁻¹ ^ 3) := by
  let S := normSupport.filter (fun a => ¬ normDegree a < 3)
  refine IsBigO.of_bound (∑ a ∈ S, |normCoefficient m a|) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have ht := inv_le_one_of_one_le₀ hh
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ h⁻¹ ^ 3 by positivity),
    integral_weightedWaveSq_eq_sum, ← Finset.sum_filter_add_sum_filter_not normSupport
      (fun a => normDegree a < 3), normSupport_filter, normSupportLow_sum]
  have H (a b : ℝ) : a + b - a = b := by ring1
  rw [H, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  have hdeg : 3 ≤ normDegree a := Nat.le_of_not_gt (Finset.mem_filter.mp ha).2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h⁻¹ ^ normDegree a), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (inv_nonneg.mpr hh'.le) ht hdeg)
    (abs_nonneg _)

/-- The squared norm of the matched true mode has the quadratic normalization expansion. -/
private theorem matchedNormSq_sub_normFactor_isBigO (sine : Bool) (m : ℕ) :
    (fun h => matchedNormSq sine m h - hermiteMass m * cosineNormFactor m h⁻¹) =O[atTop]
      (fun h : ℝ => h⁻¹ ^ 3) :=
  (matchedNormSq_sub_isBigO sine m).triangle
    ((approximateNormSq_sub_weighted_isBigO m).triangle (weightedWaveSq_sub_normFactor_isBigO m))

/-- The norm of the central Hermite mode is positive. -/
private theorem hermiteMass_pos (m : ℕ) : 0 < hermiteMass m := by
  simp only [hermiteMass, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  positivity

/-- The fourth-root scale obtained from the positive Hermite norm. -/
private theorem leadingScale_eq_sqrt (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Sips.scale m h = Real.sqrt (π * Real.sqrt h / 2 / hermiteMass m) := by
  have hn := hermiteMass_pos m
  have hM : hermiteMass m ^ 2 = π / 2 * (m.factorial : ℝ) ^ 2 := by
    simp only [hermiteMass, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs : 0 ≤ π * h / (2 * (m.factorial : ℝ) ^ 2) := by positivity
  apply (pow_left_inj₀ (by dsimp [Sips.scale]; positivity) (Real.sqrt_nonneg _)
    (by decide : (4 : ℕ) ≠ 0)).mp
  have h₁ : Sips.scale m h ^ 4 = π * h / (2 * (m.factorial : ℝ) ^ 2) := by
    rw [Sips.scale, ← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  have h₂ : (Real.sqrt (π * Real.sqrt h / 2 / hermiteMass m)) ^ 4 =
      (π * Real.sqrt h / 2 / hermiteMass m) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [h₁, h₂, div_pow, div_pow, mul_pow, Real.sq_sqrt hh.le, hM]
  field_simp [Real.pi_ne_zero]

/-- The matched mode norm divided by the unperturbed Hermite norm. -/
private def relativeNormSq (sine : Bool) (m : ℕ) (h : ℝ) : ℝ :=
  matchedNormSq sine m h / hermiteMass m

/-- Relative norm expansion with a third-order error. -/
private theorem relativeNormSq_sub_isBigO (sine : Bool) (m : ℕ) :
    (fun h => relativeNormSq sine m h - cosineNormFactor m h⁻¹) =O[atTop]
      (fun h : ℝ => h⁻¹ ^ 3) := by
  apply ((matchedNormSq_sub_normFactor_isBigO sine m).const_mul_left
    (hermiteMass m)⁻¹).congr_left
  intro h
  rw [relativeNormSq]
  field_simp [(hermiteMass_pos m).ne']

/-- The cosine norm factor tends to one. -/
private theorem tendsto_cosineNormFactor (m : ℕ) :
    Tendsto (fun h : ℝ => cosineNormFactor m h⁻¹) atTop (𝓝 1) := by
  have H : Continuous (cosineNormFactor m) := by unfold cosineNormFactor; fun_prop
  simpa [cosineNormFactor, Function.comp_def] using (H.tendsto 0).comp tendsto_inv_atTop_zero

/-- The sine norm factor tends to one. -/
private theorem tendsto_sineNormFactor (m : ℕ) :
    Tendsto (fun h : ℝ => sineNormFactor m h⁻¹) atTop (𝓝 1) := by
  have H : Continuous (sineNormFactor m) := by unfold sineNormFactor; fun_prop
  simpa [sineNormFactor, Function.comp_def] using (H.tendsto 0).comp tendsto_inv_atTop_zero

/-- The exact relative norm tends to one. -/
private theorem tendsto_relativeNormSq (sine : Bool) (m : ℕ) :
    Tendsto (relativeNormSq sine m) atTop (𝓝 1) := by
  have h := (relativeNormSq_sub_isBigO sine m).trans_tendsto
    (by simpa [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3)
  simpa [sub_add_cancel] using h.add (tendsto_cosineNormFactor m)

/-- The inverse square root is Lipschitz on the half-line above one half. -/
private theorem invSqrt_sub_bound {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ 4 * |x - y| := by
  have hx' : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hy' : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have h₀ : 1 / 2 ≤ Real.sqrt x := by
    have H := Real.sq_sqrt (show 0 ≤ x by linarith)
    nlinarith
  have h₁ : 1 / 2 ≤ Real.sqrt y := by
    have H := Real.sq_sqrt (show 0 ≤ y by linarith)
    nlinarith
  let d := Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 1 / 4 ≤ d := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) * (1 / 2 + 1 / 2) := by norm_num
      _ ≤ d := by dsimp only [d]; gcongr
  have H : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ = (y - x) / d := by
    field_simp [hx'.ne', hy'.ne', hd.ne']
    dsimp [d]
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sq_sqrt (show 0 ≤ y by linarith)]
  rw [H, abs_div, abs_of_pos hd, abs_sub_comm, div_le_iff₀ hd]
  have h := mul_le_mul_of_nonneg_right hD (abs_nonneg (x - y))
  nlinarith

/-- The cosine normalization factor differs from the exact inverse square root by order three. -/
private theorem inverseNorm_sub_isBigO (sine : Bool) (m : ℕ) :
    (fun h : ℝ => (Real.sqrt (relativeNormSq sine m h))⁻¹ -
      (Real.sqrt (cosineNormFactor m h⁻¹))⁻¹) =O[atTop] (fun h : ℝ => h⁻¹ ^ 3) := by
  obtain ⟨C, -, hC⟩ := (relativeNormSq_sub_isBigO sine m).exists_pos
  refine IsBigO.of_bound (4 * C) ?_
  have hh : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [hC.bound, (tendsto_relativeNormSq sine m).eventually (eventually_ge_nhds hh),
    (tendsto_cosineNormFactor m).eventually (eventually_ge_nhds hh)] with h hN hX hY
  simp only [Real.norm_eq_abs] at hN ⊢
  exact (invSqrt_sub_bound hX hY).trans
    ((mul_le_mul_of_nonneg_left hN (by norm_num)).trans_eq (by ring1))

/-- The angular mode with the leading normalization factors into the inverse
square root of the relative norm and the matched initial-value solution. -/
private theorem eventually_scaledAngularMode_div_leadingScale (sine : Bool) (m : ℕ) :
    ∀ᶠ h in atTop, ∀ x : ℝ, scaledAngularMode sine m h x / Sips.scale m h =
      (Real.sqrt (relativeNormSq sine m h))⁻¹ *
        (amplitude m h * exactWave sine m h x) := by
  filter_upwards [eventually_scaledAngularMode_eq_sqrt_norm sine m,
    eventually_gt_atTop (0 : ℝ)] with h hnorm hh
  intro x
  have hM := hermiteMass_pos m
  have hScale : 0 < Sips.scale m h := by unfold Sips.scale; positivity
  have hN := hnorm.1
  have he : Real.sqrt (π * Real.sqrt h / 2 / matchedNormSq sine m h) =
      Sips.scale m h * (Real.sqrt (relativeNormSq sine m h))⁻¹ := by
    rw [leadingScale_eq_sqrt m hh, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [relativeNormSq]
    field_simp [hM.ne', hN.ne']
  rw [hnorm.2, he]
  field_simp [hScale.ne']

/-- The inverse square root of the cosine norm factor tends to one. -/
private theorem cosineNormFactor_atTop (m : ℕ) :
    Tendsto (fun h : ℝ => (Real.sqrt (cosineNormFactor m h⁻¹))⁻¹) atTop (𝓝 1) := by
  have H : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) 1 :=
    (Real.continuous_sqrt.continuousAt).inv₀ (by norm_num)
  simpa [Function.comp_def] using H.tendsto.comp (tendsto_cosineNormFactor m)

end DLMF.Mathieu.SipsComparison
