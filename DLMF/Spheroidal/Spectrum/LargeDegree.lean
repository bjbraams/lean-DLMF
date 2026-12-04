/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Spheroidal.Parity
import all DLMF.Spheroidal.Spectrum.Perturbation
import all DLMF.Spheroidal.Spectrum.GreenDerivative
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Large-degree estimates for spheroidal eigenvalues

For fixed order and coupling, the Legendre eigenvalues give the large-degree scale.
Projecting onto the normalized ultraspherical modes controls the off-diagonal terms.
The two neighboring-mode contributions cancel to leading order.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Spheroidal

open DLMF.OrthogonalPolynomials

/-- The normalized unperturbed mode has modulus at most one on the real interval. -/
private theorem abs_unperturbed_mode_le_one (m j : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x| ≤ 1 := by
  let s : ℝ := (m : ℝ) + 1 / 2
  let C := ultrasphericalPolynomial (s : ℂ) j
  have hs : 0 < s := by dsimp [s]; positivity
  have hn := ultrasphericalPolynomial_bound_at_one hs hx j
  have hC : ‖C x‖ ≤ ‖C 1‖ := by
    have he : (C 1).re = (DLMF.Hypergeometric.pochhammer (2 * (s : ℂ)) j).re / j.factorial := by
      rw [show C 1 = DLMF.Hypergeometric.pochhammer (2 * (s : ℂ)) j / (j.factorial : ℂ)
          from ultrasphericalPolynomial_at_one j]
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    rw [← he] at hn
    exact hn.trans (Complex.re_le_norm _)
  have he : ((frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x : ℝ) : ℂ) =
      C x / C 1 := by
    rw [← normalizedUltraspherical_eq_frobeniusReal]
    simp only [C, s, normalizedUltraspherical]
    push_cast
    norm_num
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  by_cases h : C 1 = 0
  · simp [h]
  · rw [norm_div, div_le_one₀ (norm_pos_iff.mpr h)]
    exact hC

/-- With the right endpoint normalization, the projections are bounded uniformly in the mode. -/
private theorem bddAbove_abs_spheroidalCross (m k : ℕ) (t : ℝ) :
    BddAbove (range fun j : ℕ => if j % 2 = k % 2 then |spheroidalCross m k j t| else 0) := by
  let l := spheroidalEigenvalue (m + k) m t
  let F := frobeniusSolutionReal m t l
  have hc : ContinuousOn F (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using continuousOn_frobeniusReal_half m t l
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 := (norm_nonneg (F 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, ?_⟩
  rintro a ⟨j, rfl⟩
  by_cases hj : j % 2 = k % 2
  · change (if j % 2 = k % 2 then |spheroidalCross m k j t| else 0) ≤ C
    rw [ite_eq_left hj]
    simp only [spheroidalCross, frobeniusRealGreenIntegral, ← Real.norm_eq_abs]
    have hb (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) :
        ‖(1 - x ^ 2) ^ m * frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x * F x‖ ≤ C := by
      rw [uIoc_of_le zero_le_one] at hx
      have hw₀ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1.le, hx.2]
      have hw₁ : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
      have hu := abs_unperturbed_mode_le_one m j (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw₀ m),
        Real.norm_eq_abs (frobeniusSolutionReal m 0 _ x)]
      have hprod : (1 - x ^ 2) ^ m *
          |frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x| ≤ 1 := by
        simpa only [one_mul] using
          mul_le_mul (pow_le_one₀ hw₀ hw₁) hu (abs_nonneg _) zero_le_one
      exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
        (by simpa only [one_mul] using hC x ⟨hx.1.le, hx.2⟩)
    simpa [F, l] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  · change (if j % 2 = k % 2 then |spheroidalCross m k j t| else 0) ≤ C
    rwa [ite_eq_right hj]

/-- The even and odd starting modes are one and the independent variable, respectively. -/
private theorem unperturbed_mode_parity_start (m p : ℕ) (hp : p < 2) (x : ℝ) :
    frobeniusSolutionReal m 0 (unperturbedEigenvalue m p) x = x ^ p := by
  have hpos : 0 < ((m : ℂ) + 1 / 2).re := by simp; positivity
  apply Complex.ofReal_injective
  rw [← normalizedUltraspherical_eq_frobeniusReal, Complex.ofReal_pow]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · simp [normalizedUltraspherical, ultrasphericalPolynomial_zero]
  · rw [normalizedUltraspherical, pow_one]
    exact ultrasphericalPolynomial_normalized_one hpos _

/-- If every projection of the correct parity vanishes, then all corresponding moments vanish. -/
private theorem spheroidalCross_moment_eq_zero (m k : ℕ) (t : ℝ)
    (hzero : ∀ j : ℕ, j % 2 = k % 2 → spheroidalCross m k j t = 0) (d : ℕ) :
    let F := frobeniusSolutionReal m t (spheroidalEigenvalue (m + k) m t)
    let Y (j : ℕ) := frobeniusSolutionReal m 0 (unperturbedEigenvalue m j)
    ∀ j, j % 2 = k % 2 → ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ m * Y j x * F x * x ^ (2 * d) = 0 := by
  intro F Y
  induction d with
  | zero =>
    intro j hj
    simpa only [mul_zero, pow_zero, mul_one, spheroidalCross, frobeniusRealGreenIntegral, F, Y]
      using hzero j hj
  | succ d ih =>
    intro j hj
    let Z (i : ℕ) (x : ℝ) := (1 - x ^ 2) ^ m * Y i x * F x * x ^ (2 * d)
    have hZ (i : ℕ) : IntervalIntegrable (Z i) volume 0 1 := by
      refine (((((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ m).continuousOn.mul
        (continuousOn_frobeniusReal_half m 0 (unperturbedEigenvalue m i))).mul
        (continuousOn_frobeniusReal_half m t (spheroidalEigenvalue (m + k) m t))).mul
        (continuous_id.pow (2 * d)).continuousOn)).intervalIntegrable
    have he (x : ℝ) : (1 - x ^ 2) ^ m * Y j x * F x * x ^ (2 * (d + 1)) =
        ultraSecondUpper m j * Z (j + 2) x + ultraSecondDiagonal m j * Z j x +
          ultraSecondLower m j * Z (j - 1 - 1) x := by
      have h := sq_mul_frobeniusReal_zero m j x
      change x ^ 2 * Y j x = _ at h
      rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]
      dsimp only [Z]
      linear_combination ((1 - x ^ 2) ^ m * F x * x ^ (2 * d)) * h
    simp_rw [he]
    have hA := (hZ (j + 2)).const_mul (ultraSecondUpper m j)
    have hB := (hZ j).const_mul (ultraSecondDiagonal m j)
    have hC := (hZ (j - 1 - 1)).const_mul (ultraSecondLower m j)
    rw [intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB]
    simp only [intervalIntegral.integral_const_mul, Z]
    rw [ih (j + 2) (by omega), ih j hj, mul_zero, mul_zero, add_zero, zero_add]
    by_cases h : 2 ≤ j
    · rw [ih (j - 1 - 1) (by omega), mul_zero]
    · rw [ultraSecondLower_eq_zero_of_lt_two _ _ (by omega), zero_mul]

/-- Integrating a weight whose even moments vanish annihilates polynomials in the square. -/
private theorem integral_mul_polynomial_sq_eq_zero {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (0 : ℝ) 1))
    (hzero : ∀ i : ℕ, ∫ x in (0 : ℝ)..1, W x * x ^ (2 * i) = 0) (P : Polynomial ℝ) :
    ∫ x in (0 : ℝ)..1, W x * P.eval (x ^ 2) = 0 := by
  have hI (i : ℕ) : IntervalIntegrable (fun x => P.coeff i * (W x * x ^ (2 * i))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hW.mul (continuous_id.pow _).continuousOn)
  have he (x : ℝ) : W x * P.eval (x ^ 2) =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (W x * x ^ (2 * i)) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hI i)]
  simp [intervalIntegral.integral_const_mul, hzero]

/-- Even moments determine integration against continuous functions on the nonnegative interval. -/
private theorem integral_mul_eq_zero_of_even_moments {W F : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (0 : ℝ) 1)) (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hmom : ∀ i : ℕ, ∫ x in (0 : ℝ)..1, W x * x ^ (2 * i) = 0) :
    ∫ x in (0 : ℝ)..1, W x * F x = 0 := by
  let B := ∫ x in (0 : ℝ)..1, W x * F x
  change B = 0
  by_contra hb
  have hB : 0 < |B| := abs_pos.mpr hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  have hC0 := (norm_nonneg (W 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  let ε := |B| / (2 * (C + 1))
  have hε : 0 < ε := div_pos hB (by positivity)
  have hs : MapsTo Real.sqrt (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro x hx
    exact ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt hx.2⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => F (Real.sqrt s))
    (hF.comp Real.continuous_sqrt.continuousOn hs) ε hε
  have hE (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |P.eval (x ^ 2) - F x| < ε := by
    have hp := hP (x ^ 2) ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩
    simpa only [Real.sqrt_sq hx.1] using hp
  have hInt : (∫ x in (0 : ℝ)..1, W x * (P.eval (x ^ 2) - F x)) = -B := by
    simp_rw [mul_sub]
    have hWP : IntervalIntegrable (fun x => W x * P.eval (x ^ 2)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact hW.mul (P.continuous.comp (continuous_id.pow 2)).continuousOn
    have hWF : IntervalIntegrable (fun x => W x * F x) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact hW.mul hF
    rw [intervalIntegral.integral_sub hWP hWF, integral_mul_polynomial_sq_eq_zero hW hmom,
      zero_sub]
  have hBound (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) :
      ‖W x * (P.eval (x ^ 2) - F x)‖ ≤ C * ε := by
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    rw [norm_mul, Real.norm_eq_abs (P.eval (x ^ 2) - F x)]
    exact mul_le_mul (hC x hx') (hE x hx').le (abs_nonneg _) hC0
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  rw [hInt, norm_neg, Real.norm_eq_abs] at hle
  norm_num only [sub_zero, abs_one, mul_one] at hle
  have hre : C * ε < |B| := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hB.le hC0]
  exact (not_lt_of_ge hle) hre

/-- Some projection onto an ultraspherical mode of the same parity is nonzero. -/
private theorem exists_spheroidalCross_ne_zero (m k : ℕ) (t : ℝ) :
    ∃ j : ℕ, j % 2 = k % 2 ∧ spheroidalCross m k j t ≠ 0 := by
  by_contra! hzero
  let l := spheroidalEigenvalue (m + k) m t
  let F := frobeniusSolutionReal m t l
  let p := k % 2
  let W (x : ℝ) := (1 - x ^ 2) ^ m * F x * x ^ p
  have hF : ContinuousOn F (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using continuousOn_frobeniusReal_half m t l
  have hW : ContinuousOn W (Icc 0 1) :=
    (((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ m).continuousOn.mul hF).mul
      (continuous_id.pow p).continuousOn)
  have hmom (i : ℕ) : ∫ x in (0 : ℝ)..1, W x * x ^ (2 * i) = 0 := by
    have he := spheroidalCross_moment_eq_zero m k t hzero i p (by omega)
    dsimp only at he
    simp_rw [unperturbed_mode_parity_start m p (by omega : p < 2)] at he
    simpa only [F, W, l, mul_right_comm ((1 - _ ^ 2) ^ m) (_ ^ p) (F _)] using he
  let B := ∫ x in (0 : ℝ)..1, W x * F x
  have hB : 0 < B := by
    refine intervalIntegral.integral_pos zero_lt_one (hW.mul hF) ?_ ?_
    · intro x hx
      have hw : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1.le, hx.2]
      dsimp only [W]
      rw [mul_right_comm _ (x ^ p) (F x), mul_assoc ((1 - x ^ 2) ^ m), ← sq]
      exact mul_nonneg (mul_nonneg (pow_nonneg hw m) (sq_nonneg _)) (pow_nonneg hx.1.le p)
    · obtain ⟨x, hx, hne⟩ := exists_ne_zero_frobeniusReal_half m t l
      have hw : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
      dsimp only [W]
      rw [mul_right_comm _ (x ^ p) (F x), mul_assoc ((1 - x ^ 2) ^ m), ← sq]
      exact mul_pos (mul_pos (pow_pos hw m) (sq_pos_of_ne_zero hne)) (pow_pos hx.1 p)
  exact hB.ne' (integral_mul_eq_zero_of_even_moments hW hF hmom)

/-- The upper coefficient in multiplication by the independent variable is nonnegative. -/
private theorem ultraUpper_nonneg (m j : ℕ) : 0 ≤ ultraUpper m j := by
  dsimp only [ultraUpper]
  positivity

/-- The lower coefficient in multiplication by the independent variable is nonnegative. -/
private theorem ultraLower_nonneg (m j : ℕ) : 0 ≤ ultraLower m j := by
  dsimp only [ultraLower]
  positivity

/-- The two coefficients in multiplication by the independent variable sum to one. -/
private theorem ultraUpper_add_ultraLower (m j : ℕ) : ultraUpper m j + ultraLower m j = 1 := by
  simp only [ultraUpper, ultraLower, ← add_div]
  have h : (0 : ℝ) < 2 * j + 2 * m + 1 := by positivity
  apply (div_eq_iff h.ne').2
  ring

/-- The three coefficients in multiplication by the square sum to one. -/
private theorem ultraSecond_coeff_sum (m j : ℕ) :
    ultraSecondUpper m j + ultraSecondDiagonal m j + ultraSecondLower m j = 1 := by
  calc
    _ = ultraUpper m j * (ultraUpper m (j + 1) + ultraLower m (j + 1)) +
        ultraLower m j * (ultraUpper m (j - 1) + ultraLower m (j - 1)) := by
      simp only [ultraSecondUpper, ultraSecondDiagonal, ultraSecondLower]
      ring
    _ = 1 := by simp only [ultraUpper_add_ultraLower, mul_one]

/-- Positivity and the sum identity give uniform bounds on the coefficients. -/
private theorem ultraSecond_coeff_bounds (m j : ℕ) :
    0 ≤ ultraSecondUpper m j ∧ 0 ≤ ultraSecondLower m j ∧
      0 ≤ ultraSecondDiagonal m j ∧ ultraSecondDiagonal m j ≤ 1 ∧
      ultraSecondUpper m j + ultraSecondLower m j ≤ 1 := by
  have hu := mul_nonneg (ultraUpper_nonneg m j) (ultraUpper_nonneg m (j + 1))
  have hl := mul_nonneg (ultraLower_nonneg m j) (ultraLower_nonneg m (j - 1))
  have hc := add_nonneg
    (mul_nonneg (ultraUpper_nonneg m j) (ultraLower_nonneg m (j + 1)))
    (mul_nonneg (ultraLower_nonneg m j) (ultraUpper_nonneg m (j - 1)))
  exact ⟨hu, hl, hc, by linarith [ultraSecond_coeff_sum m j],
    by linarith [ultraSecond_coeff_sum m j]⟩

/-- Integrating the eigenvalue derivative bounds the displacement from its Legendre value. -/
private theorem abs_spheroidalEigenvalue_sub_unperturbed_le (m k : ℕ) (t : ℝ) :
    |spheroidalEigenvalue (m + k) m t - unperturbedEigenvalue m k| ≤ |t| := by
  rw [← spheroidalEigenvalue_add_zero]
  exact abs_spheroidalEigenvalue_sub_zero_le (Nat.le_add_right m k) t

/-- Unperturbed values of the same parity have at least twice the central-degree separation. -/
private theorem unperturbedEigenvalue_parity_gap (m k j : ℕ)
    (hj : j % 2 = k % 2) (hne : j ≠ k) :
    2 * ((k : ℝ) + m) ≤ |unperturbedEigenvalue m k - unperturbedEigenvalue m j| := by
  have hden : 0 ≤ (k : ℝ) + j + 2 * m + 1 := by positivity
  have hdiff : 2 ≤ |(k : ℝ) - j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hJ : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
      exact (by linarith : 2 ≤ (k : ℝ) - j).trans (le_abs_self _)
    · have hJ : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
      exact (by linarith : 2 ≤ -((k : ℝ) - j)).trans (neg_le_abs _)
  have he : unperturbedEigenvalue m k - unperturbedEigenvalue m j =
      ((k : ℝ) - j) * ((k : ℝ) + j + 2 * m + 1) := by
    simp only [unperturbedEigenvalue]
    ring
  rw [he, abs_mul, abs_of_nonneg hden]
  calc
    _ ≤ 2 * ((k : ℝ) + j + 2 * m + 1) := by
      have hj₀ := Nat.cast_nonneg (α := ℝ) j
      have hm₀ := Nat.cast_nonneg (α := ℝ) m
      linarith only [hj₀, hm₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiff hden

/-- Bounded coupling perturbs each diagonal gap by at most twice its modulus. -/
private theorem abs_spheroidalCrossGap_sub_unperturbed_le (m k j : ℕ) (t : ℝ) :
    |spheroidalCrossGap m k j t -
      (unperturbedEigenvalue m k - unperturbedEigenvalue m j)| ≤ 2 * |t| := by
  obtain ⟨-, -, hD₀, hD₁, -⟩ := ultraSecond_coeff_bounds m j
  have he : spheroidalCrossGap m k j t -
      (unperturbedEigenvalue m k - unperturbedEigenvalue m j) =
        (spheroidalEigenvalue (m + k) m t - unperturbedEigenvalue m k) +
          t * (1 - ultraSecondDiagonal m j) := by
    simp only [spheroidalCrossGap]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hD₁)]
  have h := mul_le_mul_of_nonneg_left (sub_le_self 1 hD₀) (abs_nonneg t)
  linarith [abs_spheroidalEigenvalue_sub_unperturbed_le m k t]

/-- Off the central mode, large degree keeps the perturbed denominator away from zero. -/
private theorem le_abs_spheroidalCrossGap (m k j : ℕ) (t : ℝ)
    (ht : 2 * |t| ≤ (k : ℝ) + m) (hj : j % 2 = k % 2) (hne : j ≠ k) :
    (k : ℝ) + m ≤ |spheroidalCrossGap m k j t| := by
  let d := unperturbedEigenvalue m k - unperturbedEigenvalue m j
  let g := spheroidalCrossGap m k j t
  have h := abs_add_le (-(g - d)) g
  rw [abs_neg, show -(g - d) + g = d by ring] at h
  linarith [unperturbedEigenvalue_parity_gap m k j hj hne,
    abs_spheroidalCrossGap_sub_unperturbed_le m k j t]

/-- A bound for the other projections controls the two terms in the projected equation. -/
private theorem abs_spheroidalCross_offdiag_mul_le (m k j : ℕ) (t S : ℝ)
    (hS : 0 ≤ S) (hS' : ∀ i : ℕ, i % 2 = k % 2 → |spheroidalCross m k i t| ≤ S)
    (ht : 2 * |t| ≤ (k : ℝ) + m) (hj : j % 2 = k % 2) (hne : j ≠ k) :
    ((k : ℝ) + m) * |spheroidalCross m k j t| ≤ |t| * S := by
  let G (i : ℕ) := spheroidalCross m k i t
  let D := spheroidalCrossGap m k j t
  let u := ultraSecondUpper m j
  let v := ultraSecondLower m j
  obtain ⟨hu, hv, -, -, huv⟩ := ultraSecond_coeff_bounds m j
  have hlower : v * |G (j - 1 - 1)| ≤ v * S := by
    by_cases h : 2 ≤ j
    · exact mul_le_mul_of_nonneg_left (hS' _ (by omega)) hv
    · have hv₀ : v = 0 := ultraSecondLower_eq_zero_of_lt_two _ _ (by omega)
      rw [hv₀, zero_mul, zero_mul]
  have hbound : |u * G (j + 2) + v * G (j - 1 - 1)| ≤ S := by
    refine (abs_add_le _ _).trans ?_
    rw [show |u * G (j + 2)| = u * |G (j + 2)| by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ u from hu)]]
    rw [show |v * G (j - 1 - 1)| = v * |G (j - 1 - 1)| by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ v from hv)]]
    calc
      _ ≤ u * S + v * S :=
        add_le_add (mul_le_mul_of_nonneg_left (hS' _ (by omega)) hu) hlower
      _ = (u + v) * S := by ring
      _ ≤ S := by simpa only [one_mul] using mul_le_mul_of_nonneg_right huv hS
  have hrec : D * G j = t * (u * G (j + 2) + v * G (j - 1 - 1)) :=
    spheroidalCross_recurrence m k j hj t
  calc
    _ ≤ |D| * |G j| :=
      mul_le_mul_of_nonneg_right (le_abs_spheroidalCrossGap m k j t ht hj hne) (abs_nonneg _)
    _ = |t| * |u * G (j + 2) + v * G (j - 1 - 1)| := by
      rw [← abs_mul, hrec, abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- The central projection dominates, and every other ratio is small. -/
private theorem spheroidalCrossRatio_large_degree_bound (m k : ℕ) (t : ℝ)
    (hn : 0 < (k : ℝ) + m) (ht : 2 * |t| ≤ (k : ℝ) + m) :
    spheroidalCross m k k t ≠ 0 ∧
      ∀ j : ℕ, j % 2 = k % 2 → j ≠ k →
        |spheroidalCrossRatio m k j t| ≤ |t| / ((k : ℝ) + m) := by
  let G (i : ℕ) := spheroidalCross m k i t
  let A (i : ℕ) := if i % 2 = k % 2 then |G i| else 0
  let S := sSup (range A)
  let r := |t| / ((k : ℝ) + m)
  have hA := bddAbove_abs_spheroidalCross m k t
  have hAS (i : ℕ) : A i ≤ S := le_csSup hA (mem_range_self i)
  have hGS (i : ℕ) (hi : i % 2 = k % 2) : |G i| ≤ S := by simpa only [A, ite_eq_left hi] using hAS i
  obtain ⟨j, hj, hj'⟩ := exists_spheroidalCross_ne_zero m k t
  have hS : 0 < S := (abs_pos.mpr hj').trans_le (hGS j hj)
  have htail (i : ℕ) (hi : i % 2 = k % 2) (hnot : i ≠ k) : |G i| ≤ r * S := by
    have hu := abs_spheroidalCross_offdiag_mul_le m k i t S hS.le hGS ht hi hnot
    rw [mul_comm ((k : ℝ) + m), ← le_div_iff₀ hn] at hu
    simpa only [r, div_mul_eq_mul_div] using hu
  have hr : r < 1 := (div_lt_one hn).2 (by linarith)
  have he : |G k| = S := by
    refine le_antisymm (hGS k rfl) (le_of_not_gt fun hbad => ?_)
    have hmin : S ≤ max |G k| (r * S) := by
      refine csSup_le (range_nonempty A) ?_
      rintro x ⟨i, rfl⟩
      by_cases hi : i % 2 = k % 2
      · dsimp only [A]
        rw [ite_eq_left hi]
        rcases eq_or_ne i k with rfl | hne
        · exact le_max_left _ _
        · exact (htail i hi hne).trans (le_max_right _ _)
      · dsimp only [A]
        rw [ite_eq_right hi]
        exact (abs_nonneg _).trans (le_max_left _ _)
    have hsmall : r * S < S := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr hS
    exact (not_lt_of_ge hmin) (max_lt hbad hsmall)
  have hGk : G k ≠ 0 := abs_pos.mp (by rwa [he])
  refine ⟨hGk, fun i hi hne => ?_⟩
  rw [spheroidalCrossRatio, abs_div]
  change |G i| / |G k| ≤ r
  rw [he, div_le_iff₀ hS]
  exact htail i hi hne

/-- Dividing a neighboring recurrence isolates its first contribution from the central mode. -/
private theorem abs_neighbor_ratio_sub_le {N t a b R H d : ℝ} (hN : 0 < N)
    (hH : N ≤ |H|) (hd : N ≤ |d|) (hdH : |H - d| ≤ 2 * |t|)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hR : |R| ≤ |t| / N) :
    |t * (a + b * R) / H - t * a / d| ≤ 3 * |t| ^ 2 / N ^ 2 := by
  have H0 : H ≠ 0 := abs_pos.mp (hN.trans_le hH)
  have d0 : d ≠ 0 := abs_pos.mp (hN.trans_le hd)
  have hsplit : t * (a + b * R) / H - t * a / d =
      t * b * R / H - t * a * (H - d) / (H * d) := by
    field_simp
    ring
  have hden : N ^ 2 ≤ |H| * |d| := by
    rw [sq]
    exact mul_le_mul hH hd hN.le (abs_nonneg _)
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div, abs_mul]
  calc
    _ ≤ (|t| * 1 * (|t| / N)) / N + (|t| * 1 * (2 * |t|)) / N ^ 2 := by
      exact add_le_add
        (div_le_div₀ (by positivity) (by gcongr) hN hH)
        (div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hN) hden)
    _ = _ := by ring

/-- The upper coefficient in multiplication by the square is bounded by one. -/
private theorem abs_ultraSecondUpper_le_one (m j : ℕ) : |ultraSecondUpper m j| ≤ 1 := by
  obtain ⟨hu, hl, -, -, hul⟩ := ultraSecond_coeff_bounds m j
  rw [abs_of_nonneg hu]
  linarith only [hul, hl]

/-- The lower coefficient in multiplication by the square is bounded by one. -/
private theorem abs_ultraSecondLower_le_one (m j : ℕ) : |ultraSecondLower m j| ≤ 1 := by
  obtain ⟨hu, hl, -, -, hul⟩ := ultraSecond_coeff_bounds m j
  rw [abs_of_nonneg hl]
  linarith only [hul, hu]

/-- The projected recurrence with the lower index written as a single subtraction. -/
private theorem spheroidalCrossRatio_recurrence_sub_two (m k j : ℕ) (t : ℝ)
    (hj : j % 2 = k % 2) :
    spheroidalCrossGap m k j t * spheroidalCrossRatio m k j t =
      t * (ultraSecondUpper m j * spheroidalCrossRatio m k (j + 2) t +
        ultraSecondLower m j * spheroidalCrossRatio m k (j - 2) t) := by
  simpa only [spheroidalCrossForcing, Nat.sub_sub] using
    spheroidalCrossRatio_recurrence m k j hj t

/-- Each neighboring ratio equals its first central-mode contribution up to a quadratic error. -/
private theorem abs_spheroidalNeighbor_ratio_sub_le (m k : ℕ) (t : ℝ)
    (hk : 4 ≤ k) (ht : 2 * |t| ≤ (k : ℝ) + m) :
    let N := (k : ℝ) + m
    let d (j : ℕ) := unperturbedEigenvalue m k - unperturbedEigenvalue m j
    let R (j : ℕ) := spheroidalCrossRatio m k j t
    R k = 1 ∧ |R (k + 2) - t * ultraSecondLower m (k + 2) / d (k + 2)| ≤ 3 * |t| ^ 2 / N ^ 2 ∧
      |R (k - 2) - t * ultraSecondUpper m (k - 2) / d (k - 2)| ≤ 3 * |t| ^ 2 / N ^ 2 := by
  intro N d R
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : 0 < N := by
    dsimp only [N]
    linarith only [hkR, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨hG, htail⟩ := spheroidalCrossRatio_large_degree_bound m k t hN ht
  let H (j : ℕ) := spheroidalCrossGap m k j t
  have hR : R k = 1 := div_self hG
  have hnbr (j : ℕ) (hj : j % 2 = k % 2) (hjk : j ≠ k) {a b r : ℝ}
      (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ |t| / N)
      (he : H j * R j = t * (a + b * r)) :
      |R j - t * a / d j| ≤ 3 * |t| ^ 2 / N ^ 2 := by
    have hg := le_abs_spheroidalCrossGap m k j t ht hj hjk
    have hd := unperturbedEigenvalue_parity_gap m k j hj hjk
    have hne : H j ≠ 0 := abs_pos.mp (hN.trans_le hg)
    have hRq : R j = t * (a + b * r) / H j := (eq_div_iff hne).2 ((mul_comm _ _).trans he)
    rw [hRq]
    exact abs_neighbor_ratio_sub_le hN hg (by linarith only [hd, hN])
      (abs_spheroidalCrossGap_sub_unperturbed_le m k j t) ha hb hr
  refine ⟨hR, ?_, ?_⟩
  · refine hnbr (k + 2) (by omega) (by omega) (abs_ultraSecondLower_le_one m (k + 2))
      (abs_ultraSecondUpper_le_one m (k + 2)) (htail (k + 2 + 2) (by omega) (by omega)) ?_
    have he := spheroidalCrossRatio_recurrence_sub_two m k (k + 2) t (by omega)
    rw [show k + 2 - 2 = k by omega, show spheroidalCrossRatio m k k t = 1 from hR, mul_one,
      add_comm (_ * spheroidalCrossRatio m k (k + 2 + 2) t)] at he
    exact he
  · refine hnbr (k - 2) (by omega) (by omega) (abs_ultraSecondUpper_le_one m (k - 2))
      (abs_ultraSecondLower_le_one m (k - 2)) (htail (k - 2 - 2) (by omega) (by omega)) ?_
    have he := spheroidalCrossRatio_recurrence_sub_two m k (k - 2) t (by omega)
    rw [show k - 2 + 2 = k by omega, show spheroidalCrossRatio m k k t = 1 from hR, mul_one] at he
    exact he

/-- At sufficiently large degree, the two neighboring ratios determine the central gap. -/
private theorem abs_spheroidalGap_sub_neighbor_terms_le (m k : ℕ) (t : ℝ)
    (hk : 4 ≤ k) (ht : 2 * |t| ≤ (k : ℝ) + m) :
    let N := (k : ℝ) + m
    let d (j : ℕ) := unperturbedEigenvalue m k - unperturbedEigenvalue m j
    let A := ultraSecondUpper m k * ultraSecondLower m (k + 2)
    let B := ultraSecondLower m k * ultraSecondUpper m (k - 2)
    |spheroidalCrossGap m k k t - t ^ 2 * (A / d (k + 2) + B / d (k - 2))| ≤
      6 * |t| ^ 3 / N ^ 2 := by
  intro N d A B
  let R (j : ℕ) := spheroidalCrossRatio m k j t
  let H (j : ℕ) := spheroidalCrossGap m k j t
  let U (j : ℕ) := ultraSecondUpper m j
  let L (j : ℕ) := ultraSecondLower m j
  obtain ⟨hR, hleft, hright⟩ := abs_spheroidalNeighbor_ratio_sub_le m k t hk ht
  have hcenter : H k = t * (U k * R (k + 2) + L k * R (k - 2)) := by
    simpa only [hR, mul_one] using spheroidalCrossRatio_recurrence_sub_two m k k t rfl
  change |H k - _| ≤ _
  rw [hcenter, show t * (U k * R (k + 2) + L k * R (k - 2)) -
    t ^ 2 * (A / d (k + 2) + B / d (k - 2)) =
      t * (U k * (R (k + 2) - t * L (k + 2) / d (k + 2)) +
        L k * (R (k - 2) - t * U (k - 2) / d (k - 2))) by
    dsimp only [A, B, U, L]
    ring]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg t)).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ |t| * (1 * (3 * |t| ^ 2 / N ^ 2) + 1 * (3 * |t| ^ 2 / N ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (abs_ultraSecondUpper_le_one m k) hleft (abs_nonneg _) zero_le_one)
          (mul_le_mul (abs_ultraSecondLower_le_one m k) hright (abs_nonneg _) zero_le_one))
        (abs_nonneg t)
    _ = _ := by ring

/-- For nearby indices, either one-step coefficient differs from one half by at most
a constant divided by the central degree. -/
private theorem ultra_step_near_half (m k j : ℕ) (hk : 4 ≤ k) (hj : k - 2 ≤ j) :
    let N := (k : ℝ) + m
    let C := (m : ℝ) + 1 / 2
    (|ultraUpper m j| ≤ 1 ∧ |ultraUpper m j - 1 / 2| ≤ C / N) ∧
      (|ultraLower m j| ≤ 1 ∧ |ultraLower m j - 1 / 2| ≤ C / N) := by
  intro N C
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hjR : (k : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast (show k ≤ j + 2 by omega)
  let d : ℝ := 2 * j + 2 * m + 1
  have hN : 0 < N := by
    dsimp only [N]
    linarith only [hkR, Nat.cast_nonneg (α := ℝ) m]
  have hNd : N ≤ d := by
    dsimp only [N, d]
    linarith only [hkR, hjR, Nat.cast_nonneg (α := ℝ) m]
  have hd : 0 < d := hN.trans_le hNd
  have hCd : 0 ≤ C / d := by dsimp only [C]; positivity
  have hU : ultraUpper m j - 1 / 2 = C / d := by
    dsimp only [ultraUpper, C, d] at hd ⊢
    field_simp [hd.ne']
    ring
  have hL : ultraLower m j - 1 / 2 = -(C / d) := by
    linarith only [ultraUpper_add_ultraLower m j, hU]
  have hle : C / d ≤ C / N :=
    div_le_div_of_nonneg_left (by dsimp only [C]; positivity) hN hNd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg (ultraUpper_nonneg m j)]
    linarith only [ultraUpper_add_ultraLower m j, ultraLower_nonneg m j]
  · rwa [hU, abs_of_nonneg hCd]
  · rw [abs_of_nonneg (ultraLower_nonneg m j)]
    linarith only [ultraUpper_add_ultraLower m j, ultraUpper_nonneg m j]
  · rwa [hL, abs_neg, abs_of_nonneg hCd]

/-- Multiplication by a bounded factor propagates an error of at most `δ` from that factor. -/
private theorem abs_mul_sub_half_mul_le {a b c δ : ℝ} (ha : |a| ≤ 1)
    (hc : |c| ≤ 1) (ha' : |a - 1 / 2| ≤ δ) : |a * b - (1 / 2) * c| ≤ |b - c| + δ := by
  rw [show a * b - (1 / 2) * c = a * (b - c) + (a - 1 / 2) * c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg (b - c))
  have h₂ := mul_le_mul ha' hc (abs_nonneg c) ((abs_nonneg _).trans ha')
  simpa only [one_mul, mul_one] using add_le_add h₁ h₂

/-- A product of four one-step coefficients is close to the product of their common limits. -/
private theorem abs_four_prod_sub_sixteenth_le {a b c d δ : ℝ}
    (ha : |a| ≤ 1 ∧ |a - 1 / 2| ≤ δ) (hb : |b| ≤ 1 ∧ |b - 1 / 2| ≤ δ)
    (hc : |c| ≤ 1 ∧ |c - 1 / 2| ≤ δ) (hd : |d| ≤ 1 ∧ |d - 1 / 2| ≤ δ) :
    |(a * b) * (c * d) - 1 / 16| ≤ 4 * δ := by
  have h₁ := abs_mul_sub_half_mul_le hc.1 (by norm_num : |(1 / 2 : ℝ)| ≤ 1) hc.2 (b := d)
  have h₂ := abs_mul_sub_half_mul_le hb.1 (by norm_num : |(1 / 4 : ℝ)| ≤ 1) hb.2 (b := c * d)
  have h₃ := abs_mul_sub_half_mul_le ha.1 (by norm_num : |(1 / 8 : ℝ)| ≤ 1) ha.2 (b := b * (c * d))
  norm_num at h₁ h₂ h₃
  rw [mul_assoc a b]
  linarith only [hd.2, h₁, h₂, h₃]

/-- The diagonal coefficient has no term of order one over the central degree. -/
private theorem abs_ultraSecondDiagonal_sub_half_le (m k : ℕ) (hk : 4 ≤ k) :
    let N := (k : ℝ) + m
    |ultraSecondDiagonal m k - 1 / 2| ≤ |(2 * (m : ℝ) - 1) * (2 * m + 1)| / (2 * N ^ 2) := by
  intro N
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : 4 ≤ N := by
    dsimp only [N]
    linarith only [hkR, Nat.cast_nonneg (α := ℝ) m]
  let C := (2 * (m : ℝ) - 1) * (2 * m + 1)
  have he : ultraSecondDiagonal m k - 1 / 2 = -C / (2 * ((2 * N - 1) * (2 * N + 3))) := by
    have h := ultraSecondDiagonal_real m k
    change 2 * ultraSecondDiagonal m k = 1 - C / ((2 * N - 1) * (2 * N + 3)) at h
    rw [mul_comm (2 : ℝ), ← div_div, neg_div]
    linarith only [h]
  have hN₀ : 0 < N := by linarith only [hN]
  have hd₁ : N ≤ 2 * N - 1 := by linarith only [hN]
  have hd₂ : N ≤ 2 * N + 3 := by linarith only [hN]
  have hd₁₀ := hN₀.le.trans hd₁
  have hd₂₀ := hN₀.le.trans hd₂
  rw [he, abs_div, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hd₁₀ hd₂₀))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hd₁ hd₂ hN₀.le hd₁₀) zero_le_two)

/-- The neighboring fractions have opposite leading terms and a quadratic remainder. -/
private theorem abs_paired_fractions_le {N A B C : ℝ} (hN : 4 ≤ N)
    (hA : |A - 1 / 16| ≤ 4 * (C / N)) (hB : |B - 1 / 16| ≤ 4 * (C / N)) :
    |A / (-(4 * N + 6)) + B / (4 * N - 2)| ≤ (8 * C + 1 / 2) / N ^ 2 := by
  have hN₀ : 0 < N := by linarith only [hN]
  let p := 4 * N + 6
  let q := 4 * N - 2
  have hp : N ≤ p := by dsimp only [p]; linarith only [hN]
  have hq : N ≤ q := by dsimp only [q]; linarith only [hN]
  have hp₀ := hN₀.trans_le hp
  have hq₀ := hN₀.trans_le hq
  have hC : 0 ≤ C := by
    by_contra! h
    exact (not_lt_of_ge ((abs_nonneg _).trans hA)) (by
      linarith only [div_neg_of_neg_of_pos h hN₀])
  have he : A / (-p) + B / q =
      (A - 1 / 16) / (-p) + (B - 1 / 16) / q + (1 / 2) / (p * q) := by
    field_simp [hp₀.ne', hq₀.ne']
    dsimp only [p, q]
    ring
  change |A / (-p) + B / q| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le ((A - 1 / 16) / (-p)) ((B - 1 / 16) / q)) (le_refl _)).trans ?_
  simp only [abs_div, abs_neg, abs_of_pos hp₀, abs_of_pos hq₀,
    abs_of_pos (mul_pos hp₀ hq₀), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (4 * (C / N)) / N + (4 * (C / N)) / N + (1 / 2) / N ^ 2 := by
      exact add_le_add
        (add_le_add
          (div_le_div₀ (by positivity) hA hN₀ hp)
          (div_le_div₀ (by positivity) hB hN₀ hq))
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hN₀)
          (by simpa only [sq] using mul_le_mul hp hq hN₀.le hp₀.le))
    _ = _ := by ring

/-- The two neighboring fractions in the projected equation satisfy the cancellation bound. -/
private theorem abs_spheroidal_neighbor_terms_le (m k : ℕ) (hk : 4 ≤ k) :
    let N := (k : ℝ) + m
    let d (j : ℕ) := unperturbedEigenvalue m k - unperturbedEigenvalue m j
    let A := ultraSecondUpper m k * ultraSecondLower m (k + 2)
    let B := ultraSecondLower m k * ultraSecondUpper m (k - 2)
    |A / d (k + 2) + B / d (k - 2)| ≤ (8 * ((m : ℝ) + 1 / 2) + 1 / 2) / N ^ 2 := by
  intro N d A B
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : 4 ≤ N := by
    dsimp only [N]
    linarith only [hkR, Nat.cast_nonneg (α := ℝ) m]
  have hplus : d (k + 2) = -(4 * N + 6) := by
    simp only [d, N, unperturbedEigenvalue, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hminus : d (k - 2) = 4 * N - 2 := by
    simp only [d, N, unperturbedEigenvalue, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    ring
  rw [hplus, hminus]
  refine abs_paired_fractions_le hN ?_ ?_
  · exact abs_four_prod_sub_sixteenth_le
      (ultra_step_near_half m k k hk (by omega)).1
      (ultra_step_near_half m k (k + 1) hk (by omega)).1
      (ultra_step_near_half m k (k + 2) hk (by omega)).2
      (ultra_step_near_half m k (k + 2 - 1) hk (by omega)).2
  · exact abs_four_prod_sub_sixteenth_le
      (ultra_step_near_half m k k hk (by omega)).2
      (ultra_step_near_half m k (k - 1) hk (by omega)).2
      (ultra_step_near_half m k (k - 2) hk (by omega)).1
      (ultra_step_near_half m k (k - 2 + 1) hk (by omega)).1

/-- A constant for the bound on the central eigenvalue displacement. -/
private def largeDegreeRemainderConst (m : ℕ) (t : ℝ) : ℝ :=
  6 * |t| ^ 3 + t ^ 2 * (8 * ((m : ℝ) + 1 / 2) + 1 / 2) +
    |t| * (|(2 * (m : ℝ) - 1) * (2 * m + 1)| / 2)

/-- The displacement from the Legendre value minus half the coupling is quadratically small. -/
private theorem abs_spheroidalEigenvalue_sub_legendre_le (m k : ℕ) (t : ℝ)
    (hk : 4 ≤ k) (ht : 2 * |t| ≤ (k : ℝ) + m) :
    |spheroidalEigenvalue (m + k) m t - (unperturbedEigenvalue m k - t / 2)| ≤
      largeDegreeRemainderConst m t / ((k : ℝ) + m) ^ 2 := by
  let N := (k : ℝ) + m
  let H := spheroidalCrossGap m k k t
  let P := ultraSecondUpper m k * ultraSecondLower m (k + 2) /
      (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2)) +
    ultraSecondLower m k * ultraSecondUpper m (k - 2) /
      (unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 2))
  have hH : |H - t ^ 2 * P| ≤ 6 * |t| ^ 3 / N ^ 2 :=
    abs_spheroidalGap_sub_neighbor_terms_le m k t hk ht
  have hP : |P| ≤ (8 * ((m : ℝ) + 1 / 2) + 1 / 2) / N ^ 2 :=
    abs_spheroidal_neighbor_terms_le m k hk
  have hdiag := abs_ultraSecondDiagonal_sub_half_le m k hk
  have he : spheroidalEigenvalue (m + k) m t - (unperturbedEigenvalue m k - t / 2) =
      (H - t ^ 2 * P) + t ^ 2 * P + t * (ultraSecondDiagonal m k - 1 / 2) := by
    dsimp only [H, spheroidalCrossGap]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le (H - t ^ 2 * P) (t ^ 2 * P)) (le_refl _)).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ 6 * |t| ^ 3 / N ^ 2 + t ^ 2 * ((8 * ((m : ℝ) + 1 / 2) + 1 / 2) / N ^ 2) +
        |t| * (|(2 * (m : ℝ) - 1) * (2 * m + 1)| / (2 * N ^ 2)) :=
      add_le_add (add_le_add hH (mul_le_mul_of_nonneg_left hP (sq_nonneg t)))
        (mul_le_mul_of_nonneg_left hdiag (abs_nonneg t))
    _ = _ := by
      unfold largeDegreeRemainderConst
      change _ = _ / N ^ 2
      rw [mul_comm (2 : ℝ) (N ^ 2), ← div_div]
      ring

/-- At fixed order and coupling, the spheroidal eigenvalue approaches the shifted Legendre value
with an error of order at most the inverse square of its degree. -/
private theorem spheroidalEigenvalue_largeDegree_isBigO (m : ℕ) (t : ℝ) :
    (fun n : ℕ => spheroidalEigenvalue n m t - ((n : ℝ) * (n + 1) - t / 2)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (largeDegreeRemainderConst m t) ?_
  filter_upwards [eventually_ge_atTop (max (m + 4) ⌈2 * |t|⌉₊)] with n hn
  have hn₁ : m + 4 ≤ n := (le_max_left _ _).trans hn
  have hn₂ : ⌈2 * |t|⌉₊ ≤ n := (le_max_right _ _).trans hn
  have ht := (Nat.le_ceil (2 * |t|)).trans (Nat.cast_le.mpr hn₂)
  let k := n - m
  have hk : 4 ≤ k := by dsimp only [k]; omega
  have he : m + k = n := by dsimp only [k]; omega
  have heR : (k : ℝ) + m = n := by exact_mod_cast (show k + m = n by omega)
  have h := abs_spheroidalEigenvalue_sub_legendre_le m k t hk (heR ▸ ht)
  rw [unperturbedEigenvalue, he, heR] at h
  change ‖spheroidalEigenvalue n m t - ((n : ℝ) * (n + 1) - t / 2)‖ ≤
    largeDegreeRemainderConst m t * ‖((n : ℝ) ^ 2)⁻¹‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ))),
    ← div_eq_mul_inv]
  exact h

end DLMF.Spheroidal
