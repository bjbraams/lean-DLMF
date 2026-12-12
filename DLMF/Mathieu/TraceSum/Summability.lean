module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.ModeParity
import all DLMF.Mathieu.PeriodicExpansion.FourierLocalization
import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import Mathlib.Analysis.PSeries

/-!
# Absolute summability of the Mathieu eigenvalue shifts

The two neighboring Fourier coefficients have first-order terms with opposite signs.
Their sum in the central recurrence bounds the eigenvalue shift by the inverse square of
the mode number.
-/

noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Mathieu

/-- Lower bound for the periodic spectral gap. -/
private theorem abs_periodicModeGap_ge {q : ℝ} {n k : ℤ} {ρ : ℝ} (hρ : 2 * |q| < ρ)
    (hn : 2 * ρ < |(n : ℝ)|) (hk : k.natAbs ≠ n.natAbs) :
    |(n : ℝ)| / 2 ≤ |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2| := by
  have ha := periodicMathieuEigenvalue_abs_sub_sq_lt (n := n) hρ hn
  have hb := int_abs_le_abs_sq_sub_sq hk
  have hc := abs_sub_le ((n : ℝ) ^ 2) (periodicMathieuEigenvalue q n) ((k : ℝ) ^ 2)
  rw [abs_sub_comm ((n : ℝ) ^ 2) (periodicMathieuEigenvalue q n)] at hc
  linarith

/-- Estimate Fourier coefficients away from the central periodic mode. -/
private theorem periodicMode_fourierCoeff_offcenter_le {q : ℝ} {n : ℤ}
    (hn : max 5 (8 * |q| + 2) < |(n : ℝ)|) :
    let c := periodicFourierCoeff (periodicMathieuMode q n)
    c n ≠ 0 ∧ ∀ k : ℤ, k.natAbs ≠ n.natAbs →
      ‖c k‖ ≤ (16 * |q| / |(n : ℝ)|) * ‖c n‖ := by
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  let r := |(n : ℝ)|
  let T := ∑' k, periodicModeFourierMass 0 q n k
  let S := ∑' k, periodicModeFourierTail 0 q n k
  have h₀ : n ≠ 0 := by
    intro h
    subst n
    simp only [Int.cast_zero, abs_zero] at hn
    linarith [le_max_left 5 (8 * |q| + 2)]
  have hr : 0 < r := abs_pos.mpr (by exact_mod_cast h₀)
  have he : T = 2 * ‖c n‖ + S := by
    have H := periodicModeFourierMass_eq_add_tail (s := 0) le_rfl q h₀
    rw [norm_periodicWeightedMathieuMode_apply_self le_rfl q h₀] at H
    simpa only [T, S, c, periodicModeFourierMass, periodicFourierWeight, zero_mul,
      Real.exp_zero, mul_one] using H
  have hg (k : ℤ) := abs_periodicModeGap_ge (q := q) (n := n) (k := k) (ρ := 2 * |q| + 1)
    (by linarith) (by linarith [le_max_right 5 (8 * |q| + 2), abs_nonneg q])
  have hs : S ≤ (4 * |q| / r) * T := by
    have H := periodicModeFourierTail_sum_le (s := 0) le_rfl q n (half_pos hr) hg
    simp only [mul_zero, Real.exp_zero, mul_one] at H
    convert H using 2
    ring
  have hT : 0 < T := by
    obtain ⟨k, hk⟩ := periodicMathieuMode_coeff_ne_zero q n
    have H := (summable_periodicModeFourierMass (s := 0) le_rfl q n).le_tsum k
      (fun j _ => periodicModeFourierMass_nonneg 0 q n j)
    exact (mul_pos (norm_pos_iff.mpr hk) (periodicFourierWeight_pos _ _)).trans_le H
  have hh : T ≤ 4 * ‖c n‖ := by
    have H := (div_le_iff₀ hr).mpr
      (show 4 * |q| ≤ (1 / 2 : ℝ) * r by linarith [le_max_right 5 (8 * |q| + 2)])
    linarith [mul_le_mul_of_nonneg_right H hT.le]
  refine ⟨norm_pos_iff.mp (by linarith), fun k hk => ?_⟩
  have hkk := (summable_periodicModeFourierTail (s := 0) le_rfl q n).le_tsum k
    (fun j _ => by
      by_cases hj : j.natAbs = n.natAbs
      · simp [periodicModeFourierTail, hj]
      · simpa only [periodicModeFourierTail, hj, ↓reduceIte] using
          periodicModeFourierMass_nonneg 0 q n j)
  have hle : ‖c k‖ ≤ S := by
    simpa only [periodicModeFourierTail, hk, ↓reduceIte, periodicModeFourierMass,
      periodicFourierWeight, zero_mul, Real.exp_zero, mul_one, c, S] using hkk
  calc
    ‖c k‖ ≤ (4 * |q| / r) * T := hle.trans hs
    _ ≤ (4 * |q| / r) * (4 * ‖c n‖) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Bound the result of eliminating two adjacent modes. -/
private theorem norm_two_neighbor_elimination_le {q a dl dr : ℝ} {L l c r R : ℂ}
    (hdl : dl ≠ 0) (hdr : dr ≠ 0)
    (he : (a : ℂ) * c = (q : ℂ) * (l + r))
    (heL : (dl : ℂ) * l = (q : ℂ) * (L + c))
    (heR : (dr : ℂ) * r = (q : ℂ) * (c + R)) :
    ‖(a : ℂ) * c‖ ≤ |q| ^ 2 *
      ((|dl + dr| / (|dl| * |dr|)) * ‖c‖ + ‖L‖ / |dl| + ‖R‖ / |dr|) := by
  have hform : (a : ℂ) * c =
      (q : ℂ) ^ 2 * (((dl + dr : ℝ) : ℂ) / ((dl : ℂ) * dr) * c +
        L / dl + R / dr) := by
    have hL : l = ((q : ℂ) * (L + c)) / dl :=
      (eq_div_iff (ofReal_ne_zero.mpr hdl)).mpr (by rw [mul_comm]; exact heL)
    have hR : r = ((q : ℂ) * (c + R)) / dr :=
      (eq_div_iff (ofReal_ne_zero.mpr hdr)).mpr (by rw [mul_comm]; exact heR)
    rw [he, hL, hR]
    push_cast
    field_simp [ofReal_ne_zero.mpr hdl, ofReal_ne_zero.mpr hdr]
    ring
  rw [hform, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let X : ℂ := ((dl + dr : ℝ) : ℂ) / ((dl : ℂ) * dr) * c
  let Y : ℂ := L / dl
  let Z : ℂ := R / dr
  change ‖X + Y + Z‖ ≤ _
  exact ((norm_add_le (X + Y) Z).trans (add_le_add (norm_add_le X Y) le_rfl)).trans_eq
    (by simp only [X, Y, Z, norm_mul, norm_div, norm_real, Real.norm_eq_abs])

/-- Control the deviation from a square by the neighboring mode estimate. -/
private theorem abs_sub_sq_of_two_neighbor_bound {q r dl dr a : ℝ} {c L R : ℂ}
    (hr : 0 < r) (hl : r / 2 ≤ |dl|) (hr' : r / 2 ≤ |dr|) (hd : |dl + dr| ≤ 4 * |q| + 10)
    (hp : 0 < ‖c‖) (hcL : ‖L‖ ≤ (16 * |q| / r) * ‖c‖)
    (hcR : ‖R‖ ≤ (16 * |q| / r) * ‖c‖)
    (hbound : ‖(a : ℂ) * c‖ ≤
      |q| ^ 2 * ((|dl + dr| / (|dl| * |dr|)) * ‖c‖ + ‖L‖ / |dl| + ‖R‖ / |dr|)) :
    |a| ≤ |q| ^ 2 * (80 * |q| + 48) / r ^ 2 := by
  have hd₁ : |dl + dr| / (|dl| * |dr|) ≤ (4 * |q| + 10) / (r / 2 * (r / 2)) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul hl hr' (by positivity) (abs_nonneg _)) |>.trans
      (div_le_div_of_nonneg_right hd (by positivity))
  have hd₂ : ‖L‖ / |dl| ≤ (16 * |q| / r) * ‖c‖ / (r / 2) :=
    (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) hl).trans
      (div_le_div_of_nonneg_right hcL (by positivity))
  have hd₃ : ‖R‖ / |dr| ≤ (16 * |q| / r) * ‖c‖ / (r / 2) :=
    (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) hr').trans
      (div_le_div_of_nonneg_right hcR (by positivity))
  rw [norm_mul, norm_real, Real.norm_eq_abs] at hbound
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ ≤ _ := hbound
    _ ≤ |q| ^ 2 * ((4 * |q| + 10) / (r / 2 * (r / 2)) * ‖c‖ +
          (16 * |q| / r) * ‖c‖ / (r / 2) + (16 * |q| / r) * ‖c‖ / (r / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hd₁ hp.le) hd₂) hd₃) (sq_nonneg _)
    _ ≤ _ := by
      have he :
          |q| ^ 2 * ((4 * |q| + 10) / (r / 2 * (r / 2)) * ‖c‖ +
                (16 * |q| / r) * ‖c‖ / (r / 2) + (16 * |q| / r) * ‖c‖ / (r / 2)) =
            |q| ^ 2 * (80 * |q| + 40) / r ^ 2 * ‖c‖ := by
        field_simp [hr.ne']
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
          (sq_nonneg r)) hp.le

/-- Inverse square bound on the difference between the periodic eigenvalue and n². -/
private theorem abs_sub_sq_periodicMathieuEigenvalue_le {q : ℝ} {n : ℤ}
    (hn : max 5 (8 * |q| + 2) < |(n : ℝ)|) :
    |periodicMathieuEigenvalue q n - (n : ℝ) ^ 2| ≤
      |q| ^ 2 * (80 * |q| + 48) / |(n : ℝ)| ^ 2 := by
  let a := periodicMathieuEigenvalue q n
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  let r := |(n : ℝ)|
  let dl : ℝ := a - (n - 2 : ℤ) ^ 2
  let dr : ℝ := a - (n + 2 : ℤ) ^ 2
  have hρ : 2 * |q| < 2 * |q| + 1 := by linarith
  have hnρ : 2 * (2 * |q| + 1) < r := by
    linarith [le_max_right 5 (8 * |q| + 2), abs_nonneg q]
  have hr : 0 < r := by linarith [le_max_left 5 (8 * |q| + 2)]
  have hni : (5 : ℤ) < |n| := by
    exact_mod_cast (show (5 : ℝ) < |(n : ℝ)| from (le_max_left _ _).trans_lt hn)
  have hn' : n < -5 ∨ 5 < n := by
    rcases le_or_gt 0 n with hn' | hn'
    · right; rwa [abs_of_nonneg hn'] at hni
    · left; rw [abs_of_neg hn'] at hni; omega
  have hk (j : ℤ) (hj : j = 2 ∨ j = -2 ∨ j = 4 ∨ j = -4) :
      (n + j).natAbs ≠ n.natAbs := by
    intro h
    rcases hj with rfl | rfl | rfl | rfl <;>
      rcases Int.natAbs_eq_natAbs_iff.mp h with h | h <;> omega
  have hg (k : ℤ) := abs_periodicModeGap_ge (q := q) (n := n) (k := k) hρ hnρ
  have hl : r / 2 ≤ |dl| := by
    simpa only [dl, a, sub_eq_add_neg] using hg (n + -2) (hk (-2) (by simp))
  have hr' : r / 2 ≤ |dr| := hg (n + 2) (hk 2 (by simp))
  have hdl : dl ≠ 0 := abs_ne_zero.mp ((half_pos hr).trans_le hl).ne'
  have hdr : dr ≠ 0 := abs_ne_zero.mp ((half_pos hr).trans_le hr').ne'
  have hs := periodicMathieuEigenvalue_abs_sub_sq_lt (n := n) hρ hnρ
  have hd : |dl + dr| ≤ 4 * |q| + 10 := by
    have he : dl + dr = 2 * (a - (n : ℝ) ^ 2) - 8 := by
      simp only [dl, dr, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    linarith
  obtain ⟨hc, htail⟩ := periodicMode_fourierCoeff_offcenter_le hn
  have hcL : ‖c (n - 4)‖ ≤ (16 * |q| / r) * ‖c n‖ :=
    htail _ (by simpa only [sub_eq_add_neg] using hk (-4) (by simp))
  have hcR : ‖c (n + 4)‖ ≤ (16 * |q| / r) * ‖c n‖ := htail _ (hk 4 (by simp))
  have hrec (k : ℤ) : ((a - (k : ℝ) ^ 2 : ℝ) : ℂ) * c k =
      q * (c (k - 2) + c (k + 2)) := by
    push_cast
    exact mathieuMode_fourierRecurrence (isMathieuSolution_periodicMathieuMode q n)
      (periodicMathieuMode_periodic q n) k
  have he := hrec n
  have heL := hrec (n - 2)
  have heR := hrec (n + 2)
  rw [show n - 2 - 2 = n - 4 by omega, sub_add_cancel] at heL
  rw [add_sub_cancel_right, show n + 2 + 2 = n + 4 by omega] at heR
  change (dl : ℂ) * c (n - 2) = _ at heL
  change (dr : ℂ) * c (n + 2) = _ at heR
  have hp : ‖c n‖ > 0 := norm_pos_iff.mpr hc
  have hbound := norm_two_neighbor_elimination_le hdl hdr he heL heR
  exact abs_sub_sq_of_two_neighbor_bound hr hl hr' hd hp hcL hcR hbound

end DLMF.Mathieu
