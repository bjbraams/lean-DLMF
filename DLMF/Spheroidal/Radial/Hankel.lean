/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Spheroidal.Basic.EquationAndSpectralData
import DLMF.Bessel.Elementary
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.SecondKind

/-!
# Spherical Hankel functions in the spheroidal expansion

The order recurrence (DLMF 10.51.1) and the formulas at half-integer order give
`ψ^{(3,4)}_ν(w)` as an exponential times a finite Laurent polynomial. The recurrence gives a
degree-dependent majorant uniform for bounded `1/w`, used in the radial asymptotics (DLMF 30.11.6).
-/

noncomputable section

open Complex Set
open scoped Real

namespace DLMF.Spheroidal
open DLMF.Bessel

/-- The recurrence 10.6.1 for `Y_ν` at non-integer `ν`, for every `z ≠ 0`. -/
private lemma besselY_add_sub_of_not_int {ν z : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (hz : z ≠ 0) :
    (2 * ν / z) * DLMF.Bessel.besselY ν z =
      DLMF.Bessel.besselY (ν - 1) z + DLMF.Bessel.besselY (ν + 1) z := by
  have hν1 : ∀ k : ℤ, ν - 1 ≠ k := fun k h => hν (k + 1) (by push_cast; linear_combination h)
  have hν2 : ∀ k : ℤ, ν + 1 ≠ k := fun k h => hν (k - 1) (by push_cast; linear_combination h)
  have hs : sin (ν * π) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
    exact hν k (by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp at hk; exact hk)
  rw [DLMF.Bessel.besselY_eq_of_not_int hν, DLMF.Bessel.besselY_eq_of_not_int hν1,
    DLMF.Bessel.besselY_eq_of_not_int hν2]
  simp only [DLMF.Bessel.besselD]
  have e1 : sin ((ν - 1) * π) = -sin (ν * π) := by
    rw [sub_mul, one_mul, Complex.sin_sub_pi]
  have e2 : sin ((ν + 1) * π) = -sin (ν * π) := by
    rw [add_mul, one_mul, Complex.sin_add_pi]
  have e3 : cos ((ν - 1) * π) = -cos (ν * π) := by
    rw [sub_mul, one_mul, Complex.cos_sub_pi]
  have e4 : cos ((ν + 1) * π) = -cos (ν * π) := by
    rw [add_mul, one_mul, Complex.cos_add_pi]
  rw [e1, e2, e3, e4]
  have hJ := DLMF.Bessel.besselJ_add_sub (ν := ν) hz
  have hJ' := DLMF.Bessel.besselJ_add_sub (ν := -ν) hz
  rw [show -ν - 1 = -(ν + 1) by ring, show -ν + 1 = -(ν - 1) by ring] at hJ'
  have key : (2 * ν / z) * (besselJ ν z * cos (ν * π) - besselJ (-ν) z) =
      -((besselJ (ν - 1) z * -cos (ν * π) - besselJ (-(ν - 1)) z) +
        (besselJ (ν + 1) z * -cos (ν * π) - besselJ (-(ν + 1)) z)) := by
    linear_combination cos (ν * π) * hJ + hJ'
  rw [div_neg, div_neg, ← mul_div_assoc, key]
  ring


/-- The recurrence of the spherical Bessel functions `ψ^{(j)}`, `j = 2, 3, 4` (DLMF 10.51.1). -/
private lemma spheroidalPsi_recurrence {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (N : ℕ) {w : ℂ}
    (hw : w ≠ 0) :
    spheroidalPsi j N w + spheroidalPsi j (N + 2) w =
      (2 * N + 3) / w * spheroidalPsi j (N + 1) w := by
  set ν : ℂ := ((N + 1 : ℕ) : ℂ) + 1 / 2 with hν
  have hνZ : ∀ k : ℤ, ν ≠ k := by
    intro k h
    have h2 := congrArg (fun x : ℂ => 2 * x) h
    simp only [hν] at h2
    have : ((2 * (N + 1) + 1 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
      push_cast at h2 ⊢; linear_combination h2
    have := Int.cast_injective this
    omega
  have e1 : ((N : ℕ) : ℂ) + 1 / 2 = ν - 1 := by simp only [hν]; push_cast; ring
  have e2 : ((N + 2 : ℕ) : ℂ) + 1 / 2 = ν + 1 := by simp only [hν]; push_cast; ring
  have e3 : (2 * (N : ℂ) + 3) = 2 * ν := by simp only [hν]; push_cast; ring
  have hj1 : j ≠ 1 := by omega
  simp only [spheroidalPsi, hj1, ↓reduceIte]
  rw [e1, e2, ← hν, e3]
  have hJ := DLMF.Bessel.besselJ_add_sub (ν := ν) hw
  have hY := besselY_add_sub_of_not_int hνZ hw
  rcases hj with rfl | rfl | rfl <;> simp only [spheroidalCylinder]
  · linear_combination (-((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ)) * hY
  · linear_combination (-((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ)) * (hJ + I * hY)
  · linear_combination (-((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ)) * (hJ - I * hY)

/-- Product of the two principal half-order prefactors. -/
private lemma halfOrder_prefactor_mul {w : ℂ} (hw : w ≠ 0) :
    ((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * (2 / ((π : ℂ) * w)) ^ (1 / 2 : ℂ) = w⁻¹ := by
  let a : ℝ := π / 2
  let b : ℝ := 2 / π
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a * b = 1 := by dsimp [a, b]; field_simp
  have h1 : (π : ℂ) / (2 * w) = a * w⁻¹ := by dsimp [a]; push_cast; ring
  have h2 : (2 : ℂ) / ((π : ℂ) * w) = b * w⁻¹ := by dsimp [b]; push_cast; ring
  have hi : w⁻¹ ≠ 0 := inv_ne_zero hw
  rw [h1, h2, Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') hi),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hb.ne') hi), ← exp_add,
    log_ofReal_mul ha hi, log_ofReal_mul hb hi]
  have hlog : (Real.log a : ℂ) + (Real.log b : ℂ) = 0 := by
    rw [← ofReal_add, ← Real.log_mul ha.ne' hb.ne', hab, Real.log_one, ofReal_zero]
  rw [show ((Real.log a : ℂ) + log w⁻¹) * (1 / 2) +
    ((Real.log b : ℂ) + log w⁻¹) * (1 / 2) = log w⁻¹ by linear_combination hlog / 2,
    exp_log hi]

/-- Convert half-order identities to spherical normalization. -/
private lemma sphericalHalfOrder {w s : ℂ} (hw : w ≠ 0) {H : ℂ → ℂ}
    (hH₀ : H (1 / 2) = -s * (2 / ((π : ℂ) * w)) ^ (1 / 2 : ℂ) * exp (s * w))
    (hHneg : H (-(1 / 2)) = (2 / ((π : ℂ) * w)) ^ (1 / 2 : ℂ) * exp (s * w))
    (hR : 1 / w * H (1 / 2) = H (-(1 / 2)) + H (3 / 2)) :
    ((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * H (1 / 2) = -s * exp (s * w) / w ∧
      ((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * H (3 / 2) =
        -(exp (s * w) / w) * (1 + s / w) := by
  let P := ((π : ℂ) / (2 * w)) ^ (1 / 2 : ℂ)
  let U := (2 / ((π : ℂ) * w)) ^ (1 / 2 : ℂ)
  have hnorm : P * U = w⁻¹ := halfOrder_prefactor_mul hw
  have hzero : P * H (1 / 2) = -s * exp (s * w) / w := by
    rw [hH₀, show P * (-s * U * exp (s * w)) = -s * (P * U) * exp (s * w) by ring, hnorm]
    ring
  have hminus : P * H (-(1 / 2)) = exp (s * w) / w := by
    rw [hHneg, show P * (U * exp (s * w)) = (P * U) * exp (s * w) by ring, hnorm]
    ring
  refine ⟨hzero, ?_⟩
  have hh : 1 / w * (P * H (1 / 2)) = P * H (-(1 / 2)) + P * H (3 / 2) := by
    linear_combination P * hR
  rw [hzero, hminus] at hh
  linear_combination -hh

/-- Base cases for the two spherical Hankel waves on the slit plane. -/
private lemma spheroidalPsi_hankel_base {j : ℕ} (hj : j = 3 ∨ j = 4) {w : ℂ}
    (hw : w ∈ slitPlane) :
    let s : ℂ := if j = 3 then I else -I
    spheroidalPsi j 0 w = -s * exp (s * w) / w ∧
      spheroidalPsi j 1 w = -(exp (s * w) / w) * (1 + s / w) := by
  rcases hj with rfl | rfl
  · have hR := hankelH1_add_sub (1 / 2) hw
    norm_num at hR
    have hb := sphericalHalfOrder (H := fun ν => hankelH1 ν w) (s := I)
      (slitPlane_ne_zero hw) (hankelH1_half hw) (hankelH1_neg_half hw)
      (by simpa only [one_div] using hR)
    simpa [spheroidalPsi, spheroidalCylinder, hankelH1,
      show (1 + 2⁻¹ : ℂ) = 3 / 2 by ring] using hb
  · have hR := hankelH2_add_sub (1 / 2) hw
    norm_num at hR
    have hb := sphericalHalfOrder (H := fun ν => hankelH2 ν w) (s := -I) (slitPlane_ne_zero hw)
      (by simpa [neg_mul] using hankelH2_half hw)
      (by simpa [neg_mul] using hankelH2_neg_half hw) (by simpa only [one_div] using hR)
    simpa [spheroidalPsi, spheroidalCylinder, hankelH2,
      show (1 + 2⁻¹ : ℂ) = 3 / 2 by ring] using hb

/-- Polynomial factor of a spherical Hankel wave in the reciprocal argument. -/
private def hankelPolynomial (s : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, u => 1 + s * u
  | N + 2, u => hankelPolynomial s N u + s * (2 * N + 3) * u * hankelPolynomial s (N + 1) u

/-- Polynomial representation of each spherical Hankel wave on the slit plane. -/
private lemma spheroidalPsi_hankel_eq {j : ℕ} (hj : j = 3 ∨ j = 4) {w : ℂ}
    (hw : w ∈ slitPlane) (N : ℕ) :
    let s : ℂ := if j = 3 then I else -I
    spheroidalPsi j N w = (-s) ^ (N + 1) * (exp (s * w) / w) * hankelPolynomial s N w⁻¹ := by
  let s : ℂ := if j = 3 then I else -I
  have hs : (-s) ^ 2 = -1 := by rcases hj with rfl | rfl <;> simp [s, I_sq]
  have hb := spheroidalPsi_hankel_base hj hw
  change spheroidalPsi j N w = (-s) ^ (N + 1) * (exp (s * w) / w) * hankelPolynomial s N w⁻¹
  induction N using Nat.twoStepInduction with
  | zero =>
    rw [pow_one, hankelPolynomial, mul_one, ← mul_div_assoc]
    exact hb.1
  | one => rw [hb.2, hankelPolynomial]; simp [s, hs, div_eq_mul_inv]
  | more N h₀ h₁ =>
    have he := spheroidalPsi_recurrence (show j = 2 ∨ j = 3 ∨ j = 4 from Or.inr hj)
      N (slitPlane_ne_zero hw)
    rw [h₀, h₁] at he
    rw [hankelPolynomial, show N + 2 + 1 = N + 1 + 2 by omega, pow_add, hs]
    rw [show N + 1 + 1 = N + 1 + 1 by rfl, pow_succ (-s) (N + 1)] at he
    simp only [div_eq_mul_inv] at he ⊢
    linear_combination he


/-- Product majorant for the Hankel polynomials on a disk. -/
private def hankelPolynomialMajorant (R : ℝ) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range N, ((2 * (i : ℝ) + 1) * R + 1)

/-- Recurrence for the product majorant. -/
private lemma hankelPolynomialMajorant_succ (R : ℝ) (N : ℕ) :
    hankelPolynomialMajorant R (N + 1) = hankelPolynomialMajorant R N * ((2 * N + 1) * R + 1) := by
  simp [hankelPolynomialMajorant, Finset.prod_range_succ]

/-- Positivity of the majorant at nonnegative radii. -/
private lemma hankelPolynomialMajorant_pos {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    0 < hankelPolynomialMajorant R N := by
  unfold hankelPolynomialMajorant
  exact Finset.prod_pos fun i _ => by positivity

/-- Monotonicity of the majorant in the degree. -/
private lemma hankelPolynomialMajorant_mono {R : ℝ} (hR : 0 ≤ R) :
    Monotone (hankelPolynomialMajorant R) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [hankelPolynomialMajorant_succ]
  exact le_mul_of_one_le_right (hankelPolynomialMajorant_pos hR i).le
    (le_add_of_nonneg_left (by positivity))

/-- Norm of the recurrence contribution for a unit phase. -/
private lemma norm_hankelPolynomial_recurrence_term {s u : ℂ} (hs : ‖s‖ = 1) (N : ℕ) :
    ‖s * (2 * N + 3) * u * hankelPolynomial s (N + 1) u‖ =
      (2 * (N : ℝ) + 3) * ‖u‖ * ‖hankelPolynomial s (N + 1) u‖ := by
  have hcast : 2 * (N : ℂ) + 3 = ((2 * (N : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
  simp only [norm_mul, hs, one_mul, hcast, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) + 3)]

/-- Disk bound for the deviation of a Hankel polynomial from one. -/
private lemma norm_hankelPolynomial_sub_one_le {s u : ℂ} (hs : ‖s‖ = 1) {R : ℝ} (hu : ‖u‖ ≤ R)
    (N : ℕ) : ‖hankelPolynomial s N u‖ ≤ hankelPolynomialMajorant R N ∧
      ‖hankelPolynomial s N u - 1‖ ≤ (N + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R N * ‖u‖ := by
  let B := hankelPolynomialMajorant R
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have hB := hankelPolynomialMajorant_pos hR
  have hmono := hankelPolynomialMajorant_mono hR
  change ‖hankelPolynomial s N u‖ ≤ B N ∧ ‖hankelPolynomial s N u - 1‖ ≤ (N + 1 : ℝ) ^ 2 * B N * ‖u‖
  induction N using Nat.twoStepInduction with
  | zero => simp [B, hankelPolynomial, hankelPolynomialMajorant]
  | one =>
    simp only [B, hankelPolynomial, hankelPolynomialMajorant, Finset.prod_range_one, Nat.cast_zero,
      mul_zero, zero_add, Nat.cast_one, add_sub_cancel_left, norm_mul, hs, one_mul]
    constructor
    · exact (norm_add_le _ _).trans (by rw [norm_one, norm_mul, hs, one_mul]; linarith)
    · exact le_mul_of_one_le_left (norm_nonneg _)
        (by nlinarith : (1 : ℝ) ≤ (1 + 1) ^ 2 * (R + 1))
  | more N h₀ h₁ =>
    have hnext : B (N + 2) = B (N + 1) * ((2 * N + 3) * R + 1) := by
      simp only [B]
      rw [show N + 2 = (N + 1) + 1 by omega, hankelPolynomialMajorant_succ]
      push_cast
      ring
    have hab := hmono (show N ≤ N + 1 by omega)
    have hab' := hmono (show N + 1 ≤ N + 2 by omega)
    rw [hankelPolynomial]
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_hankelPolynomial_recurrence_term hs, hnext]
      calc _ ≤ B (N + 1) + (2 * (N : ℝ) + 3) * R * B (N + 1) := by
               gcongr
               · exact h₀.1.trans hab
               · exact h₁.1
        _ = _ := by ring
    · rw [show ∀ x y : ℂ, x + y - 1 = (x - 1) + y by intros; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_hankelPolynomial_recurrence_term hs]
      calc
        _ ≤ ((N + 1 : ℝ) ^ 2 * B (N + 2) * ‖u‖) +
            (2 * (N : ℝ) + 3) * ‖u‖ * B (N + 2) := by
          gcongr
          · exact h₀.2.trans (by gcongr; exact hab.trans hab')
          · exact h₁.1.trans hab'
        _ = ((N + 1 : ℝ) ^ 2 + (2 * (N : ℝ) + 3)) * B (N + 2) * ‖u‖ := by ring
        _ ≤ _ := by
          rw [mul_assoc, mul_assoc ((↑(N + 2) + 1 : ℝ) ^ 2)]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hB (N + 2)).le (norm_nonneg _))
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) N]


end DLMF.Spheroidal
