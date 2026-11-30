/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.Basic.Connections
import DLMFMathlib.Analysis.Complex.Sqrt
import DLMF.Airy.ErrorBoundTools
import DLMF.Airy.Basic.Properties

/-!
# Complex Airy envelopes

The three weights select their principal fractional power after rotating the
argument into their own sector. These real weights are continuous across their
opposite rays; their branch choices are separate from logarithmic continuation
of analytic solutions. The two error constants are actual finite suprema.
The uniform whole-plane Airy bounds control the densities outside a ball; continuity
handles the compact interior.
Rotation and reflection identify the sectorial images at every index.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§8.3, (8.07)–(8.12), pp. 415–416, used in Theorem 9.1, pp. 417–418.
-/

public noncomputable section

open Complex Set
open scoped Real

namespace DLMF.Airy.ComplexEnvelope

/-- The cubic rotation taking sector `j` to the positive sector. The index is
periodic modulo three. Olver, Chapter 11, §8.1, pp. 413–414. -/
@[expose]
def rotation (j : ℤ) : ℂ := exp (-2 * Real.pi * I * j / 3)

/-- The defining cubic root of unity. -/
theorem rotation_def (j : ℤ) : rotation j = exp (-2 * Real.pi * I * j / 3) := rfl

/-- The canonical Airy rotations respect addition of sector indices. -/
theorem rotation_add (j k : ℤ) : rotation (j + k) = rotation j * rotation k := by
  simp only [rotation, Int.cast_add]
  rw [← exp_add]
  congr 1
  ring

/-- Every canonical Airy rotation has modulus one. -/
theorem norm_rotation (j : ℤ) : ‖rotation j‖ = 1 := by
  rw [rotation, norm_exp]
  simp

/-- Every canonical Airy rotation is a cubic root of unity. -/
theorem rotation_pow_three (j : ℤ) : rotation j ^ 3 = 1 := by
  have he : rotation j = exp (-(2 * Real.pi * I / 3)) ^ j := by
    rw [← exp_int_mul]
    dsimp only [rotation]
    congr 1
    ring
  rw [he, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast,
    omega_recip_cube, one_zpow]

/-- The canonical Airy rotation is periodic with period three in the sector index. -/
theorem rotation_add_three (j : ℤ) : rotation (j + 3) = rotation j := by
  rw [rotation_add]
  have hthree : rotation 3 = 1 := by
    dsimp only [rotation]
    rw [show -2 * (Real.pi : ℂ) * I * (3 : ℤ) / 3 = -(2 * Real.pi * I) by
      push_cast; ring, exp_neg, exp_two_pi_mul_I, inv_one]
  rw [hthree, mul_one]

/-- The canonical recessive Airy solution in sector `j`. Olver, Chapter 11,
§8.1, pp. 413–414. -/
@[expose]
def solution (j : ℤ) (z : ℂ) : ℂ := airyAi (rotation j * z)

/-- The defining rotated Airy solution. -/
theorem solution_def (j : ℤ) (z : ℂ) : solution j z = airyAi (rotation j * z) := rfl

/-- The derivative with respect to the physical argument, including its rotation
factor. Olver, Chapter 11, §8.3, (8.09), p. 415. -/
@[expose]
def derivative (j : ℤ) (z : ℂ) : ℂ := rotation j * airyAiDeriv (rotation j * z)

/-- The defining physical derivative. -/
theorem derivative_def (j : ℤ) (z : ℂ) :
    derivative j z = rotation j * airyAiDeriv (rotation j * z) := rfl

/-- The closed recessive sector `S_j`, with opening `2pi/3`.
Olver, Chapter 11, §8.1, p. 413. -/
@[expose]
def sector (j : ℤ) : Set ℂ := {z | |arg (rotation j * z)| ≤ Real.pi / 3}

/-- The defining equation of `sector`. -/
theorem sector_def (j : ℤ) : sector j = {z | |arg (rotation j * z)| ≤ Real.pi / 3} := rfl

/-- Membership in the closed canonical Airy sector. -/
theorem mem_sector (j : ℤ) (z : ℂ) : z ∈ sector j ↔
    |arg (rotation j * z)| ≤ Real.pi / 3 := Iff.rfl

/-- The weight `E_j`, at least one in `S_j` and at most one in the adjacent
sectors. The rotated principal power fixes the branch in each sector separately.
Olver, Chapter 11, §8.3, (8.07), p. 415. -/
@[expose]
def weight (j : ℤ) (z : ℂ) : ℝ :=
  Real.exp (((2 / 3 : ℂ) * (rotation j * z) ^ (3 / 2 : ℂ)).re)

/-- The defining real exponential weight. -/
theorem weight_def (j : ℤ) (z : ℂ) : weight j z =
    Real.exp (((2 / 3 : ℂ) * (rotation j * z) ^ (3 / 2 : ℂ)).re) := rfl

/-- Every complex Airy weight is positive. -/
theorem weight_pos (j : ℤ) (z : ℂ) : 0 < weight j z := Real.exp_pos _

/-- The complex Airy modulus `M_j`. Olver, Chapter 11, (8.08), p. 415. -/
@[expose]
def modulus (j : ℤ) (z : ℂ) : ℝ := Real.sqrt
  ((weight (j + 1) z * ‖solution (j + 1) z‖) ^ 2 +
    (weight (j - 1) z * ‖solution (j - 1) z‖) ^ 2)

/-- The defining weighted adjacent-solution modulus. -/
theorem modulus_def (j : ℤ) (z : ℂ) : modulus j z = Real.sqrt
    ((weight (j + 1) z * ‖solution (j + 1) z‖) ^ 2 +
      (weight (j - 1) z * ‖solution (j - 1) z‖) ^ 2) := rfl

/-- The complex derivative modulus `N_j`. Olver, Chapter 11, (8.09), p. 415. -/
@[expose]
def derivativeModulus (j : ℤ) (z : ℂ) : ℝ := Real.sqrt
  ((weight (j + 1) z * ‖derivative (j + 1) z‖) ^ 2 +
    (weight (j - 1) z * ‖derivative (j - 1) z‖) ^ 2)

/-- The defining weighted derivative modulus. -/
theorem derivativeModulus_def (j : ℤ) (z : ℂ) : derivativeModulus j z = Real.sqrt
    ((weight (j + 1) z * ‖derivative (j + 1) z‖) ^ 2 +
      (weight (j - 1) z * ‖derivative (j - 1) z‖) ^ 2) := rfl

/-- The source constant `upsilon_1`, using index zero; all three indices give
this same supremum. Olver, Chapter 11, (8.11), pp. 415–416. -/
@[expose]
def firstErrorConstant : ℝ := sSup
  ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus 0 z ^ 2) '' (sector (-1) ∪ sector 1))

/-- The defining supremum of the first constant. -/
theorem firstErrorConstant_def : firstErrorConstant = sSup
    ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus 0 z ^ 2) ''
      (sector (-1) ∪ sector 1)) := rfl

/-- The source constant `upsilon_2`, with the equivalent adjacent choice supplied
by the reflection/rotation symmetries. Olver, Chapter 11, (8.12), pp. 415–416. -/
@[expose]
def secondErrorConstant : ℝ := sSup
  ((fun z : ℂ => Real.pi * weight (-1) z * modulus 0 z * Real.sqrt ‖z‖ * ‖solution (-1) z‖) ''
    (sector (-1) ∪ sector 1))

/-- The defining supremum of the second constant. -/
theorem secondErrorConstant_def : secondErrorConstant = sSup
    ((fun z : ℂ => Real.pi * weight (-1) z * modulus 0 z * Real.sqrt ‖z‖ * ‖solution (-1) z‖) ''
      (sector (-1) ∪ sector 1)) := rfl

/-- The defined derivative and function form an entire Airy solution.
Olver, Chapter 11, §8.1, pp. 413–414. -/
theorem isAirySolution_solution (j : ℤ) : IsAirySolution (solution j) (derivative j) := by
  exact isAirySolution_rotated (rotation_pow_three j)

/-- Adjacent canonical Airy solutions have Wronskian modulus `1/(2pi)`.
Olver, Chapter 11, Exercise 8.1, p. 416. -/
theorem norm_wronskian_solution_adjacent (j : ℤ) (z : ℂ) :
    ‖solution j z * derivative (j + 1) z - derivative j z * solution (j + 1) z‖ =
      1 / (2 * Real.pi) := by
  have hw := (isAirySolution_solution j).wronskian_eq
    (isAirySolution_solution (j + 1)) z
  simp only [solution, derivative, mul_zero] at hw
  have hvalue : solution j z * derivative (j + 1) z -
      derivative j z * solution (j + 1) z =
        rotation j * (rotation 1 - 1) * (airyAi 0 * airyAiDeriv 0) := by
    dsimp only [solution, derivative]
    rw [hw, rotation_add]
    ring
  have hdifference : ‖rotation 1 - 1‖ = Real.sqrt 3 := by
    have hr : rotation 1 = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * I := by
      dsimp only [rotation]
      rw [Int.cast_one, mul_one, show (-2 * (Real.pi : ℂ) * I / 3) =
        -(2 * Real.pi * I / 3) by ring]
      exact exp_neg_two_pi_I_div_three
    rw [hr]
    apply sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)|>.mp
    rw [← normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hvalue, norm_mul, norm_mul, norm_rotation, one_mul, hdifference,
    airyAi_zero_mul_airyAiDeriv_zero, norm_div, norm_neg]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  simp only [norm_one, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp

/-- The weights and both moduli are continuous and positive on the whole plane.
Olver, Chapter 11, §8.3, (8.07)–(8.10), pp. 415–416. -/
theorem envelope_properties (j : ℤ) : Continuous (weight j) ∧ Continuous (modulus j) ∧
    Continuous (derivativeModulus j) ∧ ∀ z, 0 < modulus j z ∧ 0 < derivativeModulus j z := by
  have hweight (k : ℤ) : Continuous (weight k) := by
    have hphase := Complex.continuous_re_cpow_three_div_two.comp
      (continuous_const.mul continuous_id : Continuous (fun z : ℂ => rotation k * z))
    apply Real.continuous_exp.comp
    convert (continuous_const (y := (2 / 3 : ℝ))).mul hphase using 1
    funext z
    norm_num [mul_re]
  have hsolution (k : ℤ) : Continuous (solution k) :=
    differentiable_airyAi.continuous.comp (continuous_const.mul continuous_id)
  have hderivative (k : ℤ) : Continuous (derivative k) := by
    have hd : Continuous airyAiDeriv := continuous_iff_continuousAt.mpr
      fun z => (hasDerivAt_airyAiDeriv z).continuousAt
    exact continuous_const.mul (hd.comp (continuous_const.mul continuous_id))
  have hmodulus : Continuous (modulus j) := Real.continuous_sqrt.comp
    (((hweight (j + 1)).mul (hsolution (j + 1)).norm).pow 2 |>.add
      (((hweight (j - 1)).mul (hsolution (j - 1)).norm).pow 2))
  have hderivativeModulus : Continuous (derivativeModulus j) := Real.continuous_sqrt.comp
    (((hweight (j + 1)).mul (hderivative (j + 1)).norm).pow 2 |>.add
      (((hweight (j - 1)).mul (hderivative (j - 1)).norm).pow 2))
  refine ⟨hweight j, hmodulus, hderivativeModulus, fun z => ?_⟩
  have hrot : rotation (j + 2) = rotation (j - 1) := by
    rw [show j + 2 = (j - 1) + 3 by ring, rotation_add_three]
  have hW := norm_wronskian_solution_adjacent (j + 1) z
  have hWpos : 0 < (1 : ℝ) / (2 * Real.pi) := by positivity
  have hsol : solution (j + 1) z ≠ 0 ∨ solution (j - 1) z ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz₂ : solution (j + 1 + 1) z = 0 := by
      dsimp only [solution]
      rw [show j + 1 + 1 = j + 2 by ring, hrot]
      exact hn.2
    rw [hn.1, hz₂, mul_zero, zero_mul, sub_self, norm_zero] at hW
    linarith
  have hder : derivative (j + 1) z ≠ 0 ∨ derivative (j - 1) z ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz₂ : derivative (j + 1 + 1) z = 0 := by
      dsimp only [derivative]
      rw [show j + 1 + 1 = j + 2 by ring, hrot]
      exact hn.2
    rw [hn.1, hz₂, mul_zero, zero_mul, sub_self, norm_zero] at hW
    linarith
  constructor
  · dsimp only [modulus]
    apply Real.sqrt_pos.mpr
    rcases hsol with h | h
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (mul_pos (weight_pos _ _) (norm_pos_iff.mpr h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (mul_pos (weight_pos _ _) (norm_pos_iff.mpr h)))
  · dsimp only [derivativeModulus]
    apply Real.sqrt_pos.mpr
    rcases hder with h | h
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (mul_pos (weight_pos _ _) (norm_pos_iff.mpr h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (mul_pos (weight_pos _ _) (norm_pos_iff.mpr h)))

/-- The source sector signs of the exponential weights.
Olver, Chapter 11, §8.3, (8.07), p. 415. -/
theorem weight_sector_bounds (j : ℤ) (z : ℂ) :
    (z ∈ sector j → 1 ≤ weight j z) ∧
      (z ∈ sector (j - 1) ∪ sector (j + 1) → weight j z ≤ 1) := by
  have hsector (k : ℤ) (hk : z ∈ sector k) :
      ‖rotation k * z‖ ≤ 2 * (rotation k * z).re := by
    have ha : |arg (rotation k * z)| ≤ Real.pi / 3 := hk
    have hc : (1 / 2 : ℝ) ≤ Real.cos (arg (rotation k * z)) := by
      rw [← Real.cos_abs]
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) ha
    have hm := mul_le_mul_of_nonneg_left hc (norm_nonneg (rotation k * z))
    rw [norm_mul_cos_arg] at hm
    linarith
  have hnegative (v : ℂ) (hv : ‖v‖ ≤ 2 * v.re) :
      -(v.re / 2) + Real.sqrt 3 / 2 * |v.im| ≤ ‖v‖ / 2 := by
    have hn := norm_nonneg v
    have hr : 0 ≤ v.re := by linarith
    have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have him : |v.im| ≤ Real.sqrt 3 * ‖v‖ / 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, div_pow, mul_pow, hsqrt]
      nlinarith [mul_nonneg (show 0 ≤ 2 * v.re - ‖v‖ by linarith)
        (show 0 ≤ 2 * v.re + ‖v‖ by positivity)]
    have hm := mul_le_mul_of_nonneg_left him (Real.sqrt_nonneg 3)
    rw [show Real.sqrt 3 * (Real.sqrt 3 * ‖v‖ / 2) =
      (Real.sqrt 3) ^ 2 * ‖v‖ / 2 by ring, hsqrt] at hm
    linarith
  have hrot : rotation 1 = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * I := by
    dsimp only [rotation]
    rw [Int.cast_one, mul_one, show (-2 * (Real.pi : ℂ) * I / 3) =
      -(2 * Real.pi * I / 3) by ring]
    exact exp_neg_two_pi_I_div_three
  have hrotneg : rotation (-1) = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I := by
    dsimp only [rotation]
    rw [Int.cast_neg, Int.cast_one, mul_neg_one]
    rw [show -(-2 * (Real.pi : ℂ) * I) / 3 = 2 * Real.pi * I / 3 by ring]
    exact exp_two_pi_I_div_three
  constructor
  · intro hz
    apply Real.one_le_exp_iff.mpr
    have hp : 0 ≤ ((rotation j * z) ^ (3 / 2 : ℂ)).re := by
      rw [cpow_three_div_two_re]
      exact mul_nonneg (Real.sqrt_nonneg _)
        (by linarith [hsector j hz])
    norm_num [weight, mul_re]
    linarith
  · intro hz
    apply Real.exp_le_one_iff.mpr
    have hnorm (k : ℤ) : ‖rotation k * z‖ = ‖z‖ := by
      rw [norm_mul, norm_rotation, one_mul]
    have hreal : 2 * (rotation j * z).re ≤ ‖rotation j * z‖ := by
      rcases hz with hz | hz
      · have hm := hnegative (rotation (j - 1) * z) (hsector (j - 1) hz)
        have hindex : rotation j * z = rotation 1 * (rotation (j - 1) * z) := by
          rw [← mul_assoc, ← rotation_add, show 1 + (j - 1) = j by ring]
        rw [hnorm j]
        have hre : (rotation j * z).re =
            -((rotation (j - 1) * z).re / 2) +
              Real.sqrt 3 / 2 * (rotation (j - 1) * z).im := by
          rw [hindex, hrot]
          norm_num [mul_re]
          ring
        rw [hre]
        rw [hnorm] at hm
        have ht := mul_le_mul_of_nonneg_left
          (le_abs_self (rotation (j - 1) * z).im) (Real.sqrt_nonneg 3)
        linarith
      · have hm := hnegative (rotation (j + 1) * z) (hsector (j + 1) hz)
        have hindex : rotation j * z = rotation (-1) * (rotation (j + 1) * z) := by
          rw [← mul_assoc, ← rotation_add, show -1 + (j + 1) = j by ring]
        rw [hnorm j]
        have hre : (rotation j * z).re =
            -((rotation (j + 1) * z).re / 2) -
              Real.sqrt 3 / 2 * (rotation (j + 1) * z).im := by
          rw [hindex, hrotneg]
          norm_num [mul_re]
          ring
        rw [hre]
        rw [hnorm] at hm
        have ht := mul_le_mul_of_nonneg_left
          (neg_le_abs (rotation (j + 1) * z).im) (Real.sqrt_nonneg 3)
        linarith
    have hp : ((rotation j * z) ^ (3 / 2 : ℂ)).re ≤ 0 := by
      rw [cpow_three_div_two_re]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (by linarith)
    norm_num [weight, mul_re]
    linarith

/-- Rotation and conjugation preserve the canonical envelope normalizations.
Olver, Chapter 11, (8.07), (8.10), pp. 415–416. -/
theorem rotation_conjugation (j : ℤ) (z : ℂ) :
    weight j (rotation (-1) * z) = weight (j - 1) z ∧
    modulus j (rotation (-1) * z) = modulus (j - 1) z ∧
    derivativeModulus j (rotation (-1) * z) = derivativeModulus (j - 1) z ∧
    weight j (star z) = weight (-j) z ∧ modulus j (star z) = modulus (-j) z ∧
    derivativeModulus j (star z) = derivativeModulus (-j) z := by
  have hrotation (k : ℤ) : rotation k * rotation (-1) = rotation (k - 1) := by
    rw [← rotation_add, sub_eq_add_neg]
  have hconj (k : ℤ) : rotation k = star (rotation (-k)) := by
    dsimp only [rotation]
    rw [Complex.star_def, ← exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_intCast, Int.cast_neg,
      conj_ofReal, conj_I]
    ring
  have hwrotate (k : ℤ) : weight k (rotation (-1) * z) = weight (k - 1) z := by
    dsimp only [weight]
    rw [← mul_assoc, hrotation]
  have hsrotate (k : ℤ) : solution k (rotation (-1) * z) = solution (k - 1) z := by
    dsimp only [solution]
    rw [← mul_assoc, hrotation]
  have hdrotate (k : ℤ) : ‖derivative k (rotation (-1) * z)‖ =
      ‖derivative (k - 1) z‖ := by
    dsimp only [derivative]
    rw [norm_mul, norm_mul, norm_rotation, norm_rotation, one_mul, one_mul,
      ← mul_assoc, hrotation]
  have hwconj (k : ℤ) : weight k (star z) = weight (-k) z := by
    dsimp only [weight]
    rw [hconj, ← star_mul]
    have he := Complex.cpow_three_div_two_conj_re (rotation (-k) * z)
    simp only [mul_re] at he ⊢
    norm_num at he ⊢
    simpa only [mul_comm] using he
  have hsconj (k : ℤ) : ‖solution k (star z)‖ = ‖solution (-k) z‖ := by
    dsimp only [solution]
    rw [hconj, ← star_mul]
    simp only [Complex.star_def, airyAi_conj, norm_conj, mul_comm]
  have hdconj (k : ℤ) : ‖derivative k (star z)‖ = ‖derivative (-k) z‖ := by
    dsimp only [derivative]
    rw [norm_mul, norm_mul, norm_rotation, norm_rotation, one_mul, one_mul,
      hconj, ← star_mul, airyAiDeriv_conj, norm_star]
    rw [mul_comm]
  refine ⟨hwrotate j, ?_, ?_, hwconj j, ?_, ?_⟩
  · dsimp only [modulus]
    rw [hwrotate, hwrotate, hsrotate, hsrotate]
    rw [show j + 1 - 1 = (j - 1) + 1 by ring,
      show j - 1 - 1 = (j - 1) - 1 by ring]
  · dsimp only [derivativeModulus]
    rw [hwrotate, hwrotate, hdrotate, hdrotate]
    rw [show j + 1 - 1 = (j - 1) + 1 by ring,
      show j - 1 - 1 = (j - 1) - 1 by ring]
  · dsimp only [modulus]
    rw [hwconj, hwconj, hsconj, hsconj,
      show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring, add_comm]
  · dsimp only [derivativeModulus]
    rw [hwconj, hwconj, hdconj, hdconj,
      show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring, add_comm]

/-- A normalized weighted Airy solution has a uniform algebraic bound outside a ball,
independently of its canonical sector index. -/
theorem exists_bound_normalized_weighted_solution :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (j : ℤ) (z : ℂ), R ≤ ‖z‖ →
      ‖z‖ ^ (1 / 4 : ℝ) * weight j z * ‖solution j z‖ ≤ C := by
  obtain ⟨C, R, hC, hbound⟩ := UniformBounds.ai_uniform
  refine ⟨C / (2 * Real.sqrt Real.pi), max R 1, by positivity, by positivity, ?_⟩
  intro j z hz
  have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hz)
  have hwne : rotation j * z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_mul, norm_rotation, one_mul]
    exact hn.ne'
  have hnorm : ‖rotation j * z‖ = ‖z‖ := by rw [norm_mul, norm_rotation, one_mul]
  have hb := (hbound (rotation j * z) (by rw [hnorm]; exact (le_max_left R 1).trans hz)
    hwne).1
  have hexp : weight j z * ‖exp (-airyZetaComplex (rotation j * z))‖ = 1 := by
    rw [norm_exp]
    simp only [neg_re]
    dsimp only [weight, airyZetaComplex]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpref : ‖z‖ ^ (1 / 4 : ℝ) * weight j z *
      ‖airyPrefactor .ai (rotation j * z)‖ = 1 / (2 * Real.sqrt Real.pi) := by
    rw [UniformBounds.norm_prefactor_ai, hnorm]
    have hq : ‖z‖ ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    calc
      _ = (weight j z * ‖exp (-airyZetaComplex (rotation j * z))‖) /
          (2 * Real.sqrt Real.pi) := by field_simp [hq]
      _ = _ := by rw [hexp]
  have hweight := weight_pos j z
  calc
    ‖z‖ ^ (1 / 4 : ℝ) * weight j z * ‖solution j z‖ ≤
        ‖z‖ ^ (1 / 4 : ℝ) * weight j z *
          (C * ‖airyPrefactor .ai (rotation j * z)‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * (‖z‖ ^ (1 / 4 : ℝ) * weight j z *
        ‖airyPrefactor .ai (rotation j * z)‖) := by ring
    _ = _ := by rw [hpref]; ring

/-- The normalized squared complex Airy modulus has a global finite upper bound. -/
theorem bddAbove_range_normalized_modulus_sq (j : ℤ) :
    BddAbove (range fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2) := by
  obtain ⟨C, R, hC, hR, hbound⟩ := exists_bound_normalized_weighted_solution
  have hc : Continuous (fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2) :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_norm)).mul
      ((envelope_properties j).2.1.pow 2)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max A (2 * Real.pi * C ^ 2), ?_⟩
  rintro _ ⟨z, rfl⟩
  dsimp only
  by_cases hz : R ≤ ‖z‖
  · have hsq (k : ℤ) : (‖z‖ ^ (1 / 4 : ℝ) * weight k z * ‖solution k z‖) ^ 2 ≤
        C ^ 2 := (sq_le_sq₀ (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (weight_pos k z).le)
          (norm_nonneg _)) hC).mpr (hbound k z hz)
    have hquarter : (‖z‖ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ‖z‖ := by
      rw [← Real.rpow_mul_natCast (norm_nonneg z), Real.sqrt_eq_rpow]
      norm_num
    have he : Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2 = Real.pi *
        ((‖z‖ ^ (1 / 4 : ℝ) * weight (j + 1) z * ‖solution (j + 1) z‖) ^ 2 +
          (‖z‖ ^ (1 / 4 : ℝ) * weight (j - 1) z * ‖solution (j - 1) z‖) ^ 2) := by
      rw [modulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        ← hquarter]
      ring
    rw [he]
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ Real.pi * (C ^ 2 + C ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hsq (j + 1)) (hsq (j - 1))) Real.pi_pos.le
      _ = _ := by ring
  · exact (le_abs_self _).trans ((hA z (by simpa only [Metric.mem_closedBall,
      dist_zero_right] using (le_of_not_ge hz))).trans (le_max_left _ _))

/-- Each weighted adjacent component density is at most the full modulus density. -/
theorem component_error_density_le (j k : ℤ) (hk : k = j + 1 ∨ k = j - 1) (z : ℂ) :
    Real.pi * weight k z * modulus j z * Real.sqrt ‖z‖ * ‖solution k z‖ ≤
      Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2 := by
  have hM := (envelope_properties j).2.2.2 z |>.1
  have hsq : modulus j z ^ 2 =
      (weight (j + 1) z * ‖solution (j + 1) z‖) ^ 2 +
        (weight (j - 1) z * ‖solution (j - 1) z‖) ^ 2 := by
    rw [modulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hcomp : weight k z * ‖solution k z‖ ≤ modulus j z := by
    rcases hk with rfl | rfl <;>
      nlinarith [sq_nonneg (weight (j + 1) z * ‖solution (j + 1) z‖),
        sq_nonneg (weight (j - 1) z * ‖solution (j - 1) z‖),
        weight_pos (j + 1) z, weight_pos (j - 1) z,
        norm_nonneg (solution (j + 1) z), norm_nonneg (solution (j - 1) z)]
  convert mul_le_mul_of_nonneg_left hcomp
    (show 0 ≤ Real.pi * Real.sqrt ‖z‖ * modulus j z by positivity) using 1 <;> ring

/-- Sector index zero has no rotation. -/
@[simp] theorem rotation_zero : rotation 0 = 1 := by simp [rotation]

/-- Rotation of the argument translates the index of an Airy weight. -/
theorem weight_rotation_mul (j k : ℤ) (z : ℂ) :
    weight j (rotation k * z) = weight (j + k) z := by
  dsimp only [weight]
  rw [← mul_assoc, ← rotation_add]

/-- Rotation of the argument translates the index of a canonical Airy solution. -/
theorem solution_rotation_mul (j k : ℤ) (z : ℂ) :
    solution j (rotation k * z) = solution (j + k) z := by
  dsimp only [solution]
  rw [← mul_assoc, ← rotation_add]

/-- Rotation of the argument translates the index of a complex Airy modulus. -/
theorem modulus_rotation_mul (j k : ℤ) (z : ℂ) :
    modulus j (rotation k * z) = modulus (j + k) z := by
  dsimp only [modulus]
  rw [weight_rotation_mul, weight_rotation_mul, solution_rotation_mul, solution_rotation_mul,
    show j + 1 + k = j + k + 1 by ring, show j - 1 + k = j + k - 1 by ring]

/-- Rotations translate closed Airy-sector membership. -/
theorem mem_sector_rotation_mul (j k : ℤ) (z : ℂ) :
    rotation k * z ∈ sector j ↔ z ∈ sector (j + k) := by
  simp only [sector, mem_ofPred_eq]
  rw [← mul_assoc, ← rotation_add]

/-- Conjugation reverses the canonical Airy rotation index. -/
theorem star_rotation (j : ℤ) : star (rotation j) = rotation (-j) := by
  dsimp only [rotation]
  rw [Complex.star_def, ← exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, map_intCast, Int.cast_neg,
    conj_ofReal, conj_I]
  ring

/-- The norm of a reflected canonical Airy solution reverses its sector index. -/
theorem norm_solution_star (j : ℤ) (z : ℂ) :
    ‖solution j (star z)‖ = ‖solution (-j) z‖ := by
  have he : rotation j = star (rotation (-j)) := by rw [star_rotation, neg_neg]
  dsimp only [solution]
  rw [he, ← star_mul]
  simp only [Complex.star_def, airyAi_conj, norm_conj, mul_comm]

/-- Conjugation reverses membership in the closed Airy sectors, including their boundary. -/
theorem mem_sector_star (j : ℤ) (z : ℂ) : star z ∈ sector j ↔ z ∈ sector (-j) := by
  have he : rotation j = star (rotation (-j)) := by rw [star_rotation, neg_neg]
  simp only [sector, mem_ofPred_eq]
  rw [he, ← star_mul, Complex.star_def, arg_conj, mul_comm z (rotation (-j))]
  by_cases h : arg (rotation (-j) * z) = Real.pi
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, abs_neg]

/-- The normalized modulus density has exactly the same sectorial image at every index. -/
theorem image_normalized_modulus_sq (j : ℤ) :
    ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2) ''
      (sector (j - 1) ∪ sector (j + 1))) =
    ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus 0 z ^ 2) ''
      (sector (-1) ∪ sector 1)) := by
  have hnorm (k : ℤ) (z : ℂ) : ‖rotation k * z‖ = ‖z‖ := by
    rw [norm_mul, norm_rotation, one_mul]
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨rotation j * z, ?_, ?_⟩
    · simpa only [mem_union, mem_sector_rotation_mul,
        show -1 + j = j - 1 by ring, show 1 + j = j + 1 by ring] using hz
    · dsimp only
      rw [hnorm, modulus_rotation_mul, zero_add]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨rotation (-j) * z, ?_, ?_⟩
    · simpa only [mem_union, mem_sector_rotation_mul,
        show j - 1 + -j = -1 by ring, show j + 1 + -j = 1 by ring] using hz
    · dsimp only
      rw [hnorm, modulus_rotation_mul, add_neg_cancel]

/-- A fixed adjacent component density rotates to index zero. -/
theorem image_component_error_density_rotation (j σ : ℤ) :
    ((fun z : ℂ => Real.pi * weight (j + σ) z * modulus j z * Real.sqrt ‖z‖ *
      ‖solution (j + σ) z‖) '' (sector (j - 1) ∪ sector (j + 1))) =
    ((fun z : ℂ => Real.pi * weight σ z * modulus 0 z * Real.sqrt ‖z‖ *
      ‖solution σ z‖) '' (sector (-1) ∪ sector 1)) := by
  have hnorm (k : ℤ) (z : ℂ) : ‖rotation k * z‖ = ‖z‖ := by
    rw [norm_mul, norm_rotation, one_mul]
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨rotation j * z, ?_, ?_⟩
    · simpa only [mem_union, mem_sector_rotation_mul,
        show -1 + j = j - 1 by ring, show 1 + j = j + 1 by ring] using hz
    · dsimp only
      rw [hnorm, modulus_rotation_mul, zero_add, weight_rotation_mul, solution_rotation_mul,
        add_comm σ j]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨rotation (-j) * z, ?_, ?_⟩
    · simpa only [mem_union, mem_sector_rotation_mul,
        show j - 1 + -j = -1 by ring, show j + 1 + -j = 1 by ring] using hz
    · dsimp only
      rw [hnorm, modulus_rotation_mul, add_neg_cancel, weight_rotation_mul,
        solution_rotation_mul, show j + σ + -j = σ by ring]

/-- Reflection exchanges the two adjacent component-density images. -/
theorem image_component_error_density_neg :
    ((fun z : ℂ => Real.pi * weight 1 z * modulus 0 z * Real.sqrt ‖z‖ *
      ‖solution 1 z‖) '' (sector (-1) ∪ sector 1)) =
    ((fun z : ℂ => Real.pi * weight (-1) z * modulus 0 z * Real.sqrt ‖z‖ *
      ‖solution (-1) z‖) '' (sector (-1) ∪ sector 1)) := by
  have hmem (z : ℂ) : star z ∈ sector (-1) ∪ sector 1 ↔ z ∈ sector (-1) ∪ sector 1 := by
    simp only [mem_union, mem_sector_star, neg_neg]
    exact or_comm
  have hw (j : ℤ) (z : ℂ) : weight j (star z) = weight (-j) z :=
    (rotation_conjugation j z).2.2.2.1
  have hM (z : ℂ) : modulus 0 (star z) = modulus 0 z := by
    simpa only [neg_zero] using (rotation_conjugation 0 z).2.2.2.2.1
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨star z, (hmem z).mpr hz, ?_⟩
    dsimp only
    rw [hw, hM, norm_star, norm_solution_star, neg_neg]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨star z, (hmem z).mpr hz, ?_⟩
    dsimp only
    rw [hw, hM, norm_star, norm_solution_star]

/-- The two defining ranges are bounded, their suprema are independent of the
index and the adjacent sign, and both source constants are positive.
Olver, Chapter 11, (8.11)–(8.12), pp. 415–416. -/
theorem errorConstant_bounds : 0 < firstErrorConstant ∧ 0 < secondErrorConstant ∧
    ∀ j : ℤ,
      BddAbove ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2) ''
        (sector (j - 1) ∪ sector (j + 1))) ∧
      sSup ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus j z ^ 2) ''
        (sector (j - 1) ∪ sector (j + 1))) = firstErrorConstant ∧
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        BddAbove ((fun z : ℂ => Real.pi * weight (j + σ) z * modulus j z *
          Real.sqrt ‖z‖ * ‖solution (j + σ) z‖) '' (sector (j - 1) ∪ sector (j + 1))) ∧
        sSup ((fun z : ℂ => Real.pi * weight (j + σ) z * modulus j z *
          Real.sqrt ‖z‖ * ‖solution (j + σ) z‖) '' (sector (j - 1) ∪ sector (j + 1))) =
          secondErrorConstant := by
  obtain ⟨C, hC⟩ := bddAbove_range_normalized_modulus_sq 0
  have hfirst : BddAbove ((fun z : ℂ => Real.pi * Real.sqrt ‖z‖ * modulus 0 z ^ 2) ''
      (sector (-1) ∪ sector 1)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact hC (mem_range_self z)
  have hsecond : BddAbove ((fun z : ℂ => Real.pi * weight (-1) z * modulus 0 z *
      Real.sqrt ‖z‖ * ‖solution (-1) z‖) '' (sector (-1) ∪ sector 1)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (component_error_density_le 0 (-1) (Or.inr (by norm_num)) z).trans
      (hC (mem_range_self z))
  have hz : rotation 1 ∈ sector (-1) ∪ sector 1 := by
    apply Or.inl
    rw [mem_sector, ← rotation_add]
    norm_num only [show (-1 : ℤ) + 1 = 0 by norm_num, rotation_zero,
      Complex.arg_one, abs_zero]
    positivity
  have hM := (envelope_properties 0).2.2.2 (rotation 1) |>.1
  have hsol : solution (-1) (rotation 1) = airyAi 1 := by
    dsimp only [solution]
    rw [← rotation_add]
    simp only [show (-1 : ℤ) + 1 = 0 by norm_num, rotation_zero]
  obtain ⟨a, ha, he⟩ := airyAi_ofReal_pos (x := 1) (by norm_num)
  simp only [Complex.ofReal_one] at he
  have hn : 0 < ‖solution (-1) (rotation 1)‖ := by
    rw [hsol, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact ha
  have hweight := weight_pos (-1) (rotation 1)
  have hpfirst : 0 < Real.pi * Real.sqrt ‖rotation 1‖ * modulus 0 (rotation 1) ^ 2 := by
    rw [norm_rotation, Real.sqrt_one]
    positivity
  have hpsecond : 0 < Real.pi * weight (-1) (rotation 1) * modulus 0 (rotation 1) *
      Real.sqrt ‖rotation 1‖ * ‖solution (-1) (rotation 1)‖ := by
    rw [norm_rotation, Real.sqrt_one]
    positivity
  refine ⟨lt_of_lt_of_le hpfirst (le_csSup hfirst ⟨rotation 1, hz, rfl⟩),
    lt_of_lt_of_le hpsecond (le_csSup hsecond ⟨rotation 1, hz, rfl⟩), fun j => ?_⟩
  rw [image_normalized_modulus_sq]
  refine ⟨hfirst, rfl, fun σ hσ => ?_⟩
  rw [image_component_error_density_rotation]
  rcases hσ with rfl | rfl
  · rw [image_component_error_density_neg]
    exact ⟨hsecond, rfl⟩
  · exact ⟨hsecond, rfl⟩


end DLMF.Airy.ComplexEnvelope
