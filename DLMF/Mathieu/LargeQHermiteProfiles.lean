/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.LargeQQuasimodes
import all DLMF.Mathieu.LargeQEigenvalueCoefficients
import all DLMF.Mathieu.OscillatorLimit
import DLMFMathlib.Analysis.Distribution.SchwartzBounds
import DLMFMathlib.MeasureTheory.Integral.HalfLine
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Order.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Hermite profiles and moments for Sips' expansion

The finite Hermite coefficient recursion gives the first two corrections to the
oscillator mode. Orthogonality on the positive half-line within a parity class
computes its normalization moments.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.SipsComparison

open OscillatorLimit OscillatorExpansion

/-- Reflection of the integer-index unnormalized Hermite mode. -/
private theorem profile_neg_of_nonneg {n : ℤ} (hn : 0 ≤ n) (x : ℝ) :
    profile n (-x) = (-1 : ℝ) ^ n.toNat * profile n x := by
  simp only [profile, ite_eq_left hn, hermiteMode, mul_neg,
    TauCeti.hermiteFunction_neg]
  ring1

/-- The product of two Hermite profiles with the same parity is even. -/
private theorem profile_mul_even {m n : ℤ} (hp : m % 2 = n % 2) :
    Function.Even (fun x => profile m x * profile n x) := by
  intro x
  by_cases hm : 0 ≤ m; swap
  · simp [profile_of_neg (not_le.mp hm)]
  by_cases hn : 0 ≤ n; swap
  · simp [profile_of_neg (not_le.mp hn)]
  change profile m (-x) * profile n (-x) = profile m x * profile n x
  rw [profile_neg_of_nonneg hm, profile_neg_of_nonneg hn]
  have h : Even (m.toNat + n.toNat) := by rw [Nat.even_iff]; omega
  calc
    (-1 : ℝ) ^ m.toNat * profile m x * ((-1 : ℝ) ^ n.toNat * profile n x) =
        (-1 : ℝ) ^ (m.toNat + n.toNat) * (profile m x * profile n x) := by rw [pow_add]; ring1
    _ = _ := by rw [h.neg_one_pow, one_mul]

/-- The full-line inner product reduces to the scaled Hermite orthogonality identity. -/
private theorem integral_full_profile_mul {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (∫ x : ℝ, profile m x * profile n x) =
      (Real.sqrt ((m.toNat.factorial : ℝ) * Real.sqrt π) *
        Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π)) *
        (hermiteScale⁻¹ * (if m.toNat = n.toNat then 1 else 0)) := by
  let M := Real.sqrt ((m.toNat.factorial : ℝ) * Real.sqrt π)
  let N := Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π)
  have H := Measure.integral_comp_mul_left
    (fun x => TauCeti.hermiteFunction m.toNat x * TauCeti.hermiteFunction n.toNat x)
    OscillatorLimit.hermiteScale
  simp only [abs_of_pos (inv_pos.mpr hermiteScale_pos), smul_eq_mul] at H
  calc
    (∫ x : ℝ, profile m x * profile n x) =
        ∫ x : ℝ, (M * N) * (TauCeti.hermiteFunction m.toNat (hermiteScale * x) *
          TauCeti.hermiteFunction n.toNat (hermiteScale * x)) := by
      congr 1
      funext x
      simp only [profile, ite_eq_left hm, ite_eq_left hn, M, N, hermiteMode]
      ring1
    _ = _ := by rw [integral_const_mul, H, TauCeti.integral_hermiteFunction_mul_hermiteFunction]

/-- Orthogonality of Hermite profiles on the positive half-line within each parity. -/
private theorem integral_profile_mul {m n : ℤ} (hp : m % 2 = n % 2) :
    (∫ x in Ioi (0 : ℝ), profile m x * profile n x) =
      if m = n ∧ 0 ≤ m then Real.sqrt (π / 2) * (m.toNat.factorial : ℝ) else 0 := by
  by_cases hm : 0 ≤ m; swap
  · simp [profile_of_neg (not_le.mp hm), hm]
  by_cases hn : 0 ≤ n; swap
  · simp only [profile_of_neg (not_le.mp hn), Pi.zero_apply, mul_zero, integral_zero]
    rw [ite_eq_right (by omega)]
  have he := profile_mul_even hp
  have hint : Integrable (fun x => profile m x * profile n x) := by
    simpa only [pow_zero, one_mul, profileSchwartz_apply] using
      SchwartzMap.integrable_pow_mul_mul 0 (profileSchwartz m) (profileSchwartz n)
  have heq : ∫ x : ℝ, profile m x * profile n x =
      2 * ∫ x in Ioi (0 : ℝ), profile m x * profile n x := by
    rw [integral_eq_integral_Ioi_add_neg hint]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have H := he x
    change profile m (-x) * profile n (-x) = profile m x * profile n x at H
    rw [H, two_mul]
  let M := Real.sqrt ((m.toNat.factorial : ℝ) * Real.sqrt π)
  let N := Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π)
  have hscale : (∫ x : ℝ, profile m x * profile n x) =
      (M * N) * (hermiteScale⁻¹ * (if m.toNat = n.toNat then 1 else 0)) :=
    integral_full_profile_mul hm hn
  rw [hscale] at heq
  by_cases hmN : m = n
  · subst n
    rw [ite_eq_left ⟨rfl, hm⟩]
    have hM : 0 ≤ (m.toNat.factorial : ℝ) * Real.sqrt π := by positivity
    simp only [M, N, ite_true, mul_one, ← sq, Real.sq_sqrt hM, hermiteScale, inv_inv] at heq
    have hS : Real.sqrt π * Real.sqrt 2 = 2 * Real.sqrt (π / 2) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      ring1
    rw [mul_assoc, hS] at heq
    simp only [← pow_two] at ⊢
    linarith
  · have H : m.toNat ≠ n.toNat := by omega
    rw [ite_eq_right (by omega)]
    simp [H] at heq
    linarith

/-- Hermite profiles are positive for sufficiently large positive arguments. -/
private theorem eventually_profile_pos (m : ℕ) : ∀ᶠ x in atTop, 0 < profile m x := by
  have hm : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
  cases m with
  | zero =>
    exact Eventually.of_forall fun x => by
      rw [profile_of_nonneg hm]
      simpa using Real.exp_pos (-(x ^ 2 / 4))
  | succ m =>
    let P := (Polynomial.hermite (m + 1)).map (algebraMap ℤ ℝ)
    have hM : P.Monic := (Polynomial.hermite_monic _).map _
    have hD : 0 < P.degree := by
      rw [show P.degree = (Polynomial.hermite (m + 1)).degree by
        exact (Polynomial.hermite_monic _).degree_map _, Polynomial.degree_hermite]
      exact_mod_cast m.succ_pos
    filter_upwards [(P.tendsto_atTop_of_leadingCoeff_nonneg hD
      (by rw [hM.leadingCoeff]; norm_num)).eventually_gt_atTop 0] with x hx
    rw [profile_of_nonneg hm, Int.toNat_natCast, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact mul_pos hx (Real.exp_pos _)

/-- The descending factorial as a polynomial of the real mode number. -/
private def falling (m r : ℕ) : ℝ := ∏ j ∈ Finset.range r, ((m : ℝ) - j)

/-- The real falling product equals the cast of the natural descending factorial. -/
private theorem falling_eq_descFactorial (m r : ℕ) :
    falling m r = (m.descFactorial r : ℝ) := by
  by_cases hr : r ≤ m
  · rw [falling, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hr), Nat.cast_zero, falling]
    apply Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr (not_le.mp hr))
    simp

/-- The two-factor case of the descending product. -/
private theorem falling_two (m : ℕ) : falling m 2 = (m : ℝ) * ((m : ℝ) - 1) := by
  simp [falling, Finset.prod_range_succ]

/-- The descending product makes negative Hermite indices irrelevant. -/
private theorem falling_mul_profile (m r : ℕ) (x : ℝ) :
    falling m r * profile ((m : ℤ) - r) x = falling m r * profile ((m - r : ℕ) : ℤ) x := by
  by_cases hr : r ≤ m
  · rw [Int.natCast_sub hr]
  · rw [falling_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hr),
      Nat.cast_zero, zero_mul, zero_mul]

/-- The four off-central Hermite coefficients at first order. -/
private def firstModeVector (m : ℕ) : ℤ →₀ ℝ :=
  Finsupp.single 4 (-1 / 64) + Finsupp.single 2 (-1 / 16) +
    Finsupp.single (-2) (-falling m 2 / 16) + Finsupp.single (-4) (falling m 4 / 64)

/-- The eight off-central Hermite coefficients at second order. -/
private def secondModeVector (m : ℕ) : ℤ →₀ ℝ :=
  let n : ℝ := m
  Finsupp.single 8 (1 / 8192) + Finsupp.single 6 (1 / 1024) +
    Finsupp.single 4 (-(n + 2) / 256) + Finsupp.single 2 ((n ^ 2 - 25 * n - 36) / 1024) +
    Finsupp.single (-2) (-falling m 2 * (n ^ 2 + 27 * n - 10) / 1024) +
    Finsupp.single (-4) (falling m 4 * (n - 1) / 256) +
    Finsupp.single (-6) (-falling m 6 / 1024) + Finsupp.single (-8) (falling m 8 / 8192)

/-- The perturbation recursion at first order. -/
private theorem modeVector_one (m : ℕ) : modeVector m 1 = firstModeVector m := by
  ext s
  rw [modeVector_apply]
  by_cases hs : s ∈ Finset.Icc (-4 : ℤ) 4
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    interval_cases s <;>
      simp [modeCoefficient_succ, modeCoefficient_zero, perturbationCoefficient, firstModeVector,
        falling, Finset.prod_range_succ] <;> ring1
  · rw [modeCoefficient_eq_zero_of_not_mem m 1 (by simpa using hs)]
    simp only [firstModeVector, Finsupp.add_apply, Finsupp.single_apply]
    rw [Finset.mem_Icc] at hs
    have H (i : ℤ) (hi : -4 ≤ i ∧ i ≤ 4) : i ≠ s := by omega
    simp [H 4 (by norm_num), H 2 (by norm_num), H (-2) (by norm_num), H (-4) (by norm_num)]

/-- The perturbation recursion at second order. -/
private theorem modeVector_two (m : ℕ) : modeVector m 2 = secondModeVector m := by
  ext s
  rw [modeVector_apply]
  by_cases hs : s ∈ Finset.Icc (-8 : ℤ) 8
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    have H (s : ℤ) : modeCoefficient m 1 s = firstModeVector m s := by
      rw [← modeVector_apply, modeVector_one]
    have hE := energyCoefficient_succ m 0
    interval_cases s <;>
      rw [modeCoefficient_succ] <;>
      simp [modeCoefficient_zero, H, hE, perturbationCoefficient,
        firstModeVector, secondModeVector, falling, Finset.prod_range_succ] <;>
      ring1
  · rw [modeCoefficient_eq_zero_of_not_mem m 2 (by simpa using hs)]
    simp only [secondModeVector, Finsupp.add_apply, Finsupp.single_apply]
    rw [Finset.mem_Icc] at hs
    have H (i : ℤ) (hi : -8 ≤ i ∧ i ≤ 8) : i ≠ s := by omega
    simp [H 8 (by norm_num), H 6 (by norm_num), H 4 (by norm_num), H 2 (by norm_num),
      H (-2) (by norm_num), H (-4) (by norm_num), H (-6) (by norm_num), H (-8) (by norm_num)]

/-- Multiplication by the squared coordinate is tridiagonal in the parity basis. -/
private theorem sq_mul_profile (n : ℤ) (hn : 0 ≤ n) (x : ℝ) :
    x ^ 2 * profile n x = profile (n + 2) x + (2 * (n : ℝ) + 1) * profile n x +
      (n : ℝ) * ((n : ℝ) - 1) * profile (n - 2) x := by
  rw [pow_two, mul_assoc, profile_mul n hn, mul_add, profile_mul (n + 1) (by omega),
    show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega,
    show x * ((n : ℝ) * profile (n - 1) x) = (n : ℝ) * (x * profile (n - 1) x) by ring1]
  by_cases h : 0 ≤ n - 1
  · rw [profile_mul _ h, show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega]
    push_cast
    ring1
  · have H : n = 0 := by omega
    subst n
    norm_num

/-- Squared norm of a single unnormalized Hermite mode on the positive half-line. -/
private def hermiteMass (n : ℤ) : ℝ :=
  if 0 ≤ n then Real.sqrt (π / 2) * (n.toNat.factorial : ℝ) else 0

/-- The bilinear pairing of real Schwartz functions on the positive half-line. -/
private def hermitePairing : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →ₗ[ℝ] ℝ := by
  let pair (f g : 𝓢(ℝ, ℝ)) := ∫ x in Ioi (0 : ℝ), f x * g x
  have hint (f g : 𝓢(ℝ, ℝ)) : IntegrableOn (fun x => f x * g x) (Ioi (0 : ℝ)) := by
    simpa using (SchwartzMap.integrable_pow_mul_mul 0 f g).integrableOn (s := Ioi (0 : ℝ))
  refine LinearMap.mk₂ ℝ pair ?_ ?_ ?_ ?_
  · intro f g v
    simp only [pair, add_apply, add_mul, integral_add (hint f v) (hint g v)]
  · intro a f v
    simp only [pair, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  · intro f g v
    simp only [pair, add_apply, mul_add, integral_add (hint f g) (hint f v)]
  · intro a f v
    simp only [pair, smul_apply, smul_eq_mul, mul_left_comm (f _) a, integral_const_mul]

/-- The pointwise integral underlying the Hermite pairing. -/
private theorem hermitePairing_apply (u v : 𝓢(ℝ, ℝ)) :
    hermitePairing u v = ∫ x in Ioi (0 : ℝ), u x * v x := rfl

/-- The real Hermite pairing is symmetric. -/
private theorem hermitePairing_comm (u v : 𝓢(ℝ, ℝ)) :
    hermitePairing u v = hermitePairing v u := by
  simp only [hermitePairing_apply, mul_comm]

/-- Orthogonality of equally paritied shifts of the same mode number. -/
@[simp] private theorem hermitePairing_profile_shift (m : ℕ) {a b : ℤ}
    (hab : a % 2 = b % 2) :
    hermitePairing (profileSchwartz ((m : ℤ) + a)) (profileSchwartz ((m : ℤ) + b)) =
      if a = b then hermiteMass ((m : ℤ) + a) else 0 := by
  simp only [hermitePairing_apply, profileSchwartz_apply]
  rw [integral_profile_mul (by omega)]
  by_cases h : a = b <;> simp [h, hermiteMass]

/-- The norm ratio for the Hermite index raised by two. -/
private theorem hermiteMass_add_two (m : ℕ) :
    hermiteMass ((m : ℤ) + 2) =
      hermiteMass m * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
  simp only [hermiteMass, ite_eq_left (show 0 ≤ (m : ℤ) + 2 by omega), Int.natCast_nonneg,
    ite_true, Int.toNat_natCast, show ((m : ℤ) + 2).toNat = m + 2 by omega]
  simp [Nat.factorial_succ]
  ring1

/-- The norm ratio for the Hermite index raised by four. -/
private theorem hermiteMass_add_four (m : ℕ) :
    hermiteMass ((m : ℤ) + 4) =
      hermiteMass m * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) := by
  simp only [hermiteMass, ite_eq_left (show 0 ≤ (m : ℤ) + 4 by omega), Int.natCast_nonneg,
    ite_true, Int.toNat_natCast, show ((m : ℤ) + 4).toNat = m + 4 by omega]
  simp [Nat.factorial_succ]
  ring1

/-- A lowered norm times the squared falling coefficient simplifies. -/
private theorem hermiteMass_sub_mul_falling (m k : ℕ) :
    falling m k ^ 2 * hermiteMass ((m : ℤ) - k) = falling m k * hermiteMass m := by
  by_cases hk : k ≤ m
  · have H : ((m - k).factorial : ℝ) * (m.descFactorial k : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    simp only [falling_eq_descFactorial, hermiteMass,
      ite_eq_left (show 0 ≤ (m : ℤ) - k by omega), Int.natCast_nonneg,
      ite_true, Int.toNat_natCast, show ((m : ℤ) - k).toNat = m - k by omega]
    linear_combination Real.sqrt (π / 2) * (m.descFactorial k : ℝ) * H
  · rw [falling_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hk)]
    simp

/-- The central Hermite mode multiplied by the squared coordinate. -/
private def squareProfile (m : ℕ) : 𝓢(ℝ, ℝ) :=
  wave m (Finsupp.single 2 1 + Finsupp.single 0 (2 * (m : ℝ) + 1) +
    Finsupp.single (-2) (falling m 2))

/-- Evaluation of the squared-coordinate Hermite representation. -/
private theorem squareProfile_apply (m : ℕ) (x : ℝ) : squareProfile m x = x ^ 2 * profile m x := by
  rw [sq_mul_profile (m : ℤ) (Int.natCast_nonneg m)]
  simp [squareProfile, falling_two, sub_eq_add_neg, smul_eq_mul]
  ring1

/-- The leading squared Hermite norm. -/
private theorem integral_profile_sq (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), waveCoefficient m 0 x ^ 2) = hermiteMass m := by
  simp only [pow_two, waveCoefficient_zero, ← hermitePairing_apply]
  have H := hermitePairing_profile_shift m (a := 0) (b := 0) rfl
  simpa using H

/-- The corrections are orthogonal to the central Hermite mode. -/
private theorem integral_profile_mul_waveCoefficient (m k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∫ x in Ioi (0 : ℝ), waveCoefficient m 0 x * waveCoefficient m k x) = 0 := by
  have gram (i : ℤ) (hi : i % 2 = 0) :
      hermitePairing (profileSchwartz m) (profileSchwartz ((m : ℤ) + i)) =
        if i = 0 then hermiteMass m else 0 := by
    simpa [eq_comm] using hermitePairing_profile_shift m (a := 0) (b := i) (by omega)
  rw [← hermitePairing_apply, waveCoefficient_zero]
  rcases hk with (rfl | rfl) <;>
    simp [waveCoefficient, modeVector_one, modeVector_two, firstModeVector, secondModeVector, gram,
      smul_eq_mul]

/-- The second moment of the central Hermite profile. -/
private theorem integral_mul_sq_profile_sq (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * waveCoefficient m 0 x ^ 2) =
      (2 * (m : ℝ) + 1) * hermiteMass m := by
  have h : (fun x => x ^ 2 * waveCoefficient m 0 x ^ 2) =
      fun x => squareProfile m x * profileSchwartz m x := by
    funext x
    simp [squareProfile_apply, pow_two]
    ring1
  rw [h, ← hermitePairing_apply]
  have gram (i : ℤ) (hi : i % 2 = 0) :
      hermitePairing (profileSchwartz ((m : ℤ) + i)) (profileSchwartz m) =
        if i = 0 then hermiteMass m else 0 := by
    by_cases h : i = 0 <;>
      simpa [h] using hermitePairing_profile_shift m (a := i) (b := 0) (by omega)
  have gram₀ : hermitePairing (profileSchwartz m) (profileSchwartz m) = hermiteMass m := by
    simpa using gram 0 (by decide)
  simp [squareProfile, gram, gram₀, smul_eq_mul]
  ring1

/-- The fourth moment of the central Hermite profile. -/
private theorem integral_mul_quartic_profile_sq (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ 4 * waveCoefficient m 0 x ^ 2) =
      hermiteMass m * (((m : ℝ) + 1) * ((m : ℝ) + 2) + (2 * (m : ℝ) + 1) ^ 2 + falling m 2) := by
  have h : (fun x => x ^ 4 * waveCoefficient m 0 x ^ 2) =
      fun x => squareProfile m x * squareProfile m x := by
    funext x
    simp [squareProfile_apply]
    ring1
  rw [h, ← hermitePairing_apply]
  simp only [squareProfile, map_add, wave_single, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [hermitePairing_profile_shift m (by decide : (2 : ℤ) % 2 = 2 % 2),
    hermitePairing_profile_shift m (by decide : (0 : ℤ) % 2 = 0 % 2),
    hermitePairing_profile_shift m (by decide : (-2 : ℤ) % 2 = (-2) % 2),
    hermitePairing_profile_shift m (by decide : (2 : ℤ) % 2 = 0 % 2),
    hermitePairing_profile_shift m (by decide : (2 : ℤ) % 2 = (-2) % 2),
    hermitePairing_profile_shift m (by decide : (0 : ℤ) % 2 = 2 % 2),
    hermitePairing_profile_shift m (by decide : (0 : ℤ) % 2 = (-2) % 2),
    hermitePairing_profile_shift m (by decide : (-2 : ℤ) % 2 = 0 % 2),
    hermitePairing_profile_shift m (by decide : (-2 : ℤ) % 2 = 2 % 2)]
  norm_num [hermiteMass_add_two, sub_eq_add_neg]
  have H := hermiteMass_sub_mul_falling m 2
  rw [sub_eq_add_neg] at H
  linear_combination H

/-- The squared norm of the first Hermite correction. -/
private theorem integral_waveCoefficient_one_sq (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), waveCoefficient m 1 x ^ 2) =
      hermiteMass m * ((((m : ℝ) + 1) * ((m : ℝ) + 2) + falling m 2) / 256 +
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) + falling m 4) / 4096) := by
  simp only [pow_two, ← hermitePairing_apply, waveCoefficient, modeVector_one,
    firstModeVector, map_add, wave_single, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  have H (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :=
    hermitePairing_profile_shift m (a := a) (b := b) (ha.trans hb.symm)
  simp [H, hermiteMass_add_two, hermiteMass_add_four]
  have H₂ := hermiteMass_sub_mul_falling m 2
  have H₄ := hermiteMass_sub_mul_falling m 4
  simp only [sub_eq_add_neg] at H₂ H₄
  linear_combination (1 / 256 : ℝ) * H₂ + (1 / 4096 : ℝ) * H₄

/-- The second moment coupling the central and first corrections. -/
private theorem integral_mul_sq_profile_mul_waveCoefficient_one (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * waveCoefficient m 0 x * waveCoefficient m 1 x) =
      -hermiteMass m * (((m : ℝ) + 1) * ((m : ℝ) + 2) + falling m 2) / 16 := by
  have h : (fun x => x ^ 2 * waveCoefficient m 0 x * waveCoefficient m 1 x) =
      fun x => squareProfile m x * waveCoefficient m 1 x := by
    funext x
    simp [squareProfile_apply]
  rw [h, ← hermitePairing_apply]
  simp only [squareProfile, waveCoefficient, modeVector_one, firstModeVector, map_add,
    wave_single, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have H (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :=
    hermitePairing_profile_shift m (a := a) (b := b) (ha.trans hb.symm)
  have H0 (b : ℤ) (hb : b % 2 = 0) (hn : b ≠ 0) :
      hermitePairing (profileSchwartz m) (profileSchwartz ((m : ℤ) + b)) = 0 := by
    simpa [Ne.symm hn] using H 0 b (by decide) hb
  simp [H, H0, hermiteMass_add_two]
  have h₂ := hermiteMass_sub_mul_falling m 2
  simp only [sub_eq_add_neg] at h₂
  linear_combination -(1 / 16 : ℝ) * h₂

end DLMF.Mathieu.SipsComparison
