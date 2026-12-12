/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.LargeQEigenvalueCoefficients
import all DLMF.Mathieu.OscillatorLimit
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Hermite quasimodes for the angular Mathieu equation

The energy and mode recursions cancel the first seven residual coefficients. The remaining
finite sum has Schwartz coefficients. Its factor `h⁻⁷` gives the error order of the
approximate equation for DLMF 28.8.1.
-/

noncomputable section

open Polynomial
open scoped Real

namespace DLMF.Mathieu.OscillatorExpansion

/-- An unnormalized integer-index Hermite mode. Negative indices stand for zero. -/
private def profile (n : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ n then
    Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) * OscillatorLimit.hermiteMode n.toNat x
  else 0

/-- The unnormalized Hermite mode is a weighted probabilists’ Hermite polynomial. -/
private theorem profile_of_nonneg {n : ℤ} (hn : 0 ≤ n) (x : ℝ) :
    profile n x = aeval x (hermite n.toNat) * Real.exp (-(x ^ 2 / 4)) := by
  rw [profile, ite_eq_left hn, OscillatorLimit.hermiteMode, TauCeti.hermiteFunction_def,
    OscillatorLimit.hermiteScale_mul_sqrt_two, mul_comm, div_mul_cancel₀ _ (by positivity)]
  congr 2
  rw [mul_pow, OscillatorLimit.hermiteScale_sq]
  ring1

/-- A negative index gives the zero function. -/
private theorem profile_of_neg {n : ℤ} (hn : n < 0) : profile n = 0 := by
  funext x
  simp [profile, not_le.mpr hn]

/-- The derivative of the unnormalized Hermite mode. -/
private theorem hasDerivAt_profile (n : ℤ) (x : ℝ) :
    HasDerivAt (profile n) (if 0 ≤ n then
      (n : ℝ) * profile (n - 1) x - x / 2 * profile n x else 0) x := by
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, funext (profile_of_nonneg hn)]
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 4)))
        (-(x / 2) * Real.exp (-(x ^ 2 / 4))) x := by
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hh : HasDerivAt (fun y : ℝ => -(y ^ 2 / 4)) (-(x / 2)) x :=
        (((hid.pow 2).div_const 4).neg).congr_deriv (by simp; ring1)
      exact hh.exp.congr_deriv (by ring1)
    apply (((hermite n.toNat).hasDerivAt_aeval x).mul he).congr_deriv
    rw [derivative_hermite, map_nsmul, nsmul_eq_mul,
      show (n.toNat : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn]
    by_cases h : 0 ≤ n - 1
    · rw [profile_of_nonneg h, show (n - 1).toNat = n.toNat - 1 by omega]
      ring1
    · have h0 : n = 0 := by omega
      subst n
      norm_num
  · rw [ite_eq_right hn, profile_of_neg (not_le.mp hn)]
    exact hasDerivAt_const _ _

/-- The second derivative satisfies the oscillator equation. -/
private theorem profile_equation (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv (profile n)) ((x ^ 2 / 4 - ((n : ℝ) + 1 / 2)) * profile n x) x := by
  by_cases hn : 0 ≤ n
  · rw [show profile n = fun y =>
      Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) * OscillatorLimit.hermiteMode n.toNat y
      by funext y; simp [profile, hn]]
    rw [show (n : ℝ) = (n.toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hn).symm]
    have H := ((OscillatorLimit.hermiteMode_equation n.toNat).2 x).const_mul
      (Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π))
    have hderiv (y : ℝ) :
        deriv (fun z => Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) *
          OscillatorLimit.hermiteMode n.toNat z) y =
        Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) *
          deriv (OscillatorLimit.hermiteMode n.toNat) y :=
      (((OscillatorLimit.hermiteMode_equation n.toNat).1 y).hasDerivAt.const_mul _).deriv
    rw [funext hderiv]
    exact H.congr_deriv (by ring1)
  · simp only [profile_of_neg (not_le.mp hn), Pi.zero_apply, mul_zero, deriv_zero]
    exact hasDerivAt_const _ _

/-- Multiplication by the coordinate raises and lowers the Hermite index. -/
private theorem profile_mul (n : ℤ) (hn : 0 ≤ n) (x : ℝ) :
    x * profile n x = profile (n + 1) x + (n : ℝ) * profile (n - 1) x := by
  rw [profile_of_nonneg hn, profile_of_nonneg (by omega : 0 ≤ n + 1),
    show (n + 1).toNat = n.toNat + 1 by omega, hermite_succ, derivative_hermite,
    map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul,
      show (n.toNat : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn]
  by_cases h : 0 ≤ n - 1
  · rw [profile_of_nonneg h, show (n - 1).toNat = n.toNat - 1 by omega]
    ring1
  · have h0 : n = 0 := by omega
    simp [h0]

/-- The Euler differential operator shifts the Hermite index by at most two. -/
private theorem profile_mul_deriv (n : ℤ) (hn : 0 ≤ n) (x : ℝ) :
    x * deriv (profile n) x =
      (-profile (n + 2) x - profile n x + (n : ℝ) * ((n : ℝ) - 1) * profile (n - 2) x) / 2 := by
  rw [(hasDerivAt_profile n x).deriv, ite_eq_left hn]
  have h (x a b c : ℝ) : x * (a * b - x / 2 * c) = a * (x * b) - x * (x * c) / 2 := by ring1
  rw [h, profile_mul n hn, mul_add, profile_mul (n + 1) (by omega), add_sub_cancel_right]
  by_cases h₁ : 0 ≤ n - 1
  · rw [show x * ((n : ℝ) * profile (n - 1) x) =
        (n : ℝ) * (x * profile (n - 1) x) by ring1, profile_mul (n - 1) h₁,
      show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega,
      show n + 1 + 1 = n + 2 by omega]
    push_cast
    ring1
  · have h0 : n = 0 := by omega
    subst n
    simp
    ring1

/-- The square of the Euler operator gives the five-diagonal perturbation. -/
private theorem perturbation_profile (n : ℤ) (hn : 0 ≤ n) (x : ℝ) :
    (x ^ 2 * deriv (deriv (profile n)) x + x * deriv (profile n) x) / 4 =
      profile (n + 4) x / 16 + profile (n + 2) x / 8 -
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / 16 * profile n x -
      (n : ℝ) * ((n : ℝ) - 1) / 8 * profile (n - 2) x +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 16 * profile (n - 4) x := by
  let F (z : ℝ) := z * deriv (profile n) z
  have hd : HasDerivAt F (deriv (profile n) x + x * deriv (deriv (profile n)) x) x := by
    have hid : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
    exact (hid.mul (profile_equation n x).differentiableAt.hasDerivAt).congr_deriv (by simp)
  have hf : F = fun z =>
      (-profile (n + 2) z - profile n z + (n : ℝ) * ((n : ℝ) - 1) * profile (n - 2) z) / 2 :=
    funext (profile_mul_deriv n hn)
  have he : HasDerivAt F
      ((-deriv (profile (n + 2)) x - deriv (profile n) x +
        (n : ℝ) * ((n : ℝ) - 1) * deriv (profile (n - 2)) x) / 2) x := by
    rw [hf]
    exact (((hasDerivAt_profile (n + 2) x).differentiableAt.hasDerivAt.neg.sub
      (hasDerivAt_profile n x).differentiableAt.hasDerivAt).add
      ((hasDerivAt_profile (n - 2) x).differentiableAt.hasDerivAt.const_mul _)).div_const _
  have hx : (x ^ 2 * deriv (deriv (profile n)) x + x * deriv (profile n) x) / 4 =
      (- (x * deriv (profile (n + 2)) x) - x * deriv (profile n) x +
        (n : ℝ) * ((n : ℝ) - 1) * (x * deriv (profile (n - 2)) x)) / 8 := by
    linear_combination x / 4 * (hd.deriv.symm.trans he.deriv)
  rw [hx, profile_mul_deriv _ (by omega), profile_mul_deriv _ hn]
  rw [show n + 2 + 2 = n + 4 by omega, show n + 2 - 2 = n by omega]
  by_cases h₂ : 0 ≤ n - 2
  · rw [profile_mul_deriv _ h₂, sub_add_cancel,
      show n - 2 - 2 = n - 4 by omega, Int.cast_add, Int.cast_sub]
    push_cast
    ring1
  · rw [profile_of_neg (by omega : n - 2 < 0), deriv_zero, Pi.zero_apply]
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with (rfl | rfl) <;> norm_num <;> ring1

open scoped SchwartzMap

/-- The unnormalized Hermite mode as a Schwartz function. -/
private def profileSchwartz (n : ℤ) : 𝓢(ℝ, ℝ) :=
  if 0 ≤ n then
    Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        ((LinearEquiv.smulOfNeZero ℝ ℝ OscillatorLimit.hermiteScale
          OscillatorLimit.hermiteScale_pos.ne').toContinuousLinearEquiv)
        (TauCeti.hermiteSchwartzMap n.toNat)
  else 0

/-- The Schwartz representation has the prescribed Hermite profile. -/
@[simp] private theorem profileSchwartz_apply (n : ℤ) (x : ℝ) :
    profileSchwartz n x = profile n x := by
  by_cases hn : 0 ≤ n
  · simp [profileSchwartz, profile, hn, OscillatorLimit.hermiteMode, smul_eq_mul]
  · simp [profileSchwartz, profile, hn]

/-- The finitely supported Hermite coefficient vector at one order. -/
private def modeVector (m k : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc (-4 * (k : ℤ)) (4 * (k : ℤ))) (modeCoefficient m k)
    (fun s hs => by
      by_contra hn
      exact hs (modeCoefficient_eq_zero_of_not_mem m k hn))

/-- The vector retains each entry of the coefficient recursion. -/
@[simp] private theorem modeVector_apply (m k : ℕ) (s : ℤ) :
    modeVector m k s = modeCoefficient m k s := rfl

/-- The unperturbed vector is supported at the central index. -/
@[simp] private theorem modeVector_zero (m : ℕ) : modeVector m 0 = Finsupp.single 0 1 := by
  ext s
  simp [modeCoefficient_zero, Finsupp.single_apply, eq_comm]

/-- The linear map from coefficient vectors to finite sums of Hermite functions. -/
private def wave (m : ℕ) : (ℤ →₀ ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) :=
  Finsupp.linearCombination ℝ (fun i : ℤ => profileSchwartz ((m : ℤ) + i))

/-- Evaluation of the finite Hermite sum. -/
private theorem wave_apply (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ) :
    wave m v x = ∑ i ∈ v.support, v i * profile ((m : ℤ) + i) x := by
  simp [wave, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply, smul_eq_mul]

/-- A singleton vector gives the corresponding scaled Hermite mode. -/
@[simp] private theorem wave_single (m : ℕ) (i : ℤ) (a : ℝ) :
    wave m (Finsupp.single i a) = a • profileSchwartz ((m : ℤ) + i) := by
  simp [wave]

/-- Differentiate the finite Hermite sum term by term. -/
private theorem hasDerivAt_wave (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ) :
    HasDerivAt (wave m v : ℝ → ℝ)
      (∑ i ∈ v.support, v i * deriv (profile ((m : ℤ) + i)) x) x := by
  rw [funext (wave_apply m v)]
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_profile _ x).differentiableAt.hasDerivAt.const_mul (v i)

/-- The second derivative is obtained from the oscillator equations. -/
private theorem wave_hasDerivAt_deriv (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ) :
    HasDerivAt (deriv (wave m v : ℝ → ℝ))
      (∑ i ∈ v.support, v i *
        ((x ^ 2 / 4 - ((m : ℝ) + (i : ℝ) + 1 / 2)) * profile ((m : ℤ) + i) x)) x := by
  rw [funext fun y => (hasDerivAt_wave m v y).deriv]
  apply HasDerivAt.fun_sum
  intro i _
  convert (profile_equation ((m : ℤ) + i) x).const_mul (v i) using 1
  push_cast
  ring1

/-- The oscillator energy difference measured from the central index. -/
private def diagonal : (ℤ →₀ ℝ) →ₗ[ℝ] (ℤ →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i => Finsupp.single i (i : ℝ)

/-- The contribution to one coordinate from a single shifted diagonal. -/
private theorem sum_mul_single_apply (v : ℤ →₀ ℝ) (u : ℤ → ℝ) (d t : ℤ) :
    (∑ i ∈ v.support, v i * (Finsupp.single (i + d) (u i) : ℤ →₀ ℝ) t) =
      v (t - d) * u (t - d) := by
  rw [Finset.sum_eq_single (t - d)]
  · simp
  · intro j _ hne
    rw [Finsupp.single_eq_of_ne (by omega : t ≠ j + d), mul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- The diagonal operator multiplies by the Hermite offset. -/
@[simp] private theorem diagonal_apply (v : ℤ →₀ ℝ) (s : ℤ) :
    diagonal v s = (s : ℝ) * v s := by
  simp only [diagonal, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simpa only [add_zero, sub_zero, mul_comm] using sum_mul_single_apply v (fun i => (i : ℝ)) 0 s

/-- The perturbation of a single unnormalized Hermite mode. -/
private def perturbationColumn (m : ℕ) (s : ℤ) : ℤ →₀ ℝ :=
  let n := (m : ℝ) + s
  Finsupp.single (s + 4) (1 / 16) + Finsupp.single (s + 2) (1 / 8) +
    Finsupp.single s (- (2 * n ^ 2 + 2 * n + 1) / 16) +
    Finsupp.single (s + (-2)) (- n * (n - 1) / 8) +
    Finsupp.single (s + (-4)) (n * (n - 1) * (n - 2) * (n - 3) / 16)

/-- The linear map encoding the five-diagonal perturbation. -/
private def perturbationMatrix (m : ℕ) : (ℤ →₀ ℝ) →ₗ[ℝ] (ℤ →₀ ℝ) :=
  Finsupp.linearCombination ℝ (perturbationColumn m)

/-- The perturbation in coordinate form. -/
@[simp] private theorem perturbationMatrix_apply (m : ℕ) (v : ℤ →₀ ℝ) (s : ℤ) :
    perturbationMatrix m v s = perturbationCoefficient m v s := by
  simp only [perturbationMatrix, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, perturbationColumn,
    Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_single_apply v (fun _ => 1 / 16) 4 s,
    sum_mul_single_apply v (fun _ => 1 / 8) 2 s]
  rw [show (∑ i ∈ v.support, v i *
      (Finsupp.single i
        (-(2 * ((m : ℝ) + i) ^ 2 + (2 * (m : ℝ) + 2 * (i : ℝ)) + 1) / 16) : ℤ →₀ ℝ) s) =
      v s * (-(2 * ((m : ℝ) + s) ^ 2 + (2 * (m : ℝ) + 2 * (s : ℝ)) + 1) / 16) by
    simpa only [add_zero, sub_zero] using sum_mul_single_apply v
      (fun i => -(2 * ((m : ℝ) + i) ^ 2 + (2 * (m : ℝ) + 2 * (i : ℝ)) + 1) / 16) 0 s]
  rw [sum_mul_single_apply v _ (-2) s, sum_mul_single_apply v _ (-4) s,
    show s - (-2) = s + 2 by omega, show s - (-4) = s + 4 by omega]
  simp only [perturbationCoefficient, Int.cast_add, sub_eq_add_neg]
  ring1

/-- The recursion as an identity of finitely supported vectors. -/
private theorem modeVector_relation (m k : ℕ) :
    diagonal (modeVector m (k + 1)) + perturbationMatrix m (modeVector m k) =
      ∑ j ∈ Finset.range (k + 1), energyCoefficient m (j + 1) • modeVector m (k - j) := by
  ext s
  simpa only [Finsupp.add_apply, diagonal_apply, perturbationMatrix_apply, modeVector_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    show ⇑(modeVector m k) = modeCoefficient m k from rfl]
    using modeCoefficient_relation m k s

/-- The shifted oscillator equation for a finite Hermite sum. -/
private theorem wave_diagonal (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ) :
    wave m (diagonal v) x = -deriv (deriv (wave m v : ℝ → ℝ)) x +
      (x ^ 2 / 4 - energyCoefficient m 0) * wave m v x := by
  rw [diagonal, Finsupp.linearCombination_apply, map_finsuppSum,
    (wave_hasDerivAt_deriv m v x).deriv, wave_apply, energyCoefficient_zero]
  simp only [map_smul, wave_single, smul_apply, profileSchwartz_apply,
    smul_eq_mul, Finsupp.sum, sum_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring1

/-- The differential perturbation agrees with the coefficient operator. -/
private theorem wave_perturbation (m : ℕ) (v : ℤ →₀ ℝ) (x : ℝ)
    (hv : ∀ i ∈ v.support, 0 ≤ (m : ℤ) + i) :
    wave m (perturbationMatrix m v) x =
      (x ^ 2 * deriv (deriv (wave m v : ℝ → ℝ)) x + x * deriv (wave m v : ℝ → ℝ) x) / 4 := by
  rw [perturbationMatrix, Finsupp.linearCombination_apply, map_finsuppSum,
    (wave_hasDerivAt_deriv m v x).deriv, (hasDerivAt_wave m v x).deriv]
  simp only [map_smul, perturbationColumn, map_add, wave_single, smul_apply,
    add_apply, smul_eq_mul, profileSchwartz_apply, Finsupp.sum, sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have H := perturbation_profile ((m : ℤ) + i) (hv i hi) x
  rw [(profile_equation ((m : ℤ) + i) x).deriv] at H
  push_cast at H
  simp only [add_assoc, sub_eq_add_neg] at H ⊢
  linear_combination -(v i) * H

/-- Every supported vector entry has a nonnegative Hermite index. -/
private theorem modeVector_nonneg (m k : ℕ) (i : ℤ) (hi : i ∈ (modeVector m k).support) :
    0 ≤ (m : ℤ) + i := by
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hi) (modeCoefficient_eq_zero_of_neg_index m k (not_le.mp hn))

/-- The Schwartz coefficient of the approximate Mathieu mode. -/
private def waveCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) := wave m (modeVector m k)

/-- The coefficient identity in the approximate differential equation. -/
private theorem waveCoefficient_relation (m k : ℕ) (x : ℝ) :
    -deriv (deriv (waveCoefficient m (k + 1) : ℝ → ℝ)) x +
      (x ^ 2 / 4 - energyCoefficient m 0) * waveCoefficient m (k + 1) x +
      (x ^ 2 * deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x +
        x * deriv (waveCoefficient m k : ℝ → ℝ) x) / 4 =
      ∑ j ∈ Finset.range (k + 1), energyCoefficient m (j + 1) * waveCoefficient m (k - j) x := by
  have h := congrArg (fun v => wave m v x) (modeVector_relation m k)
  simpa only [map_add, map_sum, map_smul, add_apply, smul_apply,
    sum_apply, wave_diagonal, wave_perturbation m _ x
      (modeVector_nonneg m k), smul_eq_mul, waveCoefficient] using h

/-- The leading Schwartz coefficient is the central Hermite profile. -/
@[simp] private theorem waveCoefficient_zero (m : ℕ) :
    waveCoefficient m 0 = profileSchwartz m := by
  simp [waveCoefficient]

/-- The unperturbed oscillator applied to the mode at one order. -/
private def unperturbedCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) :=
  wave m (diagonal (modeVector m k)) + energyCoefficient m 0 • waveCoefficient m k

/-- The differential perturbation applied to the mode at one order. -/
private def perturbedCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) :=
  wave m (perturbationMatrix m (modeVector m k))

/-- Evaluation of the unperturbed oscillator term. -/
private theorem unperturbedCoefficient_apply (m k : ℕ) (x : ℝ) :
    unperturbedCoefficient m k x =
      -deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x + x ^ 2 / 4 * waveCoefficient m k x := by
  simp only [unperturbedCoefficient, add_apply, smul_apply, smul_eq_mul, wave_diagonal,
    waveCoefficient]
  ring1

/-- Evaluation of the differential perturbation term. -/
private theorem perturbedCoefficient_apply (m k : ℕ) (x : ℝ) :
    perturbedCoefficient m k x =
      (x ^ 2 * deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x +
        x * deriv (waveCoefficient m k : ℝ → ℝ) x) / 4 := by
  exact wave_perturbation m _ x (modeVector_nonneg m k)

/-- The leading mode has the unperturbed oscillator energy. -/
private theorem unperturbedCoefficient_zero (m : ℕ) :
    unperturbedCoefficient m 0 = energyCoefficient m 0 • waveCoefficient m 0 := by
  have hd : diagonal (Finsupp.single 0 1) = 0 := by simp [diagonal]
  simp [unperturbedCoefficient, hd]

/-- The coefficient of the product of the truncated series. -/
private def truncatedProductCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) :=
  ∑ j ∈ Finset.range (k + 1), if j < 7 ∧ k - j < 7 then
    energyCoefficient m j • waveCoefficient m (k - j) else 0

/-- The Schwartz coefficient of the residual polynomial. -/
private def errorCoefficient (m k : ℕ) : 𝓢(ℝ, ℝ) :=
  (if k < 7 then unperturbedCoefficient m k else 0) +
  (if 0 < k ∧ k - 1 < 7 then perturbedCoefficient m (k - 1) else 0) -
    truncatedProductCoefficient m k

/-- The oscillator recurrence cancels every coefficient below order seven. -/
private theorem errorCoefficient_eq_zero_of_lt (m k : ℕ) (hk : k < 7) :
    errorCoefficient m k = 0 := by
  have hP : truncatedProductCoefficient m k =
      ∑ j ∈ Finset.range (k + 1), energyCoefficient m j • waveCoefficient m (k - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ite_eq_left (by omega : j < 7 ∧ k - j < 7)]
  rcases k with _ | k
  · simp [errorCoefficient, hP, unperturbedCoefficient_zero]
  · ext x
    rw [errorCoefficient, hP, ite_eq_left hk, ite_eq_left (by omega), Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero,
      sum_apply, smul_apply, sub_apply, add_apply, zero_apply, smul_eq_mul,
      unperturbedCoefficient_apply, perturbedCoefficient_apply]
    rw [show k + 1 - 1 = k by omega]
    have H := waveCoefficient_relation m k x
    linear_combination H

/-- No residual coefficient has degree thirteen or higher. -/
private theorem errorCoefficient_eq_zero_of_ge (m k : ℕ) (hk : 13 ≤ k) :
    errorCoefficient m k = 0 := by
  rw [errorCoefficient, ite_eq_right (by omega), ite_eq_right (by omega),
    truncatedProductCoefficient, add_zero]
  have hS : (∑ j ∈ Finset.range (k + 1), if j < 7 ∧ k - j < 7 then
      energyCoefficient m j • waveCoefficient m (k - j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (by omega)]
  simp [hS]

/-- The polynomial with the first `n` prescribed real coefficients. -/
private def truncatedPolynomial (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  Polynomial.ofFn n (fun i => a i)

/-- Coefficients of a polynomial after truncation. -/
private theorem coeff_truncatedPolynomial (n k : ℕ) (a : ℕ → ℝ) :
    (truncatedPolynomial n a).coeff k = if k < n then a k else 0 := by
  by_cases hk : k < n <;> simp [truncatedPolynomial, hk, Nat.le_of_not_gt]

/-- Evaluation of the polynomial as a finite power sum. -/
private theorem eval_truncatedPolynomial (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (truncatedPolynomial n a).eval t = ∑ k ∈ Finset.range n, t ^ k * a k := by
  rw [truncatedPolynomial, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Finset.sum_range]
  simp [Polynomial.eval_monomial, mul_comm]

/-- The polynomial calculation gives the pointwise Schwartz error coefficients. -/
private theorem coeff_errorPolynomial (m k : ℕ) (x : ℝ) :
    (truncatedPolynomial 7 (fun i => unperturbedCoefficient m i x) +
      X * truncatedPolynomial 7 (fun i => perturbedCoefficient m i x) -
      truncatedPolynomial 7 (energyCoefficient m) *
        truncatedPolynomial 7 (fun i => waveCoefficient m i x)).coeff k =
    errorCoefficient m k x := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, coeff_truncatedPolynomial]
  have hProd :
      ∑ j ∈ Finset.range (k + 1), (truncatedPolynomial 7 (energyCoefficient m)).coeff j *
          (truncatedPolynomial 7 (fun i => waveCoefficient m i x)).coeff (k - j) =
        truncatedProductCoefficient m k x := by
    simp only [truncatedProductCoefficient, sum_apply, coeff_truncatedPolynomial]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < 7 <;> by_cases hj' : k - j < 7 <;>
      simp [hj, hj', smul_eq_mul]
  rw [show (truncatedPolynomial 7 (energyCoefficient m) *
      truncatedPolynomial 7 (fun i => waveCoefficient m i x)).coeff k =
    truncatedProductCoefficient m k x by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact hProd]
  rw [errorCoefficient, sub_apply, add_apply]
  by_cases hk : k < 7
  all_goals
    simp only [hk, ite_eq_left, ite_false, zero_apply]
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, coeff_truncatedPolynomial]
      by_cases hk' : k < 7 <;> simp [hk']

/-- The residual is divisible by the seventh power of the perturbation parameter. -/
private theorem residualPolynomial (m : ℕ) (x : ℝ) :
    truncatedPolynomial 7 (fun i => unperturbedCoefficient m i x) +
      X * truncatedPolynomial 7 (fun i => perturbedCoefficient m i x) -
      truncatedPolynomial 7 (energyCoefficient m) *
        truncatedPolynomial 7 (fun i => waveCoefficient m i x) =
    X ^ 7 * truncatedPolynomial 6 (fun i => errorCoefficient m (i + 7) x) := by
  ext k
  rw [coeff_errorPolynomial, Polynomial.coeff_X_pow_mul', coeff_truncatedPolynomial]
  rcases lt_or_ge k 7 with hk | hk
  · simp [hk, errorCoefficient_eq_zero_of_lt]
  rcases lt_or_ge k 13 with hK | hK
  · rw [ite_eq_left hk, ite_eq_left (by omega), Nat.sub_add_cancel hk]
  · rw [ite_eq_left hk, ite_eq_right (by omega), errorCoefficient_eq_zero_of_ge m k hK]
    rfl

/-- The finite Hermite quasimode in the inverse parameter. -/
private def waveApproximation (m : ℕ) (t : ℝ) : 𝓢(ℝ, ℝ) :=
  ∑ k ∈ Finset.range 7, t ^ k • waveCoefficient m k

/-- The residual after extracting the seventh power of the inverse parameter. -/
private def residualWave (m : ℕ) (t : ℝ) : 𝓢(ℝ, ℝ) :=
  ∑ k ∈ Finset.range 6, t ^ k • errorCoefficient m (k + 7)

/-- Differentiate the finite series in the Hermite coordinate. -/
private theorem hasDerivAt_waveApproximation (m : ℕ) (t x : ℝ) :
    HasDerivAt (waveApproximation m t : ℝ → ℝ)
      (∑ k ∈ Finset.range 7, t ^ k * deriv (waveCoefficient m k : ℝ → ℝ) x) x := by
  rw [show (waveApproximation m t : ℝ → ℝ) =
    fun y => ∑ k ∈ Finset.range 7, t ^ k * waveCoefficient m k y by
      funext y; simp [waveApproximation, sum_apply, smul_eq_mul]]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_wave m (modeVector m k) x).differentiableAt.hasDerivAt.const_mul (t ^ k)

/-- The second derivative of the finite Hermite series. -/
private theorem waveApproximation_hasDerivAt_deriv (m : ℕ) (t x : ℝ) :
    HasDerivAt (deriv (waveApproximation m t : ℝ → ℝ))
      (∑ k ∈ Finset.range 7, t ^ k * deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x) x := by
  rw [funext fun y => (hasDerivAt_waveApproximation m t y).deriv]
  exact HasDerivAt.fun_sum fun k _ =>
    (wave_hasDerivAt_deriv m (modeVector m k) x).differentiableAt.hasDerivAt.const_mul (t ^ k)

/-- The finite Hermite series obeys the oscillator equation up to its residual. -/
private theorem waveApproximation_residual (m : ℕ) (t x : ℝ) :
    -deriv (deriv (waveApproximation m t : ℝ → ℝ)) x +
      (x ^ 2 / 4 - energyApproximation m t) * waveApproximation m t x +
      t * ((x ^ 2 * deriv (deriv (waveApproximation m t : ℝ → ℝ)) x +
        x * deriv (waveApproximation m t : ℝ → ℝ) x) / 4) =
      t ^ 7 * residualWave m t x := by
  have H := congrArg (Polynomial.eval t) (residualPolynomial m x)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, eval_truncatedPolynomial, unperturbedCoefficient_apply,
    perturbedCoefficient_apply] at H
  rw [(waveApproximation_hasDerivAt_deriv m t x).deriv,
    (hasDerivAt_waveApproximation m t x).deriv]
  simp only [waveApproximation, residualWave, energyApproximation,
    sum_apply, smul_apply, smul_eq_mul]
  have h₀ :
      (∑ k ∈ Finset.range 7, t ^ k * (-deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x +
        x ^ 2 / 4 * waveCoefficient m k x)) =
      -(∑ k ∈ Finset.range 7, t ^ k * deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x) +
        x ^ 2 / 4 * (∑ k ∈ Finset.range 7, t ^ k * waveCoefficient m k x) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring1
  have h₁ :
      (∑ k ∈ Finset.range 7, t ^ k *
        ((x ^ 2 * deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x +
          x * deriv (waveCoefficient m k : ℝ → ℝ) x) / 4)) =
      (x ^ 2 * (∑ k ∈ Finset.range 7, t ^ k *
        deriv (deriv (waveCoefficient m k : ℝ → ℝ)) x) +
        x * (∑ k ∈ Finset.range 7, t ^ k * deriv (waveCoefficient m k : ℝ → ℝ) x)) / 4 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring1
  rw [h₀, h₁] at H
  linear_combination H

end DLMF.Mathieu.OscillatorExpansion
