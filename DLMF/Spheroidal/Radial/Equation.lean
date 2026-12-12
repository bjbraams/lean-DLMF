/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Spheroidal.Radial.Hankel
import all DLMF.Spheroidal.Radial.SeriesEstimates
import all DLMF.Spheroidal.FerrersSeries.Recurrences
import DLMF.Spheroidal.Basic.Ferrers
import DLMF.Spheroidal.CutPlaneSolutions
import DLMF.Bessel.Basic.WeberAndHankel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The radial equation for the oscillatory spheroidal series (DLMF §30.11)

On `1 < |z|` with `γz` off the principal cut, the spherical Bessel series converges locally
uniformly and can be differentiated twice. In the equation after removing the radial
prefactor, the negative-order spheroidal coefficient recurrence reduces the sum to a
boundary term that tends to zero.
-/

noncomputable section

open Complex Set Filter Asymptotics
open scoped Real Topology

namespace DLMF.Spheroidal
open DLMF.Bessel

/-! ### Differential equations for the spherical kernels -/

/-- The argument of the half-order prefactor avoids the branch cut. -/
private lemma halfOrderArgument_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    (π : ℂ) / (2 * z) ∈ slitPlane := by
  have hz0 := slitPlane_ne_zero hz
  have hnorm := Complex.normSq_pos.mpr hz0
  rw [show (π : ℂ) / (2 * z) = ((π / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; ring]
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with hr | hi
  · exact Or.inl (by rw [re_ofReal_mul, inv_re]; positivity)
  · right
    rw [im_ofReal_mul, inv_im]
    exact mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.mpr hi) hnorm.ne')

/-- Derivative of the half-order square-root prefactor. -/
private lemma hasDerivAt_spheroidalHalfOrderPrefactor {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => ((π : ℂ)/(2*z)) ^ (1 / 2 : ℂ))
      (-(1 / (2 * z)) * ((π : ℂ)/(2*z)) ^ (1 / 2 : ℂ)) z := by
  have hz0 := slitPlane_ne_zero hz
  have h2 : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have hQ := (hasDerivAt_const z (π : ℂ)).div ((hasDerivAt_id z).const_mul 2) h2
  have hS := halfOrderArgument_mem_slitPlane hz
  refine (hQ.cpow_const (c := (1 / 2 : ℂ)) (by simpa using hS)).congr_deriv ?_
  simp only [id_eq, Pi.div_apply, mul_one, zero_mul, zero_sub]
  rw [Complex.cpow_sub _ _ (slitPlane_ne_zero hS), Complex.cpow_one]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]

/-- First derivative of the spherical wave used in the radial series. -/
private lemma hasDerivAt_spheroidalPsi {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (N : ℕ)
    {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (spheroidalPsi j N)
      ((N : ℂ) / z * spheroidalPsi j N z - spheroidalPsi j (N + 1) z) z := by
  let ν : ℂ := (N : ℂ) + 1 / 2
  have hc : HasDerivAt (spheroidalCylinder j ν)
      (ν / z * spheroidalCylinder j ν z - spheroidalCylinder j (ν + 1) z) z := by
    rcases hj with rfl | rfl | rfl
    · have h (v : ℂ) : spheroidalCylinder 2 v = besselY v :=
        funext fun _ => by simp [spheroidalCylinder]
      simpa only [h] using hasDerivAt_besselY ν hz
    · have h (v : ℂ) : spheroidalCylinder 3 v = hankelH1 v := funext fun _ => by
        simp [spheroidalCylinder, hankelH1]
      simpa only [h] using hasDerivAt_hankelH1 ν hz
    · have h (v : ℂ) : spheroidalCylinder 4 v = hankelH2 v := funext fun _ => by
        simp [spheroidalCylinder, hankelH2]
      simpa only [h] using hasDerivAt_hankelH2 ν hz
  have h := (hasDerivAt_spheroidalHalfOrderPrefactor hz).mul hc
  have hj1 : j ≠ 1 := by omega
  have he : (((N + 1 : ℕ) : ℂ) + 1 / 2) = ν + 1 := by dsimp [ν]; push_cast; ring
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => ?_)
  · simp only [spheroidalPsi_def, hj1, ↓reduceIte, he]
    change - (1 / (2 * z)) * _ * spheroidalCylinder j ν z +
      _ * (ν / z * spheroidalCylinder j ν z - _) = _
    simp only [ν]
    field_simp
    ring
  · simp [spheroidalPsi_def, ν, hj1]

/-- Second derivative of the spherical wave used in the radial series. -/
private lemma hasDerivAt_deriv_spheroidalPsi {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (N : ℕ)
    {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (deriv (spheroidalPsi j N))
      (-(2 / z) * deriv (spheroidalPsi j N) z +
        ((N : ℂ) * (N + 1) / z ^ 2 - 1) * spheroidalPsi j N z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_spheroidalPsi hj N hz
  have h2 := hasDerivAt_spheroidalPsi hj (N + 1) hz
  have hq := (hasDerivAt_const z (N : ℂ)).div (hasDerivAt_id z) hz0
  have hd := (hq.mul h1).sub h2
  refine hd.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · rw [h1.deriv]
    have he := spheroidalPsi_recurrence hj N hz0
    simp only [id_eq, Pi.div_apply, Nat.cast_add, Nat.cast_one, mul_one, zero_mul, zero_sub]
    rw [show spheroidalPsi j (N + 1 + 1) z =
      (2 * (N : ℂ) + 3) / z * spheroidalPsi j (N + 1) z - spheroidalPsi j N z by
        linear_combination he]
    field_simp [hz0]
    ring
  · filter_upwards [isOpen_slitPlane.mem_nhds hz] with x hx
    exact (hasDerivAt_spheroidalPsi hj N hx).deriv

/-! ### Recurrence and convergence of the radial series -/

/-- Lower coefficient in the radial three-term recurrence. -/
private def spheroidalRadialLowerCoefficient (n m : ℕ) (γ2 : ℝ) (k : ℤ) : ℝ :=
  -γ2 * (((n : ℝ) + m + 2 * k - 1) * ((n : ℝ) + m + 2 * k)) /
    ((2 * (n : ℝ) + 4 * k - 3) * (2 * (n : ℝ) + 4 * k - 1))

/-- Upper coefficient in the radial three-term recurrence. -/
private def spheroidalRadialUpperCoefficient (n m : ℕ) (γ2 : ℝ) (k : ℤ) : ℝ :=
  -γ2 * (((n : ℝ) - m + 2 * k + 1) * ((n : ℝ) - m + 2 * k + 2)) /
    ((2 * (n : ℝ) + 4 * k + 3) * (2 * (n : ℝ) + 4 * k + 5))

/-- Factorial weight converting spheroidal coefficients to negative order. -/
private def spheroidalCoeffNegWeight (n m : ℕ) (k : ℤ) : ℝ :=
  ((n - m).factorial : ℝ) * (((n : ℤ) + m + 2 * k).toNat.factorial : ℝ) /
    (((n + m).factorial : ℝ) * (((n : ℤ) - m + 2 * k).toNat.factorial : ℝ))

/-- Successive relation for the factorial weight. -/
private lemma spheroidalCoeffNegWeight_succ {n m : ℕ} (hmn : m ≤ n) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) :
    spheroidalCoeffNegWeight n m (k + 1) * (((n : ℝ) - m + 2 * k + 1) * ((n : ℝ) - m + 2 * k + 2)) =
      spheroidalCoeffNegWeight n m k * (((n : ℝ) + m + 2 * k + 1) * ((n : ℝ) + m + 2 * k + 2)) := by
  let a := ((n : ℤ) - m + 2 * k).toNat
  let b := ((n : ℤ) + m + 2 * k).toNat
  have ha : (a : ℤ) = (n : ℤ) - m + 2 * k := by dsimp [a]; omega
  have hb : (b : ℤ) = (n : ℤ) + m + 2 * k := by dsimp [b]; omega
  have har : (a : ℝ) = (n : ℝ) - m + 2 * k := by exact_mod_cast ha
  have hbr : (b : ℝ) = (n : ℝ) + m + 2 * k := by exact_mod_cast hb
  rw [← har, ← hbr]
  unfold spheroidalCoeffNegWeight
  rw [show ((n : ℤ) + m + 2 * (k + 1)).toNat = b + 2 by omega,
    show ((n : ℤ) - m + 2 * (k + 1)).toNat = a + 2 by omega,
    show ((n : ℤ) + m + 2 * k).toNat = b from rfl, show ((n : ℤ) - m + 2 * k).toNat = a from rfl,
    factorial_add_two_cast b, factorial_add_two_cast a]
  field_simp

/-- Transport the upper recurrence coefficient through the factorial weight. -/
private lemma spheroidalRadialUpperCoefficient_mul_weight {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) :
    spheroidalRadialUpperCoefficient n m γ2 k * spheroidalCoeffNegWeight n m (k + 1) =
      spheroidalCoeffNegWeight n m k * spheroidalRecurrenceC n m γ2 k := by
  simp only [spheroidalRadialUpperCoefficient, spheroidalRecurrenceC_def, div_eq_mul_inv]
  linear_combination (-γ2 * ((2 * (n : ℝ) + 4 * k + 3) * (2 * (n : ℝ) + 4 * k + 5))⁻¹) *
    spheroidalCoeffNegWeight_succ hmn hk

/-- Transport the lower recurrence coefficient through the factorial weight. -/
private lemma spheroidalRadialLowerCoefficient_mul_weight {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1) :
    spheroidalRadialLowerCoefficient n m γ2 k * spheroidalCoeffNegWeight n m (k - 1) =
      spheroidalCoeffNegWeight n m k * spheroidalRecurrenceA n m γ2 k := by
  have he := spheroidalCoeffNegWeight_succ hmn hk
  rw [sub_add_cancel] at he
  push_cast at he
  simp only [spheroidalRadialLowerCoefficient, spheroidalRecurrenceA_def, div_eq_mul_inv]
  linear_combination (γ2 * ((2 * (n : ℝ) + 4 * k - 3) * (2 * (n : ℝ) + 4 * k - 1))⁻¹) * he

/-- Three-term recurrence for the negative-order coefficients. -/
private lemma spheroidalCoeffNeg_recurrence {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) :
    spheroidalRadialLowerCoefficient n m γ2 k * spheroidalCoeffNeg n m γ2 (k - 1) +
      (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * spheroidalCoeffNeg n m γ2 k +
      spheroidalRadialUpperCoefficient n m γ2 k * spheroidalCoeffNeg n m γ2 (k + 1) = 0 := by
  have hC : spheroidalRadialUpperCoefficient n m γ2 k * spheroidalCoeffNeg n m γ2 (k + 1) =
      spheroidalCoeffNegWeight n m k * spheroidalRecurrenceC n m γ2 k *
        spheroidalCoeff n m γ2 (k + 1) := by
    rw [spheroidalCoeffNeg_of_le γ2 (by omega : _ ≤ k + 1)]
    change spheroidalRadialUpperCoefficient n m γ2 k *
      (spheroidalCoeffNegWeight n m (k + 1) * _) = _
    rw [← mul_assoc, spheroidalRadialUpperCoefficient_mul_weight hmn γ2 hk]
  have hA : spheroidalRadialLowerCoefficient n m γ2 k * spheroidalCoeffNeg n m γ2 (k - 1) =
      spheroidalCoeffNegWeight n m k * spheroidalRecurrenceA n m γ2 k *
        (if -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1 then spheroidalCoeff n m γ2 (k - 1) else 0) := by
    by_cases hkm : -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1
    · rw [spheroidalCoeffNeg_of_le γ2 hkm, ite_eq_left hkm]
      change spheroidalRadialLowerCoefficient n m γ2 k *
        (spheroidalCoeffNegWeight n m (k - 1) * _) = _
      rw [← mul_assoc, spheroidalRadialLowerCoefficient_mul_weight hmn γ2 hkm]
    · rw [spheroidalCoeffNeg_def, ite_eq_right hkm, ite_eq_right hkm, mul_zero, mul_zero]
  rw [hA, hC, spheroidalCoeffNeg_of_le γ2 hk]
  have h := spheroidalCoeff_recurrence_of_le hmn γ2 hk
  change _ + (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) *
    (spheroidalCoeffNegWeight n m k * spheroidalCoeff n m γ2 k) + _ = 0
  linear_combination spheroidalCoeffNegWeight n m k * h

/-- Spherical wave evaluated at the scaled radial argument. -/
private def radialCylinderFunction (j N : ℕ) (γ : ℂ) (z : ℂ) : ℂ :=
  spheroidalPsi j N (γ * z)

/-- First derivative of the scaled radial wave. -/
private lemma hasDerivAt_radialCylinderFunction {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (N : ℕ)
    {γ z : ℂ} (hz : γ * z ∈ slitPlane) :
    HasDerivAt (radialCylinderFunction j N γ)
      ((N : ℂ) / z * radialCylinderFunction j N γ z - γ * radialCylinderFunction j (N + 1) γ z)
      z := by
  have hw := slitPlane_ne_zero hz
  have hγ : γ ≠ 0 := (mul_ne_zero_iff.mp hw).1
  have hz0 : z ≠ 0 := (mul_ne_zero_iff.mp hw).2
  have hZ := (hasDerivAt_id z).const_mul γ
  have hd := (hasDerivAt_spheroidalPsi hj N hz).comp z hZ
  refine hd.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [radialCylinderFunction, mul_one]
  field_simp

/-- Second derivative of the scaled radial wave. -/
private lemma hasDerivAt_deriv_radialCylinderFunction {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (N : ℕ)
    {γ z : ℂ} (hz : γ * z ∈ slitPlane) :
    HasDerivAt (deriv (radialCylinderFunction j N γ))
      (-(2 / z) * deriv (radialCylinderFunction j N γ) z +
        ((N : ℂ) * (N + 1) / z ^ 2 - γ ^ 2) * radialCylinderFunction j N γ z) z := by
  have hZ (x : ℂ) : HasDerivAt (fun z => γ * z) γ x := by
    simpa using (hasDerivAt_id x).const_mul γ
  have he (x : ℂ) (hx : γ * x ∈ slitPlane) : deriv (radialCylinderFunction j N γ) x =
      deriv (spheroidalPsi j N) (γ * x) * γ := by
    exact ((hasDerivAt_spheroidalPsi hj N hx).differentiableAt.hasDerivAt.comp x (hZ x)).deriv
  have h := ((hasDerivAt_deriv_spheroidalPsi hj N hz).comp z (hZ z)).mul_const γ
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · rw [he z hz]
    have hw := slitPlane_ne_zero hz
    have hγ := (mul_ne_zero_iff.mp hw).1
    have hz0 := (mul_ne_zero_iff.mp hw).2
    simp only [radialCylinderFunction]
    field_simp
  · filter_upwards [((hZ z).continuousAt.eventually (isOpen_slitPlane.mem_nhds hz))] with x hx
    exact he x hx

/-- Express the weighted inverse-square term using adjacent radial orders. -/
private lemma radialCylinderFunction_div_sq_weighted {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    {m N : ℕ} (hm : m ≤ N) {γ z : ℂ} (hz : γ * z ≠ 0) :
    let L := ((N : ℂ) - m) * ((N : ℂ) - m - 1)
    let f := fun k => radialCylinderFunction j k γ z
    L * f N / z ^ 2 = γ ^ 2 * L / (2 * N + 1) *
      ((f (N - 2) + f N) / (2 * N - 1) + (f N + f (N + 2)) / (2 * N + 3)) := by
  let L := ((N : ℂ) - m) * ((N : ℂ) - m - 1)
  let f := fun k => radialCylinderFunction j k γ z
  have hγ := (mul_ne_zero_iff.mp hz).1
  have hz0 := (mul_ne_zero_iff.mp hz).2
  by_cases hN : 2 ≤ N
  · have eMinus := spheroidalPsi_recurrence hj (N - 2) hz
    have eMid := spheroidalPsi_recurrence hj (N - 1) hz
    have ePlus := spheroidalPsi_recurrence hj N hz
    change f (N - 2) + f (N - 2 + 2) =
      (2 * ((N - 2 : ℕ) : ℂ) + 3) / (γ * z) * f (N - 2 + 1) at eMinus
    rw [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega, Nat.cast_sub hN] at eMinus
    push_cast at eMinus
    rw [show 2 * ((N : ℂ) - 2) + 3 = 2 * N - 1 by ring] at eMinus
    change f (N - 1) + f (N - 1 + 2) = (2 * ((N - 1 : ℕ) : ℂ) + 3) / (γ * z) * f (N - 1 + 1) at eMid
    rw [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega,
      Nat.cast_sub (show 1 ≤ N by omega)] at eMid
    push_cast at eMid
    rw [show 2 * ((N : ℂ) - 1) + 3 = 2 * N + 1 by ring] at eMid
    change f N + f (N + 2) = (2 * (N : ℂ) + 3) / (γ * z) * f (N + 1) at ePlus
    have h2 : (2 * (N : ℂ) - 1) ≠ 0 := by
      exact_mod_cast (show (2 * (N : ℤ) - 1) ≠ 0 by omega)
    have h3 : (2 * (N : ℂ) + 3) ≠ 0 := by
      exact_mod_cast (show 2 * N + 3 ≠ 0 by omega)
    have h1 : (2 * (N : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show 2 * N + 1 ≠ 0 by omega)
    have e1 : (f (N - 2) + f N) / (2 * (N : ℂ) - 1) = f (N - 1) / (γ * z) := by
      rw [eMinus]
      field_simp [h2]
    have e2 : (f N + f (N + 2)) / (2 * (N : ℂ) + 3) = f (N + 1) / (γ * z) := by
      rw [ePlus]
      field_simp [h3]
    change L * f N / z ^ 2 = γ ^ 2 * L / (2 * N + 1) * _
    rw [e1, e2, ← add_div, eMid]
    field_simp [h1, h2, h3]
  · have hL : L = 0 := by
      dsimp [L]
      have hn : N ≤ 1 := by omega
      interval_cases N <;> interval_cases m <;> norm_num
    change L * f N / z ^ 2 = γ ^ 2 * L / (2 * N + 1) * _
    simp only [hL, zero_mul, mul_zero, zero_div]

/-- Radial differential operator after removing the algebraic prefactor. -/
private def spheroidalRadialOperator (m : ℕ) (γ2 lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - z ^ 2) * deriv (deriv f) z - 2 * (z + m / z) * deriv f z +
    ((lam : ℂ) + γ2 * (1 - z ^ 2) + (m : ℂ) * (m + 1) / z ^ 2) * f z

/-- Action of the radial operator on a scaled spherical wave. -/
private lemma spheroidalRadialOperator_radialCylinderFunction {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    {m N : ℕ} (hm : m ≤ N) {γ z : ℂ} (hz : γ * z ∈ slitPlane) {γ2 lam : ℝ}
    (hγ2 : (γ2 : ℂ) = γ ^ 2) :
    let f := fun k => radialCylinderFunction j k γ z
    spheroidalRadialOperator m γ2 lam (radialCylinderFunction j N γ) z =
      γ ^ 2 * ((N : ℂ) - m - 1) * ((N : ℂ) - m) / ((2 * N - 1) * (2 * N + 1)) * f (N - 2) +
        ((lam : ℂ) - (N : ℂ) * (N + 1) +
          2 * γ ^ 2 * ((N : ℂ) * (N + 1) - 1 + m ^ 2) /
            ((2 * (N : ℂ) - 1) * (2 * (N : ℂ) + 3))) * f N +
        γ ^ 2 * ((N : ℂ) + m + 1) * ((N : ℂ) + m + 2) / ((2 * N + 1) * (2 * N + 3)) *
          f (N + 2) := by
  let f := fun k => radialCylinderFunction j k γ z
  let L := ((N : ℂ) - m) * ((N : ℂ) - m - 1)
  let Q : ℂ := (lam : ℂ) - (N : ℂ) * (N + 1)
  have hw := slitPlane_ne_zero hz
  have hz0 := (mul_ne_zero_iff.mp hw).2
  have hgamma := (mul_ne_zero_iff.mp hw).1
  have he : spheroidalRadialOperator m γ2 lam (radialCylinderFunction j N γ) z =
      L * f N / z ^ 2 + Q * f N + 2 * γ * ((m : ℂ) + 1) / z * f (N + 1) := by
    rw [spheroidalRadialOperator, (hasDerivAt_deriv_radialCylinderFunction hj N hz).deriv,
      (hasDerivAt_radialCylinderFunction hj N hz).deriv, hγ2]
    simp only [L, Q, f]
    field_simp
    ring
  rw [he]
  have h1 : (2 * (N : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show 2 * N + 1 ≠ 0 by omega)
  have h2 : (2 * (N : ℂ) - 1) ≠ 0 := by
    exact_mod_cast (show (2 * (N : ℤ) - 1) ≠ 0 by omega)
  have h3 : (2 * (N : ℂ) + 3) ≠ 0 := by
      exact_mod_cast (show 2 * N + 3 ≠ 0 by omega)
  have hPlus := spheroidalPsi_recurrence hj N hw
  change f N + f (N + 2) = (2 * (N : ℂ) + 3) / (γ * z) * f (N + 1) at hPlus
  have hPlus' : 2 * γ * ((m : ℂ) + 1) / z * f (N + 1) =
      2 * γ ^ 2 * ((m : ℂ) + 1) / (2 * (N : ℂ) + 3) * (f N + f (N + 2)) := by
    rw [hPlus]
    field_simp
  rw [radialCylinderFunction_div_sq_weighted hj hm hw, hPlus']
  simp only [Q]
  dsimp only [f]
  field_simp [h1, h2, h3]
  simp only [mul_comm (2 : ℂ)] at h1 h2 h3
  field_simp [h1, h2, h3]
  ring

/-- Translate a natural summation index to the signed radial recurrence index. -/
private def spheroidalRadialSeriesIndex (n m : ℕ) (i : ℕ) : ℤ :=
  (i : ℤ) - ((n - m) / 2 : ℕ)

/-- Advancing the summation index advances the recurrence index by one. -/
private lemma spheroidalRadialSeriesIndex_succ (n m i : ℕ) :
    spheroidalRadialSeriesIndex n m (i + 1) = spheroidalRadialSeriesIndex n m i + 1 := by
  simp only [spheroidalRadialSeriesIndex, Nat.cast_add, Nat.cast_one]
  ring

/-- Distinct summation indices give distinct recurrence indices. -/
private lemma injective_spheroidalRadialSeriesIndex (n m : ℕ) :
    Function.Injective (spheroidalRadialSeriesIndex n m) := by
  intro i j h
  dsimp [spheroidalRadialSeriesIndex] at h
  omega

/-- Negative-order coefficient at the real part of the squared scale. -/
private def spheroidalRadialSeriesCoefficient (n m : ℕ) (γ : ℂ) (k : ℤ) : ℂ :=
  spheroidalCoeffNeg n m (γ ^ 2).re k

/-- Scaled radial wave of degree shifted by twice the signed index. -/
private def spheroidalRadialSeriesKernel (j n : ℕ) (γ : ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  radialCylinderFunction j ((n : ℤ) + 2 * k).toNat γ z

/-- Radial kernel multiplied by its negative-order coefficient. -/
private def spheroidalRadialSeriesTerm (j n m : ℕ) (γ : ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  spheroidalRadialSeriesCoefficient n m γ k * spheroidalRadialSeriesKernel j n γ k z

/-- Exterior of the unit disk with scaled argument in the slit plane. -/
private def spheroidalRadialOscillatoryDomain (γ : ℂ) : Set ℂ :=
  {z : ℂ | 1 < ‖z‖ ∧ γ * z ∈ slitPlane}

/-- The oscillatory domain is open. -/
private lemma isOpen_spheroidalRadialOscillatoryDomain (γ : ℂ) :
    IsOpen (spheroidalRadialOscillatoryDomain γ) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))

/-- Bound the scaled spherical wave using the Hankel polynomial majorant. -/
private lemma radialCylinderFunction_majorant {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    {γ : ℂ} (hγ : γ ≠ 0) {z : ℂ} (hz : z ∈ spheroidalRadialOscillatoryDomain γ) :
    ∃ (K : Set ℂ), K ∈ 𝓝 z ∧ ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧ ‖γ‖ ^ 2 * R ^ 2 < 1 ∧
      ∀ N : ℕ, ∀ w ∈ K, ‖radialCylinderFunction j N γ w‖ ≤ C * hankelPolynomialMajorant R N := by
  let r := (1 + ‖z‖) / 2
  let U := {w : ℂ | r < ‖w‖ ∧ γ * w ∈ slitPlane}
  have hr : 1 < r := by dsimp [r]; linarith [hz.1]
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))
  have hzU : z ∈ U := ⟨by dsimp [r]; linarith [hz.1], hz.2⟩
  obtain ⟨K, ⟨hKz, hK⟩, hKU⟩ := (compact_basis_nhds z).mem_iff.mp (hU.mem_nhds hzU)
  have hcont (N : ℕ) : ContinuousOn (radialCylinderFunction j N γ) K := fun w hw =>
    (hasDerivAt_radialCylinderFunction hj N (hKU hw).2).continuousAt.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hcont 0)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hcont 1)
  let C := 1 + max (max C₀ C₁) 0
  let R := (‖γ‖ * r)⁻¹
  have hγ0 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have _hr0 : 0 < r := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall : ‖γ‖ ^ 2 * R ^ 2 < 1 := by
    have he : ‖γ‖ ^ 2 * R ^ 2 = (r ^ 2)⁻¹ := by dsimp [R]; field_simp
    rw [he]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  refine ⟨K, hKz, R, C, hR, hC, hsmall, fun N w hw => ?_⟩
  let f : ℕ → ℂ := fun N => radialCylinderFunction j N γ w
  have hΩ := hKU hw
  have hRec k := spheroidalPsi_recurrence hj k (slitPlane_ne_zero hΩ.2)
  have hh : max ‖f 0‖ ‖f 1‖ ≤ C := by
    have hC' (C' : ℝ) (h : C' ≤ max C₀ C₁) : C' ≤ C := by
      dsimp [C]
      linarith [le_max_left (max C₀ C₁) (0 : ℝ)]
    exact max_le (le_trans (hC₀ _ hw) (hC' _ (le_max_left _ _)))
      (le_trans (hC₁ _ hw) (hC' _ (le_max_right _ _)))
  have hR' : ‖γ * w‖⁻¹ ≤ R := by
    rw [norm_mul]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hΩ.1.le hγ0.le)
  refine (norm_le_of_recurrence (slitPlane_ne_zero hΩ.2) hRec N).trans ?_
  rw [hankelPolynomialMajorant]
  refine mul_le_mul hh (Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_))
    (Finset.prod_nonneg fun i _ => by positivity) hC.le
  rw [div_eq_mul_inv]
  gcongr

/-- Summability of the radial majorant including the coefficient weights. -/
private lemma summable_radialSeries_weightedMajorant {n m : ℕ} (hmn : m ≤ n) {γ2 R : ℝ}
    (hγ2 : γ2 ≠ 0) (hR : 0 < R) (hsmall : |γ2| * R ^ 2 < 1) :
    Summable fun k : ℤ => |spheroidalCoeffNeg n m γ2 k| *
      ((((n : ℤ) + 2 * k).toNat + 1 : ℝ) ^ 2 *
        hankelPolynomialMajorant R ((n : ℤ) + 2 * k).toNat) := by
  let M : ℕ → ℝ := fun N => (N + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R N
  have hM : ∀ N, 0 < M N := fun N => mul_pos (by positivity) (hankelPolynomialMajorant_pos hR.le N)
  have hL : |γ2| / 16 * (16 * R ^ 2) < 1 := by
    convert hsmall using 1
    ring
  have hs := summable_abs_spheroidalCoeffNeg_mul hmn hγ2 hM
    (tendsto_hankelPolynomialErrorMajorant_ratio n hR) hL
  change Summable fun k : ℤ => |spheroidalCoeffNeg n m γ2 k| * M ((n : ℤ) + 2 * k).toNat
  refine Summable.of_nat_of_neg ?_ ?_
  · convert hs using 1
    funext k
    rw [show ((n : ℤ) + 2 * (k : ℤ)).toNat = n + 2 * k by omega]
  · refine summable_of_ne_finset_zero (s := Finset.range ((n - m) / 2 + 1)) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hlt : ¬(-(((n - m) / 2 : ℕ) : ℤ) ≤ -(k : ℤ)) := by omega
    simp only [spheroidalCoeffNeg_def, hlt, ↓reduceIte, abs_zero, zero_mul]

/-- Absolute real part of a real square in terms of the norm. -/
private lemma abs_re_sq_eq_norm_sq {γ : ℂ} (hγ2 : (γ ^ 2).im = 0) : |(γ ^ 2).re| = ‖γ‖ ^ 2 := by
  have hcast : (((γ ^ 2).re : ℝ) : ℂ) = γ ^ 2 := Complex.ext (by simp) (by simp [hγ2])
  rw [← norm_pow, ← hcast, norm_real, Real.norm_eq_abs, ofReal_re]

/-- A real square of a nonzero complex scale has nonzero real part. -/
private lemma re_sq_ne_zero {γ : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    (γ ^ 2).re ≠ 0 := by
  intro h
  have he := abs_re_sq_eq_norm_sq hγ2
  rw [h, abs_zero] at he
  exact (sq_pos_of_pos (norm_pos_iff.mpr hγ)).ne' he.symm

/-- Local uniform convergence of the oscillatory radial series. -/
private lemma tendstoLocallyUniformlyOn_spheroidalRadialSeries {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {γ : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    let f := fun (i : ℕ) (z : ℂ) =>
      spheroidalRadialSeriesTerm j n m γ (spheroidalRadialSeriesIndex n m i) z
    TendstoLocallyUniformlyOn (fun N => fun z => ∑ i ∈ Finset.range N, f i z)
      (fun z => ∑' i, f i z) atTop (spheroidalRadialOscillatoryDomain γ) := by
  let e := spheroidalRadialSeriesIndex n m
  have hinj := injective_spheroidalRadialSeriesIndex n m
  have hγ0 := re_sq_ne_zero hγ hγ2
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨K, hK, R, C, hR, hC, hsmall, hb⟩ := radialCylinderFunction_majorant hj hγ hz
  let M : ℕ → ℝ := fun i => C * (|spheroidalCoeffNeg n m (γ ^ 2).re (e i)| *
    ((((n : ℤ) + 2 * e i).toNat + 1 : ℝ) ^ 2 *
      hankelPolynomialMajorant R ((n : ℤ) + 2 * e i).toNat))
  have hu : Summable M :=
    ((summable_radialSeries_weightedMajorant hmn hγ0 hR
      (by rwa [abs_re_sq_eq_norm_sq hγ2])).comp_injective hinj).mul_left C
  refine ⟨K, mem_nhdsWithin_of_mem_nhds hK, tendstoUniformlyOn_tsum_nat hu fun i w hw => ?_⟩
  let N := ((n : ℤ) + 2 * e i).toNat
  have hN : 1 ≤ (N + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hB := (hankelPolynomialMajorant_pos hR.le N).le
  change ‖(spheroidalCoeffNeg n m (γ ^ 2).re (e i) : ℂ) * radialCylinderFunction j N γ w‖ ≤ M i
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |spheroidalCoeffNeg n m (γ ^ 2).re (e i)| * (C * hankelPolynomialMajorant R N) :=
      mul_le_mul_of_nonneg_left (hb N w hw) (abs_nonneg _)
    _ ≤ M i := by
      change _ ≤ C * (|spheroidalCoeffNeg n m (γ ^ 2).re (e i)| * ((N + 1 : ℝ)^2 *
        hankelPolynomialMajorant R N))
      rw [mul_left_comm]
      gcongr
      exact le_mul_of_one_le_left hB hN

/-- Differentiability of each radial term on the oscillatory domain. -/
private lemma differentiableOn_spheroidalRadialSeriesTerm {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (n m : ℕ) (γ : ℂ) (k : ℤ) :
    DifferentiableOn ℂ (spheroidalRadialSeriesTerm j n m γ k)
      (spheroidalRadialOscillatoryDomain γ) := fun _ hz =>
  ((hasDerivAt_radialCylinderFunction hj _ hz.2).const_mul
    _).differentiableAt.differentiableWithinAt

/-- Differentiability of the first derivative of each radial term. -/
private lemma differentiableOn_deriv_spheroidalRadialSeriesTerm {j : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (n m : ℕ) (γ : ℂ) (k : ℤ) :
    DifferentiableOn ℂ (deriv (spheroidalRadialSeriesTerm j n m γ k))
      (spheroidalRadialOscillatoryDomain γ) := by
  change DifferentiableOn ℂ (deriv (fun z => spheroidalRadialSeriesCoefficient n m γ k *
    radialCylinderFunction j ((n : ℤ) + 2 * k).toNat γ z)) _
  rw [deriv_const_mul_field']
  intro z hz
  exact ((hasDerivAt_deriv_radialCylinderFunction hj _ hz.2).const_mul
    _).differentiableAt.differentiableWithinAt

/-- The radial operator commutes with multiplication by a constant. -/
private lemma spheroidalRadialOperator_const_mul (f : ℂ → ℂ) (z : ℂ)
    (m : ℕ) (γ2 lam : ℝ) (a : ℂ) :
    spheroidalRadialOperator m γ2 lam (fun z => a * f z) z =
      a * spheroidalRadialOperator m γ2 lam f z := by
  simp only [spheroidalRadialOperator, deriv_const_mul_field']
  ring

/-- Three-term action of the radial operator on a series kernel. -/
private lemma spheroidalRadialOperator_spheroidalRadialSeriesKernel {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) {γ z : ℂ} (hz : γ * z ∈ slitPlane)
    (hγ2 : (γ ^ 2).im = 0) :
    let γ2 := (γ ^ 2).re
    let B := spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2
    let f := fun l => spheroidalRadialSeriesKernel j n γ l z
    spheroidalRadialOperator m γ2 (spheroidalEigenvalue n m γ2)
      (spheroidalRadialSeriesKernel j n γ k) z =
      -(spheroidalRadialUpperCoefficient n m γ2 (k - 1) : ℂ) * f (k - 1) - (B : ℂ) * f k -
        (spheroidalRadialLowerCoefficient n m γ2 (k + 1) : ℂ) * f (k + 1) := by
  let N := ((n : ℤ) + 2 * k).toNat
  have hN0 : (N : ℤ) = (n : ℤ) + 2 * k := by dsimp [N]; omega
  have hN : (N : ℂ) = (n : ℂ) + 2 * k := by exact_mod_cast hN0
  have hm : m ≤ N := by omega
  have hmN : ((n : ℤ) + 2 * (k - 1)).toNat = N - 2 := by omega
  have hpN : ((n : ℤ) + 2 * (k + 1)).toNat = N + 2 := by omega
  have hγ : (((γ ^ 2).re : ℝ) : ℂ) = γ ^ 2 := Complex.ext (by simp) (by simp [hγ2])
  change spheroidalRadialOperator m (γ ^ 2).re _ (radialCylinderFunction j N γ) z = _
  simp only [spheroidalRadialSeriesKernel]
  rw [spheroidalRadialOperator_radialCylinderFunction hj hm hz hγ, hmN, hpN]
  simp only [spheroidalRadialUpperCoefficient, spheroidalRadialLowerCoefficient,
    spheroidalRecurrenceB_def]
  push_cast
  rw [hγ, hN]
  ring

/-- Boundary contribution in the telescoping radial recurrence. -/
private def spheroidalRadialBoundary (j n m : ℕ) (γ : ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  let γ2 := (γ ^ 2).re
  let a := spheroidalRadialSeriesCoefficient n m γ
  let f := fun l => spheroidalRadialSeriesKernel j n γ l z
  spheroidalRadialLowerCoefficient n m γ2 k * a (k - 1) * f k -
    spheroidalRadialUpperCoefficient n m γ2 (k - 1) * a k * f (k - 1)

/-- The radial operator on a series term gives a boundary difference. -/
private lemma spheroidalRadialOperator_spheroidalRadialSeriesTerm {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) {γ z : ℂ} (hz : z ∈ spheroidalRadialOscillatoryDomain γ)
    (hγ2 : (γ ^ 2).im = 0) :
    spheroidalRadialOperator m (γ ^ 2).re (spheroidalEigenvalue n m (γ ^ 2).re)
      (spheroidalRadialSeriesTerm j n m γ k) z =
      spheroidalRadialBoundary j n m γ k z - spheroidalRadialBoundary j n m γ (k + 1) z := by
  unfold spheroidalRadialSeriesTerm
  rw [spheroidalRadialOperator_const_mul,
    spheroidalRadialOperator_spheroidalRadialSeriesKernel hj hmn hk hz.2 hγ2]
  simp only [spheroidalRadialBoundary, add_sub_cancel_right, spheroidalRadialSeriesCoefficient]
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (spheroidalCoeffNeg_recurrence hmn (γ ^ 2).re hk)
  push_cast at hr ⊢
  linear_combination -spheroidalRadialSeriesKernel j n γ k z * hr

/-- Vanishing of the initial boundary contribution. -/
private lemma spheroidalRadialBoundary_first (j : ℕ) {n m : ℕ} (hmn : m ≤ n) (γ z : ℂ) :
    spheroidalRadialBoundary j n m γ (spheroidalRadialSeriesIndex n m 0) z = 0 := by
  let k := -(((n - m) / 2 : ℕ) : ℤ)
  rw [show spheroidalRadialSeriesIndex n m 0 = k by simp [spheroidalRadialSeriesIndex, k]]
  have hA : spheroidalRadialSeriesCoefficient n m γ (k - 1) = 0 := by
    have hk : ¬(-(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1) := by dsimp [k]; omega
    simp only [spheroidalRadialSeriesCoefficient, spheroidalCoeffNeg_def, hk, ↓reduceIte,
      ofReal_zero]
  have hC : spheroidalRadialUpperCoefficient n m (γ ^ 2).re (k - 1) = 0 := by
    have he : (n : ℤ) - m + 2 * k = 0 ∨ (n : ℤ) - m + 2 * k = 1 := by dsimp [k]; omega
    have hn (l : ℤ) (hl : (n : ℤ) - m + 2 * k = l) : (n : ℝ) - m + 2 * k = l := by exact_mod_cast hl
    have hab : ((n : ℝ) - m + 2 * k - 1) * ((n : ℝ) - m + 2 * k) = 0 := by
      rcases he with he | he <;> rw [hn _ he] <;> norm_num
    unfold spheroidalRadialUpperCoefficient
    push_cast
    rw [show (n : ℝ) - m + 2 * ((k : ℝ) - 1) + 1 = (n : ℝ) - m + 2 * k - 1 by ring,
      show (n : ℝ) - m + 2 * ((k : ℝ) - 1) + 2 = (n : ℝ) - m + 2 * k by ring,
      hab, mul_zero, zero_div]
  simp [spheroidalRadialBoundary, hA, hC]

/-! ### Cancellation of the boundary terms -/

/-- Bound for a two-step increase of the Hankel polynomial majorant. -/
private lemma hankelPolynomialMajorant_succ_succ_le {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    hankelPolynomialMajorant R (N + 2) ≤
      (3 * R + 1) ^ 2 * ((N + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R N) := by
  rw [show N + 2 = (N + 1) + 1 by omega,
    hankelPolynomialMajorant_succ, hankelPolynomialMajorant_succ]
  push_cast
  let C := (3 * R + 1) * ((N : ℝ) + 1)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have ha : (2 * (N : ℝ) + 1) * R + 1 ≤ C := by
    dsimp [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hR]
  have hb : (2 * ((N : ℝ) + 1) + 1) * R + 1 ≤ C := by
    dsimp [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hR]
  have hB := (hankelPolynomialMajorant_pos hR N).le
  calc
    _ ≤ hankelPolynomialMajorant R N * C * C := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha hB) hb (by positivity) (mul_nonneg hB hc)
    _ = _ := by dsimp [C]; ring

/-- Asymptotic ratios of the radial recurrence terms. -/
private lemma tendsto_radialRatios (a b c d : ℝ) :
    Tendsto (fun i : ℕ => (a + 2 * (i : ℝ)) * (b + 2 * i) / (4 * (c + 2 * i) * (d + 2 * i)))
      atTop (𝓝 (1 / 4)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (tendsto_quad_div a b).div
    ((tendsto_quad_div c d).const_mul 4) (by norm_num)
  convert h using 1
  · funext i
    dsimp
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (show ((i : ℝ) + 1) ^ 2 ≠ 0 by positivity)]
    push_cast
    ring
  · norm_num

/-- Limit of the shifted lower radial coefficient. -/
private lemma tendsto_spheroidalRadialLowerCoefficient_succ (n m : ℕ) (γ2 : ℝ) :
    Tendsto (fun i : ℕ =>
      (spheroidalRadialLowerCoefficient n m γ2 (spheroidalRadialSeriesIndex n m (i + 1)) : ℂ))
      atTop (𝓝 ((-γ2 / 4 : ℝ) : ℂ)) := by
  let d : ℝ := n - 2 * ((n - m) / 2 : ℕ)
  have h := (tendsto_radialRatios (d + m + 1) (d + m + 2) (d + 1 / 2) (d + 3 / 2)).const_mul (-γ2)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_ : _)
  convert h using 1
  · funext i
    simp only [d, spheroidalRadialLowerCoefficient, spheroidalRadialSeriesIndex]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring
  · ring

/-- Limit of the upper radial coefficient. -/
private lemma tendsto_spheroidalRadialUpperCoefficient (n m : ℕ) (γ2 : ℝ) :
    Tendsto (fun i : ℕ =>
      (spheroidalRadialUpperCoefficient n m γ2 (spheroidalRadialSeriesIndex n m i) : ℂ))
      atTop (𝓝 ((-γ2 / 4 : ℝ) : ℂ)) := by
  let d : ℝ := n - 2 * ((n - m) / 2 : ℕ)
  have h := (tendsto_radialRatios (d - m + 1) (d - m + 2) (d + 3 / 2) (d + 5 / 2)).const_mul (-γ2)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_ : _)
  convert h using 1
  · funext i
    simp only [d, spheroidalRadialUpperCoefficient, spheroidalRadialSeriesIndex]
    simp only [Int.cast_sub, Int.cast_natCast]
    ring
  · ring

/-- Summability of radial terms with shifted indices. -/
private lemma summable_spheroidalRadialShiftedTerms {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0)
    (hz : z ∈ spheroidalRadialOscillatoryDomain γ) :
    let e := spheroidalRadialSeriesIndex n m
    let a := spheroidalRadialSeriesCoefficient n m γ
    let f := fun k => spheroidalRadialSeriesKernel j n γ k z
    Summable (fun i : ℕ => a (e i) * f (e (i + 1))) ∧
      Summable (fun i : ℕ => a (e (i + 1)) * f (e i)) := by
  let e := spheroidalRadialSeriesIndex n m
  let N := fun i : ℕ => ((n : ℤ) + 2 * e i).toNat
  have hN (i : ℕ) : N (i + 1) = N i + 2 := by
    dsimp [N]
    have he : e (i + 1) = e i + 1 := spheroidalRadialSeriesIndex_succ n m i
    rw [he]
    have hn : 0 ≤ (n : ℤ) + 2 * e i := by dsimp [e, spheroidalRadialSeriesIndex]; omega
    omega
  obtain ⟨K, hK, R, C, hR, hC, hsmall, hb⟩ := radialCylinderFunction_majorant hj hγ hz
  have hzK := mem_of_mem_nhds hK
  let M := fun i => |spheroidalCoeffNeg n m (γ ^ 2).re (e i)| *
    ((N i + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R (N i))
  have hs : Summable M :=
    (summable_radialSeries_weightedMajorant hmn (re_sq_ne_zero hγ hγ2) hR
      (by rwa [abs_re_sq_eq_norm_sq hγ2])).comp_injective
      (injective_spheroidalRadialSeriesIndex n m)
  constructor
  · refine Summable.of_norm_bounded (hs.mul_left (C * (3 * R + 1) ^ 2)) fun i => ?_
    change ‖(spheroidalCoeffNeg n m (γ ^ 2).re (e i) : ℂ) *
      radialCylinderFunction j (N (i + 1)) γ z‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_eq_abs, hN]
    have hB := hankelPolynomialMajorant_succ_succ_le hR.le (N i)
    calc
      _ ≤ |spheroidalCoeffNeg n m (γ ^ 2).re (e i)| * (C * hankelPolynomialMajorant R (N i + 2)) :=
        mul_le_mul_of_nonneg_left (hb _ z hzK) (abs_nonneg _)
      _ ≤ |spheroidalCoeffNeg n m (γ ^ 2).re (e i)| *
          (C * ((3 * R + 1) ^ 2 * ((N i + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R (N i)))) :=
        by gcongr
      _ = _ := by dsimp [M]; ring
  · have hshift : Function.Injective (fun i : ℕ => i + 1) := Nat.succ_injective
    have hs' := hs.comp_injective hshift
    refine Summable.of_norm_bounded (hs'.mul_left C) fun i => ?_
    change ‖(spheroidalCoeffNeg n m (γ ^ 2).re (e (i + 1)) : ℂ) *
      radialCylinderFunction j (N i) γ z‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    have hm : hankelPolynomialMajorant R (N i) ≤ hankelPolynomialMajorant R (N (i + 1)) :=
      hankelPolynomialMajorant_mono hR.le (by rw [hN]; omega)
    have hN1 : 1 ≤ (N (i + 1) + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (N (i + 1))]
    calc
      _ ≤ |spheroidalCoeffNeg n m (γ ^ 2).re (e (i + 1))| *
          (C * hankelPolynomialMajorant R (N i)) :=
        mul_le_mul_of_nonneg_left (hb _ z hzK) (abs_nonneg _)
      _ ≤ _ := by
        dsimp only [M, Function.comp_apply]
        rw [mul_left_comm]
        gcongr
        exact hm.trans (le_mul_of_one_le_left (hankelPolynomialMajorant_pos hR.le _).le hN1)

/-- The terminal boundary contribution tends to zero. -/
private lemma tendsto_spheroidalRadialBoundary {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0)
    (hz : z ∈ spheroidalRadialOscillatoryDomain γ) :
    Tendsto (fun i : ℕ => spheroidalRadialBoundary j n m γ (spheroidalRadialSeriesIndex n m i) z)
      atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := summable_spheroidalRadialShiftedTerms hj hmn hγ hγ2 hz
  have ht1 := (tendsto_spheroidalRadialLowerCoefficient_succ n m (γ ^ 2).re).mul
    h1.tendsto_atTop_zero
  have ht2 := (tendsto_spheroidalRadialUpperCoefficient n m (γ ^ 2).re).mul h2.tendsto_atTop_zero
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [mul_zero] at ht1 ht2
  convert ht1.sub ht2 using 1
  · funext i
    simp only [spheroidalRadialBoundary, spheroidalRadialSeriesIndex_succ,
      add_sub_cancel_right, mul_assoc]
  · simp

/-- Interchange the radial operator with finite summation. -/
private lemma spheroidalRadialOperator_sum {ι : Type*} (s : Finset ι) {U : Set ℂ} (hU : IsOpen U)
    {f : ι → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hf' : ∀ i, DifferentiableOn ℂ (deriv (f i)) U) {z : ℂ} (hz : z ∈ U) (m : ℕ) (γ2 lam : ℝ) :
    spheroidalRadialOperator m γ2 lam (fun z => ∑ i ∈ s, f i z) z =
      ∑ i ∈ s, spheroidalRadialOperator m γ2 lam (f i) z := by
  have he : deriv (fun z => ∑ i ∈ s, f i z) =ᶠ[𝓝 z] fun z => ∑ i ∈ s, deriv (f i) z := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact deriv_fun_sum fun i _ => (hf i).differentiableAt (hU.mem_nhds hw)
  simp only [spheroidalRadialOperator, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [he.deriv_eq, he.eq_of_nhds,
    deriv_fun_sum fun i _ => (hf' i).differentiableAt (hU.mem_nhds hz)]

/-- The radial series solves the differential equation without the prefactor. -/
private lemma spheroidalRadialSeries_satisfiesEquation {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {γ : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    let F := fun z => ∑' i : ℕ,
      spheroidalRadialSeriesTerm j n m γ (spheroidalRadialSeriesIndex n m i) z
    DifferentiableOn ℂ F (spheroidalRadialOscillatoryDomain γ) ∧
      DifferentiableOn ℂ (deriv F) (spheroidalRadialOscillatoryDomain γ) ∧
      ∀ z ∈ spheroidalRadialOscillatoryDomain γ,
        spheroidalRadialOperator m (γ ^ 2).re (spheroidalEigenvalue n m (γ ^ 2).re) F z = 0 := by
  let e := spheroidalRadialSeriesIndex n m
  let f := fun i => spheroidalRadialSeriesTerm j n m γ (e i)
  let F := fun z => ∑' i : ℕ, f i z
  let P := fun N (z : ℂ) => ∑ i ∈ Finset.range N, f i z
  let U := spheroidalRadialOscillatoryDomain γ
  have hU : IsOpen U := isOpen_spheroidalRadialOscillatoryDomain γ
  have hf i : DifferentiableOn ℂ (f i) U :=
    differentiableOn_spheroidalRadialSeriesTerm hj n m γ (e i)
  have hf' i : DifferentiableOn ℂ (deriv (f i)) U :=
    differentiableOn_deriv_spheroidalRadialSeriesTerm hj n m γ (e i)
  have hd N : DifferentiableOn ℂ (P N) U := DifferentiableOn.fun_sum fun i _ => hf i
  have hd' N : DifferentiableOn ℂ (deriv (P N)) U := (hd N).deriv hU
  have h : TendstoLocallyUniformlyOn P F atTop U :=
    tendstoLocallyUniformlyOn_spheroidalRadialSeries hj hmn hγ hγ2
  have h' := h.deriv (Eventually.of_forall hd) hU
  have h'' := h'.deriv (Eventually.of_forall hd') hU
  refine ⟨h.differentiableOn (Eventually.of_forall hd) hU,
    h'.differentiableOn (Eventually.of_forall hd') hU, fun z hz => ?_⟩
  let Q := spheroidalRadialOperator m (γ ^ 2).re (spheroidalEigenvalue n m (γ ^ 2).re)
  let W := fun i => spheroidalRadialBoundary j n m γ (e i) z
  have hlim : Tendsto (fun N => Q (P N) z) atTop (𝓝 (Q F z)) := by
    change Tendsto (fun N => (1 - z ^ 2) * deriv (deriv (P N)) z - 2 * (z + m / z) * deriv (P N) z +
      ((spheroidalEigenvalue n m (γ ^ 2).re : ℂ) + (γ ^ 2).re * (1 - z ^ 2) +
        (m : ℂ) * (m + 1) / z ^ 2) *
        P N z) atTop _
    exact (((h''.tendsto_at hz).const_mul _).sub ((h'.tendsto_at hz).const_mul _)).add
      ((h.tendsto_at hz).const_mul _)
  have hterm (i : ℕ) : Q (f i) z = W i - W (i + 1) := by
    have hi : -(((n - m) / 2 : ℕ) : ℤ) ≤ e i := by dsimp [e, spheroidalRadialSeriesIndex]; omega
    have he : e (i + 1) = e i + 1 := spheroidalRadialSeriesIndex_succ n m i
    simpa only [Q, W, f, he] using
      spheroidalRadialOperator_spheroidalRadialSeriesTerm hj hmn hi hz hγ2
  have hsum (N : ℕ) : ∑ i ∈ Finset.range N, (W i - W (i + 1)) = W 0 - W N := by
    induction N with
    | zero => simp
    | succ N hN => rw [Finset.sum_range_succ, hN]; ring
  have hPartial (N : ℕ) : Q (P N) z = -W N := by
    change Q (fun z => ∑ i ∈ Finset.range N, f i z) z = -W N
    unfold Q
    rw [spheroidalRadialOperator_sum _ hU hf hf' hz]
    change ∑ i ∈ Finset.range N, Q (f i) z = _
    simp only [hterm]
    rw [hsum]
    simp only [W, e, spheroidalRadialBoundary_first j hmn γ z, zero_sub]
  have hzero := (tendsto_spheroidalRadialBoundary hj hmn hγ hγ2 hz).neg
  exact tendsto_nhds_unique hlim (by simpa only [hPartial, neg_zero] using hzero)

/-- Identify the sum of the indexed radial terms with the radial series. -/
private lemma tsum_spheroidalRadialSeries (j n m : ℕ) (γ z : ℂ) :
    (∑' i : ℕ, spheroidalRadialSeriesTerm j n m γ (spheroidalRadialSeriesIndex n m i) z) =
      ∑' k : ℤ, spheroidalRadialSeriesTerm j n m γ k z := by
  refine (injective_spheroidalRadialSeriesIndex n m).tsum_eq
    (f := fun k => spheroidalRadialSeriesTerm j n m γ k z) ?_
  intro k hk
  have hk0 : -(((n - m) / 2 : ℕ) : ℤ) ≤ k := by
    by_contra hlt
    apply hk
    simp only [spheroidalRadialSeriesTerm, spheroidalRadialSeriesCoefficient,
      spheroidalCoeffNeg_def, hlt, ↓reduceIte, ofReal_zero, zero_mul]
  refine ⟨(k + (((n - m) / 2 : ℕ) : ℤ)).toNat, ?_⟩
  dsimp [spheroidalRadialSeriesIndex]
  omega

/-- Domain of the principal radial prefactor away from zero. -/
private def spheroidalRadialPrefactorDomain : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ 1 - z ^ (-2 : ℤ) ∈ slitPlane}

/-- The domain of the principal radial prefactor is open. -/
private lemma isOpen_spheroidalRadialPrefactorDomain : IsOpen spheroidalRadialPrefactorDomain := by
  have hU : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hp : ContinuousAt (fun z : ℂ => 1 - z ^ (-2 : ℤ)) z :=
    continuousAt_const.sub ((hasDerivAt_zpow (-2 : ℤ) z (Or.inl hz.1)).continuousAt)
  filter_upwards [hU.mem_nhds hz.1, hp.eventually (isOpen_slitPlane.mem_nhds hz.2)] with w hw1 hw2
  exact ⟨hw1, hw2⟩

/-- The radial prefactor domain excludes 1 and −1. -/
private lemma one_sub_sq_ne_zero_of_mem_spheroidalRadialPrefactorDomain {z : ℂ}
    (hz : z ∈ spheroidalRadialPrefactorDomain) : 1 - z ^ 2 ≠ 0 := by
  intro h
  apply slitPlane_ne_zero hz.2
  rw [zpow_neg, zpow_ofNat, show z ^ 2 = 1 by linear_combination -h]
  norm_num

/-- Derivative of the principal radial power on its branch domain. -/
private lemma hasDerivAt_spheroidalRadialPower (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hq : 1 - z ^ (-2 : ℤ) ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2))
      (-(m : ℂ) / (z * (1 - z ^ 2)) * (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)) z := by
  have hq0 := slitPlane_ne_zero hq
  have he := one_sub_sq_ne_zero_of_mem_spheroidalRadialPrefactorDomain ⟨hz, hq⟩
  have hT := (hasDerivAt_zpow (-2 : ℤ) z (Or.inl hz)).const_sub 1
  refine (hT.cpow_const (c := (m : ℂ) / 2) hq).congr_deriv ?_
  rw [cpow_sub _ _ hq0, cpow_one, show (-2 - 1 : ℤ) = -(3 : ℤ) by decide]
  simp only [zpow_neg, zpow_ofNat, Int.cast_neg, Int.cast_ofNat]
  have he' : -1 + z ^ 2 ≠ 0 := by
    intro h
    apply he
    linear_combination -h
  field_simp [he']
  ring_nf
  field_simp [he']
  ring

/-- Restore the radial prefactor to recover the spheroidal equation. -/
private lemma isSpheroidalSolutionOn_mul_of_spheroidalRadialOperator {m : ℕ} {γ2 lam : ℝ}
    {U : Set ℂ} (hU : IsOpen U) (hU0 : ∀ z ∈ U, z ≠ 0) (hU1 : ∀ z ∈ U, 1 - z ^ 2 ≠ 0)
    {f p : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf' : DifferentiableOn ℂ (deriv f) U)
    (hp : ∀ z ∈ U, HasDerivAt p (-(m : ℂ) / (z * (1 - z ^ 2)) * p z) z)
    (hfode : ∀ z ∈ U, spheroidalRadialOperator m γ2 lam f z = 0) :
    IsSpheroidalSolutionOn lam γ2 m U (fun z => p z * f z) := by
  have hd (z : ℂ) (hz : z ∈ U) := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hd' (z : ℂ) (hz : z ∈ U) := (hf'.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hpf (z : ℂ) (hz : z ∈ U) := (hp z hz).mul (hd z hz)
  have he (z : ℂ) (hz : z ∈ U) : (fun t => (1 - t ^ 2) * deriv (fun w => p w * f w) t) =ᶠ[𝓝 z]
      fun t => p t * ((1 - t ^ 2) * deriv f t - ((m : ℂ) / t) * f t) := by
    filter_upwards [hU.mem_nhds hz] with t ht
    change (1 - t ^ 2) * deriv (p * f) t = _
    rw [(hpf t ht).deriv]
    field_simp [hU0 t ht, hU1 t ht]
    ring
  refine ⟨fun z hz => (hpf z hz).differentiableAt, fun z hz => ?_⟩
  have hq : HasDerivAt (fun t : ℂ => 1 - t ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub 1)
  have hm : HasDerivAt (fun t : ℂ => (m : ℂ) / t) (-((m : ℂ) / z ^ 2)) z := by
    refine ((hasDerivAt_const z (m : ℂ)).div (hasDerivAt_id z) (hU0 z hz)).congr_deriv ?_
    simp [neg_div]
  have h := (hp z hz).mul ((hq.mul (hd' z hz)).sub (hm.mul (hd z hz)))
  refine (h.congr_of_eventuallyEq (he z hz)).congr_deriv ?_
  have hode := hfode z hz
  unfold spheroidalRadialOperator at hode
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination (norm := skip) p z * hode
  field_simp [hU0 z hz, hU1 z hz]
  ring

/-- The oscillatory radial function solves the spheroidal differential equation. -/
private lemma isSpheroidalSolutionOn_spheroidalRadial_oscillatory {j n m : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hmn : m ≤ n) {γ : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    IsSpheroidalSolutionOn (spheroidalEigenvalue n m (γ ^ 2).re) (γ ^ 2).re m
      (spheroidalRadialPrefactorDomain ∩ spheroidalRadialOscillatoryDomain γ)
      (fun z => spheroidalRadial j n m z γ) := by
  let U := spheroidalRadialPrefactorDomain ∩ spheroidalRadialOscillatoryDomain γ
  let A : ℂ := spheroidalANeg n m (γ ^ 2).re
  let p := fun z : ℂ => (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) / A
  let F := fun z => ∑' i : ℕ,
      spheroidalRadialSeriesTerm j n m γ (spheroidalRadialSeriesIndex n m i) z
  have hU : IsOpen U :=
    isOpen_spheroidalRadialPrefactorDomain.inter (isOpen_spheroidalRadialOscillatoryDomain γ)
  have hU0 (z : ℂ) (hz : z ∈ U) : z ≠ 0 := hz.1.1
  have hU1 (z : ℂ) (hz : z ∈ U) : 1 - z ^ 2 ≠ 0 :=
    one_sub_sq_ne_zero_of_mem_spheroidalRadialPrefactorDomain hz.1
  obtain ⟨hf, hf', hode⟩ := spheroidalRadialSeries_satisfiesEquation hj hmn hγ hγ2
  have hp (z : ℂ) (hz : z ∈ U) : HasDerivAt p (-(m : ℂ) / (z * (1 - z ^ 2)) * p z) z := by
    have h := (hasDerivAt_spheroidalRadialPower m hz.1.1 hz.1.2).div_const A
    simpa only [p, mul_div_assoc] using h
  have h := isSpheroidalSolutionOn_mul_of_spheroidalRadialOperator hU hU0 hU1
    (hf.mono inter_subset_right) (hf'.mono inter_subset_right) hp (fun z hz => hode z hz.2)
  refine h.congr hU fun z _ => ?_
  change p z * F z = spheroidalRadial j n m z γ
  rw [spheroidalRadial_def, show F z = _ from tsum_spheroidalRadialSeries j n m γ z]
  rfl

end DLMF.Spheroidal
