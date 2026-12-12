/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Spheroidal.Radial.Hankel
import all DLMF.Spheroidal.Radial.Equation
import all DLMF.Spheroidal.FerrersSeries.RecurrencesAndConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Topology

/-!
# Hankel amplitudes for the radial spheroidal functions

The amplitudes of the two oscillatory radial functions are analytic in `1/(γz)` near
zero and have value one there. This gives the boundary value of their weighted Wronskian
at infinity used in DLMF 30.11.7.
-/

noncomputable section

open Complex Set Filter Asymptotics Metric
open scoped Real Topology

namespace DLMF.Spheroidal

/-- Preconnectedness of the exterior oscillatory domain. -/
private lemma isPreconnected_spheroidalRadialOscillatoryDomain {γ : ℂ} (hγ : γ ≠ 0) :
    IsPreconnected (spheroidalRadialOscillatoryDomain γ) := by
  let V := {v : ℂ | Real.log ‖γ‖ < v.re} ∩ ({v : ℂ | -π < v.im} ∩ {v : ℂ | v.im < π})
  let f := fun v : ℂ => exp v / γ
  have hV : Convex ℝ V := (convex_halfSpace_gt reCLM.isLinear (Real.log ‖γ‖)).inter
    ((convex_halfSpace_gt imCLM.isLinear (-π)).inter (convex_halfSpace_lt imCLM.isLinear π))
  have hγ0 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have he : f '' V = spheroidalRadialOscillatoryDomain γ := by
    ext z
    constructor
    · rintro ⟨v, ⟨hvr, hvi1, hvi2⟩, rfl⟩
      change 1 < ‖exp v / γ‖ ∧ γ * (exp v / γ) ∈ slitPlane
      rw [norm_div, norm_exp, lt_div_iff₀ hγ0, one_mul, ← Real.exp_log hγ0, Real.exp_lt_exp,
        show γ * (exp v / γ) = exp v by field_simp [hγ], mem_slitPlane_iff_arg,
        ← log_im, log_exp hvi1 hvi2.le]
      exact ⟨hvr, hvi2.ne, exp_ne_zero v⟩
    · intro hz
      have hw := slitPlane_ne_zero hz.2
      refine ⟨log (γ * z), ?_, ?_⟩
      · change Real.log ‖γ‖ < re (log (γ * z)) ∧ -π < im (log (γ * z)) ∧ im (log (γ * z)) < π
        rw [log_re, log_im, norm_mul]
        exact ⟨Real.log_lt_log hγ0 (lt_mul_of_one_lt_right hγ0 hz.1),
          neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hz.2).1⟩
      · dsimp [f]
        rw [exp_log hw]
        field_simp [hγ]
  rw [← he]
  exact hV.isPreconnected.image f (continuous_exp.div_const γ).continuousOn

/-- Subtracting a point of the open unit disk from one avoids the cut. -/
private lemma one_sub_mem_slitPlane_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ∈ slitPlane := by
  apply Or.inl
  simp only [sub_re, one_re]
  linarith [Complex.abs_re_le_norm u, le_abs_self u.re]

/-- The base of the radial power avoids the cut outside the unit disk. -/
private lemma one_sub_zpow_neg_two_mem_slitPlane {z : ℂ} (hz : 1 < ‖z‖) :
    1 - z ^ (-2 : ℤ) ∈ slitPlane := by
  apply one_sub_mem_slitPlane_of_norm_lt_one
  rw [norm_zpow, zpow_neg, zpow_ofNat]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hz (by decide : 2 ≠ 0))

/-- Every Hankel polynomial has constant term one. -/
private lemma hankelPolynomial_at_zero (s : ℂ) (N : ℕ) : hankelPolynomial s N 0 = 1 := by
  induction N using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [hankelPolynomial]
  | more N h₀ _h₁ => simp [hankelPolynomial, h₀]

/-- Complex differentiability of the Hankel polynomial. -/
private lemma differentiable_hankelPolynomial (s : ℂ) (N : ℕ) :
    Differentiable ℂ (hankelPolynomial s N) := by
  induction N using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one =>
    rw [show hankelPolynomial s 1 = fun u => 1 + s * u from rfl]
    fun_prop
  | more N h₀ h₁ =>
    rw [show hankelPolynomial s (N + 2) =
      fun u => hankelPolynomial s N u + s * (2 * N + 3) * u * hankelPolynomial s (N + 1) u from rfl]
    exact h₀.add ((differentiable_const _ |>.mul differentiable_id).mul h₁)

/-- Weighted contribution from a Hankel polynomial minus its constant term. -/
private def radialHankelErrorTerm (n m : ℕ) (γ2 : ℝ) (s u : ℂ) (k : ℤ) : ℂ :=
  (spheroidalCoeffNeg n m γ2 k : ℂ) * (-1 : ℂ) ^ k *
    (hankelPolynomial s ((n : ℤ) + 2 * k).toNat u - 1)

/-- Normalized radial Hankel amplitude as a function of reciprocal argument. -/
private def radialHankelAmplitude (n m : ℕ) (γ s u : ℂ) : ℂ :=
  (1 - (γ * u) ^ 2) ^ ((m : ℂ) / 2) *
    (1 + (∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2).re s u k) / spheroidalANeg n m (γ ^ 2).re)

/-- The normalized Hankel amplitude equals one at the origin. -/
private lemma radialHankelAmplitude_at_zero (n m : ℕ) (γ s : ℂ) :
    radialHankelAmplitude n m γ s 0 = 1 := by
  simp [radialHankelAmplitude, radialHankelErrorTerm, hankelPolynomial_at_zero]

/-- Disk radius for the reciprocal-argument amplitude. -/
private def radialHankelAmplitudeRadius (γ : ℂ) : ℝ := (2 * ‖γ‖)⁻¹

/-- A nonzero scale gives a positive disk radius. -/
private lemma radialHankelAmplitudeRadius_pos {γ : ℂ} (hγ : γ ≠ 0) :
    0 < radialHankelAmplitudeRadius γ := by
  dsimp [radialHankelAmplitudeRadius]
  positivity

/-- Summability of the amplitude majorant. -/
private lemma summable_radialHankelAmplitudeMajorant {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    let R := radialHankelAmplitudeRadius γ
    Summable fun k : ℤ => |spheroidalCoeffNeg n m (γ ^ 2).re k| *
      ((((n : ℤ) + 2 * k).toNat + 1 : ℝ) ^ 2 *
        hankelPolynomialMajorant R ((n : ℤ) + 2 * k).toNat) := by
  refine summable_radialSeries_weightedMajorant hmn (re_sq_ne_zero hγ hγ2)
    (radialHankelAmplitudeRadius_pos hγ) ?_
  rw [abs_re_sq_eq_norm_sq hγ2]
  have hγ0 : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hγ
  dsimp [radialHankelAmplitudeRadius]
  field_simp
  nlinarith [sq_pos_of_ne_zero hγ0]

/-- Uniform disk estimate for each Hankel error term. -/
private lemma norm_radialHankelErrorTerm_le_of_norm_le (n m : ℕ) {γ2 : ℝ} {s u : ℂ} {R : ℝ}
    (hs : ‖s‖ = 1) (hu : ‖u‖ ≤ R) (k : ℤ) :
    ‖radialHankelErrorTerm n m γ2 s u k‖ ≤ |spheroidalCoeffNeg n m γ2 k| *
      ((((n : ℤ) + 2 * k).toNat + 1 : ℝ) ^ 2 *
        hankelPolynomialMajorant R ((n : ℤ) + 2 * k).toNat) * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  simp only [radialHankelErrorTerm, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    mul_one, norm_real, Real.norm_eq_abs]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_hankelPolynomial_sub_one_le hs hu _).2.trans ?_)
    (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left hu
    (mul_nonneg (sq_nonneg _) (hankelPolynomialMajorant_pos hR _).le)

/-- Holomorphy of the amplitude in its disk of convergence. -/
private lemma differentiableOn_radialHankelAmplitude {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) {s : ℂ} (hs : ‖s‖ = 1) :
    DifferentiableOn ℂ (radialHankelAmplitude n m γ s)
      (ball 0 (radialHankelAmplitudeRadius γ)) := by
  let R := radialHankelAmplitudeRadius γ
  have hM := (summable_radialHankelAmplitudeMajorant hmn hγ hγ2).mul_right R
  have hE : DifferentiableOn ℂ (fun u => ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2).re s u k)
      (ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm hM ?_ isOpen_ball fun k u hu =>
      norm_radialHankelErrorTerm_le_of_norm_le n m hs (le_of_lt (by simpa using hu)) k
    intro k
    exact ((differentiable_hankelPolynomial s _).sub_const 1 |>.const_mul _).differentiableOn
  have hP : DifferentiableOn ℂ (fun u : ℂ => (1 - (γ * u) ^ 2) ^ ((m : ℂ) / 2)) (ball 0 R) := by
    intro u hu
    have hu' : ‖u‖ < R := by simpa using hu
    have hγ0 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
    have hr : ‖γ‖ * R = 1 / 2 := by dsimp [R, radialHankelAmplitudeRadius]; field_simp
    have hb : ‖(γ * u) ^ 2‖ < 1 := by
      rw [norm_pow, norm_mul]
      have h := mul_lt_mul_of_pos_left hu' hγ0
      rw [hr] at h
      nlinarith [mul_nonneg (norm_nonneg γ) (norm_nonneg u)]
    have hb' : (1 - (γ * u) ^ 2) ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hb
    have hd : DifferentiableAt ℂ (fun u => 1 - (γ * u) ^ 2) u := by fun_prop
    exact (hd.hasDerivAt.cpow_const hb').differentiableAt.differentiableWithinAt
  exact hP.mul ((hE.div_const _).const_add _)

/-- Simplify the phase of a shifted radial Hankel wave. -/
private lemma radialHankel_phase {s : ℂ} (hs : (-s) ^ 2 = -1) {ν n : ℕ} {k : ℤ}
    (hν : (ν : ℤ) = (n : ℤ) + 2 * k) :
    (-s) ^ (ν + 1) = (-s) ^ (n + 1) * (-1 : ℂ) ^ k := by
  have hs0 : -s ≠ 0 := by intro he; simp [he] at hs
  rw [← zpow_natCast (-s) (ν + 1), ← zpow_natCast (-s) (n + 1),
    show ((ν + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 * k by push_cast; omega,
    zpow_add₀ hs0, zpow_mul, zpow_ofNat, hs]

/-- Leading exponential wave divided by its argument with degree-dependent phase. -/
private def radialHankelLeading (n : ℕ) (s w : ℂ) : ℂ := (-s) ^ (n + 1) * (exp (s * w) / w)

/-- Sum of the coefficients of the leading wave. -/
private lemma hasSum_radialHankelCoefficient {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    HasSum (fun k : ℤ =>
      (((-1 : ℝ) ^ k * spheroidalCoeffNeg n m (γ ^ 2).re k : ℝ) : ℂ))
      (spheroidalANeg n m (γ ^ 2).re : ℂ) := by
  have hM := summable_radialHankelAmplitudeMajorant hmn hγ hγ2
  refine Complex.hasSum_ofReal.mpr (Summable.hasSum ?_)
  refine Summable.of_norm_bounded hM fun k => ?_
  have hN : 1 ≤ (((n : ℤ) + 2 * k).toNat + 1 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (((n : ℤ) + 2 * k).toNat)]
  have hB : 1 ≤ hankelPolynomialMajorant (radialHankelAmplitudeRadius γ)
      ((n : ℤ) + 2 * k).toNat := by
    simpa [hankelPolynomialMajorant] using hankelPolynomialMajorant_mono
      (radialHankelAmplitudeRadius_pos hγ).le (Nat.zero_le (((n : ℤ) + 2 * k).toNat))
  simp only [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hN hB)

/-- Complex Hankel representation of the oscillatory radial functions. -/
private lemma spheroidalRadial_hankel_eq_complex {j n m : ℕ}
    (hj : j = 3 ∨ j = 4) (hmn : m ≤ n) {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0)
    (hz : 2 ≤ ‖z‖) (hslit : γ * z ∈ slitPlane) :
    let s : ℂ := if j = 3 then I else -I
    let A : ℂ := spheroidalANeg n m (γ ^ 2).re
    spheroidalRadial j n m z γ = radialHankelLeading n s (γ * z) *
      ((1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) / A) *
      (A + ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2).re s (γ * z)⁻¹ k) := by
  let s : ℂ := if j = 3 then I else -I
  let u := (γ * z)⁻¹
  let γ2 := (γ ^ 2).re
  let A : ℂ := spheroidalANeg n m γ2
  let L : ℂ := radialHankelLeading n s (γ * z)
  have hsq : (-s) ^ 2 = -1 := by rcases hj with rfl | rfl <;> simp [s, I_sq]
  have hs : ‖s‖ = 1 := by rcases hj with rfl | rfl <;> simp [s]
  have hu : ‖u‖ ≤ radialHankelAmplitudeRadius γ := by
    simp only [u, norm_inv, norm_mul, radialHankelAmplitudeRadius]
    exact inv_anti₀ (by positivity) (by nlinarith [mul_nonneg (norm_nonneg γ) (sub_nonneg.mpr hz)])
  have hM := summable_radialHankelAmplitudeMajorant hmn hγ hγ2
  have hE := Summable.of_norm_bounded (hM.mul_right (radialHankelAmplitudeRadius γ))
    (norm_radialHankelErrorTerm_le_of_norm_le n m (γ2 := γ2) hs hu)
  have hCoeff := hasSum_radialHankelCoefficient hmn hγ hγ2
  have hterm (k : ℤ) : (spheroidalCoeffNeg n m γ2 k : ℂ) *
      spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z) = L *
        (((-1 : ℝ) ^ k * spheroidalCoeffNeg n m γ2 k : ℝ) +
          radialHankelErrorTerm n m γ2 s u k) := by
    by_cases hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k
    · have hν : (((n : ℤ) + 2 * k).toNat : ℤ) = (n : ℤ) + 2 * k := by omega
      rw [spheroidalPsi_hankel_eq hj hslit, radialHankel_phase hsq hν]
      simp only [radialHankelErrorTerm, L, radialHankelLeading, u]
      push_cast
      ring
    · have ha : spheroidalCoeffNeg n m γ2 k = 0 := by
        rw [spheroidalCoeffNeg_def, ite_eq_right hk]
      simp [radialHankelErrorTerm, ha]
  have hSum := (hCoeff.add hE.hasSum).mul_left L
  let E := ∑' k : ℤ, radialHankelErrorTerm n m γ2 s u k
  let p := (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)
  have hS : HasSum (fun k : ℤ => (spheroidalCoeffNeg n m γ2 k : ℂ) *
      spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z)) (L * (A + E)) := by
    convert hSum using 1
    exact funext hterm
  change p / A * (∑' k : ℤ, (spheroidalCoeffNeg n m γ2 k : ℂ) *
      spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z)) = L * (p / A) * (A + E)
  rw [hS.tsum_eq]
  ring

/-- Factor out the leading wave to recover the radial amplitude. -/
private lemma spheroidalRadial_eq_radialHankelAmplitude {j n m : ℕ}
    (hj : j = 3 ∨ j = 4) (hmn : m ≤ n) {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0)
    (hz : 2 < ‖z‖) (hslit : γ * z ∈ slitPlane) :
    let s : ℂ := if j = 3 then I else -I
    let u := (γ * z)⁻¹
    spheroidalRadial j n m z γ = (-s) ^ (n + 1) * exp (s * (γ * z)) * u *
      radialHankelAmplitude n m γ s u := by
  let s : ℂ := if j = 3 then I else -I
  let u := (γ * z)⁻¹
  let A : ℂ := spheroidalANeg n m (γ ^ 2).re
  let L : ℂ := radialHankelLeading n s (γ * z)
  have he := spheroidalRadial_hankel_eq_complex hj hmn hγ hγ2 hz.le hslit
  change spheroidalRadial j n m z γ = (-s) ^ (n + 1) * exp (s * (γ * z)) * u *
    radialHankelAmplitude n m γ s u
  rw [he]
  have hx : γ * u = z⁻¹ := by simp [u, mul_inv_rev, mul_comm, hγ]
  unfold radialHankelAmplitude
  rw [hx, zpow_neg, zpow_ofNat, inv_pow]
  have hA0 : A ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn (γ ^ 2).re)
  let E := ∑' k : ℤ, radialHankelErrorTerm n m (γ ^ 2).re s u k
  let p := (1 - (z ^ 2)⁻¹) ^ ((m : ℂ) / 2)
  change L * (p / A) * (A + E) =
    (-s) ^ (n + 1) * exp (s * (γ * z)) * u * (p * (1 + E / A))
  simp only [L, radialHankelLeading, div_eq_mul_inv, ← show u = (γ * z)⁻¹ from rfl]
  field_simp [hA0]

/-- The reciprocal scaled argument belongs to the amplitude disk. -/
private lemma norm_radialHankelInverse_lt_radius {γ z : ℂ} (hγ : γ ≠ 0) (hz : 2 < ‖z‖) :
    ‖(γ * z)⁻¹‖ < radialHankelAmplitudeRadius γ := by
  rw [norm_inv, norm_mul, radialHankelAmplitudeRadius]
  have hγ0 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    (by simpa [mul_comm] using mul_lt_mul_of_pos_left hz hγ0)

/-- Differentiate the radial wave through its reciprocal-argument amplitude. -/
private lemma hasDerivAt_spheroidalRadial_of_radialHankelAmplitude {j n m : ℕ}
    (hj : j = 3 ∨ j = 4) (hmn : m ≤ n) {γ z : ℂ} (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0)
    (hz : 2 < ‖z‖) (hslit : γ * z ∈ slitPlane) :
    let s : ℂ := if j = 3 then I else -I
    let u := (γ * z)⁻¹
    let F := radialHankelAmplitude n m γ s
    HasDerivAt (fun z => spheroidalRadial j n m z γ)
      ((-s) ^ (n + 1) * exp (s * (γ * z)) * γ *
        (s * u * F u - u ^ 2 * F u - u ^ 3 * deriv F u)) z := by
  let s : ℂ := if j = 3 then I else -I
  let u := (γ * z)⁻¹
  let F := radialHankelAmplitude n m γ s
  have hs : ‖s‖ = 1 := by rcases hj with rfl | rfl <;> simp [s]
  have hu : u ∈ ball 0 (radialHankelAmplitudeRadius γ) := by
    simpa [u] using norm_radialHankelInverse_lt_radius hγ hz
  have hF := (differentiableOn_radialHankelAmplitude hmn hγ hγ2 hs).differentiableAt
    (isOpen_ball.mem_nhds hu)
  have he : HasDerivAt (fun z => exp (s * (γ * z))) (exp (s * (γ * z)) * (s * γ)) z := by
    simpa only [mul_assoc, id_eq, mul_one] using (((hasDerivAt_id z).const_mul γ).const_mul s).cexp
  have hU : HasDerivAt (fun z => (γ * z)⁻¹) (-γ * u ^ 2) z := by
    have h := ((hasDerivAt_id z).const_mul γ).inv (slitPlane_ne_zero hslit)
    refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [u, ← inv_pow, div_eq_mul_inv, neg_mul, mul_one, id_eq]
  have hd := ((he.const_mul ((-s) ^ (n + 1))).mul hU).mul (hF.hasDerivAt.comp z hU)
  refine hd.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · change _ = (-s) ^ (n + 1) * exp (s * (γ * z)) * γ *
      (s * u * F u - u ^ 2 * F u - u ^ 3 * deriv F u)
    simp only [Function.comp_apply, Pi.mul_apply]
    ring
  · have hN := (isOpen_lt continuous_const continuous_norm : IsOpen {w : ℂ | 2 < ‖w‖}).mem_nhds hz
    have hS := (isOpen_slitPlane.preimage (continuous_const.mul continuous_id)).mem_nhds hslit
    filter_upwards [hN,hS] with w hw hw'
    exact spheroidalRadial_eq_radialHankelAmplitude hj hmn hγ hγ2 hw hw'

/-- Weighted Wronskian expressed through the two amplitudes in reciprocal coordinates. -/
private def radialHankelWronskianAtInverse (n m : ℕ) (γ u : ℂ) : ℂ :=
  let F := radialHankelAmplitude n m γ I
  let G := radialHankelAmplitude n m γ (-I)
  γ * (u ^ 2 - (γ ^ 2)⁻¹) *
    (-2 * I * F u * G u + u ^ 2 * (deriv F u * G u - F u * deriv G u))

/-- Continuity of the amplitude Wronskian at the origin. -/
private lemma continuousAt_radialHankelWronskianAtInverse {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    ContinuousAt (radialHankelWronskianAtInverse n m γ) 0 := by
  let R := radialHankelAmplitudeRadius γ
  have hU : ball (0 : ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ (radialHankelAmplitudeRadius_pos hγ)
  have hF := differentiableOn_radialHankelAmplitude hmn hγ hγ2 (s := I) (by simp)
  have hG := differentiableOn_radialHankelAmplitude hmn hγ hγ2 (s := -I) (by simp)
  have hFc := (hF.differentiableAt hU).continuousAt
  have hGc := (hG.differentiableAt hU).continuousAt
  have hF' := ((hF.deriv isOpen_ball).differentiableAt hU).continuousAt
  have hG' := ((hG.deriv isOpen_ball).differentiableAt hU).continuousAt
  unfold radialHankelWronskianAtInverse
  fun_prop

/-- Express the weighted Wronskian of kinds three and four through the amplitudes. -/
private lemma weighted_wronskian_spheroidalRadial_three_four_eq {n m : ℕ} (hmn : m ≤ n) {γ z : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) (hz : 2 < ‖z‖) (hslit : γ * z ∈ slitPlane) :
    (1 - z ^ 2) * (spheroidalRadial 3 n m z γ * deriv (fun z => spheroidalRadial 4 n m z γ) z -
      deriv (fun z => spheroidalRadial 3 n m z γ) z * spheroidalRadial 4 n m z γ) =
      radialHankelWronskianAtInverse n m γ (γ * z)⁻¹ := by
  let F := radialHankelAmplitude n m γ I
  let G := radialHankelAmplitude n m γ (-I)
  let u := (γ * z)⁻¹
  let a := (-I) ^ (n + 1)
  let b := I ^ (n + 1)
  let e := exp (I * (γ * z))
  let f := exp (-I * (γ * z))
  have h3 := spheroidalRadial_eq_radialHankelAmplitude (Or.inl rfl : 3 = 3 ∨ 3 = 4)
    hmn hγ hγ2 hz hslit
  have h4 := spheroidalRadial_eq_radialHankelAmplitude (Or.inr rfl : 4 = 3 ∨ 4 = 4)
    hmn hγ hγ2 hz hslit
  have hd3 := (hasDerivAt_spheroidalRadial_of_radialHankelAmplitude
    (Or.inl rfl : 3 = 3 ∨ 3 = 4) hmn hγ hγ2 hz hslit).deriv
  have hd4 := (hasDerivAt_spheroidalRadial_of_radialHankelAmplitude
    (Or.inr rfl : 4 = 3 ∨ 4 = 4) hmn hγ hγ2 hz hslit).deriv
  rw [h3, h4, hd3, hd4]
  simp only [ite_eq_right (show (4 : ℕ) ≠ 3 by decide), neg_neg]
  change (1 - z ^ 2) * ((a * e * u * F u) *
    (b * f * γ * (-I * u * G u - u ^ 2 * G u - u ^ 3 * deriv G u)) -
    (a * e * γ * (I * u * F u - u ^ 2 * F u - u ^ 3 * deriv F u)) * (b * f * u * G u)) = _
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← mul_pow, neg_mul, ← pow_two, I_sq, neg_neg, one_pow]
  have hef : e * f = 1 := by
    dsimp [e, f]
    rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  have hu : (1 - z ^ 2) * u ^ 2 = u ^ 2 - (γ ^ 2)⁻¹ := by
    have hz0 := (mul_ne_zero_iff.mp (slitPlane_ne_zero hslit)).2
    dsimp [u]
    field_simp [hγ, hz0]
  calc
    _ = (a * b) * (e * f) * γ * ((1 - z ^ 2) * u ^ 2) *
        (-2 * I * F u * G u + u ^ 2 * (deriv F u * G u - F u * deriv G u)) := by ring
    _ = _ := by rw [hab, hef, hu, one_mul, one_mul]; rfl

/-- The limiting Wronskian at zero is twice the imaginary unit divided by the scale. -/
private lemma radialHankelWronskianAtInverse_zero {n m : ℕ} {γ : ℂ} (hγ : γ ≠ 0) :
    radialHankelWronskianAtInverse n m γ 0 = 2 * I / γ := by
  simp only [radialHankelWronskianAtInverse, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, radialHankelAmplitude_at_zero, zero_sub, mul_one, zero_mul, add_zero]
  field_simp [hγ]

/-- Limit of the Wronskian in reciprocal coordinates. -/
private lemma tendsto_radialHankelWronskianAtInverse {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ : γ ≠ 0) (hγ2 : (γ ^ 2).im = 0) :
    Tendsto (fun u : ℝ => radialHankelWronskianAtInverse n m γ u) (𝓝[>] 0) (𝓝 (2 * I / γ)) := by
  have hc : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa only [radialHankelWronskianAtInverse_zero hγ, Function.comp_def] using
    (continuousAt_radialHankelWronskianAtInverse hmn hγ hγ2).tendsto.comp hc

/-- Recover membership in the oscillatory domain from the inverse argument. -/
private lemma mem_spheroidalRadialOscillatoryDomain_of_inv {γ : ℂ} (hγ : γ ≠ 0) {u : ℝ}
    (hu : 0 < u) (hsmall : u < radialHankelAmplitudeRadius γ) :
    2 < ‖(γ * (u : ℂ))⁻¹‖ ∧ γ * (γ * (u : ℂ))⁻¹ ∈ slitPlane := by
  constructor
  · have hγ0 : 0 < ‖γ‖ * u := mul_pos (norm_pos_iff.mpr hγ) hu
    rw [norm_inv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hu, ← one_div, lt_div_iff₀ hγ0]
    have hr : radialHankelAmplitudeRadius γ * (2 * ‖γ‖) = 1 := by
      dsimp [radialHankelAmplitudeRadius]
      field_simp
    nlinarith [mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2 * ‖γ‖)]
  · have he : γ * (γ * (u : ℂ))⁻¹ = ((u⁻¹ : ℝ) : ℂ) := by
      rw [ofReal_inv]
      simp [mul_comm, hγ]
    rw [he]
    exact Or.inl (by simpa using inv_pos.mpr hu)

end DLMF.Spheroidal
