/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Spheroidal.Basic.Ferrers
import all DLMF.Spheroidal.FerrersSeries.RecurrencesAndConvergence
import DLMF.Spheroidal.FerrersSeries.Recurrences
import DLMF.Spheroidal.FerrersTools
import DLMF.Spheroidal.FerrersProperties
import DLMF.Spheroidal.CutPlaneSolutions
import DLMF.Spheroidal.Spectrum.FrobeniusSeries
import all DLMF.Spheroidal.Parity
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The finite Fourier transform of the angular spheroidal factor

The transform with weight `(1-x²)^m` solves the entire-factor form of the spheroidal equation.
Its value or derivative at zero is computed from the lowest-degree Ferrers coefficient, giving
the normalization in the connection formula DLMF 30.11.8. The argument uses TauCeti's
`hasFDerivAt_integral_smul_of_analyticAt` and `Real.Gamma_nat_add_half_eq_factorial`.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Spheroidal
open DLMF.OrthogonalPolynomials

/-- Weighted finite Fourier integral with a power of the phase derivative. -/
private def spheroidalFourierMoment (γ : ℂ) (m : ℕ) (g : ℂ → ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ m : ℝ) * g x * (-(I * γ * x)) ^ q *
    exp (z * -(I * γ * x))

/-- Partial derivative of the exponential product in the first variable. -/
private lemma fderiv_exp_product_comp_inl (z v : ℂ) :
    (fderiv ℂ (fun p : ℂ × ℂ => exp (p.1 * p.2)) (z, v)).comp
        (ContinuousLinearMap.inl ℂ ℂ ℂ) =
      (1 : ℂ →L[ℂ] ℂ).smulRight (v * exp (z * v)) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => exp (p.1 * p.2)) (z, v) :=
    (analyticAt_fst.fun_mul analyticAt_snd).cexp
  have hslice : HasFDerivAt (fun x : ℂ => (x, v)) (ContinuousLinearMap.inl ℂ ℂ ℂ) z :=
    hasFDerivAt_prodMk_left z v
  have hD := ha.differentiableAt.hasFDerivAt.comp z hslice
  have hd : HasDerivAt (fun z => exp (z * v)) (v * exp (z * v)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).mul_const v).cexp
  exact hD.unique hd.hasFDerivAt

/-- Differentiating a Fourier moment increases its order by one. -/
private lemma hasDerivAt_spheroidalFourierMoment (γ : ℂ) (m : ℕ) {g : ℂ → ℂ}
    (hg : Continuous g) (q : ℕ) (z : ℂ) :
    HasDerivAt (spheroidalFourierMoment γ m g q) (spheroidalFourierMoment γ m g (q + 1) z) z := by
  let clip : ℝ → ℝ := fun x => max (-1) (min 1 x)
  let φ : ℝ → ℂ := fun x => -(I * γ * clip x)
  let K : Set ℂ := (fun x : ℝ => -(I * γ * x)) '' Icc (-1 : ℝ) 1
  let W : ℝ → ℂ := fun x => ((1 - x ^ 2) ^ m : ℝ) * g x * (-(I * γ * x)) ^ q
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hφ : Continuous φ := ((continuous_const.mul (continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id)))).neg)
  have hW : Continuous W := by fun_prop
  have hw : Integrable W μ := by
    simpa only [μ, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      (hW.intervalIntegrable (μ := volume) (-1) 1).def'.integrable
  have hd := TauCeti.hasFDerivAt_integral_smul_of_analyticAt (μ := μ) (g := W) (p := z) hK hφ
    (fun x => ⟨clip x, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩)
    (f := fun p : ℂ × ℂ => exp (p.1 * p.2))
    (fun v _ => (analyticAt_fst.fun_mul analyticAt_snd).cexp) hw
  simp_rw [fderiv_exp_product_comp_inl] at hd
  have hint : Integrable (fun x => W x • (1 : ℂ →L[ℂ] ℂ).smulRight (φ x * exp (z * φ x))) μ := by
    have hc : Continuous (fun x => W x • (1 : ℂ →L[ℂ] ℂ).smulRight (φ x * exp (z * φ x))) := by
      fun_prop
    simpa only [μ, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      (hc.intervalIntegrable (μ := volume) (-1) 1).def'.integrable
  have hc : ∀ᵐ x ∂μ, φ x = -(I * γ * x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-1 : ℝ) 1) measurableSet_Ioc] with x hx
    simp [φ, clip, min_eq_right hx.2, max_eq_right hx.1.le]
  convert hd.hasDerivAt using 1
  · ext ζ
    rw [spheroidalFourierMoment, intervalIntegral.integral_of_le (by norm_num)]
    exact integral_congr_ae (hc.mono fun x hx => by dsimp only; rw [hx]; simp [W, smul_eq_mul])
  · rw [ContinuousLinearMap.integral_apply hint, spheroidalFourierMoment,
      intervalIntegral.integral_of_le (by norm_num)]
    exact integral_congr_ae (hc.mono fun x hx => by
      dsimp only
      rw [hx]
      simp only [W, smul_apply, smul_eq_mul,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, pow_succ]
      ring)


/-- Differential part of the spheroidal factor equation. -/
private def spheroidalPrincipalPart (m : ℕ) (g : ℂ → ℂ) (x : ℂ) : ℂ :=
  (1 - x ^ 2) * deriv (deriv g) x - 2 * ((m : ℂ) + 1) * x * deriv g x

/-- Wronskian weighted by the endpoint factor to power one above the order. -/
private def weightedSpheroidalWronskian (m : ℕ) (g f : ℂ → ℂ) (x : ℝ) : ℂ :=
  (1 - (x : ℂ) ^ 2) ^ (m + 1) * (g x * deriv f x - deriv g x * f x)

/-- Derivative identity for the weighted Wronskian. -/
private lemma hasDerivAt_weightedSpheroidalWronskian {m : ℕ} {g f : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hf : Differentiable ℂ f) (x : ℝ) :
    HasDerivAt (weightedSpheroidalWronskian m g f)
      ((1 - (x : ℂ) ^ 2) ^ m *
        (g x * spheroidalPrincipalPart m f x - spheroidalPrincipalPart m g x * f x)) x := by
  have hp := ((((hasDerivAt_id x).ofReal_comp).pow 2).const_sub 1).pow (m + 1)
  have hg1 := (hg x).hasDerivAt.comp_ofReal (z := x)
  have hg2 := (hg.deriv x).hasDerivAt.comp_ofReal (z := x)
  have hf1 := (hf x).hasDerivAt.comp_ofReal (z := x)
  have hf2 := (hf.deriv x).hasDerivAt.comp_ofReal (z := x)
  have h := hp.mul ((hg1.mul hf2).sub (hg2.mul hf1))
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [spheroidalPrincipalPart, Nat.add_sub_cancel, pow_succ _ m, Nat.cast_add, Nat.cast_one,
    id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, ofReal_one, mul_one]
  ring

/-- Derivative of an exponential with linear argument. -/
private lemma deriv_exp_mul (a : ℂ) :
    deriv (fun z : ℂ => exp (a * z)) = fun z => a * exp (a * z) := by
  funext z
  simpa [mul_assoc, mul_comm, mul_left_comm] using (((hasDerivAt_id z).const_mul a).cexp).deriv

/-- Green identity for the finite Fourier moment. -/
private lemma spheroidalFourierMoment_green {n m : ℕ} {γ : ℂ} {γ2 : ℝ}
    (hγ2 : (γ2 : ℂ) = γ ^ 2) {g : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 (spheroidalEigenvalue n m γ2) g) (z : ℂ) :
    ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ m : ℝ) * g x * exp (z * -(I * γ * x)) *
      ((1 - z ^ 2) * (-(I * γ * x)) ^ 2 - 2 * ((m : ℂ) + 1) * z * (-(I * γ * x)) +
        ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2))) = 0 := by
  let K : ℂ → ℂ := fun u => exp (-(I * γ * z) * u)
  have hK : Differentiable ℂ K := by fun_prop
  have hK1 : deriv K = fun u => -(I * γ * z) * K u := deriv_exp_mul _
  have hK2 : deriv (deriv K) = fun u => (-(I * γ * z)) ^ 2 * K u := by
    rw [hK1, deriv_const_mul_field', hK1]
    funext u
    ring
  have hL (x : ℝ) : spheroidalPrincipalPart m K x +
        ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - (x : ℂ) ^ 2)) * K x =
      K x * ((1 - z ^ 2) * (-(I * γ * x)) ^ 2 - 2 * ((m : ℂ) + 1) * z * (-(I * γ * x)) +
        ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2))) := by
    rw [spheroidalPrincipalPart, hK2, hK1, hγ2]
    ring_nf
    rw [I_sq]
    ring
  have hD (x : ℝ) : HasDerivAt (weightedSpheroidalWronskian m g K)
      (((1 - x ^ 2) ^ m : ℝ) * g x * exp (z * -(I * γ * x)) *
        ((1 - z ^ 2) * (-(I * γ * x)) ^ 2 - 2 * ((m : ℂ) + 1) * z * (-(I * γ * x)) +
          ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2)))) x := by
    apply (hasDerivAt_weightedSpheroidalWronskian hg.differentiable hK x).congr_deriv
    rw [show z * -(I * γ * (x : ℂ)) = -(I * γ * z) * x by ring, ← show K x = _ from rfl]
    push_cast
    have he := hg.ode (x : ℂ)
    change spheroidalPrincipalPart m g x + _ = 0 at he
    linear_combination (1 - (x : ℂ) ^ 2) ^ m * (g x * hL x - K x * he)
  have hgc := hg.differentiable.continuous
  have hIntegrand : Continuous fun x : ℝ => ((1 - x ^ 2) ^ m : ℝ) * g x *
      exp (z * -(I * γ * x)) *
        ((1 - z ^ 2) * (-(I * γ * x)) ^ 2 - 2 * ((m : ℂ) + 1) * z * (-(I * γ * x)) +
          ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2))) := by
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    (hIntegrand.intervalIntegrable (-1) 1)
  simpa [weightedSpheroidalWronskian] using hi

/-- The Fourier moment satisfies the spheroidal factor equation. -/
private lemma isSpheroidalFactor_spheroidalFourierMoment {n m : ℕ} {γ : ℂ} {γ2 : ℝ}
    (hγ2 : (γ2 : ℂ) = γ ^ 2) {g : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 (spheroidalEigenvalue n m γ2) g) :
    IsSpheroidalFactor m γ2 (spheroidalEigenvalue n m γ2) (spheroidalFourierMoment γ m g 0) := by
  have hd q z := hasDerivAt_spheroidalFourierMoment γ m hg.differentiable.continuous q z
  have hderiv (q : ℕ) : deriv (spheroidalFourierMoment γ m g q) =
      spheroidalFourierMoment γ m g (q + 1) := funext fun z => (hd q z).deriv
  refine ⟨fun z => (hd 0 z).differentiableAt, fun z => ?_⟩
  rw [hderiv 0, hderiv 1]
  simp only [spheroidalFourierMoment]
  let W : ℝ → ℂ := fun x => ((1 - x ^ 2) ^ m : ℝ) * g x
  let f : ℕ → ℝ → ℂ := fun q x => W x * (-(I * γ * x)) ^ q * exp (z * -(I * γ * x))
  let K := ((spheroidalEigenvalue n m γ2 : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2))
  have hc : Continuous g := hg.differentiable.continuous
  have hi (q : ℕ) : IntervalIntegrable (f q) volume (-1) 1 :=
    (by fun_prop : Continuous (f q)).intervalIntegrable (-1) 1
  change (1 - z ^ 2) * (∫ x in (-1 : ℝ)..1, f 2 x) - 2 * ((m : ℂ) + 1) * z *
    (∫ x in (-1 : ℝ)..1, f 1 x) + K * (∫ x in (-1 : ℝ)..1, f 0 x) = 0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hi 2).const_mul _)
      ((hi 1).const_mul _), ← intervalIntegral.integral_add
      (((hi 2).const_mul _).sub ((hi 1).const_mul _)) ((hi 0).const_mul _)]
  refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_)
    (spheroidalFourierMoment_green hγ2 hg z)
  dsimp only [f, W, K]
  ring


/-- Value of the lowest admissible Legendre jet. -/
private lemma legendreJet_lowestOrder (m : ℕ) {r : ℕ} (hr : r ≤ 1) (z : ℂ) :
    LegendreAddition.jet (m + r) m z =
      (((2 * m + r).factorial : ℂ) / (2 ^ m * (m.factorial : ℂ))) * z ^ r := by
  have hn : m ≤ m + r := by omega
  rw [LegendreAddition.jet_eq_jacobi (m + r) m hn, pochhammer_nat_succ_eq_factorial_div,
    show m + r + m = 2 * m + r by omega, Nat.add_sub_cancel_left]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · rw [jacobiPolynomialP_zero, pow_zero, mul_one, mul_one]
    ring_nf
  · have hm : -1 < (m : ℂ).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [jacobiPolynomialP_one_eq hm, Nat.factorial_succ m, pow_one]
    push_cast
    field_simp
    ring

/-- Gamma factor in the normalization of the radial integral. -/
private lemma radialGammaFactor (d : ℕ) :
    (Real.sqrt π : ℂ) / (2 ^ (d + 1) * Gamma ((d : ℂ) + 3 / 2)) =
      2 ^ d * (d.factorial : ℂ) / ((2 * d + 1).factorial : ℂ) := by
  have h : Real.sqrt π / (2 ^ (d + 1) * Real.Gamma ((d : ℝ) + 3 / 2)) =
      2 ^ d * (d.factorial : ℝ) / ((2 * d + 1).factorial : ℝ) := by
    rw [show (d : ℝ) + 3 / 2 = ((d + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Real.Gamma_nat_add_half_eq_factorial,
      show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.factorial_succ (2 * d + 1),
      Nat.factorial_succ d,
      show (4 : ℝ) ^ (d + 1) = 2 ^ (d + 1) * 2 ^ (d + 1) by rw [← mul_pow]; norm_num,
      pow_succ (2 : ℝ) d]
    push_cast
    have hs := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    ring
  rw [show (d : ℂ) + 3 / 2 = (((d : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal]
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  exact hc

/-- Specialize the Gamma factor to the lowest admissible order. -/
private lemma radialGammaFactor_lowestOrder (m : ℕ) {r : ℕ} (hr : r ≤ 1) :
    (Real.sqrt π : ℂ) / (2 ^ (m + r + 1) * Gamma (((m + r : ℕ) : ℂ) + 3 / 2)) *
      (2 * ((m + r : ℕ) : ℂ) + 1) *
        (((2 * m + r).factorial : ℂ) / (2 ^ m * (m.factorial : ℂ))) = 1 := by
  rw [radialGammaFactor (m + r)]
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · simp only [Nat.add_zero]
    rw [Nat.factorial_succ (2 * m)]
    push_cast
    have h1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
    have hF : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, hm0, hF]
  · rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega,
      Nat.factorial_succ ((2 * m + 1) + 1), Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ m, pow_succ (2 : ℂ) m]
    push_cast
    have h2 : (2 * (m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 + 1 ≠ 0 by omega)
    have h3 : (2 * (m : ℂ) + 1 + 1 + 1) ≠ 0 := by
      exact_mod_cast (show 2 * m + 1 + 1 + 1 ≠ 0 by omega)
    have hF : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2, h3, hm0, hF]
    ring


/-- The base of the radial prefactor avoids the branch cut. -/
private lemma one_sub_zpow_neg_two_mem_slitPlane {z : ℂ} (hz : z ∈ spheroidalCutPlane) :
    1 - z ^ (-2 : ℤ) ∈ slitPlane := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num [mem_spheroidalCutPlane_iff'] at hz
  rw [zpow_neg, zpow_ofNat, mem_slitPlane_iff]
  by_cases hi : (1 - (z ^ 2)⁻¹).im = 0
  · left
    have hi' : (z ^ 2).im = 0 := by
      simp only [sub_im, one_im, zero_sub, neg_eq_zero, inv_im, neg_div] at hi
      exact (div_eq_zero_iff.mp hi).resolve_right ((Complex.normSq_pos.mpr (pow_ne_zero _ hz0)).ne')
    have he : z ^ 2 = (((z ^ 2).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi'])
    rw [he, ← ofReal_inv, ← ofReal_one, ← ofReal_sub, ofReal_re]
    have hp : z.re * z.im = 0 := by
      rw [pow_two, mul_im] at hi'
      linarith
    have hr : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, mul_re]; ring
    rw [hr]
    rcases mul_eq_zero.mp hp with hre | him
    · have hNonpos : (z.re ^ 2 - z.im ^ 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by simp [hre, sq_nonneg])
      linarith
    · have hpz : 1 < z.re := by simpa [mem_spheroidalCutPlane_iff', him] using hz
      have hInv : (z.re ^ 2 - z.im ^ 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by rw [him]; nlinarith)
      linarith
  · exact Or.inr hi

/-- Real interpretation of the principal radial prefactor. -/
private lemma spheroidalRadialPrefactor_eq_ofReal (m : ℕ) {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) - 1) ^ ((m : ℂ) / 2) * ((x : ℂ) + 1) ^ ((m : ℂ) / 2) =
      (x : ℂ) ^ m * (1 - (x : ℂ) ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hup : 0 ≤ 1 - (x ^ 2)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hx2]
  have he : (x - 1) ^ ((m : ℝ) / 2) * (x + 1) ^ ((m : ℝ) / 2) =
      x ^ m * (1 - (x ^ 2)⁻¹) ^ ((m : ℝ) / 2) := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ x + 1),
      show (x - 1) * (x + 1) = x ^ 2 * (1 - (x ^ 2)⁻¹) by field_simp; ring,
      Real.mul_rpow (sq_nonneg x) hup]
    rw [← Real.rpow_natCast_mul hx0.le 2 ((m : ℝ) / 2),
      show ((2 : ℕ) : ℝ) * (m / 2) = m by push_cast; ring, Real.rpow_natCast]
  have hCast : (1 - (x : ℂ) ^ (-2 : ℤ)) = ((1 - (x ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [zpow_neg, zpow_ofNat]
    push_cast
    rfl
  rw [show (m : ℂ) / 2 = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    hCast, ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_cpow (by linarith : 0 ≤ x - 1),
    ← ofReal_cpow (by linarith : 0 ≤ x + 1), ← ofReal_cpow hup]
  exact_mod_cast he

/-- Power formula for the radial prefactor. -/
private lemma spheroidalRadialPrefactor_eq (m : ℕ) {z : ℂ} (hz : z ∈ spheroidalCutPlane) :
    (z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2) =
      z ^ m * (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) := by
  let P : ℂ → ℂ := fun z => (z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2)
  let F : ℂ → ℂ := fun z => z ^ m * (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2)
  have hP : AnalyticOnNhd ℂ P spheroidalCutPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_spheroidalCutPlane
    intro w hw
    have h1 : w - 1 ∈ slitPlane := hw
    have h2 : w + 1 ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h1 ⊢
      rcases h1 with h | h
      · left; simp at h ⊢; linarith
      · right; simpa using h
    exact (((differentiableAt_id.sub_const 1).cpow_const (by simpa using h1)).mul
      ((differentiableAt_id.add_const 1).cpow_const (by simpa using h2))).differentiableWithinAt
  have hF : AnalyticOnNhd ℂ F spheroidalCutPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_spheroidalCutPlane
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num [mem_spheroidalCutPlane_iff'] at hw
    apply DifferentiableAt.differentiableWithinAt (differentiableAt_id.pow m |>.mul ?_)
    exact ((differentiableAt_id.zpow (Or.inl hw0)).const_sub 1).cpow_const (by
      simpa using one_sub_zpow_neg_two_mem_slitPlane hw)
  have h2 : (2 : ℂ) ∈ spheroidalCutPlane := by norm_num [mem_spheroidalCutPlane_iff']
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), P w = F w := by
    refine (Complex.tendsto_ofReal_nhdsNE 2).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with x hx
    exact spheroidalRadialPrefactor_eq_ofReal m hx
  exact hP.eqOn_of_preconnected_of_frequently_eq hF
    (starConvex_spheroidalCutPlane.isPathConnected h2).isConnected.isPreconnected h2 hfreq hz


/-- Lowest moment compatible with the parity of the spheroidal factor. -/
private def spheroidalLowestMoment (n m : ℕ) (γ2 : ℝ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ m : ℝ) * spheroidalPsFactor n m γ2 x *
    (x : ℂ) ^ ((n - m) % 2)

/-- Identify the lowest negative-order coefficient with the lowest moment. -/
private lemma spheroidalCoeffNeg_lowest_eq_moment {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    let r := (n - m) % 2
    let k : ℤ := -(((n - m) / 2 : ℕ) : ℤ)
    let S : ℂ := (((2 * m + r).factorial : ℂ) / (2 ^ m * (m.factorial : ℂ)))
    (spheroidalCoeffNeg n m γ2 k : ℂ) =
      (((n - m).factorial : ℂ) / (n + m).factorial) * ((2 * ((m + r : ℕ) : ℂ) + 1) / 2) *
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ m) * S * spheroidalLowestMoment n m γ2 := by
  let r := (n - m) % 2
  let k : ℤ := -(((n - m) / 2 : ℕ) : ℤ)
  let d := m + r
  let G := spheroidalPsFactor n m γ2
  let S : ℂ := (((2 * m + r).factorial : ℂ) / (2 ^ m * (m.factorial : ℂ)))
  have hd : n - 2 * ((n - m) / 2) + 2 * 0 = d := by dsimp [d, r]; omega
  have hd' : (d : ℤ) = n + 2 * k := by dsimp [d, r, k]; omega
  have hint : ((∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (G x).re *
      (LegendreAddition.jet d m x).re : ℝ) : ℂ) = S * spheroidalLowestMoment n m γ2 := by
    rw [← intervalIntegral.integral_ofReal, spheroidalLowestMoment,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hG : (((G x).re : ℝ) : ℂ) = G x :=
      Complex.ext (by simp) (by simp [(spheroidalPsFactor_spec hmn γ2).real x, G])
    rw [ofReal_mul, ofReal_mul, hG, ← jet_ofReal_eq_re]
    change _ = S * (((1 - x ^ 2) ^ m : ℝ) * G x * (x : ℂ) ^ r)
    rw [show d = m + r from rfl, legendreJet_lowestOrder m (by dsimp [r]; omega)]
    change (((1 - x ^ 2) ^ m : ℝ) : ℂ) * G x * (S * (x : ℂ)^r) = _
    ring
  have ha := spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 0
  simp only [Nat.cast_zero] at ha
  change (spheroidalCoeffNeg n m γ2 k : ℂ) = _ * (_ / 2) * _ * S * spheroidalLowestMoment n m γ2
  rw [spheroidalCoeffNeg_of_le γ2 (by dsimp [k]; omega),
    show ((n : ℤ) + m + 2 * k).toNat = d + m by omega,
    show ((n : ℤ) - m + 2 * k).toNat = d - m by dsimp [d]; omega,
    show k = (0 : ℤ) - ((n - m) / 2 : ℕ) by simp [k],
    ha, hd]
  push_cast
  rw [hint]
  have hd1 : ((d + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : ((d - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnm : ((n + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hd1, hd2, hnm]
  dsimp only [d, r]
  push_cast
  ring_nf

/-- Fourier moment at zero in terms of the lowest moment. -/
private lemma spheroidalFourierMoment_zero_eq {n m : ℕ} (γ : ℂ) (γ2 : ℝ) :
    let r := (n - m) % 2
    let G := spheroidalPsFactor n m γ2
    spheroidalFourierMoment γ m G r 0 = (-(I * γ)) ^ r * spheroidalLowestMoment n m γ2 := by
  dsimp only [spheroidalFourierMoment, spheroidalLowestMoment]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [zero_mul, exp_zero, mul_one, ← neg_mul, mul_pow]
  ring

/-- Simplify the phase in the radial Fourier integral. -/
private lemma radialIntegral_phase {degree n m : ℕ} (hm : m ≤ degree) {k : ℤ}
    (hdeg : (degree : ℤ) = n + 2 * k) :
    I ^ (m + n) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ m * (-I) ^ (degree - m) = 1 := by
  have hd : ((degree - m : ℕ) : ℤ) = (degree : ℤ) - m := by omega
  calc
    _ = I ^ (((m + n : ℕ) : ℤ) + 2 * k + ((m : ℤ) * 2) - ((degree - m : ℕ) : ℤ)) := by
      rw [zpow_sub₀ I_ne_zero, zpow_add₀ I_ne_zero, zpow_add₀ I_ne_zero,
        zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, I_sq,
        zpow_natCast, zpow_natCast, zpow_natCast, ← Complex.inv_I, inv_pow, div_eq_mul_inv,
        ← pow_mul I m 2, mul_comm m 2, pow_mul I 2 m, I_sq]
    _ = I ^ (4 * (m : ℤ)) := by congr 1; push_cast; omega
    _ = 1 := by rw [zpow_mul, zpow_ofNat, I_pow_four, one_zpow]

/-- Determine the scale of the lowest Fourier moment. -/
private lemma spheroidalFourierMoment_lowest_scaled {n m : ℕ} (hmn : m ≤ n) (γ : ℂ) (γ2 : ℝ) :
    let r := (n - m) % 2
    let k : ℤ := -(((n - m) / 2 : ℕ) : ℤ)
    I ^ (m + n) / 2 * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial) *
        spheroidalFourierMoment γ m (spheroidalPsFactor n m γ2) r 0 =
      Real.sqrt π / 2 * (γ / 2) ^ (m + r) * (spheroidalCoeffNeg n m γ2 k : ℂ) /
        Gamma (3 / 2 + ((m + r : ℕ) : ℂ)) := by
  let r := (n - m) % 2
  let k : ℤ := -(((n - m) / 2 : ℕ) : ℤ)
  let d := m + r
  let σ : ℂ := (-1) ^ k * (-1) ^ m
  let S : ℂ := (((2 * m + r).factorial : ℂ) / (2 ^ m * (m.factorial : ℂ)))
  have hσ : σ * σ = 1 := by
    dsimp only [σ]
    rw [mul_mul_mul_comm, ← mul_zpow, ← mul_pow]
    norm_num
  have hd : (d : ℤ) = n + 2 * k := by dsimp [d, r, k]; omega
  have hp := radialIntegral_phase (show m ≤ d by dsimp [d]; omega) hd
  have hphase : I ^ (m + n) * (-I) ^ r = σ := by
    change I ^ (m + n) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ m * (-I) ^ (d - m) = 1 at hp
    rw [show d - m = r by dsimp [d]; omega] at hp
    linear_combination σ * hp - (I ^ (m + n) * (-I) ^ r) * hσ
  let M := spheroidalLowestMoment n m γ2
  let A := (((n - m).factorial : ℂ) / (n + m).factorial)
  have hCoeff : (spheroidalCoeffNeg n m γ2 k : ℂ) = A * ((2 * (d : ℂ) + 1) / 2) * σ * S * M :=
    spheroidalCoeffNeg_lowest_eq_moment hmn γ2
  have hMoment : spheroidalFourierMoment γ m (spheroidalPsFactor n m γ2) r 0 =
      (-(I * γ)) ^ r * M := spheroidalFourierMoment_zero_eq (n := n) (m := m) γ γ2
  have hGamma : (Real.sqrt π : ℂ) / (2 ^ (d + 1) * Gamma ((d : ℂ) + 3 / 2)) *
      (2 * (d : ℂ) + 1) * S = 1 := radialGammaFactor_lowestOrder m (by dsimp [r]; omega)
  change I ^ (m + n) / 2 * γ ^ m * A * spheroidalFourierMoment γ m (spheroidalPsFactor n m γ2) r 0 =
    Real.sqrt π / 2 * (γ / 2) ^ d * (spheroidalCoeffNeg n m γ2 k : ℂ) / Gamma (3 / 2 + (d : ℂ))
  rw [hMoment, ← neg_mul, mul_pow, hCoeff, add_comm (3 / 2 : ℂ), div_pow]
  calc
    _ = (I ^ (m + n) * (-I) ^ r) * (γ ^ d * A * M / 2) := by
      rw [show d = m + r from rfl, pow_add]
      ring
    _ = _ := by
      rw [hphase]
      have he := hGamma
      rw [pow_succ (2 : ℂ) d] at he
      linear_combination -(σ * γ ^ d * A * M / 2) * he


/-- Two regular spheroidal factors have zero Wronskian. -/
private lemma spheroidalFactor_wronskian_zero {m : ℕ} {γ2 lam : ℝ} {g f : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 lam g) (hf : IsSpheroidalFactor m γ2 lam f) :
    g 0 * deriv f 0 - deriv g 0 * f 0 = 0 := by
  have hD (x : ℝ) : HasDerivAt (weightedSpheroidalWronskian m g f) 0 x := by
    apply (hasDerivAt_weightedSpheroidalWronskian hg.differentiable hf.differentiable x).congr_deriv
    dsimp only [spheroidalPrincipalPart]
    linear_combination (1 - (x : ℂ) ^ 2) ^ m * (g x * hf.ode x - f x * hg.ode x)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1)
  have he' : deriv g 0 * f 0 - g 0 * deriv f 0 = 0 := by
    simpa [weightedSpheroidalWronskian] using he.symm
  linear_combination -he'

/-- Proportionality of regular factors from their initial data. -/
private lemma spheroidalFactor_scaled_eq_of_data {m : ℕ} {γ2 lam : ℝ} {g f : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 lam g) (hf : IsSpheroidalFactor m γ2 lam f) (C D : ℂ)
    (h0 : C * f 0 = D * g 0) (h1 : C * deriv f 0 = D * deriv g 0) (z : ℂ) :
    C * f z = D * g z := by
  obtain ⟨df, fs⟩ := isSpheroidalFactor_iff.mp hf
  obtain ⟨dg, gs⟩ := isSpheroidalFactor_iff.mp hg
  obtain ⟨hd, hs, hd1⟩ := isFactorSolution_linear_combination df dg fs gs C (-D)
  have he := isFactorSolution_eq_zero_of_data_zero hd hs (by linear_combination h0)
    (by rw [hd1]; linear_combination h1)
  have hz := congrFun he z
  apply sub_eq_zero.mp
  simpa only [Pi.zero_apply, neg_mul, ← sub_eq_add_neg] using hz

/-- The parity-selected initial value or derivative is nonzero. -/
private lemma spheroidalDatum_ne_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    (if Even (n - m) then spheroidalPs n m 0 γ2
      else deriv (fun x => spheroidalPs n m x γ2) 0) ≠ 0 := by
  by_cases he : Even (n - m)
  · rw [ite_eq_left he]
    have hp := spheroidalPs_zero_sign hmn γ2 he
    intro h0
    rw [h0, mul_zero] at hp
    exact (lt_irrefl _ hp)
  · rw [ite_eq_right he]
    have hp := spheroidalPs_deriv_zero_sign hmn γ2 (Nat.not_even_iff_odd.mp he)
    intro h0
    rw [h0, mul_zero] at hp
    exact (lt_irrefl _ hp)

/-- Cancel the initial datum in the spheroidal normalization. -/
private lemma spheroidalK_cancel_datum (m : ℕ) {A P H B T : ℂ} (hA : A ≠ 0) (hP : P ≠ 0) :
    (-1 : ℂ) ^ m * (H * ((-1 : ℂ) ^ m * T) / (B * A * P)) * A * P = H * T / B := by
  have hσ : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = H * T / B * ((-1 : ℂ) ^ m * (-1) ^ m) * (A * A⁻¹) * (P * P⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [hσ, mul_inv_cancel₀ hA, mul_inv_cancel₀ hP, mul_one, mul_one, mul_one]

/-- Product identity for the normalization and the selected datum. -/
private lemma spheroidalK_mul_datum {n m : ℕ} (hmn : m ≤ n) (γ : ℂ) :
    let γ2 := (γ ^ 2).re
    let r := (n - m) % 2
    let k : ℤ := -(((n - m) / 2 : ℕ) : ℤ)
    let S : ℝ := if Even (n - m) then spheroidalPs n m 0 γ2
      else deriv (fun x => spheroidalPs n m x γ2) 0
    (-1 : ℂ) ^ m * spheroidalK n m γ * (spheroidalANeg n m γ2 : ℂ) * (S : ℂ) =
      Real.sqrt π / 2 * (γ / 2) ^ (m + r) * (spheroidalCoeffNeg n m γ2 k : ℂ) /
        Gamma (3 / 2 + ((m + r : ℕ) : ℂ)) := by
  let γ2 := (γ ^ 2).re
  let r := (n - m) % 2
  let S : ℝ := if Even (n - m) then spheroidalPs n m 0 γ2
    else deriv (fun x => spheroidalPs n m x γ2) 0
  let A : ℂ := spheroidalANeg n m γ2
  have hA : A ≠ 0 := ofReal_ne_zero.mpr (spheroidalANeg_ne_zero hmn γ2)
  have hS : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr (spheroidalDatum_ne_zero hmn γ2)
  change (-1 : ℂ) ^ m * spheroidalK n m γ * A * (S : ℂ) = _
  by_cases he : Even (n - m)
  · have hr : r = 0 := by obtain ⟨s, hs⟩ := he; dsimp [r]; omega
    have hb : (spheroidalPs n m 0 γ2 : ℂ) ≠ 0 := by simpa [S, he] using hS
    simp only [spheroidalK_def, he, ↓reduceIte, S, show (n - m) % 2 = 0 from hr, Nat.add_zero]
    exact spheroidalK_cancel_datum m hA hb
  · have hr : r = 1 := by obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp he; dsimp [r]; omega
    have hb : ((deriv (fun x => spheroidalPs n m x γ2) 0 : ℝ) : ℂ) ≠ 0 := by
      simpa [S, he] using hS
    simp only [spheroidalK_def, he, ↓reduceIte, S, show (n - m) % 2 = 1 from hr]
    rw [show (5 / 2 : ℂ) + m = 3 / 2 + ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    exact spheroidalK_cancel_datum m hA hb

/-- Identify the scaled Fourier moment with the spheroidal factor. -/
private lemma spheroidalFourierMoment_scaled_eq {n m : ℕ} (hmn : m ≤ n) {γ : ℂ}
    (hγ2 : (γ ^ 2).im = 0) (z : ℂ) :
    let γ2 := (γ ^ 2).re
    let A : ℂ := spheroidalANeg n m γ2
    let G := spheroidalPsFactor n m γ2
    I ^ (m + n) / 2 * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial) *
      spheroidalFourierMoment γ m G 0 z = (-1 : ℂ) ^ m * spheroidalK n m γ * A * G z := by
  let γ2 := (γ ^ 2).re
  let A : ℂ := spheroidalANeg n m γ2
  let G := spheroidalPsFactor n m γ2
  let F := spheroidalFourierMoment γ m G 0
  let C := I ^ (m + n) / 2 * γ ^ m * (((n - m).factorial : ℂ) / (n + m).factorial)
  let D := (-1 : ℂ) ^ m * spheroidalK n m γ * A
  have hg := spheroidalPsFactor_spec hmn γ2
  have hcast : (γ2 : ℂ) = γ ^ 2 := Complex.ext (by simp [γ2]) (by simp [hγ2])
  have hf := isSpheroidalFactor_spheroidalFourierMoment hcast hg.factor
  have hW := spheroidalFactor_wronskian_zero hg.factor hf
  have hm := (spheroidalFourierMoment_lowest_scaled hmn γ γ2).trans
    (spheroidalK_mul_datum hmn γ).symm
  change C * spheroidalFourierMoment γ m G ((n - m) % 2) 0 =
    D * ((if Even (n - m) then spheroidalPs n m 0 γ2
      else deriv (fun x => spheroidalPs n m x γ2) 0 : ℝ) : ℂ) at hm
  have hS := ofReal_ne_zero.mpr (spheroidalDatum_ne_zero hmn γ2)
  have hG0 : ((spheroidalPs n m 0 γ2 : ℝ) : ℂ) = G 0 := by
    rw [spheroidalPs_zero]
    exact Complex.ext (by simp [G]) (by simpa [G] using (hg.real 0).symm)
  have hG1 : ((deriv (fun x => spheroidalPs n m x γ2) 0 : ℝ) : ℂ) = deriv G 0 := by
    rw [(hasDerivAt_spheroidalPs_zero hmn γ2).deriv]
    exact Complex.ext (by simp [G]) (by simpa [G] using
      (im_deriv_eq_zero_of_im_eq_zero hg.factor.differentiable hg.real 0).symm)
  change C * F z = D * G z
  refine spheroidalFactor_scaled_eq_of_data hg.factor hf C D ?_ ?_ z
  by_cases he : Even (n - m)
  · have hr : (n - m) % 2 = 0 := by obtain ⟨s, hs⟩ := he; omega
    simp only [hr, he, ↓reduceIte, hG0] at hm hS
    exact hm
  · have hr : (n - m) % 2 = 1 := by obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp he; omega
    simp only [hr, he, ↓reduceIte, hG1] at hm hS
    have hd :=
      (hasDerivAt_spheroidalFourierMoment γ m hg.factor.differentiable.continuous 0 0).deriv
    rw [← hd] at hm
    change C * deriv F 0 = D * deriv G 0 at hm
    have heq : deriv G 0 * (C * F 0 - D * G 0) = 0 := by
      linear_combination G 0 * hm - C * hW
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hS)
  · by_cases he : Even (n - m)
    · have hr : (n - m) % 2 = 0 := by obtain ⟨s, hs⟩ := he; omega
      simp only [hr, he, ↓reduceIte, hG0] at hm hS
      change C * F 0 = D * G 0 at hm
      have heq : G 0 * (C * deriv F 0 - D * deriv G 0) = 0 := by
        linear_combination deriv G 0 * hm + C * hW
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hS)
    · have hr : (n - m) % 2 = 1 := by obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp he; omega
      simp only [hr, he, ↓reduceIte, hG1] at hm
      rw [(hasDerivAt_spheroidalFourierMoment γ m hg.factor.differentiable.continuous 0 0).deriv]
      exact hm


end DLMF.Spheroidal
