/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
import all DLMF.Mathieu.FourierTail.Even
import all DLMF.Mathieu.IntegralEquationBesselKernel.SineDerivative
import DLMF.Mathieu.IntegralEquationKernels
import DLMF.Bessel.LargeIntegerOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The large Fourier modes of the even Mathieu sine function

Apply Fourier extraction to the derivative Bessel-kernel equation. The constant
term of the normalized product integrates to zero against the angular derivative.
Its first correction gives the leading constant in DLMF 28.4.27, and the uniform
second-order Bessel error gives the asserted reciprocal-order remainder.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Real Topology Interval

namespace DLMF.Mathieu.FourierTail

open DLMF.Bessel

/-- Reflection turns the phase integral into the cosine Fourier integral. -/
private lemma integral_mul_cos_evenKernel {q : ℝ} (hq : q ≠ 0) {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) {f : ℝ → ℂ} (hf : Continuous f) (m : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, (∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * f t) *
      cos ((2 * m : ℕ) * x) =
        (2 * π : ℂ) * ((-1 : ℂ) ^ m * integralKernelCoefficient h f (m : ℤ)) := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..π / 2, evenKernel q x t * f t
  let G (x : ℝ) := F x * exp (I * (2 * (m : ℤ) : ℤ) * x)
  let G' (x : ℝ) := F x * exp (-(I * (2 * (m : ℤ) : ℤ) * x))
  have hk (x t : ℝ) : evenKernel q (2 * π - x) t = evenKernel q x t := by
    unfold evenKernel
    simp only [ofReal_sub, ofReal_mul, ofReal_ofNat, Complex.sin_sub, Complex.sin_two_pi,
      Complex.cos_two_pi, zero_mul, one_mul, zero_sub, neg_sq]
  have hrefl (x : ℝ) : G (2 * π - x) = G' x := by
    simp only [G, G', F, hk, ofReal_sub, ofReal_mul, ofReal_ofNat]
    rw [show I * (2 * (m : ℤ) : ℤ) * (2 * π - x : ℂ) =
      ((2 * (m : ℤ) : ℤ) : ℂ) * (2 * π * I) - I * (2 * (m : ℤ) : ℤ) * x by ring,
      sub_eq_add_neg, exp_add, exp_int_mul_two_pi_mul_I, one_mul]
  have hI : (∫ x in (0 : ℝ)..2 * π, G' x) = ∫ x in (0 : ℝ)..2 * π, G x := by
    simpa only [sub_self, sub_zero, hrefl] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) G (2 * π)
  have hc : Continuous F := by
    have H (x : ℝ) := (SineKernel.hasDerivAt_fullIntegral (q := (q : ℂ)) hf (x : ℂ)).comp_ofReal
    have he (x : ℝ) : F x = SineKernel.fullIntegral q f x := by
      unfold F SineKernel.fullIntegral evenKernel
      simp_rw [SineKernel.kernel_eq_bessel]
    rw [funext he]
    exact continuous_iff_continuousAt.mpr fun x => (H x).continuousAt
  have hG : Continuous G := hc.mul (by fun_prop)
  have hG' : Continuous G' := hc.mul (by fun_prop)
  have he (x : ℝ) : G x + G' x = 2 * (F x * cos ((2 * m : ℕ) * x)) := by
    unfold G G'
    rw [Complex.cos]
    push_cast
    rw [show ((2 * (m : ℂ)) * x) * I = I * (2 * (m : ℂ)) * x by ring,
      show -((2 * (m : ℂ)) * x) * I = -(I * (2 * (m : ℂ)) * x) by ring]
    ring
  have H := intervalIntegral.integral_add (μ := volume)
    (hG.intervalIntegrable 0 (2 * π)) (hG'.intervalIntegrable 0 (2 * π))
  simp_rw [he, intervalIntegral.integral_const_mul, hI] at H
  have hF := integral_mul_phase_evenKernel hq hQ hf (m : ℤ)
  change (∫ x in (0 : ℝ)..2 * π, G x) = _ at hF
  rw [hF, zpow_natCast] at H
  change (∫ x in (0 : ℝ)..2 * π, F x * cos ((2 * m : ℕ) * x)) = _
  apply mul_left_cancel₀ (a := (2 : ℂ)) two_ne_zero
  rw [H]
  ring

/-- Integration by parts in the spectral variable extracts the sine coefficient. -/
private lemma mathieuFourierB_even_eq_integral {q : ℝ} (hq : q ≠ 0) {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) (n m : ℕ) :
    deriv (mathieuWI (mathieuB (2 * n + 2) q) q) (π / 2) *
      mathieuFourierB (2 * n + 2) (2 * m) q =
        -4 * m * (-1 : ℂ) ^ m * integralKernelCoefficient h
          (fun t => deriv (fun w => mathieuSe (2 * n + 2) w q) t) (m : ℤ) := by
  let f (t : ℝ) := mathieuSe (2 * n + 2) t q
  let f' (t : ℝ) := deriv (fun w => mathieuSe (2 * n + 2) w q) t
  let W := deriv (mathieuWI (mathieuB (2 * n + 2) q) q) (π / 2)
  let P (x : ℝ) := ∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * f' t
  let s (x : ℝ) := sin ((2 * m : ℕ) * x)
  let s' (x : ℝ) := (2 * m : ℕ) * cos ((2 * m : ℕ) * x)
  have hP (x : ℝ) : HasDerivAt P (W * f x) x :=
    (SineKernel.hasDerivAt_integral_besselJ_mathieuSe_even n q (x : ℂ)).comp_ofReal
  have hs (x : ℝ) : HasDerivAt s (s' x) x := by
    convert (((hasDerivAt_id' (x : ℂ)).const_mul ((2 * m : ℕ) : ℂ)).csin.comp_ofReal) using 1
    unfold s'
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_deriv_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  have hcP : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hcs : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have hcs' : Continuous s' := by unfold s'; fun_prop
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := s) (v := P) (u' := s') (v' := fun t => W * f t) (a := 0) (b := 2 * π)
    hcs.continuousOn hcP.continuousOn (fun t _ => hs t) (fun t _ => hP t)
    (hcs'.intervalIntegrable _ _) ((hc.const_mul W).intervalIntegrable _ _)
  have hz : s 0 = 0 := by simp [s]
  have hz' : s (2 * π) = 0 := by
    unfold s
    rw [ofReal_mul, ofReal_ofNat, show ((2 * m : ℕ) : ℂ) * (2 * π) =
      ((2 * (2 * m) : ℕ) : ℂ) * π by push_cast; ring]
    exact Complex.sin_nat_mul_pi _
  rw [hz, hz', zero_mul, zero_mul, sub_self, zero_sub] at H
  simp_rw [s', mul_assoc ((2 * m : ℕ) : ℂ), mul_comm
    (cos (((2 * m : ℕ) : ℂ) * (_ : ℝ))) (P _), intervalIntegral.integral_const_mul] at H
  have hPcoeff := integral_mul_cos_evenKernel hq hQ hc' m
  change (∫ x in (0 : ℝ)..2 * π, P x * cos (((2 * m : ℕ) : ℂ) * x)) = _ at hPcoeff
  rw [hPcoeff] at H
  have H₁ : (∫ x in (0 : ℝ)..2 * π, s x * (W * f x)) =
      W * (∫ x in (0 : ℝ)..2 * π, f x * s x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [H₁] at H
  rw [mathieuFourierB_def]
  change W * (1 / π * (∫ x in (0 : ℝ)..2 * π, f x * s x)) = _
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC : (π : ℂ) * (W * (1 / π * ∫ x in (0 : ℝ)..2 * π, f x * s x)) =
      W * ∫ x in (0 : ℝ)..2 * π, f x * s x := by field_simp
  apply mul_left_cancel₀ hp
  rw [hC, H]
  push_cast
  ring

/-- The normalized Bessel product with its first correction removed and rescaled. -/
private def productCorrection (q h : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ((m : ℂ) + 1) * (normalizedBesselJ m (leftArgument h t) *
    normalizedBesselJ m (rightArgument h t) - 1) + q / 2 * cos (2 * (t : ℂ))

/-- The first-correction error of the product is uniformly of reciprocal order squared. -/
private lemma norm_productCorrection_le {q h : ℂ} (hQ : h ^ 2 = q) (m : ℕ) (t : ℝ) :
    ‖productCorrection q h m t‖ ≤
      let C := Real.exp ((‖h‖ / 2) ^ 2)
      (2 * C + C ^ 2) / ((m : ℝ) + 1) := by
  let u := leftArgument h t
  let v := rightArgument h t
  let P := normalizedBesselJ m u
  let Q := normalizedBesselJ m v
  let S := (m : ℝ) + 1
  let C := Real.exp ((‖h‖ / 2) ^ 2)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
  have hu : ‖P - 1‖ ≤ C / S :=
    norm_normalizedBesselJ_sub_one_le m (le_of_eq (norm_leftArgument h t))
  have hv : ‖Q - 1‖ ≤ C / S :=
    norm_normalizedBesselJ_sub_one_le m (le_of_eq (norm_rightArgument h t))
  have hu' : ‖P - (1 - (u / 2) ^ 2 / S)‖ ≤ C / S ^ 2 := by
    simpa only [S, ofReal_add, ofReal_natCast, ofReal_one] using
      norm_normalizedBesselJ_sub_firstCorrection_le m (z := u) (R := ‖h‖)
        (le_of_eq (norm_leftArgument h t))
  have hv' : ‖Q - (1 - (v / 2) ^ 2 / S)‖ ≤ C / S ^ 2 := by
    simpa only [S, ofReal_add, ofReal_natCast, ofReal_one] using
      norm_normalizedBesselJ_sub_firstCorrection_le m (z := v) (R := ‖h‖)
        (le_of_eq (norm_rightArgument h t))
  have huv : (u / 2) ^ 2 + (v / 2) ^ 2 = q / 2 * cos (2 * (t : ℂ)) := by
    dsimp only [u, v, leftArgument, rightArgument]
    rw [div_pow, div_pow, mul_pow, mul_pow, hQ, Complex.cos,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  let e := (P - (1 - (u / 2) ^ 2 / S)) + (Q - (1 - (v / 2) ^ 2 / S))
  have he : productCorrection q h m t = (S : ℂ) * (e + (P - 1) * (Q - 1)) := by
    unfold productCorrection
    change ((m : ℂ) + 1) * (P * Q - 1) + _ = _
    have hSc : (S : ℂ) = (m : ℂ) + 1 := by simp only [S, ofReal_add, ofReal_natCast, ofReal_one]
    rw [← hSc, ← huv]
    dsimp only [e]
    field_simp [hS']
    ring
  change ‖productCorrection q h m t‖ ≤ (2 * C + C ^ 2) / S
  rw [he, norm_mul, norm_real, Real.norm_of_nonneg hS.le]
  have ha : ‖e‖ ≤ C / S ^ 2 + C / S ^ 2 := (norm_add_le _ _).trans (add_le_add hu' hv')
  have hb : ‖(P - 1) * (Q - 1)‖ ≤ C / S * (C / S) := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) (by dsimp only [C]; positivity)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha hb)) hS.le).trans_eq ?_
  field_simp
  ring

/-- The derivative of the sine eigenfunction has zero integral on the quarter period. -/
private lemma integral_mathieuSe_even_derivative (n : ℕ) (q : ℝ) :
    ∫ t in (0 : ℝ)..(π / 2), deriv (fun w => mathieuSe (2 * n + 2) w q) t = 0 := by
  have hc : Continuous fun t : ℝ => deriv (fun w => mathieuSe (2 * n + 2) w q) t :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_deriv_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π / 2) (fun t _ => hasDerivAt_mathieuSe_ofReal (2 * n + 2) q t)
    (hc.intervalIntegrable _ _)
  rw [mathieuSe_even_pi_div_two, ofReal_zero, mathieuSe_zero, sub_zero] at H
  exact H

/-- The first cosine moment of the angular derivative equals the first sine coefficient times half
pi. -/
private lemma integral_mathieuSe_even_derivative_mul_cos (n : ℕ) (q : ℝ) :
    ∫ t in (0 : ℝ)..(π / 2), cos (2 * (t : ℂ)) * deriv (fun w => mathieuSe (2 * n + 2) w q) t =
      (π / 2 : ℂ) * mathieuFourierB (2 * n + 2) 2 q := by
  let f (t : ℝ) := mathieuSe (2 * n + 2) t q
  let f' (t : ℝ) := deriv (fun w => mathieuSe (2 * n + 2) w q) t
  let g (t : ℝ) := cos (2 * (t : ℂ))
  let g' (t : ℝ) := -2 * sin (2 * (t : ℂ))
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    convert (((hasDerivAt_id' (t : ℂ)).const_mul (2 : ℂ)).ccos.comp_ofReal) using 1
    unfold g'
    ring
  have hf (t : ℝ) := hasDerivAt_mathieuSe_ofReal (2 * n + 2) q t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_deriv_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hg'C : Continuous g' := by unfold g'; fun_prop
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := g) (v := f) (u' := g') (v' := f') (a := 0) (b := π / 2)
    hgC.continuousOn hc.continuousOn (fun t _ => hg t) (fun t _ => hf t)
    (hg'C.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)
  have h₀ : f 0 = 0 := by simp [f, mathieuSe_zero]
  have hL : f (π / 2) = 0 := mathieuSe_even_pi_div_two n q
  rw [h₀, hL, mul_zero, mul_zero, sub_self, zero_sub] at H
  have he (t : ℝ) : g' t * f t = -4 * ((Real.sin t : ℂ) * Real.cos t * f t) := by
    unfold g'
    rw [Complex.sin_two_mul, ← ofReal_sin, ← ofReal_cos]
    ring
  have hquarter := integral_sin_mul_cos_mul_mathieuSe_even_quarter n q
  change (∫ t in (0 : ℝ)..(π / 2), (Real.sin t : ℂ) * Real.cos t * f t) = _ at hquarter
  simp_rw [he, intervalIntegral.integral_const_mul, hquarter] at H
  convert H using 1
  ring

/-- The integral of the normalized Bessel product against the angular derivative. -/
private def sineDerivativeIntegral (n : ℕ) (q : ℝ) (h : ℂ) (m : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), normalizedBesselJ m (leftArgument h t) *
    normalizedBesselJ m (rightArgument h t) * deriv (fun w => mathieuSe (2 * n + 2) w q) t

/-- The constant Bessel product term vanishes after integration against the angular derivative. -/
private lemma sineDerivativeIntegral_eq_correction (n : ℕ) (q : ℝ) (h : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * sineDerivativeIntegral n q h m =
      -(q : ℂ) / 2 * ((π / 2 : ℂ) * mathieuFourierB (2 * n + 2) 2 q) +
        ∫ t in (0 : ℝ)..(π / 2), productCorrection q h m t *
          deriv (fun w => mathieuSe (2 * n + 2) w q) t := by
  let f' (t : ℝ) := deriv (fun w => mathieuSe (2 * n + 2) w q) t
  let P (t : ℝ) := normalizedBesselJ m (leftArgument h t) * normalizedBesselJ m (rightArgument h t)
  let R (t : ℝ) := productCorrection q h m t
  have hf : Continuous f' := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_deriv_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  have hc : Continuous P :=
    ((continuous_normalizedBesselJ m).comp (by unfold leftArgument; fun_prop)).mul
      ((continuous_normalizedBesselJ m).comp (by unfold rightArgument; fun_prop))
  have hR : Continuous R :=
    ((hc.sub continuous_const).const_mul _).add (by fun_prop)
  have he (t : ℝ) : ((m : ℂ) + 1) * (P t * f' t) =
      ((m : ℂ) + 1) * f' t + (-(q : ℂ) / 2) * (cos (2 * (t : ℂ)) * f' t) + R t * f' t := by
    unfold R productCorrection P
    ring
  have h₁ : IntervalIntegrable (fun t => ((m : ℂ) + 1) * f' t) volume 0 (π / 2) :=
    (hf.const_mul _).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => (-(q : ℂ) / 2) * (cos (2 * (t : ℂ)) * f' t))
      volume 0 (π / 2) := (((by fun_prop : Continuous fun t : ℝ => cos (2 * (t : ℂ))).mul hf
        ).const_mul _).intervalIntegrable _ _
  unfold sineDerivativeIntegral
  rw [← intervalIntegral.integral_const_mul]
  change (∫ t in (0 : ℝ)..(π / 2), ((m : ℂ) + 1) * (P t * f' t)) = _
  simp_rw [he]
  have h₃ : IntervalIntegrable (fun t => R t * f' t) volume 0 (π / 2) :=
    (hR.mul hf).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold f'
  rw [integral_mathieuSe_even_derivative, integral_mathieuSe_even_derivative_mul_cos,
    mul_zero, zero_add]

/-- A scaled integral error gives a reciprocal-order error relative to its leading term. -/
private lemma norm_relativeCorrection_le {m : ℕ} {S F R : ℂ} {K : ℝ} (hF : F ≠ 0)
    (he : ((m : ℂ) + 1) * S = F + R) (hR : ‖R‖ ≤ K / ((m : ℝ) + 1)) :
    ‖(m : ℂ) * S / F - 1‖ ≤ (1 + K / ‖F‖) / ((m : ℝ) + 1) := by
  let d := (m : ℝ) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₀ : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hg : (d : ℂ) * S = F + R := by
    simpa only [d, ofReal_add, ofReal_natCast, ofReal_one] using he
  have hS : S = (F + R) / d := (eq_div_iff hd₀).2 (by simpa only [mul_comm S] using hg)
  have he' : (m : ℂ) * S / F - 1 =
      ((m : ℂ) / d) * (R / F) - 1 / d := by
    rw [hS]
    field_simp [hd₀, hF]
    simp only [d, ofReal_add, ofReal_natCast, ofReal_one]
    ring
  rw [he']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, norm_div, norm_div, norm_one, norm_natCast,
    norm_real, Real.norm_of_nonneg hd.le]
  have h₁ : (m : ℝ) / d ≤ 1 := (div_le_one hd).2 (le_add_of_nonneg_right zero_le_one)
  have h₂ : ‖R‖ / ‖F‖ ≤ (K / d) / ‖F‖ :=
    div_le_div_of_nonneg_right hR (norm_nonneg _)
  refine (add_le_add_left ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    ((one_mul _).trans_le h₂)) _).trans_eq ?_
  ring

/-- The leading sine coefficient controls the normalized integral to reciprocal order. -/
private lemma norm_sineDerivativeIntegral_relative_le (n : ℕ) {q : ℝ} {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) {F : ℂ}
    (hF : F = -(q : ℂ) / 2 * ((π / 2 : ℂ) * mathieuFourierB (2 * n + 2) 2 q)) (hF₀ : F ≠ 0) :
    ∃ K : ℝ, ∀ m : ℕ, ‖(m : ℂ) * sineDerivativeIntegral n q h m / F - 1‖ ≤
      K / ((m : ℝ) + 1) := by
  let f' (t : ℝ) := deriv (fun w => mathieuSe (2 * n + 2) w q) t
  have hc : Continuous f' := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_deriv_mathieuSe_ofReal (2 * n + 2) q t).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_bound_of_continuousOn
    hc.continuousOn
  let D := Real.exp ((‖h‖ / 2) ^ 2)
  let K := (π / 2) * (2 * D + D ^ 2) * C
  refine ⟨1 + K / ‖F‖, fun m => norm_relativeCorrection_le
    (R := ∫ t in (0 : ℝ)..(π / 2), productCorrection q h m t * f' t) hF₀ ?_ ?_⟩
  · rw [hF]
    exact sineDerivativeIntegral_eq_correction n q h m
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ((2 * D + D ^ 2) / ((m : ℝ) + 1)) * C)
      (f := fun t => productCorrection q h m t * f' t) (a := 0) (b := π / 2) fun t ht => by
        rw [uIoc_of_le (by positivity)] at ht
        rw [norm_mul]
        exact mul_le_mul (norm_productCorrection_le hQ m t) (hC t (Ioc_subset_Icc_self ht))
          (norm_nonneg _) (by positivity)
    refine H.trans_eq ?_
    rw [sub_zero, abs_of_nonneg (by positivity)]
    unfold K
    ring

/-- The exact sine coefficient with its factorial scale factored out. -/
private lemma mathieuFourierB_even_eq_scaled {q : ℝ} (hq : q ≠ 0) {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) (n m : ℕ) {A F N : ℂ}
    (hA : A = (q : ℂ) * mathieuFourierB (2 * n + 2) 2 q)
    (hF : F = -(q : ℂ) / 2 * ((π / 2 : ℂ) * mathieuFourierB (2 * n + 2) 2 q))
    (hF₀ : F ≠ 0) (hN : N = (m : ℂ) * sineDerivativeIntegral n q h m / F) :
    deriv (mathieuWI (mathieuB (2 * n + 2) q) q) (π / 2) *
      mathieuFourierB (2 * n + 2) (2 * m) q =
      A * ((-1 : ℂ) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (π * N)) := by
  have H := mathieuFourierB_even_eq_integral hq hQ n m
  rw [integralKernelCoefficient_eq_normalized, hQ] at H
  rw [H]
  have hNF := (eq_div_iff hF₀).mp hN
  change -4 * m * (-1 : ℂ) ^ m * (((q : ℂ) / 4) ^ m / (m.factorial : ℂ) ^ 2 *
    sineDerivativeIntegral n q h m) = _
  rw [show -4 * m * (-1 : ℂ) ^ m * (((q : ℂ) / 4) ^ m / (m.factorial : ℂ) ^ 2 *
      sineDerivativeIntegral n q h m) =
    -4 * (-1 : ℂ) ^ m * (((q : ℂ) / 4) ^ m / (m.factorial : ℂ) ^ 2) *
      ((m : ℂ) * sineDerivativeIntegral n q h m) by ring, ← hNF, hA, hF]
  ring

/-- The even sine coefficients have the DLMF reciprocal-factorial asymptotic. -/
theorem exists_even_sine_coefficient_error (n : ℕ) {q : ℝ} (hq : q ≠ 0)
    (hB₂ : mathieuFourierB (2 * n + 2) 2 q ≠ 0) :
    ∃ ε : ℕ → ℂ, ε =O[atTop] (fun m : ℕ => (1 : ℝ) / m) ∧ ∀ m : ℕ,
      mathieuFourierB (2 * n + 2) (2 * m) q = mathieuFourierB (2 * n + 2) 2 q *
        ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (q * π * (1 + ε m)) /
          deriv (mathieuWI (mathieuB (2 * n + 2) q) q) (π / 2)) := by
  let h := (q : ℂ) ^ (1 / 2 : ℂ)
  have hQ : h ^ 2 = (q : ℂ) := by
    dsimp only [h]
    rw [← Complex.cpow_ofNat_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
  let A := (q : ℂ) * mathieuFourierB (2 * n + 2) 2 q
  let F := -(q : ℂ) / 2 * ((π / 2 : ℂ) * mathieuFourierB (2 * n + 2) 2 q)
  have hQc : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hF : F ≠ 0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hQc) two_ne_zero)
    (mul_ne_zero (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero) hB₂)
  let N (m : ℕ) := (m : ℂ) * sineDerivativeIntegral n q h m / F
  obtain ⟨K, hK⟩ := norm_sineDerivativeIntegral_relative_le n hQ rfl hF
  have hEq (m : ℕ) (_ : 0 < m) := mathieuFourierB_even_eq_scaled hq hQ n m
    (A := A) (F := F) (N := N m) rfl rfl hF rfl
  obtain ⟨ε, hε, hexact⟩ := exists_even_error_of_scaled_identity hq (mul_ne_zero hQc hB₂)
    hK hEq
  refine ⟨ε, hε, fun m => ?_⟩
  rw [hexact m]
  ring

end DLMF.Mathieu.FourierTail
