/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.IntegralEquationKernels
import DLMF.Mathieu.IntegralEquations
import DLMF.Bessel.BesselIntegral
import DLMF.Bessel.GrafAddition
import DLMF.Bessel.LargeIntegerOrder
import ToMathlib.Analysis.SpecialFunctions.Bessel

/-!
# The large Fourier modes of the even Mathieu cosine function

Graf addition expands the kernel in DLMF 28.10.9 into products of integer-order
Bessel functions. Orthogonality extracts each Fourier coefficient, and a
uniform factorial bound from lean-codes justifies the two termwise integrations.
The leading monomial in each Bessel factor gives the constant and factorial
scale in DLMF 28.4.24.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.Mathieu.FourierTail

open DLMF.Bessel

/-- The first argument in the conjugate angular pair for Graf addition. -/
private def leftArgument (h : ℂ) (t : ℝ) : ℂ := h * exp (I * t)
/-- The second argument in the conjugate angular pair for Graf addition. -/
private def rightArgument (h : ℂ) (t : ℝ) : ℂ := h * exp (-(I * t))

/-- Rotation preserves the first argument norm. -/
private lemma norm_leftArgument (h : ℂ) (t : ℝ) : ‖leftArgument h t‖ = ‖h‖ := by
  rw [leftArgument, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]

/-- Rotation preserves the second argument norm. -/
private lemma norm_rightArgument (h : ℂ) (t : ℝ) : ‖rightArgument h t‖ = ‖h‖ := by
  rw [rightArgument, norm_mul, norm_exp, neg_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]

/-- The product of the rotated arguments is constant. -/
private lemma leftArgument_mul_rightArgument (h : ℂ) (t : ℝ) :
    leftArgument h t * rightArgument h t = h ^ 2 := by
  unfold leftArgument rightArgument
  rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one, pow_two]

/-- The Bessel J kernel for the even Mathieu cosine integral equation. -/
private def evenKernel (q x t : ℝ) : ℂ :=
  besselJ 0 (2 * ((q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin x ^ 2)) ^ (1 / 2 : ℂ))

/-- One Fourier term of the Graf representation of the kernel. -/
private def grafKernelTerm (h : ℂ) (x t : ℝ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * besselJ k (leftArgument h t) * besselJ k (rightArgument h t) *
    exp (-(I * (2 * k : ℤ) * x))

/-- Graf addition gives the kernel at each nondegenerate third side. -/
private lemma hasSum_evenKernel {q : ℝ} (hq : q ≠ 0) {h : ℂ} (hQ : h ^ 2 = (q : ℂ)) (x t : ℝ)
    (ht : Real.cos (2 * t) ≠ -Real.cos (2 * x)) :
    HasSum (grafKernelTerm h x t) (evenKernel q x t) := by
  let u := leftArgument h t
  let v := rightArgument h t
  let α := π - 2 * (x : ℂ)
  let a := (q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin x ^ 2)
  let w := 2 * a ^ (1 / 2 : ℂ)
  have he : u ^ 2 + v ^ 2 = 2 * (q : ℂ) * Real.cos (2 * t) := by
    unfold u v leftArgument rightArgument
    rw [mul_pow, mul_pow, hQ, Complex.ofReal_cos, Complex.cos,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hc : cos α = -(Real.cos (2 * x) : ℂ) := by
    dsimp only [α]
    rw [Complex.cos_pi_sub, ofReal_cos, ofReal_mul, ofReal_ofNat]
  have hw : w ^ 2 = 4 * a := by
    dsimp only [w]
    rw [mul_pow, ← Complex.cpow_ofNat_mul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    norm_num
  have ha : 4 * a = 2 * (q : ℂ) * (Real.cos (2 * t) + Real.cos (2 * x)) := by
    simp only [a, ← Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [Complex.cos_two_mul, Complex.cos_two_mul']
    rw [Complex.ofReal_sin]
    linear_combination -(2 * (q : ℂ)) * Complex.sin_sq_add_cos_sq (x : ℂ)
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_pow (by decide), ha] at hw
    rw [← ofReal_add] at hw
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hq))
      (ofReal_ne_zero.mpr (fun k => ht (eq_neg_of_add_eq_zero_left k)))) hw.symm
  have hsq : w ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cos α := by
    have huv : u * v = (q : ℂ) := (leftArgument_mul_rightArgument h t).trans hQ
    rw [hw, ha, he, hc, mul_assoc (2 : ℂ) u v, huv]
    ring
  refine (hasSum_besselJ_graf_zero_of_sq hw0 hsq).congr_fun fun k => ?_
  have hE : exp (I * (k : ℂ) * α) = (-1 : ℂ) ^ k * exp (-(I * (2 * k : ℤ) * x)) := by
    rw [show I * (k : ℂ) * α = (k : ℂ) * (π * I) - I * (2 * k : ℤ) * x by
      push_cast [α]; ring, sub_eq_add_neg, exp_add, exp_int_mul, exp_pi_mul_I]
  rw [grafKernelTerm, hE]
  dsimp only [u, v]
  ring

/-- The vanishing third side occurs at most once in the quarter-period integral. -/
private lemma almostEverywhere_evenKernel_nondegenerate (x : ℝ) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Ioc 0 (π / 2) → Real.cos (2 * t) ≠ -Real.cos (2 * x) := by
  let S := {t : ℝ | t ∈ Ioc 0 (π / 2) ∧ Real.cos (2 * t) = -Real.cos (2 * x)}
  have hs : S.Subsingleton := by
    rintro u ⟨hu, hcu⟩ v ⟨hv, hcv⟩
    have hm (t : ℝ) (ht : t ∈ Ioc 0 (π / 2)) : 2 * t ∈ Icc 0 π :=
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have he := Real.strictAntiOn_cos.injOn (hm u hu) (hm v hv) (hcu.trans hcv.symm)
    linarith only [he]
  have hzero : volume S = 0 := by
    rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · have hsub : S ⊆ {a} := fun _ h => mem_singleton_iff.mpr (hs h ha)
      exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton a)) bot_le
  have he : {t : ℝ | ¬ (t ∈ Ioc 0 (π / 2) → Real.cos (2 * t) ≠ -Real.cos (2 * x))} = S := by
    ext t
    simp only [S, mem_ofPred_eq, not_imp, not_not]
  rwa [ae_iff, he]

/-- The uniform factorial bound for integer-order Bessel J. -/
private def besselBound (R : ℝ) (k : ℤ) : ℝ :=
  Real.exp (R ^ 2 / 4) * ((R / 2) ^ k.natAbs / (k.natAbs.factorial : ℝ))

/-- The factorial majorant is nonnegative. -/
private lemma besselBound_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℤ) : 0 ≤ besselBound R k := by
  unfold besselBound
  positivity

/-- The factorial majorant is summable on all integer orders. -/
private lemma summable_besselBound (R : ℝ) : Summable (besselBound R) := by
  unfold besselBound
  apply Summable.mul_left
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast] using Real.summable_pow_div_factorial (R / 2)
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Real.summable_pow_div_factorial (R / 2)

/-- Both Bessel arguments have fixed norm on the integration interval. -/
private lemma norm_jacobiKernelCoeff_le (h : ℂ) (k : ℤ) (t : ℝ) :
    ‖besselJ k (leftArgument h t) * besselJ k (rightArgument h t)‖ ≤ besselBound ‖h‖ k ^ 2 := by
  have h₁ := Complex.norm_besselJ_intCast_le k (leftArgument h t)
  have h₂ := Complex.norm_besselJ_intCast_le k (rightArgument h t)
  rw [norm_leftArgument] at h₁
  rw [norm_rightArgument] at h₂
  rw [norm_mul, pow_two]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (besselBound_nonneg (norm_nonneg _) _)

/-- The angular phases have norm one. -/
private lemma norm_grafKernelTerm_le (h : ℂ) (x t : ℝ) (k : ℤ) :
    ‖grafKernelTerm h x t k‖ ≤ besselBound ‖h‖ k ^ 2 := by
  have he : ‖exp (-(I * (2 * k : ℤ) * (x : ℂ)))‖ = 1 := by
    rw [show -(I * (2 * k : ℤ) * (x : ℂ)) = ((-2 * (k : ℝ) * x : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  rw [grafKernelTerm, mul_assoc ((-1 : ℂ) ^ k), norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
    one_zpow, he, one_mul, mul_one]
  exact norm_jacobiKernelCoeff_le h k t

/-- The squared majorant is also summable. -/
private lemma summable_besselBound_sq {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℤ => besselBound R k ^ 2) := by
  let D := ∑' k : ℤ, besselBound R k
  have hb := summable_besselBound R
  apply (hb.mul_right D).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  rw [pow_two]
  have H := hb.sum_le_tsum {k} (fun j _ => besselBound_nonneg hR j)
  simp only [Finset.sum_singleton] at H
  exact mul_le_mul_of_nonneg_left H (besselBound_nonneg hR _)

/-- The summable majorant permits termwise integration against the angular function. -/
private lemma hasSum_integral_evenKernel {q : ℝ} (hq : q ≠ 0) {h : ℂ} (hQ : h ^ 2 = (q : ℂ))
    (x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 (π / 2), ‖f t‖ ≤ C) :
    HasSum (fun k : ℤ => ∫ t in (0 : ℝ)..(π / 2), grafKernelTerm h x t k * f t)
      (∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * f t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := π / 2)
    (fun k _ => besselBound ‖h‖ k ^ 2 * C) (fun k => ?_) (fun k => ?_)
    (Eventually.of_forall fun _ _ => (summable_besselBound_sq (norm_nonneg h)).mul_right _)
    intervalIntegrable_const ?_
  · apply Continuous.aestronglyMeasurable
    have hb : Continuous (besselJ (k : ℂ)) :=
      continuousOn_univ.mp (Complex.analyticOnNhd_besselJ_int k).continuousOn
    have hu : Continuous (leftArgument h) := by unfold leftArgument; fun_prop
    have hv : Continuous (rightArgument h) := by unfold rightArgument; fun_prop
    exact ((((hb.comp hu).const_mul _).mul (hb.comp hv)).mul continuous_const).mul hf
  · refine Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc 0 (π / 2) := by
      rw [uIoc_of_le (by positivity)] at ht
      exact Ioc_subset_Icc_self ht
    rw [norm_mul]
    exact mul_le_mul (norm_grafKernelTerm_le h x t k) (hfC t ht') (norm_nonneg _) (sq_nonneg _)
  · filter_upwards [almostEverywhere_evenKernel_nondegenerate x] with t ht ht'
    rw [uIoc_of_le (by positivity)] at ht'
    exact (hasSum_evenKernel hq hQ x t (ht ht')).mul_right (f t)


/-- The integrated Bessel product in one integer Fourier mode. -/
private def integralKernelCoefficient (h : ℂ) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..(π / 2), besselJ k (leftArgument h t) * besselJ k (rightArgument h t) * f t

/-- The uniform Bessel bound controls the integrated coefficient. -/
private lemma norm_integralKernelCoefficient_le {f : ℝ → ℂ} {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 (π / 2), ‖f t‖ ≤ C) (h : ℂ) (k : ℤ) :
    ‖integralKernelCoefficient h f k‖ ≤ (π / 2) * (besselBound ‖h‖ k ^ 2 * C) := by
  rw [integralKernelCoefficient]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := besselBound ‖h‖ k ^ 2 * C)
    (fun t ht => ?_)).trans_eq (by rw [sub_zero, abs_of_nonneg (by positivity)]; ring)
  rw [uIoc_of_le (by positivity)] at ht
  rw [norm_mul]
  exact mul_le_mul (norm_jacobiKernelCoeff_le h k t) (hfC t (Ioc_subset_Icc_self ht))
    (norm_nonneg _) (sq_nonneg _)

/-- The Fourier phase is independent of the inner integration variable. -/
private lemma integral_grafKernelTerm (h : ℂ) (f : ℝ → ℂ) (x : ℝ) (k : ℤ) :
    ∫ t in (0 : ℝ)..(π / 2), grafKernelTerm h x t k * f t =
      (-1 : ℂ) ^ k * integralKernelCoefficient h f k * exp (-(I * (2 * k : ℤ) * x)) := by
  have he (t : ℝ) : grafKernelTerm h x t k * f t =
      (-1 : ℂ) ^ k * (besselJ k (leftArgument h t) * besselJ k (rightArgument h t) * f t) *
        exp (-(I * (2 * k : ℤ) * x)) := by unfold grafKernelTerm; ring
  simp_rw [he, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integralKernelCoefficient]

/-- Fourier orthogonality selects the required mode of the integrated kernel. -/
private lemma integral_mul_phase_evenKernel {q : ℝ} (hq : q ≠ 0) {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) {f : ℝ → ℂ} (hf : Continuous f) (m : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, (∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * f t) *
      exp (I * (2 * m : ℤ) * x) =
        (2 * π : ℂ) * ((-1 : ℂ) ^ m * integralKernelCoefficient h f m) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_bound_of_continuousOn
    hf.continuousOn
  let G (k : ℤ) (x : ℝ) := (-1 : ℂ) ^ k * integralKernelCoefficient h f k *
    exp (I * (2 * (m - k) : ℤ) * x)
  have hsum (x : ℝ) : HasSum (G · x) ((∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * f t) *
      exp (I * (2 * m : ℤ) * x)) := by
    have H := (hasSum_integral_evenKernel hq hQ x hf hC).mul_right (exp (I * (2 * m : ℤ) * x))
    refine H.congr_fun fun k => ?_
    rw [integral_grafKernelTerm, mul_assoc ((-1 : ℂ) ^ k * integralKernelCoefficient h f k),
      ← exp_add]
    dsimp only [G]
    push_cast
    ring_nf
  have hnorm (k : ℤ) (x : ℝ) : ‖G k x‖ ≤ besselBound ‖h‖ k ^ 2 * ((π / 2) * C) := by
    unfold G
    have he : ‖exp (I * (2 * (m - k) : ℤ) * (x : ℂ))‖ = 1 := by
      rw [show I * (2 * (m - k) : ℤ) * (x : ℂ) =
        ((2 * ((m - k : ℤ) : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, he, one_mul, mul_one]
    exact (norm_integralKernelCoefficient_le hC h k).trans_eq (by ring)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * π) (F := G)
    (fun k _ => besselBound ‖h‖ k ^ 2 * ((π / 2) * C))
    (fun k => (by unfold G; fun_prop : Continuous (G k)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x _ => hnorm k x)
    (Eventually.of_forall fun _ _ => (summable_besselBound_sq (norm_nonneg h)).mul_right _)
    intervalIntegrable_const (Eventually.of_forall fun x _ => hsum x)
  have hterm (k : ℤ) : (∫ x in (0 : ℝ)..2 * π, G k x) =
      if k = m then (2 * π : ℂ) * ((-1 : ℂ) ^ m * integralKernelCoefficient h f m) else 0 := by
    simp only [G, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hk : k = m
    · subst k
      simp only [sub_self, mul_zero, ↓reduceIte, ofReal_mul, ofReal_ofNat]
      ring
    · rw [ite_eq_right hk, ite_eq_right (by omega), ofReal_zero, mul_zero]
  simp only [hterm] at H
  exact H.unique (hasSum_ite_eq _ _)

/-- The complex Fourier integral equals the cosine-mode integral by reflection. -/
private lemma integral_mathieuCe_even_phase (n m : ℕ) (hm : 0 < m) (q : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, mathieuCe (2 * n) x q * exp (I * (2 * (m : ℤ) : ℤ) * x) =
      (π : ℂ) * mathieuFourierA (2 * n) (2 * m) q := by
  let g (x : ℝ) := mathieuCe (2 * n) x q * exp (I * (2 * (m : ℤ) : ℤ) * x)
  let g' (x : ℝ) := mathieuCe (2 * n) x q * exp (-(I * (2 * (m : ℤ) : ℤ) * x))
  have hrefl (x : ℝ) : g (2 * π - x) = g' x := by
    simp only [g, g', ofReal_sub, ofReal_mul, ofReal_ofNat]
    rw [show 2 * (π : ℂ) - x = -(x : ℂ) + π + π by ring,
      mathieuCe_even_add_pi, mathieuCe_even_add_pi, mathieuCe_neg,
      show I * (2 * (m : ℤ) : ℤ) * (-(x : ℂ) + π + π) =
          ((2 * (m : ℤ) : ℤ) : ℂ) * (2 * π * I) - I * (2 * (m : ℤ) : ℤ) * x by ring,
      sub_eq_add_neg, exp_add, exp_int_mul_two_pi_mul_I, one_mul]
  have hI : (∫ x in (0 : ℝ)..2 * π, g' x) = ∫ x in (0 : ℝ)..2 * π, g x := by
    have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) g (2 * π)
    simpa only [sub_self, sub_zero, hrefl] using H
  have hcont : Continuous fun x : ℝ => mathieuCe (2 * n) x q :=
    (isMathieuSolution_mathieuCe (2 * n) q).differentiable.continuous.comp continuous_ofReal
  have hg : Continuous g := hcont.mul (by fun_prop)
  have hg' : Continuous g' := hcont.mul (by fun_prop)
  have he (x : ℝ) : g x + g' x = 2 * (mathieuCe (2 * n) x q * cos ((2 * m : ℕ) * x)) := by
    unfold g g'
    rw [Complex.cos]
    push_cast
    rw [show ((2 * (m : ℂ)) * x) * I = I * (2 * (m : ℂ)) * x by ring,
      show -((2 * (m : ℂ)) * x) * I = -(I * (2 * (m : ℂ)) * x) by ring]
    ring
  have H := intervalIntegral.integral_add (μ := volume) (hg.intervalIntegrable 0 (2 * π))
    (hg'.intervalIntegrable 0 (2 * π))
  simp_rw [he, intervalIntegral.integral_const_mul, hI] at H
  rw [mathieuFourierA_def, ite_eq_right (by omega)]
  change (∫ x in (0 : ℝ)..2 * π, g x) = _
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_assoc, mul_one_div_cancel hp, one_mul]
  linear_combination -(1 / 2 : ℂ) * H

/-- The Bessel-kernel equation identifies the exact cosine coefficient. -/
private lemma mathieuFourierA_even_eq_integral {q : ℝ} (hq : q ≠ 0) {h : ℂ}
    (hQ : h ^ 2 = (q : ℂ)) (n m : ℕ) (hm : 0 < m) :
    mathieuWII (mathieuA (2 * n) q) q (π / 2) * mathieuFourierA (2 * n) (2 * m) q =
      2 * (-1 : ℂ) ^ m * integralKernelCoefficient h (fun t => mathieuCe (2 * n) t q) m := by
  have hc : Continuous fun x : ℝ => mathieuCe (2 * n) x q :=
    (isMathieuSolution_mathieuCe (2 * n) q).differentiable.continuous.comp continuous_ofReal
  have H := integral_mul_phase_evenKernel hq hQ hc (m : ℤ)
  have he (x : ℝ) :
      ∫ t in (0 : ℝ)..(π / 2), evenKernel q x t * mathieuCe (2 * n) t q =
        mathieuWII (mathieuA (2 * n) q) q (π / 2) * mathieuCe (2 * n) x q :=
    integral_besselJ_mathieuCe_even n q x
  simp_rw [he, mul_assoc (mathieuWII _ _ _), intervalIntegral.integral_const_mul,
    integral_mathieuCe_even_phase n m hm q, zpow_natCast] at H
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hp
  linear_combination H

/-- The relative error of the product is uniformly of reciprocal order. -/
private lemma norm_normalizedProduct_sub_one_le (h : ℂ) (m : ℕ) (t : ℝ) :
    ‖normalizedBesselJ m (leftArgument h t) * normalizedBesselJ m (rightArgument h t) - 1‖ ≤
      let C := Real.exp ((‖h‖ / 2) ^ 2)
      (2 * C + C ^ 2) / ((m : ℝ) + 1) := by
  let u := normalizedBesselJ m (leftArgument h t)
  let v := normalizedBesselJ m (rightArgument h t)
  let C := Real.exp ((‖h‖ / 2) ^ 2)
  let b := C / ((m : ℝ) + 1)
  have hu : ‖u - 1‖ ≤ b := norm_normalizedBesselJ_sub_one_le m (by rw [norm_leftArgument])
  have hv : ‖v - 1‖ ≤ b := norm_normalizedBesselJ_sub_one_le m (by rw [norm_rightArgument])
  have hb : 0 ≤ b := by dsimp only [b, C]; positivity
  have hC : b ≤ C := div_le_self (by dsimp only [C]; positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  change ‖u * v - 1‖ ≤ _
  rw [show u * v - 1 = ((u - 1) + (v - 1)) + (u - 1) * (v - 1) by ring]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  rw [norm_mul]
  refine (add_le_add (add_le_add hu hv)
    (mul_le_mul hu (hv.trans hC) (norm_nonneg _) hb)).trans_eq ?_
  dsimp only [b, C]
  ring

/-- Remove the constant leading factorial scale from the integrated coefficient. -/
private lemma integralKernelCoefficient_eq_normalized (h : ℂ) (f : ℝ → ℂ) (m : ℕ) :
    integralKernelCoefficient h f (m : ℤ) =
      ((h ^ 2 / 4) ^ m / (m.factorial : ℂ) ^ 2) *
        ∫ t in (0 : ℝ)..(π / 2), normalizedBesselJ m (leftArgument h t) *
          normalizedBesselJ m (rightArgument h t) * f t := by
  unfold integralKernelCoefficient
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Int.cast_natCast]
  rw [besselJ_nat_eq_monomial_mul_normalized,
    besselJ_nat_eq_monomial_mul_normalized]
  rw [← show (leftArgument h t / 2) * (rightArgument h t / 2) = h ^ 2 / 4 by
    rw [div_mul_div_comm, leftArgument_mul_rightArgument]; norm_num, mul_pow]
  ring

/-- The uniform relative error passes to the normalized integral. -/
private lemma norm_normalizedIntegral_sub_one_le (h : ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    {C : ℝ} (hfC : ∀ t ∈ Icc 0 (π / 2), ‖f t‖ ≤ C)
    (F : ℂ) (hF : F = ∫ t in (0 : ℝ)..(π / 2), f t) (hF0 : F ≠ 0) (m : ℕ) :
    ‖((∫ t in (0 : ℝ)..(π / 2), normalizedBesselJ m (leftArgument h t) *
      normalizedBesselJ m (rightArgument h t) * f t) / F) - 1‖ ≤
      let D := Real.exp ((‖h‖ / 2) ^ 2)
      ((π / 2) * C * (2 * D + D ^ 2) / ‖F‖) / ((m : ℝ) + 1) := by
  let G (t : ℝ) := normalizedBesselJ m (leftArgument h t) *
    normalizedBesselJ m (rightArgument h t)
  let D := Real.exp ((‖h‖ / 2) ^ 2)
  have hc : Continuous G :=
    ((continuous_normalizedBesselJ m).comp (by unfold leftArgument; fun_prop)).mul
      ((continuous_normalizedBesselJ m).comp (by unfold rightArgument; fun_prop))
  have hh (t : ℝ) : G t * f t - f t = (G t - 1) * f t := by ring
  have hsub :
      (∫ t in (0 : ℝ)..(π / 2), G t * f t) - F =
        ∫ t in (0 : ℝ)..(π / 2), (G t - 1) * f t := by
    rw [hF, ← intervalIntegral.integral_sub (f := fun t => G t * f t)
      ((hc.mul hf).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    simp_rw [hh]
  change ‖((∫ t in (0 : ℝ)..(π / 2), G t * f t) / F) - 1‖ ≤ _
  rw [div_sub_one hF0, hsub, norm_div]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((2 * D + D ^ 2) / ((m : ℝ) + 1)) * C) (f := fun t => (G t - 1) * f t)
    (a := 0) (b := π / 2) fun t ht => by
      rw [uIoc_of_le (by positivity)] at ht
      rw [norm_mul]
      exact mul_le_mul (norm_normalizedProduct_sub_one_le h m t) (hfC t (Ioc_subset_Icc_self ht))
        (norm_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right H (norm_nonneg _)).trans_eq ?_
  rw [sub_zero, abs_of_nonneg (by positivity)]
  dsimp only [D]
  ring

/-- The nonzero leading scale gives the reciprocal-order relative error,
with the zero mode treated by its Fourier normalization. -/
private lemma exists_even_error_of_scaled_identity {q K : ℝ} (hq : q ≠ 0)
    {A W : ℂ} (hA0 : A ≠ 0) {N coeff : ℕ → ℂ}
    (htail : ∀ m : ℕ, ‖N m - 1‖ ≤ K / ((m : ℝ) + 1))
    (he : ∀ m : ℕ, 0 < m → W * coeff m = A *
      ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (π * N m))) :
    ∃ ε : ℕ → ℂ, ε =O[atTop] (fun m : ℕ => (1 : ℝ) / m) ∧ ∀ m : ℕ,
      coeff m = A * ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m *
        (π * (1 + ε m)) / W) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hW : W ≠ 0 := by
    intro hW
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 K)
    have hm₀ : 0 < m := by exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt hm))
    have h := he m hm₀
    rw [hW, zero_mul] at h
    have hbase : A * ((-1 : ℂ) ^ m / (m.factorial : ℂ) ^ 2 *
        ((q : ℂ) / 4) ^ m * π) ≠ 0 := by
      have hqr : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact mul_ne_zero hA0 (mul_ne_zero
        (mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hfac))
          (pow_ne_zero _ (div_ne_zero hqr (by norm_num)))) hπ)
    have ht : N m = 0 := by
      rw [← mul_assoc, ← mul_assoc, eq_comm] at h
      exact (mul_eq_zero.mp h).resolve_left (by simpa only [mul_assoc] using hbase)
    have hb := htail m
    rw [ht, zero_sub, norm_neg, norm_one, le_div_iff₀ (by positivity)] at hb
    linarith only [hb, (le_max_right 1 K).trans_lt hm]
  let ε (m : ℕ) := if m = 0 then W * coeff 0 / (A * π) - 1 else N m - 1
  refine ⟨ε, IsBigO.of_bound K ?_, fun m => ?_⟩
  · have hK : 0 ≤ K := by
      have H := htail 0
      simpa only [Nat.cast_zero, zero_add, div_one] using (norm_nonneg _).trans H
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm)
    change ‖(if m = 0 then W * coeff 0 / (A * π) - 1 else N m - 1)‖ ≤ K * ‖(1 : ℝ) / m‖
    rw [ite_eq_right (by omega), Real.norm_of_nonneg (by positivity), mul_one_div]
    exact (htail m).trans (div_le_div_of_nonneg_left hK hm' (le_add_of_nonneg_right zero_le_one))
  · by_cases hm : m = 0
    · subst m
      simp only [ε, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
        mul_one, one_mul, show 1 + (W * coeff 0 / (A * π) - 1) = W * coeff 0 / (A * π) by ring]
      field_simp
    · have hε : 1 + ε m = N m := by dsimp only [ε]; rw [ite_eq_right hm]; ring
      rw [hε]
      have h := he m (Nat.pos_of_ne_zero hm)
      change coeff m = A *
        ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (π * N m) / W)
      rw [← mul_div_assoc]
      exact (eq_div_iff hW).2 (by simpa only [mul_comm (coeff m) W] using h)

/-- The even cosine coefficients have the DLMF reciprocal-factorial asymptotic. -/
theorem exists_even_coefficient_error (n : ℕ) {q : ℝ} (hq : q ≠ 0)
    (hA0 : mathieuFourierA (2 * n) 0 q ≠ 0) :
    ∃ ε : ℕ → ℂ, ε =O[atTop] (fun m : ℕ => (1 : ℝ) / m) ∧ ∀ m : ℕ,
      mathieuFourierA (2 * n) (2 * m) q = mathieuFourierA (2 * n) 0 q *
        ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (π * (1 + ε m)) /
          mathieuWII (mathieuA (2 * n) q) q (π / 2)) := by
  let h := (q : ℂ) ^ (1 / 2 : ℂ)
  have hQ : h ^ 2 = (q : ℂ) := by
    dsimp only [h]
    rw [← Complex.cpow_ofNat_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
  let f (t : ℝ) := mathieuCe (2 * n) t q
  let A := mathieuFourierA (2 * n) 0 q
  let W := mathieuWII (mathieuA (2 * n) q) q (π / 2)
  let F := (π / 2 : ℂ) * A
  have hF : F = ∫ t in (0 : ℝ)..(π / 2), f t := (integral_mathieuCe_even_quarter n q).symm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF0 : F ≠ 0 := mul_ne_zero (div_ne_zero hπ two_ne_zero) hA0
  have hf : Continuous f :=
    (isMathieuSolution_mathieuCe (2 * n) q).differentiable.continuous.comp continuous_ofReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_bound_of_continuousOn
    hf.continuousOn
  let N (m : ℕ) := (∫ t in (0 : ℝ)..(π / 2), normalizedBesselJ m (leftArgument h t) *
    normalizedBesselJ m (rightArgument h t) * f t) / F
  let D := Real.exp ((‖h‖ / 2) ^ 2)
  let K := (π / 2) * C * (2 * D + D ^ 2) / ‖F‖
  have htail (m : ℕ) : ‖N m - 1‖ ≤ K / ((m : ℝ) + 1) :=
    norm_normalizedIntegral_sub_one_le h hf hC F hF hF0 m
  have he (m : ℕ) (hm : 0 < m) :
      W * mathieuFourierA (2 * n) (2 * m) q = A *
        ((-1) ^ m / (m.factorial : ℂ) ^ 2 * ((q : ℂ) / 4) ^ m * (π * N m)) := by
    have H := mathieuFourierA_even_eq_integral hq hQ n m hm
    rw [integralKernelCoefficient_eq_normalized, hQ] at H
    rw [show (∫ t in (0 : ℝ)..(π / 2), normalizedBesselJ m (leftArgument h t) *
      normalizedBesselJ m (rightArgument h t) * f t) = N m * F by dsimp only [N]; field_simp]
      at H
    change W * mathieuFourierA (2 * n) (2 * m) q = _ at H
    rw [H]
    dsimp only [F]
    ring
  exact exists_even_error_of_scaled_identity hq hA0 htail he

end DLMF.Mathieu.FourierTail
