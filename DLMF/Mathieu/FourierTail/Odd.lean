/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.RingTheory.Polynomial.Pochhammer
import DLMF.Bessel.LargeIntegerOrder
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.IntegralEquations
import all DLMF.Mathieu.FourierTail.OddKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The large Fourier modes of the odd Mathieu cosine function

After Fourier extraction, the Bessel monomial gives a Wallis moment concentrated
near the maximum of sine. The sine-kernel equation of DLMF 28.10.3 identifies its
leading amplitude. The Wallis recurrence and the uniform integer-order Bessel
bound control the reciprocal-order remainder in DLMF 28.4.25.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics Polynomial
open scoped Real Topology Interval

namespace DLMF.Mathieu.FourierTail.Odd

open DLMF.Bessel

/-- The Wallis integral of a natural power of sine on a half period. -/
private def sinePowerIntegral (k : ℕ) : ℝ := ∫ t in (0 : ℝ)..π, Real.sin t ^ k

/-- The recurrence of the Wallis integrals two powers apart. -/
private lemma sinePowerIntegral_succ_two (k : ℕ) :
    sinePowerIntegral (k + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) * sinePowerIntegral k := by
  simp only [sinePowerIntegral, integral_sin_pow, Real.sin_zero, Real.sin_pi,
    zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self, zero_div, zero_add]

/-- The quarter-period sine integral is Lipschitz on the real unit interval. -/
private lemma exists_sineKernelIntegral_lipschitz (n : ℕ) (q : ℝ) (h : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖sineKernelIntegral n q h s - sineKernelIntegral n q h 1‖ ≤ C * (1 - s) := by
  let f (s : ℝ) := sineKernelIntegral n q h s
  let f' (s : ℝ) := ∫ t in (0 : ℝ)..(π / 2), 2 * h * cos t * cos (2 * h * cos t * s) *
    mathieuCe (2 * n + 1) t q
  let F (p : ℝ × ℝ) := 2 * h * cos p.2 * cos (2 * h * cos p.2 * p.1) *
    mathieuCe (2 * n + 1) p.2 q
  have hc : Continuous fun t : ℝ => mathieuCe (2 * n + 1) t q :=
    (isMathieuSolution_mathieuCe (2 * n + 1) q).differentiable.continuous.comp continuous_ofReal
  have hF : Continuous F :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * h * cos p.2 * cos (2 * h * cos p.2 * p.1)).mul
      (hc.comp continuous_snd))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (π / 2))).exists_bound_of_continuousOn hF.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0)
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 1) : ‖f' s‖ ≤ (π / 2) * C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => F (s, t)) (C := C) (a := 0) (b := π / 2) fun t ht => ?_).trans_eq ?_
    · rw [uIoc_of_le (by positivity)] at ht
      exact hC (s, t) ⟨hs, Ioc_subset_Icc_self ht⟩
    · rw [sub_zero, abs_of_nonneg (by positivity)]; ring
  refine ⟨(π / 2) * C, by positivity, fun s hs => ?_⟩
  have hd (s : ℝ) : HasDerivAt f (f' s) s :=
    (hasDerivAt_sineKernelIntegral n q h (s : ℂ)).comp_ofReal
  have H := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound ⟨zero_le_one, le_rfl⟩ hs
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at H
  exact H

/-- Factor out the leading Bessel monomial from the weighted sine moment. -/
private def normalizedSineMoment (n : ℕ) (q : ℝ) (h : ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..π, (Real.sin t : ℂ) ^ k * normalizedBesselJ k (2 * h * sin t) *
    sineKernelIntegral n q h (sin t)

/-- A reciprocal-order weight and a quadratic sine deficit dominate the integrand error. -/
private lemma norm_normalizedSineMoment_integrand_le (n : ℕ) (q : ℝ) (h : ℂ) (k : ℕ)
    (M L : ℝ) (hL₀ : 0 ≤ L)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖sineKernelIntegral n q h s‖ ≤ M)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖sineKernelIntegral n q h s - sineKernelIntegral n q h 1‖ ≤ L * (1 - s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    ‖(Real.sin t : ℂ) ^ k * (normalizedBesselJ k (2 * h * sin t) *
      sineKernelIntegral n q h (sin t) - sineKernelIntegral n q h 1)‖ ≤
      Real.sin t ^ k * (Real.exp ((2 * ‖h‖ / 2) ^ 2) * M / ((k : ℝ) + 1) +
        L * (1 - Real.sin t ^ 2)) := by
  let G (s : ℝ) := sineKernelIntegral n q h s
  let G₁ := sineKernelIntegral n q h 1
  let B := Real.exp ((2 * ‖h‖ / 2) ^ 2)
  let J := normalizedBesselJ k (2 * h * sin t)
  let w := Real.sin t ^ k
  let g := G (Real.sin t)
  have hs : Real.sin t ∈ Icc 0 1 :=
    ⟨Real.sin_nonneg_of_mem_Icc ht, Real.sin_le_one _⟩
  have hz : ‖2 * h * sin (t : ℂ)‖ ≤ 2 * ‖h‖ := by
    rw [norm_mul, norm_mul, Complex.norm_two, ← ofReal_sin, norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_right (by positivity) hs.2
  have hJ : ‖J - 1‖ ≤ B / ((k : ℝ) + 1) := norm_normalizedBesselJ_sub_one_le k hz
  have hg : ‖g - G₁‖ ≤ L * (1 - Real.sin t) := hL _ hs
  have hs' : Real.sin t ^ 2 ≤ Real.sin t := by
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have he : J * g - G₁ = (J - 1) * g + (g - G₁) := by ring
  have hwt : 0 ≤ w := pow_nonneg hs.1 _
  rw [← ofReal_pow, show sineKernelIntegral n q h (sin (t : ℂ)) =
    sineKernelIntegral n q h (Real.sin t) by rw [ofReal_sin] ]
  change ‖(w : ℂ) * (J * g - G₁)‖ ≤ _
  rw [he, norm_mul, norm_real, Real.norm_of_nonneg hwt]
  have hprod : ‖(J - 1) * g‖ ≤ (B / ((k : ℝ) + 1)) * M := by
    rw [norm_mul]
    exact mul_le_mul hJ (hM _ hs) (norm_nonneg _) (by dsimp only [B]; positivity)
  have h₁ := (norm_add_le _ _).trans (add_le_add hprod
    (hg.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs' _) hL₀)))
  exact (mul_le_mul_of_nonneg_left h₁ hwt).trans_eq (by ring)

/-- The Wallis recurrence integrates the two error weights to reciprocal order. -/
private lemma integral_sinePower_error_weight_le (k : ℕ) (B M L : ℝ) (hL₀ : 0 ≤ L) :
    (∫ t in (0 : ℝ)..π, Real.sin t ^ k *
      (B * M / ((k : ℝ) + 1) + L * (1 - Real.sin t ^ 2))) ≤
      sinePowerIntegral k * ((B * M + L) / ((k : ℝ) + 1)) := by
  let w (t : ℝ) := Real.sin t ^ k
  let P (t : ℝ) := w t * (B * M / ((k : ℝ) + 1) + L * (1 - Real.sin t ^ 2))
  change (∫ t in (0 : ℝ)..π, P t) ≤ _
  have hterm (t : ℝ) : P t =
      (B * M / ((k : ℝ) + 1) + L) * w t - L * Real.sin t ^ (k + 2) := by
    unfold P w
    rw [pow_add]
    ring
  have h₁ : IntervalIntegrable (fun t => (B * M / ((k : ℝ) + 1) + L) * w t) volume 0 π := by
    apply Continuous.intervalIntegrable; unfold w; fun_prop
  have h₂ : IntervalIntegrable (fun t => L * Real.sin t ^ (k + 2)) volume 0 π := by
    apply Continuous.intervalIntegrable; fun_prop
  simp_rw [hterm]
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (B * M / ((k : ℝ) + 1) + L) * sinePowerIntegral k - L * sinePowerIntegral (k + 2) ≤ _
  rw [sinePowerIntegral_succ_two]
  have H := div_le_div_of_nonneg_left hL₀ (by positivity : 0 < (k : ℝ) + 1)
    (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
  refine (show _ = sinePowerIntegral k *
      (B * M / ((k : ℝ) + 1) + L / ((k : ℝ) + 2)) by field_simp; ring).trans_le ?_
  rw [add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add_right H _) (integral_sin_pow_pos (n := k)).le

/-- The weighted sine moment divided by its limiting constant differs from one by reciprocal order.
-/
private lemma norm_normalizedSineMoment_sub_limit_le (n : ℕ) (q : ℝ) (h : ℂ)
    (hG₀ : sineKernelIntegral n q h 1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖normalizedSineMoment n q h k /
        ((sinePowerIntegral k : ℂ) * sineKernelIntegral n q h 1) - 1‖ ≤ C / ((k : ℝ) + 1) := by
  let G (s : ℝ) := sineKernelIntegral n q h s
  let G₁ := sineKernelIntegral n q h 1
  let T (k : ℕ) := (sinePowerIntegral k : ℂ) * G₁
  let B := Real.exp ((2 * ‖h‖ / 2) ^ 2)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun s =>
    ((hasDerivAt_sineKernelIntegral n q h (s : ℂ)).comp_ofReal).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  obtain ⟨L, hL₀, hL⟩ := exists_sineKernelIntegral_lipschitz n q h
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨(B * M + L) / ‖G₁‖, by dsimp only [B]; positivity, fun k => ?_⟩
  let J (t : ℝ) := normalizedBesselJ k (2 * h * sin t)
  let w (t : ℝ) := Real.sin t ^ k
  let g (t : ℝ) := G (Real.sin t)
  let A (t : ℝ) := (w t : ℂ) * (J t * g t - G₁)
  let P (t : ℝ) := w t * (B * M / ((k : ℝ) + 1) + L * (1 - Real.sin t ^ 2))
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) π) : ‖A t‖ ≤ P t := by
    simpa only [A, P, w, J, g, G, G₁, B, ofReal_pow, ofReal_sin] using
      norm_normalizedSineMoment_integrand_le n q h k M L hL₀ hM hL ht
  have hP : Continuous P := by unfold P w; fun_prop
  have H := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
    (Eventually.of_forall fun t ht => hA t (Ioc_subset_Icc_self ht))
    (hP.intervalIntegrable (μ := volume) _ _)
  have hG' : Continuous g := hG.comp Real.continuous_sin
  have hJ' : Continuous J := by
    unfold J
    exact (continuous_normalizedBesselJ k).comp (by fun_prop)
  have hw : Continuous (fun t : ℝ => (w t : ℂ)) := by unfold w; fun_prop
  have he : (∫ t in (0 : ℝ)..π, A t) = normalizedSineMoment n q h k - T k := by
    unfold A
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun t => (w t : ℂ) * (J t * g t))
      (g := fun t => (w t : ℂ) * G₁) ((hw.mul (hJ'.mul hG')).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_mul_const]
    have hwI : (∫ t in (0 : ℝ)..π, (w t : ℂ)) = ((∫ t in (0 : ℝ)..π, w t : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hwI]
    unfold T sinePowerIntegral normalizedSineMoment w J g G
    simp_rw [mul_assoc, ofReal_pow, ofReal_sin]
  have hT : T k ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (integral_sin_pow_pos (n := k)).ne') hG₀
  change ‖normalizedSineMoment n q h k / T k - 1‖ ≤ _
  rw [div_sub_one hT, norm_div]
  refine (div_le_div_of_nonneg_right (he ▸ H) (norm_nonneg _)).trans ?_
  have hPi := integral_sinePower_error_weight_le k B M L hL₀
  have hk : 0 < sinePowerIntegral k := integral_sin_pow_pos k
  refine (div_le_div_of_nonneg_right hPi (norm_nonneg _)).trans_eq ?_
  dsimp only [T]
  rw [norm_mul, norm_real, Real.norm_of_nonneg hk.le]
  field_simp


/-- The rising factorial with initial argument one half. -/
private def halfPochhammer (m : ℕ) : ℂ := (ascPochhammer ℂ m).eval (1 / 2)

/-- Advance the half-argument rising factorial by one factor. -/
private lemma halfPochhammer_succ (m : ℕ) :
    halfPochhammer (m + 1) = halfPochhammer m * ((m : ℂ) + 1 / 2) := by
  simp only [halfPochhammer, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
  rw [add_comm (1 / 2 : ℂ)]

/-- Every factor in the half-argument rising factorial is positive. -/
private lemma halfPochhammer_ne_zero (m : ℕ) : halfPochhammer m ≠ 0 := by
  induction m with
  | zero => simp [halfPochhammer]
  | succ m ih =>
    rw [halfPochhammer_succ]
    have h : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    exact mul_ne_zero ih (by
      simpa only [ofReal_add, ofReal_natCast, ofReal_div, ofReal_one, ofReal_ofNat] using
        ofReal_ne_zero.mpr h.ne')

/-- The exact odd Wallis integral divided by the factorial of its power. -/
private lemma sinePowerIntegral_div_factorial (m : ℕ) :
    (sinePowerIntegral (2 * m + 1) : ℂ) / (((2 * m + 1).factorial : ℕ) : ℂ) =
      2 / ((4 : ℂ) ^ (m + 1) * halfPochhammer (m + 1) ^ 2) := by
  induction m with
  | zero => norm_num [sinePowerIntegral, halfPochhammer_succ, halfPochhammer]
  | succ m ih =>
    have hk : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hk, sinePowerIntegral_succ_two, ofReal_mul, ofReal_div, ofReal_add, ofReal_add,
      ofReal_natCast, ofReal_one, ofReal_ofNat]
    have hF : ((2 * m + 1 + 2).factorial : ℂ) =
        ((2 * m + 1 : ℕ) + 2 : ℂ) * ((2 * m + 1 : ℕ) + 1 : ℂ) *
          ((2 * m + 1).factorial : ℂ) := by
      rw [show 2 * m + 1 + 2 = Nat.succ (Nat.succ (2 * m + 1)) by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ,
        Nat.cast_succ]
      ring
    rw [hF, show (m + 1 + 1 : ℕ) = (m + 1) + 1 by rfl, pow_succ, halfPochhammer_succ]
    have h₁ : (((2 * m + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m + 1)
    have h₂ : (((2 * m + 1 : ℕ) : ℂ) + 2) ≠ 0 := by
      exact_mod_cast (show (2 * m + 1 : ℕ) + 2 ≠ 0 by omega)
    rw [show (((2 * m + 1 : ℕ) : ℂ) + 1) / (((2 * m + 1 : ℕ) : ℂ) + 2) *
        (sinePowerIntegral (2 * m + 1) : ℂ) /
        ((((2 * m + 1 : ℕ) : ℂ) + 2) * (((2 * m + 1 : ℕ) : ℂ) + 1) *
          ((2 * m + 1).factorial : ℂ)) =
        ((sinePowerIntegral (2 * m + 1) : ℂ) / ((2 * m + 1).factorial : ℂ)) /
          ((((2 * m + 1 : ℕ) : ℂ) + 2) ^ 2) by
      field_simp [h₁, h₂]
    ]
    rw [ih]
    have hP := halfPochhammer_ne_zero (m + 1)
    have hP' : ((m + 1 : ℕ) : ℂ) + 1 / 2 ≠ 0 := by
      have h : 0 < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      simpa only [ofReal_add, ofReal_natCast, ofReal_div, ofReal_one, ofReal_ofNat] using
        ofReal_ne_zero.mpr h.ne'
    have h4 : (4 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (((2 * m + 1 : ℕ) : ℂ) + 2) = 2 * (((m + 1 : ℕ) : ℂ) + 1 / 2)
      by push_cast; ring, mul_pow]
    field_simp [hP, hP', h4]
    norm_num

/-- The weighted kernel integral factors as its Bessel monomial times the normalized moment. -/
private lemma integral_bessel_sineKernel_eq_monomial (n k : ℕ) (q : ℝ) (h : ℂ) :
    ∫ t in (0 : ℝ)..π, besselJ (k : ℂ) (2 * h * sin t) * sineKernelIntegral n q h (sin t) =
      h ^ k / (k.factorial : ℂ) * normalizedSineMoment n q h k := by
  unfold normalizedSineMoment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [besselJ_nat_eq_monomial_mul_normalized,
    show (2 * h * sin (t : ℂ)) / 2 = h * sin t by ring, mul_pow, ← ofReal_sin]
  ring

/-- The first odd Fourier coefficient evaluates the sine integral at unit argument. -/
private lemma sineKernelIntegral_one_eq_normalizer (n : ℕ) {q : ℝ} {h : ℂ}
    (hQ : (q : ℂ) = h ^ 2) :
    sineKernelIntegral n q h 1 = (π / 2 : ℂ) * h * mathieuFourierA (2 * n + 1) 1 q *
      mathieuWII (mathieuA (2 * n + 1) q) q (π / 2) :=
  by
  let a := (mathieuA (2 * n + 1) q : ℂ)
  let L : ℂ := π / 2
  let f (z : ℂ) := mathieuCe (2 * n + 1) z q
  let W := mathieuWII a q L
  let I₁ := sineKernelIntegral n q h 1
  have h0 : mathieuWI a q L = 0 := mathieuWI_half_pi_mathieuA_odd n q
  have hWr := mathieuWI_wronskian a q L
  rw [h0, zero_mul, zero_sub] at hWr
  have hWr' : deriv f L * W = -f 0 := by
    have H := ((isMathieuSolution_mathieuWI a q).differentiable L).hasDerivAt.const_mul
      (mathieuCeZero (2 * n + 1) q : ℂ)
    unfold f
    rw [show (fun z => mathieuCe (2 * n + 1) z q) =
      (fun z => (mathieuCeZero (2 * n + 1) q : ℂ) * mathieuWI a q z) from rfl, H.deriv,
      mathieuCe_zero]
    dsimp only [W]
    linear_combination -(mathieuCeZero (2 * n + 1) q : ℂ) * hWr
  have hCe : f 0 ≠ 0 := by
    rw [show f 0 = (mathieuCeZero (2 * n + 1) q : ℂ) from mathieuCe_zero _ _]
    exact ofReal_ne_zero.mpr (mathieuCeZero_pos (2 * n + 1) q).ne'
  have hfL : deriv f L ≠ 0 := left_ne_zero_of_mul (hWr'.symm ▸ neg_ne_zero.mpr hCe)
  have he := integral_sin_mathieuCe_odd_of_sq n hQ 0
  simp only [Complex.cos_zero, mul_one] at he
  have hI₁ : (∫ t in (0 : ℝ)..(π / 2), sin (2 * h * (Real.cos t : ℂ)) *
      mathieuCe (2 * n + 1) t q) = I₁ := by
    simp only [I₁, sineKernelIntegral, mul_one, ← ofReal_cos]
  rw [hI₁] at he
  change 2 / π * I₁ = -(h * mathieuFourierA (2 * n + 1) 1 q / deriv f L) * f 0 at he
  rw [← neg_neg (f 0), ← hWr', mul_neg] at he
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have H : 2 / π * I₁ = h * mathieuFourierA (2 * n + 1) 1 q * W := by
    rw [he]
    field_simp
  change I₁ = (π / 2 : ℂ) * h * mathieuFourierA (2 * n + 1) 1 q * W
  field_simp at H ⊢
  linear_combination H


/-- The factorial scale of an odd Mathieu Fourier coefficient. -/
private def oddCoefficientScale (q : ℝ) (m : ℕ) : ℂ :=
  (-1) ^ (m + 1) / halfPochhammer (m + 1) ^ 2 * ((q : ℂ) / 4) ^ (m + 1) * 2

/-- The coefficient scale is nonzero for nonzero Mathieu parameter. -/
private lemma oddCoefficientScale_ne_zero {q : ℝ} (hq : q ≠ 0) (m : ℕ) :
    oddCoefficientScale q m ≠ 0 := by
  unfold oddCoefficientScale
  exact mul_ne_zero (mul_ne_zero
    (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (halfPochhammer_ne_zero _)))
    (pow_ne_zero _ (div_ne_zero (ofReal_ne_zero.mpr hq) (by norm_num)))) two_ne_zero

/-- The exact Wallis integral and the Bessel monomial combine into the factorial scale. -/
private lemma oddKernelPrefactor {q : ℝ} {h : ℂ} (hQ : h ^ 2 = (q : ℂ)) (m : ℕ) :
    (-1 : ℂ) ^ (m + 1) * h ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) *
      (sinePowerIntegral (2 * m + 1) : ℂ) * h = oddCoefficientScale q m := by
  have he : h ^ (2 * m + 1) * h = (q : ℂ) ^ (m + 1) := by
    rw [← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, hQ]
  calc
    _ = (-1 : ℂ) ^ (m + 1) * (h ^ (2 * m + 1) * h) *
        ((sinePowerIntegral (2 * m + 1) : ℂ) / ((2 * m + 1).factorial : ℂ)) := by ring
    _ = _ := by
      rw [he, sinePowerIntegral_div_factorial]
      unfold oddCoefficientScale
      rw [div_pow]
      ring

/-- The fundamental odd solution is nonzero at the quarter period by the Wronskian. -/
private lemma mathieuWII_odd_cosine_half_pi_ne_zero (n : ℕ) (q : ℝ) :
    mathieuWII (mathieuA (2 * n + 1) q) q (π / 2) ≠ 0 := by
  intro h
  have H := mathieuWI_wronskian (mathieuA (2 * n + 1) q) q (π / 2)
  rw [mathieuWI_half_pi_mathieuA_odd, h, zero_mul, mul_zero, sub_self] at H
  exact zero_ne_one H

/-- The exact Fourier coefficient in terms of its scale and normalized sine moment. -/
private lemma oddCosineCoefficient_eq_scaled (n m : ℕ) {q : ℝ} {h : ℂ}
    (hQ : h = (q : ℂ) ^ (1 / 2 : ℂ)) (hSq : h ^ 2 = (q : ℂ))
    (hG : sineKernelIntegral n q h 1 ≠ 0) :
    deriv (mathieuWII (mathieuA (2 * n + 1) q) q) (π / 2) *
      mathieuFourierA (2 * n + 1) (2 * m + 1) q =
        mathieuFourierA (2 * n + 1) 1 q * oddCoefficientScale q m *
        (normalizedSineMoment n q h (2 * m + 1) /
          ((sinePowerIntegral (2 * m + 1) : ℂ) * sineKernelIntegral n q h 1)) := by
  let k := 2 * m + 1
  let W := mathieuWII (mathieuA (2 * n + 1) q) q (π / 2)
  let W' := deriv (mathieuWII (mathieuA (2 * n + 1) q) q) (π / 2)
  let A := mathieuFourierA (2 * n + 1) 1 q
  let N := normalizedSineMoment n q h k /
    ((sinePowerIntegral k : ℂ) * sineKernelIntegral n q h 1)
  have hN : normalizedSineMoment n q h k =
      N * ((sinePowerIntegral k : ℂ) * sineKernelIntegral n q h 1) := by
    have H := integral_sin_pow_pos k
    have hT : (sinePowerIntegral k : ℂ) * sineKernelIntegral n q h 1 ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr H.ne') hG
    unfold N
    exact (div_mul_cancel₀ _ hT).symm
  have hG₁ : sineKernelIntegral n q h 1 = (π / 2 : ℂ) * h * A * W :=
    sineKernelIntegral_one_eq_normalizer n hSq.symm
  have hE := integral_oddCosineKernel_fourier n m hQ
  rw [integral_bessel_sineKernel_eq_monomial, mathieuWII_pi] at hE
  change 2 * W * W' * mathieuFourierA (2 * n + 1) k q =
    (4 / π : ℂ) * (-1 : ℂ) ^ (m + 1) *
      (h ^ k / (k.factorial : ℂ) * normalizedSineMoment n q h k) at hE
  rw [hN, hG₁] at hE
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw := mathieuWII_odd_cosine_half_pi_ne_zero n q
  have hc : (4 / π : ℂ) * (-1) ^ (m + 1) *
      (h ^ k / (k.factorial : ℂ) * (N * ((sinePowerIntegral k : ℂ) * (π / 2 * h * A * W)))) =
      (2 * W) * (A * oddCoefficientScale q m * N) := by
    rw [← oddKernelPrefactor hSq m]
    change _ = (2 * W) * (A * ((-1 : ℂ) ^ (m + 1) * h ^ k / (k.factorial : ℂ) *
      (sinePowerIntegral k : ℂ) * h) * N)
    field_simp [hp]
    ring
  change W' * mathieuFourierA (2 * n + 1) k q = A * oddCoefficientScale q m * N
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hw)
  rw [← hc, ← mul_assoc, hE]

/-- The odd cosine coefficients have the DLMF reciprocal-Pochhammer asymptotic. -/
theorem exists_odd_cosine_coefficient_error (n : ℕ) {q : ℝ} (hq : q ≠ 0)
    (hA₁ : mathieuFourierA (2 * n + 1) 1 q ≠ 0) :
    ∃ ε : ℕ → ℂ, ε =O[atTop] (fun m : ℕ => (1 : ℝ) / m) ∧ ∀ m : ℕ,
      mathieuFourierA (2 * n + 1) (2 * m + 1) q = mathieuFourierA (2 * n + 1) 1 q *
        ((-1) ^ (m + 1) / (ascPochhammer ℂ (m + 1)).eval (1 / 2) ^ 2 * ((q : ℂ) / 4) ^ (m + 1) *
          (2 * (1 + ε m)) / deriv (mathieuWII (mathieuA (2 * n + 1) q) q) (π / 2)) := by
  let h := (q : ℂ) ^ (1 / 2 : ℂ)
  have hSq : h ^ 2 = (q : ℂ) := by
    dsimp only [h]
    rw [← Complex.cpow_ofNat_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
  have hh : h ≠ 0 := fun hh => (ofReal_ne_zero.mpr hq) (by rw [← hSq, hh, zero_pow (by decide)])
  have hG : sineKernelIntegral n q h 1 ≠ 0 := by
    rw [sineKernelIntegral_one_eq_normalizer n hSq.symm]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero) hh) hA₁)
      (mathieuWII_odd_cosine_half_pi_ne_zero n q)
  let W' := deriv (mathieuWII (mathieuA (2 * n + 1) q) q) (π / 2)
  let A := mathieuFourierA (2 * n + 1) 1 q
  let N (m : ℕ) := normalizedSineMoment n q h (2 * m + 1) /
    ((sinePowerIntegral (2 * m + 1) : ℂ) * sineKernelIntegral n q h 1)
  obtain ⟨C, hC, hN⟩ := norm_normalizedSineMoment_sub_limit_le n q h hG
  have htail (m : ℕ) : ‖N m - 1‖ ≤ C / ((m : ℝ) + 1) := by
    refine (hN (2 * m + 1)).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hEq (m : ℕ) := oddCosineCoefficient_eq_scaled n m rfl hSq hG
  have hW : W' ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have H := hEq m
    change W' * mathieuFourierA (2 * n + 1) (2 * m + 1) q = A * oddCoefficientScale q m * N m at H
    rw [h0, zero_mul, eq_comm] at H
    have hn : N m = 0 := (mul_eq_zero.mp H).resolve_left
      (mul_ne_zero hA₁ (oddCoefficientScale_ne_zero hq m))
    have hb := htail m
    rw [hn, zero_sub, norm_neg, norm_one, le_div_iff₀ (by positivity)] at hb
    linarith only [hm, hb]
  refine ⟨fun m => N m - 1, IsBigO.of_bound C ?_, fun m => ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div]
    exact (htail m).trans (div_le_div_of_nonneg_left hC hm' (le_add_of_nonneg_right zero_le_one))
  · rw [show 1 + (N m - 1) = N m by ring, ← mul_div_assoc]
    apply (eq_div_iff hW).2
    have H := hEq m
    change W' * mathieuFourierA (2 * n + 1) (2 * m + 1) q = A * oddCoefficientScale q m * N m at H
    rw [mul_comm _ W', H]
    unfold oddCoefficientScale halfPochhammer A
    ring

end DLMF.Mathieu.FourierTail.Odd
