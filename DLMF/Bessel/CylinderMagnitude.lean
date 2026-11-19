/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.CylinderMagnitude.Bounds
public import DLMF.Bessel.NicholsonIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DLMF.Bessel.Elementary
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ordinary-cylinder magnitudes

Nicholson's integral determines the magnitude of the ordinary cylinder functions.
The magnitude decreases with its positive argument. Multiplication by the argument
reverses this monotonicity below the half-order threshold and preserves it above
the threshold; at the two half-orders this product is constant.
-/

public noncomputable section
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real Asymptotics
namespace DLMF.Bessel

/-- The change of variables `u = x sinh t` in the real Nicholson kernel. -/
theorem integrableOn_and_integral_nicholson_rescaled (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (besselK 0 ((2 * u : ℝ) : ℂ)).re *
      (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x))))
        (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, (besselK 0 ((2 * u : ℝ) : ℂ)).re *
      (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x)))) =
    x * ∫ t : ℝ in Ioi 0,
      (besselK 0 ((2 * x * Real.sinh t : ℝ) : ℂ)).re * Real.cosh (2 * ν * t) := by
  let f : ℝ → ℝ := fun t => x * Real.sinh t
  let G : ℝ → ℝ := fun u => (besselK 0 ((2 * u : ℝ) : ℂ)).re *
    (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x)))
  let R : ℝ → ℝ := fun t =>
    (besselK 0 ((2 * x * Real.sinh t : ℝ) : ℂ)).re * Real.cosh (2 * ν * t)
  have hder (t : ℝ) : HasDerivAt f (x * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul x
  have hinj : InjOn f (Ioi 0) := by
    intro t _ u _ h
    exact Real.sinh_injective (mul_left_cancel₀ hx.ne' h)
  have himage : f '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos hx (Real.sinh_pos_iff.mpr ht)
    · intro hu
      refine ⟨Real.arsinh (u / x), Real.arsinh_pos_iff.mpr (div_pos hu hx), ?_⟩
      dsimp only [f]
      rw [Real.sinh_arsinh, mul_div_cancel₀ _ hx.ne']
  have hpoint (t : ℝ) : |x * Real.cosh t| • G (f t) = x * R t := by
    dsimp only [G, f, R]
    rw [mul_div_cancel_left₀ _ hx.ne', Real.arsinh_sinh,
      abs_of_pos (mul_pos hx (Real.cosh_pos t)), smul_eq_mul]
    field_simp
  have hreal (t : ℝ) :
      (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re = R t := by
    have ha : 2 * (x : ℂ) * Real.sinh t = ((2 * x * Real.sinh t : ℝ) : ℂ) := by
      push_cast
      ring
    have hc : cosh (2 * (ν : ℂ) * (t : ℂ)) = (Real.cosh (2 * ν * t) : ℂ) := by
      rw [show 2 * (ν : ℂ) * (t : ℂ) = ((2 * ν * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cosh]
    rw [ha, hc, mul_re]
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, R]
  have hRi : IntegrableOn R (Ioi 0) := by
    have h := (integrableOn_nicholson (ν := (ν : ℂ)) (z := (x : ℂ))
      (by simpa using hx)).re
    exact h.congr (Eventually.of_forall hreal)
  have hi : IntegrableOn (fun t => |x * Real.cosh t| • G (f t)) (Ioi 0) := by
    exact (hRi.const_mul x).congr (Eventually.of_forall fun t => (hpoint t).symm)
  have hswap := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hder t).hasDerivWithinAt) hinj G
  rw [himage] at hswap
  constructor
  · rw [← himage]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (hder t).hasDerivWithinAt) hinj G).mpr hi
  · simpa only [hpoint, MeasureTheory.integral_const_mul] using hswap

/-- The squared magnitude times the argument is a fixed Macdonald integral. -/
theorem mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral (ν : ℝ)
    {x : ℝ} (hx : 0 < x) :
    x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re =
      (8 / Real.pi ^ 2) * ∫ u : ℝ in Ioi 0, (besselK 0 ((2 * u : ℝ) : ℂ)).re *
        (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x))) := by
  have hpoint (t : ℝ) :
      (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re =
        (besselK 0 ((2 * x * Real.sinh t : ℝ) : ℂ)).re * Real.cosh (2 * ν * t) := by
    have ha : 2 * (x : ℂ) * Real.sinh t = ((2 * x * Real.sinh t : ℝ) : ℂ) := by
      push_cast
      ring
    have hc : cosh (2 * (ν : ℂ) * (t : ℂ)) = (Real.cosh (2 * ν * t) : ℂ) := by
      rw [show 2 * (ν : ℂ) * (t : ℂ) = ((2 * ν * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cosh]
    rw [ha, hc, mul_re]
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
  have h := congrArg Complex.re
    (nicholson_integral_of_re_pos (ν := (ν : ℂ)) (z := (x : ℂ)) (by simpa using hx))
  have hc : (8 / (Real.pi : ℂ) ^ 2) = ((8 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, mul_re] at h
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero] at h
  have hre : (∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) *
      cosh (2 * (ν : ℂ) * t)).re = ∫ t : ℝ in Ioi 0,
      (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re :=
    (integral_re (integrableOn_nicholson (ν := (ν : ℂ))
      (z := (x : ℂ)) (by simpa using hx))).symm
  rw [hre] at h
  simp_rw [hpoint] at h
  rw [h, (integrableOn_and_integral_nicholson_rescaled ν hx).2]
  ring


/-- The squared ordinary-cylinder magnitude strictly decreases with positive
argument for every real order. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictAntiOn_besselJ_sq_add_besselY_sq (ν : ℝ) :
    StrictAntiOn (fun x : ℝ => (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  let R : ℝ → ℝ → ℝ := fun x t =>
    (besselK 0 ((2 * x * Real.sinh t : ℝ) : ℂ)).re * Real.cosh (2 * ν * t)
  have hpoint (x t : ℝ) :
      (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re = R x t := by
    have ha : 2 * (x : ℂ) * Real.sinh t = ((2 * x * Real.sinh t : ℝ) : ℂ) := by
      push_cast
      ring
    have hc : cosh (2 * (ν : ℂ) * (t : ℂ)) = (Real.cosh (2 * ν * t) : ℂ) := by
      rw [show 2 * (ν : ℂ) * (t : ℂ) = ((2 * ν * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cosh]
    rw [ha, hc, mul_re]
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, R]
  have hint (x : ℝ) (hx : 0 < x) : IntegrableOn (R x) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ =>
        (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re) (Ioi 0) :=
      (integrableOn_nicholson (ν := (ν : ℂ)) (z := (x : ℂ)) (by simpa using hx)).re
    exact h.congr (Eventually.of_forall fun t => hpoint x t)
  have hformula (x : ℝ) (hx : 0 < x) :
      (besselJ ν x ^ 2 + besselY ν x ^ 2).re =
        (8 / Real.pi ^ 2) * ∫ t : ℝ in Ioi 0, R x t := by
    have h := congrArg Complex.re
      (nicholson_integral_of_re_pos (ν := (ν : ℂ)) (z := (x : ℂ)) (by simpa using hx))
    have hc : (8 / (Real.pi : ℂ) ^ 2) = ((8 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, mul_re] at h
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    have hre : (∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) *
        cosh (2 * (ν : ℂ) * t)).re = ∫ t : ℝ in Ioi 0,
        (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * (ν : ℂ) * t)).re :=
      (integral_re (integrableOn_nicholson (ν := (ν : ℂ))
        (z := (x : ℂ)) (by simpa using hx))).symm
    rw [hre] at h
    simpa only [hpoint] using h
  intro x hx y hy hxy
  have hlt (t : ℝ) (ht : 0 < t) : R y t < R x t := by
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have harg : 2 * x * Real.sinh t < 2 * y * Real.sinh t :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy two_pos) hs
    have hk := (Real.strictAntiOn_re_besselK 0)
      (mul_pos (mul_pos two_pos hx) hs) (mul_pos (mul_pos two_pos hy) hs) harg
    exact mul_lt_mul_of_pos_right hk (Real.cosh_pos _)
  have hpos : 0 < ∫ t : ℝ in Ioi 0, R x t - R y t := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => R x t - R y t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (sub_pos.mpr (hlt t ht)).le
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg ((hint x hx).sub (hint y hy))).mpr
    have hs : Ioi (0 : ℝ) ⊆ Function.support (fun t => R x t - R y t) := by
      intro t ht
      exact (sub_pos.mpr (hlt t ht)).ne'
    have hp : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by simp
    exact hp.trans_le (measure_mono hs)
  rw [integral_sub (hint x hx) (hint y hy)] at hpos
  dsimp only
  rw [hformula y hy, hformula x hx]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hpos) (by positivity)

/-- Multiplication by the argument reverses the magnitude monotonicity when the
order has modulus below `1/2`. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictMonoOn_mul_besselJ_sq_add_besselY_sq {ν : ℝ} (hν : |ν| < 1 / 2) :
    StrictMonoOn (fun x : ℝ => x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  let G : ℝ → ℝ → ℝ := fun x u => (besselK 0 ((2 * u : ℝ) : ℂ)).re *
    (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x)))
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (G x) (Ioi 0) :=
    (integrableOn_and_integral_nicholson_rescaled ν hx).1
  have ha : |2 * ν| < 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
  intro x hx y hy hxy
  have hlt (u : ℝ) (hu : 0 < u) : G x u < G y u := by
    have harg : Real.arsinh (u / y) < Real.arsinh (u / x) :=
      Real.arsinh_strictMono ((div_lt_div_iff₀ hy hx).mpr (mul_lt_mul_of_pos_left hxy hu))
    have hr := (_root_.Real.strictAntiOn_cosh_mul_div_cosh ha)
      (Real.arsinh_pos_iff.mpr (div_pos hu hy)).le
      (Real.arsinh_pos_iff.mpr (div_pos hu hx)).le harg
    obtain ⟨r, hrpos, hrval⟩ := besselK_ofReal_pos 0 (mul_pos two_pos hu)
    simp only [ofReal_zero] at hrval
    have hk : 0 < (besselK 0 ((2 * u : ℝ) : ℂ)).re := by
      rw [hrval, ofReal_re]
      exact hrpos
    exact mul_lt_mul_of_pos_left hr hk
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun u => G y u - G x u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (sub_pos.mpr (hlt u hu)).le
  have hpos : 0 < ∫ u : ℝ in Ioi 0, G y u - G x u := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg ((hi y hy).sub (hi x hx))).mpr
    have hs : Ioi (0 : ℝ) ⊆ Function.support (fun u => G y u - G x u) := by
      intro u hu
      exact (sub_pos.mpr (hlt u hu)).ne'
    have hp : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by simp
    exact hp.trans_le (measure_mono hs)
  rw [integral_sub (hi y hy) (hi x hx)] at hpos
  dsimp only
  rw [mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ν hx,
    mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ν hy]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hpos) (by positivity)

/-- The argument times the squared magnitude decreases when the order has modulus
above `1/2`. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictAntiOn_mul_besselJ_sq_add_besselY_sq {ν : ℝ} (hν : 1 / 2 < |ν|) :
    StrictAntiOn (fun x : ℝ => x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  let G : ℝ → ℝ → ℝ := fun x u => (besselK 0 ((2 * u : ℝ) : ℂ)).re *
    (Real.cosh (2 * ν * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x)))
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (G x) (Ioi 0) :=
    (integrableOn_and_integral_nicholson_rescaled ν hx).1
  have ha : 1 < |2 * ν| := by rw [abs_mul, abs_of_pos two_pos]; linarith
  intro x hx y hy hxy
  have hlt (u : ℝ) (hu : 0 < u) : G y u < G x u := by
    have harg : Real.arsinh (u / y) < Real.arsinh (u / x) :=
      Real.arsinh_strictMono ((div_lt_div_iff₀ hy hx).mpr (mul_lt_mul_of_pos_left hxy hu))
    have hr := (_root_.Real.strictMonoOn_cosh_mul_div_cosh ha)
      (Real.arsinh_pos_iff.mpr (div_pos hu hy)).le
      (Real.arsinh_pos_iff.mpr (div_pos hu hx)).le harg
    obtain ⟨r, hrpos, hrval⟩ := besselK_ofReal_pos 0 (mul_pos two_pos hu)
    simp only [ofReal_zero] at hrval
    have hk : 0 < (besselK 0 ((2 * u : ℝ) : ℂ)).re := by
      rw [hrval, ofReal_re]
      exact hrpos
    exact mul_lt_mul_of_pos_left hr hk
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun u => G x u - G y u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (sub_pos.mpr (hlt u hu)).le
  have hpos : 0 < ∫ u : ℝ in Ioi 0, G x u - G y u := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg ((hi x hx).sub (hi y hy))).mpr
    have hs : Ioi (0 : ℝ) ⊆ Function.support (fun u => G x u - G y u) := by
      intro u hu
      exact (sub_pos.mpr (hlt u hu)).ne'
    have hp : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by simp
    exact hp.trans_le (measure_mono hs)
  rw [integral_sub (hi x hx) (hi y hy)] at hpos
  dsimp only
  rw [mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ν hx,
    mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ν hy]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hpos) (by positivity)

/-- At the two half-orders the argument times the squared magnitude is constant.
Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.mul_besselJ_sq_add_besselY_sq_of_abs_eq_half {ν x : ℝ}
    (hν : |ν| = 1 / 2) (hx : 0 < x) :
    x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re = 2 / Real.pi := by
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  have hpow : ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
      2 / (π * (x : ℂ)) := by
    rw [← cpow_mul_nat]
    norm_num
  have heq : besselJ ν x ^ 2 + besselY ν x ^ 2 = 2 / (π * (x : ℂ)) := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hν with hν' | hν'
    · rw [hν']
      norm_num only [ofReal_div, ofReal_one, ofReal_ofNat]
      rw [besselJ_half _ hslit, besselY_half hslit]
      calc
        _ = ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) *
            (Complex.sin x ^ 2 + Complex.cos x ^ 2) := by ring
        _ = _ := by rw [Complex.sin_sq_add_cos_sq, mul_one, hpow]
    · rw [hν']
      norm_num only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
      rw [besselJ_neg_half _ hslit, besselY_neg_half hslit]
      calc
        _ = ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) *
            (Complex.sin x ^ 2 + Complex.cos x ^ 2) := by ring
        _ = _ := by rw [Complex.sin_sq_add_cos_sq, mul_one, hpow]
  rw [heq]
  have hreal : (2 / ((π : ℂ) * x)).re = 2 / (Real.pi * x) := by norm_cast
  rw [hreal]
  field_simp

end DLMF.Bessel
