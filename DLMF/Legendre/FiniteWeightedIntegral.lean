/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Functions
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.Basic.CutPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# A finite weighted integral for the Legendre Q function

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 4,
equations (4.74)–(4.75), gives this integral for every real degree greater than -1.
It uses the standard principal Legendre Q normalization on the real ray `x>1`.
Euler's integral (DLMF 15.6.1), the double-denominator quadratic transformation
(DLMF 15.8.13), and Mathlib's Gamma duplication formula identify the normalization.
Positive real powers keep both endpoint totalizations in the affine substitution.
-/

public noncomputable section

open Complex MeasureTheory DLMF.Hypergeometric

namespace DLMF.Legendre

/-- The Gamma prefactor of the double-denominator representation, by Legendre's duplication
formula. -/
private theorem Gamma_normalization {ν : ℝ} (hν : -1 < ν) :
    (2 : ℂ) ^ (ν : ℂ) * Gamma ((ν : ℂ) + 1) ^ 2 / Gamma (2 * (ν : ℂ) + 2) =
      (Real.sqrt Real.pi : ℂ) * Gamma ((ν : ℂ) + 1) * 2 ^ (-((ν : ℂ) + 1)) /
        Gamma ((ν : ℂ) + 3 / 2) := by
  have hB : Gamma ((ν : ℂ) + 3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hC : Gamma (2 * (ν : ℂ) + 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hd := Gamma_mul_Gamma_add_half ((ν : ℂ) + 1)
  rw [show ((ν : ℂ) + 1) + 1 / 2 = ν + 3 / 2 by ring,
    show 2 * ((ν : ℂ) + 1) = 2 * ν + 2 by ring,
    show 1 - (2 * (ν : ℂ) + 2) = -(2 * ν + 1) by ring] at hd
  have ht : (2 : ℂ) ^ (ν : ℂ) * 2 ^ (-(2 * (ν : ℂ) + 1)) = 2 ^ (-((ν : ℂ) + 1)) := by
    rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    ring
  have hratio : Gamma ((ν : ℂ) + 1) * Gamma ((ν : ℂ) + 3 / 2) /
      Gamma (2 * (ν : ℂ) + 2) = 2 ^ (-(2 * (ν : ℂ) + 1)) * (Real.sqrt Real.pi : ℂ) := by
    apply (div_eq_iff hC).mpr
    linear_combination hd
  generalize Gamma ((ν : ℂ) + 1) = A at hratio ⊢
  generalize Gamma ((ν : ℂ) + 3 / 2) = B at hB hratio ⊢
  generalize Gamma (2 * (ν : ℂ) + 2) = C at hC hratio ⊢
  calc
    _ = (2 ^ (ν : ℂ) * A / B) *
        (A * B / C) := by
      field_simp [hB, hC]
    _ = _ := by
      rw [hratio]
      calc
        _ = (2 ^ (ν : ℂ) * 2 ^ (-(2 * (ν : ℂ) + 1))) *
            (Real.sqrt Real.pi : ℂ) * A / B := by ring
        _ = _ := by rw [ht]; ring

/-- `Q_ν(x)` through the double-denominator quadratic transformation (DLMF 15.8.13). -/
private theorem legendreQ_eq_double_representation {ν x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    legendreQ ν x = (2 : ℂ) ^ (ν : ℂ) * Gamma ((ν : ℂ) + 1) ^ 2 /
      Gamma (2 * (ν : ℂ) + 2) * ((x : ℂ) + 1) ^ (-((ν : ℂ) + 1)) *
        ₂F₁ ((ν : ℂ) + 1) ((ν : ℂ) + 1) (2 * (ν : ℂ) + 2) (2 / ((x : ℂ) + 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hxC1 : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hx1.ne'
  have hc : ∀ k : ℕ, 2 * ((ν : ℂ) + 1) ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have ht : ∀ k : ℕ, ((ν : ℂ) + 1) + 1 / 2 ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hct : ∀ k : ℕ, (ν : ℂ) + 3 / 2 ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hΓ : Gamma ((ν : ℂ) + 3 / 2) ≠ 0 := Gamma_ne_zero hct
  have hz : ‖(2 : ℂ) / ((x : ℂ) + 1)‖ < 1 := by
    have he : (2 : ℂ) / ((x : ℂ) + 1) = ((2 / (x + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / (x + 1))]
    exact (div_lt_one hx1).mpr (by linarith)
  have hn : ‖(1 : ℂ) / (x : ℂ) ^ 2‖ < 1 := by
    have he : (1 : ℂ) / (x : ℂ) ^ 2 = ((1 / x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / x ^ 2)]
    exact (div_lt_one (sq_pos_of_pos hx0)).mpr (by nlinarith)
  have harg : (((2 : ℂ) / ((x : ℂ) + 1)) /
      (2 - 2 / ((x : ℂ) + 1))) ^ 2 = 1 / (x : ℂ) ^ 2 := by
    field_simp [hxC, hxC1]
    ring
  have hbase : (1 : ℂ) - (2 / ((x : ℂ) + 1)) / 2 = (x : ℂ) / ((x : ℂ) + 1) := by
    field_simp [hxC1]
    ring
  have hq := quadratic_double_denominator (a := (ν : ℂ) + 1) (b := (ν : ℂ) + 1) hc ht hz
  rw [show 2 * ((ν : ℂ) + 1) = 2 * ν + 2 by ring,
    show ((ν : ℂ) + 1) + 1 / 2 = ν + 3 / 2 by ring,
    show (((ν : ℂ) + 1) + 1) / 2 = (ν + 2) / 2 by ring, harg, hbase] at hq
  have hF : ₂F₁ (((ν : ℂ) + 1) / 2) (((ν : ℂ) + 2) / 2) (ν + 3 / 2)
      (1 / (x : ℂ) ^ 2) = Gamma ((ν : ℂ) + 3 / 2) *
        regularizedGaussHypergeometric (((ν : ℂ) + 2) / 2) (((ν : ℂ) + 1) / 2)
          (ν + 3 / 2) (1 / (x : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hct hn,
      regularizedGaussHypergeometric_symm (((ν : ℂ) + 1) / 2) (((ν : ℂ) + 2) / 2)
        (ν + 3 / 2) (mem_cutPlane_of_norm_lt_one hn)]
  have hp : ((x : ℂ) + 1) ^ (-((ν : ℂ) + 1)) *
      ((x : ℂ) / ((x : ℂ) + 1)) ^ (-((ν : ℂ) + 1)) =
        (x : ℂ) ^ (-((ν : ℂ) + 1)) := by
    have h := mul_cpow_ofReal_nonneg (a := x + 1) (b := x / (x + 1)) hx1.le
      (div_nonneg hx0.le hx1.le) (-((ν : ℂ) + 1))
    simp only [ofReal_add, ofReal_one, ofReal_div] at h
    rw [← h]
    congr 1
    field_simp [hxC1]
  have hr (A X Y G : ℂ) (hG : G ≠ 0) : A * (X * Y) = (A / G) * X * (G * Y) := by
    field_simp [hG]
  calc
    legendreQ ν x =
        ((Real.sqrt Real.pi : ℂ) * Gamma ((ν : ℂ) + 1) * 2 ^ (-((ν : ℂ) + 1)) /
          Gamma ((ν : ℂ) + 3 / 2)) * (x : ℂ) ^ (-((ν : ℂ) + 1)) *
            (Gamma ((ν : ℂ) + 3 / 2) * regularizedGaussHypergeometric
              (((ν : ℂ) + 2) / 2) (((ν : ℂ) + 1) / 2) (ν + 3 / 2) (1 / (x : ℂ) ^ 2)) := by
      unfold legendreQ
      exact hr _ _ _ _ hΓ
    _ = (2 : ℂ) ^ (ν : ℂ) * Gamma ((ν : ℂ) + 1) ^ 2 / Gamma (2 * (ν : ℂ) + 2) *
        ((x : ℂ) + 1) ^ (-((ν : ℂ) + 1)) *
          ₂F₁ ((ν : ℂ) + 1) ((ν : ℂ) + 1) (2 * (ν : ℂ) + 2) (2 / ((x : ℂ) + 1)) := by
      rw [hq, hF, Gamma_normalization hν]
      rw [← hp]
      ring

/-- The weight of the finite integral after the affine substitution `t = 2u - 1`. -/
private theorem weight_substitution {ν x : ℝ} (hx : 1 < x) (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    (1 - (2 * u - 1) ^ 2) ^ ν * (x - (2 * u - 1)) ^ (-ν - 1) =
      (4 ^ ν * (x + 1) ^ (-ν - 1)) *
        (u ^ ν * (1 - u) ^ ν * (1 - (2 / (x + 1)) * u) ^ (-ν - 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hz0 : 0 < 2 / (x + 1) := by positivity
  have hz1 : 2 / (x + 1) < 1 := (div_lt_one hx1).mpr (by linarith)
  have hfac : 0 < 1 - (2 / (x + 1)) * u := by
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hz0.le]
  have hw : 1 - (2 * u - 1) ^ 2 = 4 * u * (1 - u) := by ring
  have hd : x - (2 * u - 1) = (x + 1) * (1 - (2 / (x + 1)) * u) := by
    field_simp [hx1.ne']
    ring
  rw [hw, hd,
    Real.mul_rpow (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hu.1,
    Real.mul_rpow hx1.le hfac.le]
  ring

/-- The power-of-two normalization `2^(-ν-1) · 2 · 4^ν = 2^ν`. -/
private theorem weight_normalization (ν : ℝ) : (2 : ℝ) ^ (-ν - 1) * 2 * 4 ^ ν = 2 ^ ν := by
  have h4 : (4 : ℝ) ^ ν = 2 ^ (2 * ν) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  calc
    _ = (2 : ℝ) ^ (-ν - 1) * 2 ^ (1 : ℝ) * 2 ^ (2 * ν) := by rw [h4, Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- Pulling back along `t = 2u - 1`: if `f (2u - 1) = C g(u)` on `[0, 1]` and `g` is
interval integrable on `[0, 1]`, then `f` is interval integrable on `[-1, 1]` and
`∫_{-1}^1 f = 2 C ∫_0^1 g`. -/
theorem intervalIntegrable_and_integral_eq_of_affine_pullback {f g : ℝ → ℂ} {C : ℂ}
    (hg : IntervalIntegrable g volume 0 1)
    (hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1, f (2 * u - 1) = C * g u) :
    IntervalIntegrable f volume (-1) 1 ∧
      (∫ t in (-1 : ℝ)..1, f t) = 2 * C * ∫ u in (0 : ℝ)..1, g u := by
  have hcomp : IntervalIntegrable (fun u : ℝ => f (2 * u - 1)) volume 0 1 := by
    apply (hg.const_mul C).congr
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact (hpoint u ⟨hu.1.le, hu.2⟩).symm
  have hshift := (hcomp.comp_add_right (1 / 2)).comp_mul_left (c := 1 / 2)
  have hf : IntervalIntegrable f volume (-1) 1 := by
    convert hshift using 1
    · funext t
      congr 1
      ring
    · norm_num
    · norm_num
  refine ⟨hf, ?_⟩
  have hchange := intervalIntegral.smul_integral_comp_mul_sub f (a := 0) (b := 1)
    (2 : ℝ) (1 : ℝ)
  norm_num only [mul_zero, mul_one, zero_sub, Complex.real_smul, Complex.ofReal_ofNat] at hchange
  have he : (∫ u in (0 : ℝ)..1, f (2 * u - 1)) = C * ∫ u in (0 : ℝ)..1, g u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    exact hpoint u (by simpa only [Set.uIcc_of_le zero_le_one] using hu)
  rw [← hchange, he]
  ring

/-- Absolute convergence and evaluation of the weighted finite integral for `Q_ν`.
Duverney (4.74)–(4.75). -/
theorem legendreQ_eq_finite_weighted_integral {ν x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ ν * (x - t) ^ (-ν - 1))
      volume (-1) 1 ∧
      legendreQ ν x = (((2 : ℝ) ^ (-ν - 1) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2) ^ ν * (x - t) ^ (-ν - 1) : ℝ) := by
  let a : ℂ := (ν : ℂ) + 1
  let z : ℂ := 2 / ((x : ℂ) + 1)
  let g : ℝ → ℂ := eulerKernel a a (2 * a) z
  let f : ℝ → ℂ := fun t => (((1 - t ^ 2) ^ ν * (x - t) ^ (-ν - 1) : ℝ) : ℂ)
  let C : ℂ := ((4 ^ ν * (x + 1) ^ (-ν - 1) : ℝ) : ℂ)
  have hx1 : 0 < x + 1 := by linarith
  have hz0 : 0 < 2 / (x + 1) := by positivity
  have hz1 : 2 / (x + 1) < 1 := (div_lt_one hx1).mpr (by linarith)
  have hz : ‖z‖ < 1 := by
    have he : z = ((2 / (x + 1) : ℝ) : ℂ) := by dsimp only [z]; push_cast; rfl
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    exact hz1
  have hb : 0 < a.re := by dsimp only [a]; simp; linarith
  have hcb : 0 < (2 * a - a).re := by rw [show 2 * a - a = a by ring]; exact hb
  have hkernel (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : g u =
      ((u ^ ν * (1 - u) ^ ν * (1 - (2 / (x + 1)) * u) ^ (-ν - 1) : ℝ) : ℂ) := by
    have hfac : 0 < 1 - (2 / (x + 1)) * u := by
      nlinarith [mul_le_mul_of_nonneg_left hu.2 hz0.le]
    dsimp only [g, eulerKernel, a, z]
    rw [show (ν : ℂ) + 1 - 1 = ν by ring,
      show 2 * ((ν : ℂ) + 1) - ((ν : ℂ) + 1) - 1 = ν by ring,
      show -((ν : ℂ) + 1) = ((-ν - 1 : ℝ) : ℂ) by push_cast; ring,
      show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (2 / ((x : ℂ) + 1)) * u =
        ((1 - (2 / (x + 1)) * u : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow hu.1 ν, ← ofReal_cpow (sub_nonneg.mpr hu.2) ν,
      ← ofReal_cpow hfac.le (-ν - 1)]
    simp only [ofReal_mul]
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : f (2 * u - 1) = C * g u := by
    rw [hkernel u hu]
    simpa only [f, C, ofReal_mul] using congrArg Complex.ofReal
      (weight_substitution hx u hu)
  have hg : IntervalIntegrable g volume 0 1 :=
    intervalIntegrable_eulerKernel hb hcb (mem_cutPlane_of_norm_lt_one hz)
  obtain ⟨hf, hI⟩ := intervalIntegrable_and_integral_eq_of_affine_pullback hg hpoint
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [Function.comp_def, f, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrableOn_comp hf.1
  · simpa only [Function.comp_def, f, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrableOn_comp hf.2
  · have hEuler : ₂F₁ a a (2 * a) z = Gamma (2 * a) / (Gamma a * Gamma a) *
        ∫ u in (0 : ℝ)..1, g u := by
      simpa only [g, eulerKernel, show 2 * a - a = a by ring] using
        ordinaryHypergeometric_eq_integral (a := a) (b := a) (c := 2 * a) (z := z) hb hcb hz
    have hΓa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos hb
    have hΓ2a : Gamma (2 * a) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hb)
    have hrearr (G I A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (he : G = A / B * I) :
        I = B / A * G := by
      rw [he]
      field_simp [hA, hB]
    have hEval : (∫ u in (0 : ℝ)..1, g u) =
        Gamma ((ν : ℂ) + 1) ^ 2 / Gamma (2 * (ν : ℂ) + 2) *
          ₂F₁ ((ν : ℂ) + 1) ((ν : ℂ) + 1) (2 * (ν : ℂ) + 2) (2 / ((x : ℂ) + 1)) := by
      have he := hrearr _ _ _ _ hΓ2a (mul_ne_zero hΓa hΓa) hEuler
      dsimp only [a, z] at he
      rw [show 2 * ((ν : ℂ) + 1) = 2 * ν + 2 by ring] at he
      simpa only [pow_two] using he
    have hscale : (((2 : ℝ) ^ (-ν - 1) : ℝ) : ℂ) * 2 * ((4 ^ ν : ℝ) : ℂ) =
        ((2 ^ ν : ℝ) : ℂ) := by
      have he := congrArg Complex.ofReal (weight_normalization ν)
      simpa only [ofReal_mul, ofReal_ofNat] using he
    have hp2 : (2 : ℂ) ^ (ν : ℂ) = ((2 ^ ν : ℝ) : ℂ) := by
      simpa only [ofReal_ofNat] using (ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) ν).symm
    have hpx : ((x : ℂ) + 1) ^ (-((ν : ℂ) + 1)) =
        (((x + 1) ^ (-ν - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow hx1.le]
      push_cast
      congr 1
      ring
    rw [← intervalIntegral.integral_ofReal, hI, hEval, legendreQ_eq_double_representation hν hx,
      hp2, hpx, ← hscale]
    simp only [C, ofReal_mul]
    ring

end DLMF.Legendre
