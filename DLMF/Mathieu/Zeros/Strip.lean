module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Basic.Eigenfunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exclusion of off-axis Mathieu zeros in the central strip

The imaginary part of the Lagrange identity along the segment from zero to a proposed zero
has a definite sign. The weight `z.re * z.im` gives the same sign in all four quadrants.
-/

noncomputable section

open Complex Set
open scoped Real ComplexConjugate

namespace DLMF.Mathieu

/-- Positivity of the real coordinate times the sine along a ray in the strip. -/
private theorem re_mul_sin_ray_pos {x t : ℝ} (hx : x ≠ 0) (hπ : |x| < π / 2)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < x * Real.sin (2 * t * x) := by
  have ht₀ := ht.1
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hh : -π < 2 * t * x := by
      have hx' := (abs_lt.mp hπ).1
      nlinarith [mul_pos (sub_pos.mpr ht.2) (neg_pos.mpr hx)]
    have hx'' : 2 * t * x < 0 := mul_neg_of_pos_of_neg (by positivity) hx
    exact mul_pos_of_neg_of_neg hx (Real.sin_neg_of_neg_of_neg_pi_lt hx'' hh)
  · have hh : 2 * t * x < π := by
      have hx' := (abs_lt.mp hπ).2
      nlinarith [mul_pos (sub_pos.mpr ht.2) hx]
    exact mul_pos hx (Real.sin_pos_of_pos_of_lt_pi (by positivity) hh)

/-- Positivity of the imaginary coordinate times the hyperbolic sine along a ray. -/
private theorem im_mul_sinh_ray_pos {y t : ℝ} (hy : y ≠ 0) (ht : 0 < t) :
    0 < y * Real.sinh (2 * t * y) := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact mul_pos_of_neg_of_neg hy
      (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hy))
  · exact mul_pos hy (Real.sinh_pos_iff.mpr (by positivity))

/-- Imaginary part of the cosine of twice a point on the ray. -/
private theorem im_cos_ray (z : ℂ) (t : ℝ) :
    (Complex.cos (2 * ((t : ℂ) * z))).im =
      -(Real.sin (2 * t * z.re) * Real.sinh (2 * t * z.im)) := by
  have hre : (2 * ((t : ℂ) * z)).re = 2 * t * z.re := by
    simp [mul_re]
    ring
  have him : (2 * ((t : ℂ) * z)).im = 2 * t * z.im := by
    simp [mul_im]
    ring
  rw [Complex.cos_eq, hre, him]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul, sub_im, ofReal_im, mul_im, I_re, I_im,
    ofReal_re, mul_one, mul_zero, add_zero, zero_sub]

/-- Negativity of the weighted imaginary part of the Mathieu potential. -/
private theorem weighted_im_mathieuPotential_neg {a q t : ℝ} (hq : 0 < q)
    {z : ℂ} (hx : z.re ≠ 0) (hy : z.im ≠ 0) (hz : |z.re| < π / 2)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    z.re * z.im * ((2 * (q : ℂ) * Complex.cos (2 * ((t : ℂ) * z)) - a).im) < 0 := by
  have h₁ := re_mul_sin_ray_pos hx hz ht
  have h₂ := im_mul_sinh_ray_pos hy ht.1
  have he : z.re * z.im * (2 * (q : ℂ) * Complex.cos (2 * ((t : ℂ) * z)) - a).im =
      -(2 * q * ((z.re * Real.sin (2 * t * z.re)) * (z.im * Real.sinh (2 * t * z.im)))) := by
    rw [show (2 : ℂ) * q = ((2 * q : ℝ) : ℂ) by push_cast; rfl,
      sub_im, ofReal_im, sub_zero, mul_im, im_cos_ray, ofReal_re, ofReal_im, zero_mul, add_zero]
    ring
  rw [he]
  exact neg_lt_zero.mpr (mul_pos (by positivity) (mul_pos h₁ h₂))

/-- Negativity of the weighted imaginary part of the inverse square. -/
private theorem weighted_im_inv_sq_neg {z : ℂ} (hx : z.re ≠ 0) (hy : z.im ≠ 0) :
    z.re * z.im * ((z ^ 2)⁻¹).im < 0 := by
  have hz : z ≠ 0 := fun h => hx (by simp [h])
  rw [Complex.inv_im]
  have hI : (z ^ 2).im = 2 * z.re * z.im := by rw [pow_two, mul_im]; ring
  rw [hI, ← mul_div_assoc]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (pow_ne_zero 2 hz))
  nlinarith [sq_pos_of_ne_zero (mul_ne_zero hx hy)]

/-- Differentiate the Mathieu solution and its ray derivative along the ray. -/
private theorem hasDerivAt_mathieuRay {a q : ℝ} {w : ℂ → ℂ}
    (hw : IsMathieuSolution a q w) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => w ((s : ℂ) * z)) (z * deriv w ((t : ℂ) * z)) t ∧
      HasDerivAt (fun s : ℝ => z * deriv w ((s : ℂ) * z))
        (z ^ 2 * (2 * (q : ℂ) * Complex.cos (2 * ((t : ℂ) * z)) - a) * w ((t : ℂ) * z)) t := by
  have ht := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have ht' : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by simpa using ht
  refine ⟨((hw.differentiable _).hasDerivAt.comp t ht').congr_deriv (by ring), ?_⟩
  exact (((hw.hasDerivAt_deriv _).comp t ht').const_mul z).congr_deriv (by ring)

/-- Weighted imaginary flux of a Mathieu solution along the segment from zero to z. -/
private def mathieuRayFlux (w : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  z.re * z.im * (((z ^ 2)⁻¹) * conj (w ((t : ℂ) * z)) * (z * deriv w ((t : ℂ) * z))).im

/-- Differentiate the ray flux using the Mathieu differential equation. -/
private theorem hasDerivAt_mathieuRayFlux {a q : ℝ} {w : ℂ → ℂ}
    (hw : IsMathieuSolution a q w) {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (mathieuRayFlux w z)
      ((z.re * z.im * ((z ^ 2)⁻¹).im) * normSq (z * deriv w ((t : ℂ) * z)) +
        (z.re * z.im * (2 * (q : ℂ) * Complex.cos (2 * ((t : ℂ) * z)) - a).im) *
          normSq (w ((t : ℂ) * z))) t := by
  let f (s : ℝ) := w ((s : ℂ) * z)
  let g (s : ℝ) := z * deriv w ((s : ℂ) * z)
  let V := 2 * (q : ℂ) * Complex.cos (2 * ((t : ℂ) * z)) - a
  obtain ⟨hf, hg⟩ := hasDerivAt_mathieuRay hw z t
  have hf' : HasDerivAt (fun s => conj (f s)) (conj (g t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    ((hf'.const_mul (z ^ 2)⁻¹).mul hg)
  refine (H.const_mul (z.re * z.im)).congr_deriv ?_
  change z.re * z.im * (((z ^ 2)⁻¹ * conj (g t)) * g t +
    ((z ^ 2)⁻¹ * conj (f t)) * (z ^ 2 * V * f t)).im =
      z.re * z.im * ((z ^ 2)⁻¹).im * normSq (g t) +
        z.re * z.im * V.im * normSq (f t)
  have he : (z ^ 2)⁻¹ * (z ^ 2) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hz)
  rw [show ((z ^ 2)⁻¹ * conj (f t)) * (z ^ 2 * V * f t) =
      ((z ^ 2)⁻¹ * z ^ 2) * V * (f t * conj (f t)) by ring, he, one_mul,
    mul_assoc ((z ^ 2)⁻¹), mul_comm (conj (g t)), Complex.mul_conj, Complex.mul_conj,
    add_im]
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  ring

/-- A Mathieu solution with the prescribed initial data cannot vanish off the axes in the strip.
-/
private theorem mathieu_ne_zero_off_axes {a q : ℝ} (hq : 0 < q) {w : ℂ → ℂ}
    (hw : IsMathieuSolution a q w) (hwn : w ≠ 0) (h₀ : w 0 = 0 ∨ deriv w 0 = 0)
    {z : ℂ} (hz : |z.re| < π / 2) (hx : z.re ≠ 0) (hy : z.im ≠ 0) :
    w z ≠ 0 := by
  intro hzero
  have hz₀ : z ≠ 0 := fun h => hx (by simp [h])
  have hd := hasDerivAt_mathieuRayFlux hw hz₀
  have hstrict : StrictAntiOn (mathieuRayFlux w z) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have h₁ := weighted_im_inv_sq_neg hx hy
    have h₂ := weighted_im_mathieuPotential_neg (a := a) hq hx hy hz ht
    by_cases hwz : w ((t : ℂ) * z) = 0
    · have hnd : deriv w ((t : ℂ) * z) ≠ 0 := by
        intro h
        have hZ : IsMathieuSolution (a : ℂ) q (0 : ℂ → ℂ) := by
          refine ⟨differentiable_const _, fun x => ?_⟩
          simp
        exact hwn (hw.eq_of_initial hZ (by simpa using hwz) (by simpa using h))
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_neg_of_pos h₁ (Complex.normSq_pos.mpr (mul_ne_zero hz₀ hnd)))
        (mul_nonpos_of_nonpos_of_nonneg h₂.le (Complex.normSq_nonneg _))
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonpos_of_nonneg h₁.le (Complex.normSq_nonneg _))
        (mul_neg_of_neg_of_pos h₂ (Complex.normSq_pos.mpr hwz))
  have H := hstrict (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_lt_one
  have hF : mathieuRayFlux w z 0 = 0 := by
    rcases h₀ with h | h <;> simp [mathieuRayFlux, h]
  rw [hF] at H
  simp [mathieuRayFlux, hzero] at H

/-- Deduce the axial location of Mathieu zeros in the strip from the differential equation. -/
private theorem mathieu_zeros_strip_of_ode (m : ℕ) {q : ℝ} (hq : 0 < q)
    {z : ℂ} (hz : |z.re| < π / 2) :
    (mathieuCe m z q = 0 → z.re = 0 ∨ z.im = 0) ∧
      (m ≠ 0 → mathieuSe m z q = 0 → z.re = 0 ∨ z.im = 0) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨hx, hy⟩ := not_or.mp hn
    have hce : (fun z => mathieuCe m z q) ≠ 0 := by
      intro he
      have H := congrFun he 0
      rw [mathieuCe_zero] at H
      exact (Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos m q).ne') H
    exact mathieu_ne_zero_off_axes hq (isMathieuSolution_mathieuCe m q) hce
      (Or.inr (((mathieuWI_spec (mathieuA m q) q).1.differentiable 0).hasDerivAt.const_mul
        (mathieuCeZero m q : ℂ) |>.deriv.trans (by rw [(mathieuWI_spec _ _).2.2, mul_zero])))
      hz hx hy h
  · intro _ h
    by_contra hn
    obtain ⟨hx, hy⟩ := not_or.mp hn
    have hse : (fun z => mathieuSe m z q) ≠ 0 := by
      intro he
      have H := deriv_mathieuSe_zero m q
      rw [he, Pi.zero_def, deriv_const] at H
      exact (Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos m q).ne') H.symm
    exact mathieu_ne_zero_off_axes hq (isMathieuSolution_mathieuSe m q) hse
      (Or.inl (by simp [mathieuSe, (mathieuWII_spec _ _).2.1])) hz hx hy h

end DLMF.Mathieu
