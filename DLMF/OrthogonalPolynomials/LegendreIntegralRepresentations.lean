/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import DLMF.OrthogonalPolynomials.LegendreComplexLaplace
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations

/-!
# Complex Laplace and complementary Mehler integrals for Legendre polynomials

Temme, *Special Functions*, (6.49)–(6.53), pp. 156–158, and Andrews, Askey and
Roy, *Special Functions*, Theorem 6.7.1. The Laplace integral retains either
square root, so it does not prescribe an artificial branch for polynomial data.
It reuses the recurrence proof of the complex Laplace integral in
`DLMF.OrthogonalPolynomials.LegendreComplexLaplace`. Reflection of the proved
Dirichlet–Mehler integral, together with Legendre parity, gives its complementary form.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace DLMF.OrthogonalPolynomials

/-- Laplace's integral for every complex argument and either root of z²−1.
Temme, *Special Functions*, (6.49)–(6.50), pp. 156–157 (synopsis TEM-06-12). -/
theorem legendrePolynomialP_eq_integral_pow (n : ℕ) {z s : ℂ}
    (hs : s ^ 2 = z ^ 2 - 1) :
    legendrePolynomialP n z = (Real.pi : ℂ)⁻¹ *
      ∫ φ : ℝ in (0 : ℝ)..Real.pi, (z + s * Real.cos φ) ^ n := by
  exact legendrePolynomialP_eq_laplace_integral_complex n z s hs

/-- The complementary Dirichlet–Mehler integral, integrated from θ to π.
Temme, *Special Functions*, (6.51)–(6.53), pp. 157–158 (synopsis TEM-06-12);
Andrews–Askey–Roy, Theorem 6.7.1 (synopsis AAR-6.7.1–6.7.4). -/
theorem legendrePolynomialP_eq_complementary_mehler (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    legendrePolynomialP n (Real.cos θ) =
      ((Real.sqrt 2 / Real.pi * ∫ φ : ℝ in θ..Real.pi,
        Real.sin ((n + 1 / 2) * φ) /
          Real.sqrt (Real.cos θ - Real.cos φ) : ℝ) : ℂ) := by
  have hmain := legendre_dirichlet_mehler n (θ := Real.pi - θ) (by linarith) (by linarith)
  have hparity : legendrePolynomialP n (Real.cos (Real.pi - θ)) =
      (-1 : ℂ) ^ n * legendrePolynomialP n (Real.cos θ) := by
    rw [Real.cos_pi_sub, Complex.ofReal_neg, legendrePolynomialP,
      jacobi_reflection (by norm_num) (by norm_num)]
    rfl
  let F (φ : ℝ) := Real.sin ((n + 1 / 2) * φ) /
    Real.sqrt (Real.cos θ - Real.cos φ)
  have he (u : ℝ) : F (Real.pi - u) = (-1 : ℝ) ^ n *
      (Real.cos ((n + 1 / 2) * u) /
        Real.sqrt (Real.cos u - Real.cos (Real.pi - θ))) := by
    have ha : ((n : ℝ) + 1 / 2) * (Real.pi - u) =
        (Real.pi / 2 - (n + 1 / 2) * u) + n * Real.pi := by ring
    dsimp only [F]
    rw [ha, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub,
      Real.cos_pi_sub, Real.cos_pi_sub]
    have hd : Real.cos θ - -Real.cos u = Real.cos u - -Real.cos θ := by ring
    rw [hd]
    ring
  have hsub := intervalIntegral.integral_comp_sub_left F Real.pi
    (a := 0) (b := Real.pi - θ)
  simp only [sub_sub_cancel, sub_zero] at hsub
  simp_rw [he] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  rw [show (∫ φ : ℝ in θ..Real.pi,
      Real.sin ((n + 1 / 2) * φ) / Real.sqrt (Real.cos θ - Real.cos φ)) =
      ∫ φ : ℝ in θ..Real.pi, F φ from rfl, ← hsub]
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
  rw [← hparity, hmain]
  push_cast
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  symm
  calc
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        ((Real.sqrt 2 : ℂ) / (Real.pi : ℂ) *
          ∫ u : ℝ in (0 : ℝ)..Real.pi - θ,
            Real.cos ((n + 1 / 2) * u) /
              Real.sqrt (Real.cos u - Real.cos (Real.pi - θ))) := by ring
    _ = _ := by rw [hsign, one_mul]

end DLMF.OrthogonalPolynomials
