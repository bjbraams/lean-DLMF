/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.OrthogonalPolynomials.JacobiContinuation
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Complex Laplace integral and growth bound for Legendre polynomials

Olver, *Asymptotics and Special Functions*, Chapter 2, (7.19) and
Exercise 7.9, pp. 51–52. Either square root is allowed.
The complex Laplace integral satisfies the Legendre recurrence by integration by parts.
Its exponential convex combination gives the complex hyperbolic-cosine growth bound.
The Rodrigues numerator derivative follows from the normalized Jacobi coefficient identity
and analytic continuation across the endpoints; Mathlib's Cauchy derivative formula
gives the circle representation at every positive radius.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Metric
open scoped Topology Real

namespace DLMF.OrthogonalPolynomials

/-- The complex angular representation depends only on the square of the chosen root.
Olver, Chapter 2, (7.19). -/
theorem legendrePolynomialP_eq_laplace_integral_complex (n : ℕ) (z s : ℂ)
    (hs : s ^ 2 = z ^ 2 - 1) :
    legendrePolynomialP n z = (Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, (z + s * Real.cos θ) ^ n := by
  let A (k : ℕ) : ℂ := ∫ θ in (0 : ℝ)..Real.pi, (z + s * Real.cos θ) ^ k
  have hrec (n : ℕ) : (n + 2 : ℂ) * A (n + 2) =
      (2 * n + 3) * z * A (n + 1) - (n + 1) * A n := by
    set w : ℝ → ℂ := fun t => z + s * Real.cos t with hw
    -- the exact derivative `d/dt [w^{n+1} sin t]`
    have hD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w t ^ (n + 1) * (Real.sin t : ℂ))
        ((n + 1 : ℂ) * w t ^ n * (-s * Real.sin t) * Real.sin t +
          w t ^ (n + 1) * Real.cos t) t := by
      intro t
      have hwd : HasDerivAt w (-s * Real.sin t) t := by
        have := ((Real.hasDerivAt_cos t).ofReal_comp).const_mul s
        exact (this.const_add z).congr_deriv (by push_cast; ring)
      have := (hwd.pow (n + 1)).mul (Real.hasDerivAt_sin t).ofReal_comp
      exact this.congr_deriv (by simp only [Pi.pow_apply, Nat.add_sub_cancel]; push_cast; ring)
    have hcont : Continuous fun t : ℝ => (n + 1 : ℂ) * w t ^ n * (-s * Real.sin t) *
        Real.sin t + w t ^ (n + 1) * Real.cos t := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
      (hcont.intervalIntegrable 0 π)
    simp only [Real.sin_pi, Real.sin_zero, Complex.ofReal_zero, mul_zero, sub_zero] at hint
    -- multiply by `s` and use the pointwise identity
    have hpt : ∀ t : ℝ, s * ((n + 1 : ℂ) * w t ^ n * (-s * Real.sin t) * Real.sin t +
        w t ^ (n + 1) * Real.cos t) = (n + 1) * w t ^ n - (2 * n + 3) * z * w t ^ (n + 1) +
          (n + 2) * w t ^ (n + 2) := by
      intro t
      have htrig : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
          Real.sin_sq_add_cos_sq]; simp
      simp only [hw]
      linear_combination -((n + 1 : ℂ) * (z + s * Real.cos t) ^ n) * hs -
        ((n + 1 : ℂ) * (z + s * Real.cos t) ^ n * s ^ 2) * htrig
    have h0 : ∫ t : ℝ in (0 : ℝ)..π, s * ((n + 1 : ℂ) * w t ^ n * (-s * Real.sin t) *
        Real.sin t + w t ^ (n + 1) * Real.cos t) = 0 := by
      rw [intervalIntegral.integral_const_mul, hint]; simp
    rw [intervalIntegral.integral_congr (fun t _ => hpt t)] at h0
    have hc' : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => w t ^ k) volume 0 π :=
      fun k => (by fun_prop : Continuous fun t : ℝ => w t ^ k).intervalIntegrable 0 π
    rw [intervalIntegral.integral_add (((hc' n).const_mul _).sub ((hc' (n + 1)).const_mul _))
      ((hc' (n + 2)).const_mul _), intervalIntegral.integral_sub ((hc' n).const_mul _)
      ((hc' (n + 1)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    simp only [A]
    linear_combination h0

  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  suffices h : ∀ n : ℕ, A n = Real.pi * legendrePolynomialP n z ∧
      A (n + 1) = Real.pi * legendrePolynomialP (n + 1) z by
    rw [show (∫ θ in (0 : ℝ)..Real.pi, (z + s * Real.cos θ) ^ n) = A n from rfl,
      (h n).1]
    field_simp
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [A, legendrePolynomialP_zero]
    · simp only [A, zero_add, pow_one, legendrePolynomialP_one]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ => s * Real.cos t).intervalIntegrable 0 Real.pi),
        intervalIntegral.integral_const_mul,
        show ∫ x in (0 : ℝ)..Real.pi, ((Real.cos x : ℝ) : ℂ) =
          ((∫ x in (0 : ℝ)..Real.pi, Real.cos x : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
        integral_cos]
      simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hr := hrec n
    have hP := legendrePolynomialP_recurrence n z
    rw [ih.1, ih.2] at hr
    have hn : (n + 2 : ℂ) ≠ 0 := by norm_cast
    apply mul_left_cancel₀ hn
    rw [hr]
    rw [show n + 1 + 1 = n + 2 by omega]
    linear_combination -(Real.pi : ℂ) * hP

/-- The hyperbolic-cosine growth bound for complex Legendre polynomials.
Olver, Chapter 2, Exercise 7.9. -/
theorem norm_legendrePolynomialP_cosh_le (n : ℕ) (α β : ℝ) :
    ‖legendrePolynomialP n (Complex.cosh (α + Complex.I * β))‖ ≤
      Real.exp ((n : ℝ) * |α|) := by
  let w : ℂ := α + I * β
  have hs : sinh w ^ 2 = cosh w ^ 2 - 1 := by
    linear_combination -(cosh_sq_sub_sinh_sq w)
  have hexp : ‖exp w‖ ≤ Real.exp |α| := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simpa only [w, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero] using le_abs_self α
  have hexpneg : ‖exp (-w)‖ ≤ Real.exp |α| := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simpa only [w, neg_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero] using neg_le_abs α
  have hpoint (φ : ℝ) : ‖cosh w + sinh w * Real.cos φ‖ ≤ Real.exp |α| := by
    have h₁ : 0 ≤ (1 + Real.cos φ) / 2 := by linarith [Real.neg_one_le_cos φ]
    have h₂ : 0 ≤ (1 - Real.cos φ) / 2 := by linarith [Real.cos_le_one φ]
    have he : cosh w + sinh w * Real.cos φ =
        (((1 + Real.cos φ) / 2 : ℝ) : ℂ) * exp w +
          (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * exp (-w) := by
      rw [cosh, sinh]
      push_cast
      ring
    rw [he]
    calc
      _ ≤ ‖(((1 + Real.cos φ) / 2 : ℝ) : ℂ) * exp w‖ +
          ‖(((1 - Real.cos φ) / 2 : ℝ) : ℂ) * exp (-w)‖ := norm_add_le _ _
      _ = (1 + Real.cos φ) / 2 * ‖exp w‖ +
          (1 - Real.cos φ) / 2 * ‖exp (-w)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
      _ ≤ (1 + Real.cos φ) / 2 * Real.exp |α| +
          (1 - Real.cos φ) / 2 * Real.exp |α| := by gcongr
      _ = _ := by ring
  have hpow (φ : ℝ) : ‖(cosh w + sinh w * Real.cos φ) ^ n‖ ≤
      Real.exp ((n : ℝ) * |α|) := by
    rw [norm_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint φ) n
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := Real.pi) (fun φ _ => hpow φ)
  rw [legendrePolynomialP_eq_laplace_integral_complex n (cosh w) (sinh w) hs,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ Real.pi⁻¹ * (Real.exp ((n : ℝ) * |α|) * |Real.pi - 0|) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by rw [sub_zero, abs_of_pos Real.pi_pos]; field_simp

/-- The complex Rodrigues numerator derivative is `2ⁿ n! Pₙ(z)` at every argument,
including the endpoints. This is the polynomial form of DLMF 18.5.5. -/
theorem iteratedDeriv_legendreRodrigues_numerator (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun t : ℂ => (t ^ 2 - 1) ^ n) z =
      (2 : ℂ) ^ n * n.factorial * legendrePolynomialP n z := by
  have hpoly : Differentiable ℂ (fun t : ℂ => (t ^ 2 - 1) ^ n) := by fun_prop
  have hf : Differentiable ℂ (iteratedDeriv n (fun t : ℂ => (t ^ 2 - 1) ^ n)) :=
    hpoly.contDiff.differentiable_iteratedDeriv' n
  have hJ : Differentiable ℂ (legendrePolynomialP n) :=
    fun t => (analyticAt_jacobiPolynomialP 0 0 n t).differentiableAt
  have hg : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ n * n.factorial * legendrePolynomialP n z) :=
    hJ.const_mul _
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 0)
    (fun t _ => hf.analyticAt t) (fun t _ => hg.analyticAt t) isPreconnected_univ
    (mem_univ _) ?_ (mem_univ z)
  have hU : IsOpen {t : ℂ | t ≠ 1 ∧ t ≠ -1} :=
    (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)
  filter_upwards [hU.mem_nhds (by norm_num)] with t ht
  have h := JacobiGenerating.iteratedDeriv_schlafli_numerator 0 0 n ht.1 ht.2
  simpa only [cpow_zero, mul_one, legendrePolynomialP,
    jacobiExtended_eq_jacobiPolynomialP (by norm_num : -1 < (0 : ℂ).re)] using h

/-- The Rodrigues–Cauchy contour formula on any positively oriented circle about `z`.
Olver, Chapter 2, (7.19). -/
theorem legendrePolynomialP_eq_circleIntegral (n : ℕ) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    legendrePolynomialP n z = (2 : ℂ)⁻¹ ^ n / (2 * Real.pi * I) *
      circleIntegral (fun t => (t ^ 2 - 1) ^ n / (t - z) ^ (n + 1)) z R := by
  have hP : DifferentiableOn ℂ (fun t : ℂ => (t ^ 2 - 1) ^ n) (closedBall z R) := by
    fun_prop
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR n hP
  have he : (fun t : ℂ => (t ^ 2 - 1) ^ n / (t - z) ^ (n + 1)) =
      fun t => (1 / (t - z) ^ (n + 1)) • (t ^ 2 - 1) ^ n := by
    funext t
    rw [smul_eq_mul]
    ring
  rw [he, hc, iteratedDeriv_legendreRodrigues_numerator]
  simp only [smul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, Real.pi_ne_zero, I_ne_zero]
  rw [mul_assoc, ← mul_pow]
  norm_num

end DLMF.OrthogonalPolynomials
