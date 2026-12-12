/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.Basic
import DLMF.AlgebraicAnalytic.Transforms.Fourier
import DLMF.AlgebraicAnalytic.Fourier.Series
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import DLMFMathlib.Analysis.Fourier.DirichletKernel
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Fourier series for the Dirac delta

For DLMF §1.17(iii), `tendsto_fourier_series` and `tendsto_dirichletKernel_integral`
express point evaluation as a limit of Fourier sums.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions

namespace DLMF.AlgebraicAnalytic

/-! ## §1.17(iii): series representations -/

/-- `∑_{k=-n}^{n} e^{ikθ} = 1 + 2 ∑_{k=1}^{n} cos(kθ)`. -/
private lemma sum_exp_Icc_eq_cos (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ) =
      1 + 2 * ∑ k ∈ Finset.range n, (Real.cos ((k + 1 : ℕ) * θ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    have hc : (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℂ) =
        (exp (I * ((n + 1 : ℕ) : ℤ) * θ) + exp (I * (-((n + 1 : ℕ) : ℤ) : ℤ) * θ)) / 2 := by
      rw [ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    rw [hc]
    ring

/-- The finite Dirichlet kernel equals its cosine-series expression. -/
private lemma dirichletKernel_eq_cos (n : ℕ) (θ : ℝ) :
    dirichletKernel n θ = (1 / Real.pi : ℂ) *
      ((1 / 2 + ∑ k ∈ Finset.range n, Real.cos ((k + 1 : ℕ) * θ) : ℝ) : ℂ) := by
  rw [dirichletKernel, sum_exp_Icc_eq_cos, ofReal_add, ofReal_sum]
  generalize (∑ k ∈ Finset.range n, (Real.cos ((k + 1 : ℕ) * θ) : ℂ)) = S
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- Pointwise convergence of the Dirichlet-kernel integrals for `C¹` periodic functions. -/
private theorem tendsto_integral_dirichletKernel_mul {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in -Real.pi..Real.pi, dirichletKernel n (x - a) * φ x) atTop
      (𝓝 (φ a)) := by
  have hd : HasDerivAt φ (deriv φ a) a := (hφ.differentiable one_ne_zero a).hasDerivAt
  have hslope := hd.tendsto_slope_zero
  have hL : Tendsto (fun h : ℝ => (φ (a + h) - φ a) / h) (𝓝[<] 0) (𝓝 (deriv φ a)) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun h hh =>
      Set.mem_compl_singleton_iff.2 (ne_of_lt (Set.mem_Iio.1 hh)))).congr fun h => ?_
    rw [Complex.real_smul, div_eq_inv_mul, ofReal_inv]
  have hR : Tendsto (fun h : ℝ => (φ (a + h) - φ a) / h) (𝓝[>] 0) (𝓝 (deriv φ a)) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun h hh =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (Set.mem_Ioi.1 hh)))).congr fun h => ?_
    rw [Complex.real_smul, div_eq_inv_mul, ofReal_inv]
  have h := tendsto_integral_mul_cosineKernel_of_oneSidedDeriv
    (hφ.continuous.intervalIntegrable _ _) hper hL hR
  rw [add_halves] at h
  refine h.congr fun N => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [dirichletKernel_eq_cos]
  ring

/-- DLMF 1.17.17 (Fourier series at a point): for `φ` smooth and `2π`-periodic,
`(2π)⁻¹ Σ_k e^{-ika} ∫_{-π}^{π} φ(x) e^{ikx} dx = φ(a)`, as the limit of the symmetric partial
sums. -/
@[dlmf 1.17.E17]
theorem tendsto_fourier_series {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi) : ℂ) * ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      exp (-(I * k * a)) * ∫ x in -Real.pi..Real.pi, φ x * exp (I * k * x)) atTop
      (𝓝 (φ a)) := by
  refine (tendsto_integral_dirichletKernel_mul (hφ.of_le (by exact_mod_cast le_top)) hper
    a).congr fun n => ?_
  have hi : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => exp (I * k * (x - a)) * φ x) volume
      (-Real.pi) Real.pi := fun k =>
    (Continuous.mul (by fun_prop) hφ.continuous).intervalIntegrable _ _
  have hpt : ∀ x : ℝ, dirichletKernel n (x - a) * φ x = (1 / (2 * Real.pi) : ℂ) *
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * ((x : ℂ) - a)) * φ x := by
    intro x
    simp only [dirichletKernel, Finset.sum_mul, mul_assoc]
    push_cast
    rfl
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ => hi k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [show I * k * ((x : ℂ) - a) = -(I * k * a) + I * k * x by ring, Complex.exp_add]
  ring

/-- DLMF 1.17.20 (closed form): `(2π)⁻¹ Σ_{k=-n}^{n} e^{ikθ} = sin((n+½)θ) / (2π sin(θ/2))`
when `sin(θ/2) ≠ 0`. -/
@[dlmf 1.17.E20]
theorem dirichletKernel_eq {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    dirichletKernel n θ =
      ((Real.sin ((n + 1 / 2) * θ) / (2 * Real.pi * Real.sin (θ / 2)) : ℝ) : ℂ) := by
  have hsum (n : ℕ) :
      (Real.sin (θ / 2) : ℂ) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ)) =
        (Real.sin ((n + 1 / 2) * θ) : ℂ) := by
    induction n with
    | zero => simp; congr 1; ring
    | succ n ih =>
      rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints]
      have he : exp (I * ((n : ℤ) + 1) * θ) + exp (I * (-((n : ℤ) + 1)) * θ) =
          (2 * Real.cos (((n : ℝ) + 1) * θ) : ℝ) := by
        have h₁ : I * (((n : ℤ) + 1) : ℂ) * θ = (((n : ℝ) + 1) * θ : ℝ) * I := by
          push_cast; ring
        have h₂ : I * ((-((n : ℤ) + 1)) : ℂ) * θ = -((((n : ℝ) + 1) * θ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [h₁, h₂, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
        simp only [← ofReal_cos, ← ofReal_sin]
        push_cast
        ring
      simp only [Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_natCast, Nat.cast_add,
        Nat.cast_one] at he ⊢
      rw [he, mul_add, ih]
      have hs := Real.sin_sub_sin (((n : ℝ) + 1 + 1 / 2) * θ)
        (((n : ℝ) + 1 / 2) * θ)
      rw [show ((((n : ℝ) + 1 + 1 / 2) * θ - ((n : ℝ) + 1 / 2) * θ) / 2) = θ / 2 by ring,
        show ((((n : ℝ) + 1 + 1 / 2) * θ + ((n : ℝ) + 1 / 2) * θ) / 2) =
          ((n : ℝ) + 1) * θ by ring] at hs
      exact_mod_cast (by linarith : Real.sin (θ / 2) *
        (2 * Real.cos (((n : ℝ) + 1) * θ)) + Real.sin (((n : ℝ) + 1 / 2) * θ) =
          Real.sin (((n : ℝ) + 1 + 1 / 2) * θ))
  have hθ' : (Real.sin (θ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hθ
  have hsum' : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, exp (I * k * θ)) =
      (Real.sin ((n + 1 / 2) * θ) : ℂ) / Real.sin (θ / 2) :=
    (eq_div_iff hθ').mpr (by simpa only [mul_comm] using hsum n)
  rw [dirichletKernel, hsum']
  push_cast
  ring

/-- DLMF 1.17.18–1.17.21: `lim_{n→∞} ∫_{-π}^{π} δₙ(x - a) φ(x) dx = φ(a)` with the Dirichlet
kernel `δₙ` (1.17.20), the meaning of the formal `2π`-periodic series
`δ(x - a) = (2π)⁻¹ Σ_k e^{ik(x-a)}` (1.17.21).

DLMF asks only that `φ` be continuous and `2π`-periodic; that is not sufficient (by du
Bois-Reymond there are continuous periodic functions whose Fourier series diverge at a point,
and the integral here is the `n`-th symmetric partial sum of the Fourier series of `φ` at `a`).
The statement is made for continuously differentiable `φ` (any Dini-type condition of
§1.8(ii) would do). -/
@[dlmf 1.17.E18, dlmf 1.17.E19, dlmf 1.17.E21]
theorem tendsto_dirichletKernel_integral {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in -Real.pi..Real.pi, dirichletKernel n (x - a) * φ x) atTop
      (𝓝 (φ a)) :=
  tendsto_integral_dirichletKernel_mul hφ hper a

/-- Green's identity on `[a, b]`: if `F = w f'` and `G = w g'` (so that `f' G = g' F`) and the
boundary terms agree, then `∫ₐᵇ f G' = ∫ₐᵇ g F'`. -/
theorem integral_mul_deriv_flux_eq {a b : ℝ} {f g f' g' F G F' G' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hf' : Continuous f') (hg' : Continuous g') (hF' : Continuous F') (hG' : Continuous G')
    (hsym : ∀ x, f' x * G x = g' x * F x)
    (hbd : f b * G b - f a * G a = g b * F b - g a * F a) :
    ∫ x in a..b, f x * G' x = ∫ x in a..b, g x * F' x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hG x)
      (hf'.intervalIntegrable _ _) (hG'.intervalIntegrable _ _),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hg x) (fun x _ => hF x)
      (hg'.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  simp_rw [hsym]
  linear_combination hbd

end DLMF.AlgebraicAnalytic
