/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Basic.Polynomials
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.BernoulliEuler.IntegralKernels
import DLMFMathlib.Analysis.Complex.IdentityTheoremStrip
import ToMathlib.Analysis.SpecialFunctions.RamanujanMaster
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import DLMF.BernoulliEuler.Series
import DLMF.BernoulliEuler.Properties.SpecialValuesAndUmbral
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.PSeries
import DLMF.BernoulliEuler.IntegralsNumbers

/-!
# Bernoulli and Euler numbers and polynomials: integral representations

This file proves the integral representations of DLMF §24.7(ii): integrals over `(0, ∞)` for the
Bernoulli and Euler polynomials, and the Mellin–Barnes integral for `Bₙ(x)`. The representations
of the numbers (§24.7(i)) live in `DLMF.BernoulliEuler.IntegralsNumbers`.

## Main results

* `bernoulliPolyB_two_mul_eq_integral`, `bernoulliPolyB_two_mul_add_one_eq_integral`,
  `eulerPolyE_two_mul_eq_integral`, `eulerPolyE_two_mul_add_one_eq_integral`: the polynomials for
  `0 < Re x < 1` (DLMF 24.7.7–24.7.10).
* `bernoulliPolyB_eq_mellinBarnes`: the Mellin–Barnes integral (DLMF 24.7.11), for every
  complex `x`.

## Implementation notes

The integrals over `(0, ∞)` are Lebesgue (Bochner) integrals `∫ t in Set.Ioi 0, …`; all
integrands are integrable on the stated ranges, so Lean's totalization of non-integrable
integrals to `0` plays no role. The polynomial representations 24.7.7–24.7.10 are stated for
complex `x` with `0 < Re x < 1` (DLMF §24.7(ii)); 24.7.7 for `n ≥ 1`, 24.7.8–24.7.10 for `n ≥ 0`.
They are proved at real `x` from the Fourier series of DLMF §24.8, with the kernel moments of
`DLMF.BernoulliEuler.IntegralKernels`, and extended to the strip by the identity theorem.

The Mellin–Barnes representation 24.7.11 is proved by shifting the integration line to
`Re t = -1/2` and expanding against the moments of `sech²(πs)`. With `t = -c + is`, the contour
normalization becomes `(1/(2πi)) ∫ … dt = (1/(2π)) ∫_ℝ … ds`. The proof uses the vertical-line
shift theorem from lean-codes' `ToMathlib.Analysis.MellinBarnes` and the sine lower bound from
its `ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped Real Nat

namespace DLMF.BernoulliEuler

/-! ### §24.7(ii) Bernoulli and Euler polynomials -/

/-- A convergent norm admits an eventual constant upper bound. -/
private lemma exists_eventually_norm_le {f : ℂ → ℂ} (hf : Continuous f) (x₀ : ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x₀, ‖f y‖ ≤ C :=
  ⟨‖f x₀‖ + 1, by positivity, ((hf.norm.tendsto x₀).eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

/-- A norm bound for the decaying exponential with frequency `2π`. -/
private lemma norm_cexp_neg_two_pi_le (t : ℝ) (ht : 0 < t) :
    ‖Complex.exp (-(2 * π * t))‖ ≤ Real.exp (π * t) := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.re_ofNat, Complex.im_ofNat]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

/-- The hyperbolic cosine with scale `π` satisfies the exponential norm bound. -/
private lemma norm_cosh_pi_le {t : ℝ} (ht : 0 < t) :
    ‖Complex.cosh (π * t)‖ ≤ Real.exp (π * t) := by
  rw [show (π : ℂ) * t = ((π * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le,
    Real.cosh_eq]
  have : Real.exp (-(π * t)) ≤ Real.exp (π * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  linarith

/-- The hyperbolic sine with scale `π` satisfies the exponential norm bound. -/
private lemma norm_sinh_pi_le {t : ℝ} (ht : 0 < t) :
    ‖Complex.sinh (π * t)‖ ≤ Real.exp (π * t) := by
  rw [show (π : ℂ) * t = ((π * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs, Real.sinh_eq]
  have : Real.exp (-(π * t)) ≤ Real.exp (π * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h0 := Real.exp_pos (-(π * t))
  rw [abs_le]; constructor <;> linarith

/-- Shift of a series whose zeroth term vanishes. -/
private lemma hasSum_succ_of_zero {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (h0 : f 0 = 0) :
    HasSum (fun k => f (k + 1)) a := by
  simpa [h0] using (hasSum_nat_add_iff' 1).mpr h

/-- `∑_{k ≥ 1} sin(k y)/k = (π - y)/2` for `0 < y < 2π`, as a limit of partial sums. -/
private lemma tendsto_sum_sin_div {y : ℝ} (hy0 : 0 < y) (hy1 : y < 2 * π) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, Real.sin ((k + 1) * y) / (k + 1)) atTop
      (𝓝 ((π - y) / 2)) := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h := (tendsto_sum_sin_div_eq_bernoulliFun_one (x := y / (2 * π)) (by positivity)
    (by rw [div_lt_one (by positivity)]; exact hy1)).const_mul (-π)
  rw [bernoulliFun_one] at h
  convert h using 2 with N
  · rw [← mul_assoc]
    have : -π * -(2 / (2 * π)) = 1 := by field_simp
    rw [this, one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; field_simp
  · field_simp; ring

/-- The square-wave series: `∑_{k ≥ 0} sin((2k+1)y)/(2k+1) = π/4` for `0 < y < π`. -/
private lemma tendsto_sum_sin_odd_div {y : ℝ} (hy0 : 0 < y) (hy1 : y < π) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, Real.sin ((2 * k + 1) * y) / (2 * k + 1))
      atTop (𝓝 (π / 4)) := by
  have h1 := (tendsto_sum_sin_div hy0 (by linarith)).comp
    (Filter.tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 2 * N)) tendsto_id)
  have h2 := tendsto_sum_sin_div (y := 2 * y) (by positivity) (by linarith)
  have h := h1.sub (h2.const_mul (1 / 2))
  rw [show (π - y) / 2 - 1 / 2 * ((π - 2 * y) / 2) = π / 4 by ring] at h
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), Real.sin ((k + 1) * y) / (k + 1) =
      ∑ k ∈ Finset.range N, Real.sin ((2 * k + 1) * y) / (2 * k + 1) +
        1 / 2 * ∑ k ∈ Finset.range N, Real.sin ((k + 1) * (2 * y)) / (k + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      generalize ∑ k ∈ Finset.range N, Real.sin ((2 * (k : ℝ) + 1) * y) / (2 * k + 1) = A
      generalize ∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1) * (2 * y)) / (k + 1) = B
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      rw [show ((2 * (N : ℝ) + 1 + 1) * y) = ((N : ℝ) + 1) * (2 * y) by ring,
        show (2 * (N : ℝ) + 1 + 1) = 2 * ((N : ℝ) + 1) by ring]
      field_simp
      ring
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, key]
  ring

/-- **DLMF 24.7.7**: for `0 < Re x < 1` and `n ≥ 1`, `B₂ₙ(x) = (-1)ⁿ⁺¹ 2n
∫₀^∞ (cos 2πx - e^{-2πt})/(cosh 2πt - cos 2πx) t^{2n-1} dt`. -/
@[dlmf 24.7.E7]
theorem bernoulliPolyB_two_mul_eq_integral {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx0 : 0 < x.re)
    (hx1 : x.re < 1) :
    bernoulliPolyB (2 * n) x = (-1) ^ (n + 1) * (2 * n) *
      ∫ t in Set.Ioi (0 : ℝ), (Complex.cos (2 * π * x) - Complex.exp (-(2 * π * t))) /
        (Complex.cosh (2 * π * t) - Complex.cos (2 * π * x)) * (t : ℂ) ^ (2 * n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  refine Complex.eqOn_strip_of_eq_ofReal (differentiable_bernoulliPolyB _).differentiableOn
    ((differentiableOn_integral_div_cosh_sub_cos (2 * n + 1)
      (fun y t => Complex.cos (2 * π * y) - Complex.exp (-(2 * π * t))) (fun t => by fun_prop)
      (fun y => by fun_prop) (fun x₀ => ?_)).const_mul _) (fun x hx0 hx1 => ?_) ⟨hx0, hx1⟩
  · obtain ⟨C, hC0, hC⟩ := exists_eventually_norm_le
      (f := fun y : ℂ => Complex.cos (2 * π * y)) (by fun_prop) x₀
    refine ⟨C + 1, hC.mono fun y hy t ht => ?_⟩
    have h1 := norm_cexp_neg_two_pi_le t ht
    have h2 : 1 ≤ Real.exp (π * t) :=
      Real.one_le_exp (by nlinarith [Real.pi_pos, show (0:ℝ) < t from ht])
    calc _ ≤ ‖Complex.cos (2 * π * y)‖ + ‖Complex.exp (-(2 * π * t))‖ := norm_sub_le _ _
      _ ≤ (C + 1) * Real.exp (π * t) := by nlinarith
  · have hT := tendsto_sum_cos_integral_bernoulliKernel (2 * n + 1) hx0 hx1
    have hS := hasSum_succ_of_zero (hasSum_one_div_nat_pow_mul_cos (k := n + 1) (by omega)
      (x := x) ⟨hx0.le, hx1.le⟩) (by simp)
    have hT2 := (Complex.continuous_ofReal.tendsto _).comp
      ((hS.mul_left (2 * (2 * n + 1)! / (2 * π) ^ (2 * n + 2))).tendsto_sum_nat)
    have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
    · rw [heq, bernoulliPolyB_ofReal]
      have hb : bernoulliFun (2 * (n + 1)) x = (-1) ^ (n + 1 + 1) * (2 * ((n + 1 : ℕ) : ℝ)) *
          (2 * (2 * n + 1)! / (2 * π) ^ (2 * n + 2) * ((-1) ^ (n + 1 + 1) *
            (2 * π) ^ (2 * (n + 1)) / 2 / (2 * (n + 1))! * (Polynomial.map (algebraMap ℚ ℝ)
              (Polynomial.bernoulli (2 * (n + 1)))).eval x)) := by
        unfold bernoulliFun
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1)]
        have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        have hf : ((2 * n + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have h1 : ((-1 : ℝ) ^ (n + 1 + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; simp
        push_cast
        generalize (-1 : ℝ) ^ (n + 1 + 1) = s at *
        field_simp
        linear_combination (-(2 * (n : ℝ) + 2) * (Polynomial.map (algebraMap ℚ ℝ)
          (Polynomial.bernoulli (2 * n + 1 + 1))).eval x) * h1
      rw [hb]
      push_cast
      ring
    · simp only [Function.comp_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      push_cast
      rw [mul_pow (2 * π) ((k : ℝ) + 1), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      field_simp

/-- **DLMF 24.7.8**: for `0 < Re x < 1`, `B₂ₙ₊₁(x) = (-1)ⁿ⁺¹ (2n+1)
∫₀^∞ sin(2πx)/(cosh 2πt - cos 2πx) t^{2n} dt`. -/
@[dlmf 24.7.E8]
theorem bernoulliPolyB_two_mul_add_one_eq_integral (n : ℕ) {x : ℂ} (hx0 : 0 < x.re)
    (hx1 : x.re < 1) :
    bernoulliPolyB (2 * n + 1) x = (-1) ^ (n + 1) * (2 * n + 1) *
      ∫ t in Set.Ioi (0 : ℝ), Complex.sin (2 * π * x) /
        (Complex.cosh (2 * π * t) - Complex.cos (2 * π * x)) * (t : ℂ) ^ (2 * n) := by
  refine Complex.eqOn_strip_of_eq_ofReal (differentiable_bernoulliPolyB _).differentiableOn
    ((differentiableOn_integral_div_cosh_sub_cos (2 * n)
      (fun y _ => Complex.sin (2 * π * y)) (fun t => by fun_prop)
      (fun y => by fun_prop) (fun x₀ => ?_)).const_mul _) (fun x hx0 hx1 => ?_) ⟨hx0, hx1⟩
  · obtain ⟨C, hC0, hC⟩ := exists_eventually_norm_le
      (f := fun y : ℂ => Complex.sin (2 * π * y)) (by fun_prop) x₀
    refine ⟨C, hC.mono fun y hy t ht => ?_⟩
    have h2 : 1 ≤ Real.exp (π * t) := Real.one_le_exp (by nlinarith [Real.pi_pos,
      show (0 : ℝ) < t from ht])
    exact hy.trans (le_mul_of_one_le_right hC0 h2)
  have hT := tendsto_sum_sin_integral_bernoulliKernel (2 * n) hx0 hx1
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rcases n with _ | n
  · have hT2 := (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_sum_sin_div_eq_bernoulliFun_one hx0 hx1).neg)
    have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
    · rw [heq, bernoulliPolyB_ofReal]; push_cast; ring
    · simp only [Function.comp_apply, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  · have hS := hasSum_succ_of_zero (hasSum_one_div_nat_pow_mul_sin (k := n + 1) (by omega)
      (x := x) ⟨hx0.le, hx1.le⟩) (by simp)
    have hT2 := (Complex.continuous_ofReal.tendsto _).comp
      ((hS.mul_left (2 * (2 * n + 2)! / (2 * π) ^ (2 * n + 3))).tendsto_sum_nat)
    have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
    · rw [heq, bernoulliPolyB_ofReal]
      have hb : bernoulliFun (2 * (n + 1) + 1) x =
          (-1) ^ (n + 1 + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (2 * (2 * n + 2)! / (2 * π) ^ (2 * n + 3) * ((-1) ^ (n + 1 + 1) *
            (2 * π) ^ (2 * (n + 1) + 1) / 2 / (2 * (n + 1) + 1)! * (Polynomial.map (algebraMap ℚ ℝ)
              (Polynomial.bernoulli (2 * (n + 1) + 1))).eval x)) := by
        unfold bernoulliFun
        rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring, Nat.factorial_succ (2 * n + 2)]
        have hf : ((2 * n + 2)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have h1 : ((-1 : ℝ) ^ (n + 1 + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; simp
        push_cast
        generalize (-1 : ℝ) ^ (n + 1 + 1) = s at *
        field_simp
        linear_combination (-(Polynomial.map (algebraMap ℚ ℝ)
          (Polynomial.bernoulli (2 * n + 2 + 1))).eval x) * h1
      rw [hb]
      push_cast
      ring
    · simp only [Function.comp_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [mul_pow (2 * π) ((k : ℝ) + 1), show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring,
        show 2 * (n + 1) = 2 * n + 2 by ring]
      field_simp

/-- **DLMF 24.7.9**: for `0 < Re x < 1`, `E₂ₙ(x) = (-1)ⁿ 4
∫₀^∞ sin(πx) cosh(πt)/(cosh 2πt - cos 2πx) t^{2n} dt`. -/
@[dlmf 24.7.E9]
theorem eulerPolyE_two_mul_eq_integral (n : ℕ) {x : ℂ} (hx0 : 0 < x.re) (hx1 : x.re < 1) :
    eulerPolyE (2 * n) x = (-1) ^ n * 4 *
      ∫ t in Set.Ioi (0 : ℝ), Complex.sin (π * x) * Complex.cosh (π * t) /
        (Complex.cosh (2 * π * t) - Complex.cos (2 * π * x)) * (t : ℂ) ^ (2 * n) := by
  refine Complex.eqOn_strip_of_eq_ofReal (differentiable_eulerPolyE _).differentiableOn
    ((differentiableOn_integral_div_cosh_sub_cos (2 * n)
      (fun y t => Complex.sin (π * y) * Complex.cosh (π * t)) (fun t => by fun_prop)
      (fun y => by fun_prop) (fun x₀ => ?_)).const_mul _) (fun x hx0 hx1 => ?_) ⟨hx0, hx1⟩
  · obtain ⟨C, hC0, hC⟩ := exists_eventually_norm_le
      (f := fun y : ℂ => Complex.sin (π * y)) (by fun_prop) x₀
    refine ⟨C, hC.mono fun y hy t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul hy (norm_cosh_pi_le ht) (norm_nonneg _) hC0
  have hT := tendsto_sum_sin_integral_eulerKernel (2 * n) hx0 hx1
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rcases n with _ | n
  · have hT2 := (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_sum_sin_odd_div (y := π * x) (by positivity)
        (by nlinarith [Real.pi_pos])).div_const π)
    have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
    · rw [heq, eulerPolyE_zero]; push_cast; field_simp
    · simp only [Function.comp_apply, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      rw [show (2 * (k : ℝ) + 1) * (π * x) = (2 * k + 1) * π * x by ring]
      field_simp
      ring
  · have hT2 := (Complex.continuous_ofReal.tendsto _).comp
      ((hasSum_sin_odd_eulerFun (n := n + 1) (by omega) hx0.le hx1.le).tendsto_sum_nat.const_mul
        ((-1) ^ (n + 1) / 4))
    have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
    · rw [heq, eulerPolyE_ofReal]
      have h1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      push_cast
      generalize (-1 : ℂ) ^ (n + 1) = s at *
      linear_combination (-(eulerFun (2 * (n + 1)) x : ℂ)) * h1
    · simp only [Function.comp_apply, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have h1 : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [mul_pow ((2 * (k : ℝ) + 1)) π]
      generalize (-1 : ℝ) ^ (n + 1) = s at *
      generalize 2 * (k : ℝ) + 1 = c at *
      generalize Real.sin (c * π * x) = S
      field_simp
      linear_combination S * h1

/-- **DLMF 24.7.10**: for `0 < Re x < 1`, `E₂ₙ₊₁(x) = (-1)ⁿ⁺¹ 4
∫₀^∞ cos(πx) sinh(πt)/(cosh 2πt - cos 2πx) t^{2n+1} dt`. -/
@[dlmf 24.7.E10]
theorem eulerPolyE_two_mul_add_one_eq_integral (n : ℕ) {x : ℂ} (hx0 : 0 < x.re)
    (hx1 : x.re < 1) :
    eulerPolyE (2 * n + 1) x = (-1) ^ (n + 1) * 4 *
      ∫ t in Set.Ioi (0 : ℝ), Complex.cos (π * x) * Complex.sinh (π * t) /
        (Complex.cosh (2 * π * t) - Complex.cos (2 * π * x)) * (t : ℂ) ^ (2 * n + 1) := by
  refine Complex.eqOn_strip_of_eq_ofReal (differentiable_eulerPolyE _).differentiableOn
    ((differentiableOn_integral_div_cosh_sub_cos (2 * n + 1)
      (fun y t => Complex.cos (π * y) * Complex.sinh (π * t)) (fun t => by fun_prop)
      (fun y => by fun_prop) (fun x₀ => ?_)).const_mul _) (fun x hx0 hx1 => ?_) ⟨hx0, hx1⟩
  · obtain ⟨C, hC0, hC⟩ := exists_eventually_norm_le
      (f := fun y : ℂ => Complex.cos (π * y)) (by fun_prop) x₀
    refine ⟨C, hC.mono fun y hy t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul hy (norm_sinh_pi_le ht) (norm_nonneg _) hC0
  have hT := tendsto_sum_cos_integral_eulerKernel (2 * n + 1) hx0 hx1
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hT2 := (Complex.continuous_ofReal.tendsto _).comp
    ((hasSum_cos_odd_eulerFun (n := n + 1) (by omega) hx0.le hx1.le).tendsto_sum_nat.const_mul
      ((-1) ^ (n + 1) / 4))
  have heq := tendsto_nhds_unique hT (hT2.congr fun N => ?_)
  · rw [heq, eulerPolyE_ofReal, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    have h1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    push_cast
    generalize (-1 : ℂ) ^ (n + 1) = s at *
    linear_combination (-(eulerFun (2 * n + 1) x : ℂ)) * h1
  · simp only [Function.comp_apply, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h1 : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [mul_pow ((2 * (k : ℝ) + 1)) π, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    generalize (-1 : ℝ) ^ (n + 1) = s at *
    generalize 2 * (k : ℝ) + 1 = c at *
    generalize Real.cos (c * π * x) = S
    field_simp
    linear_combination S * h1

/-! ### Mellin–Barnes representation -/

/-- The sine denominator of the Bernoulli Mellin–Barnes kernel has no zeros in the strip
`-1 < Re z < 0`. -/
private lemma bernoulli_mellinBarnes_sin_ne_zero {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    Complex.sin ((π : ℂ) * z) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hr := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.intCast_re, Complex.intCast_im, mul_zero] at hr
  have hk0 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith [pi_pos])
  have hk1 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [pi_pos])
  omega

/-- The polynomial Mellin–Barnes kernel is holomorphic between its two neighboring pole lines. -/
private lemma differentiable_bernoulli_mellinBarnes (n : ℕ) (x : ℂ) {z : ℂ}
    (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    DifferentiableAt ℂ (fun z => (x + z) ^ n * ((π : ℂ) / Complex.sin (π * z)) ^ 2) z := by
  have hs := bernoulli_mellinBarnes_sin_ne_zero hz0 hz1
  fun_prop

/-- The real sine factor stays uniformly away from zero on a closed subinterval of `(-1, 0)`. -/
private lemma bernoulli_mellinBarnes_sin_strip_lower {a b : ℝ}
    (ha : -1 < a) (hb : b < 0) (hab : a ≤ b) :
    ∃ m > (0 : ℝ), ∀ σ ∈ Icc a b, m ≤ |sin (π * σ)| := by
  obtain ⟨σ, hσ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (by fun_prop : ContinuousOn (fun σ : ℝ => |sin (π * σ)|) (Icc a b))
  refine ⟨|sin (π * σ)|, abs_pos.mpr ?_, fun t ht => hmin ht⟩
  apply ne_of_lt
  exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos (lt_of_le_of_lt hσ.2 hb))
    (by nlinarith [pi_pos, hσ.1])

/-- On a closed substrip of `-1 < Re z < 0`, the polynomial Mellin–Barnes kernel has an
integrable bound of order `(1 + |Im z|)⁻²`. Exponential sine growth absorbs any polynomial
degree. -/
private lemma bernoulli_mellinBarnes_tail_bound (n : ℕ) (x : ℂ) {a b : ℝ}
    (ha : -1 < a) (hb : b < 0) (hab : a ≤ b) :
    ∃ C T : ℝ, ∀ σ t : ℝ, a ≤ σ → σ ≤ b → T ≤ |t| →
      ‖(x + (σ + t * Complex.I)) ^ n *
        ((π : ℂ) / Complex.sin (π * (σ + t * Complex.I))) ^ 2‖ ≤
          C * (1 + |t|) ^ (-2 : ℝ) := by
  obtain ⟨m, hm, hml⟩ := bernoulli_mellinBarnes_sin_strip_lower ha hb hab
  have hlim := Polynomial.tendsto_div_exp_atTop
    ((Polynomial.X + 1 : Polynomial ℝ) ^ (n + 2))
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at hlim
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let A : ℝ := ‖x‖ + 1
  let C : ℝ := 4 * π ^ 2 * A ^ n / m ^ 2
  refine ⟨C, max T 0, fun σ t hσa hσb ht => ?_⟩
  have htT : T ≤ |t| := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hA : 1 ≤ A := by dsimp [A]; linarith [norm_nonneg x]
  have he : (1 + |t|) ^ (n + 2) ≤ rexp (2 * π * |t|) := by
    have h := hT _ htT
    rw [div_lt_one (exp_pos _)] at h
    rw [add_comm |t| 1] at h
    refine h.le.trans (Real.exp_le_exp.mpr ?_)
    nlinarith [pi_gt_three]
  have hs : m * (rexp (π * |t|) / 2) ≤
      ‖Complex.sin (π * ((σ : ℂ) + t * Complex.I))‖ := by
    -- The sine and hyperbolic cosine bounds are imported from lean-codes.
    have hec := Real.exp_abs_div_two_le_cosh (π * t)
    rw [abs_mul, abs_of_pos pi_pos] at hec
    exact (mul_le_mul (hml σ ⟨hσa, hσb⟩) hec (by positivity) (by positivity)).trans
      (Complex.abs_sin_mul_cosh_le_norm_sin_pi σ t)
  have hn : ‖x + ((σ : ℂ) + t * Complex.I)‖ ≤ A * (1 + |t|) := by
    have hσ : |σ| ≤ 1 := by rw [abs_of_neg (lt_of_le_of_lt hσb hb)]; linarith
    calc
      _ ≤ ‖x‖ + (‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ‖x‖ + (1 + |t|) := by simpa using add_le_add_left (add_le_add_right hσ |t|) ‖x‖
      _ ≤ _ := by dsimp [A]; nlinarith [norm_nonneg x]
  calc
    _ = ‖x + ((σ : ℂ) + t * Complex.I)‖ ^ n *
        (π / ‖Complex.sin (π * ((σ : ℂ) + t * Complex.I))‖) ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos pi_pos]
    _ ≤ (A * (1 + |t|)) ^ n * (π / (m * (rexp (π * |t|) / 2))) ^ 2 := by
      gcongr
    _ = C * ((1 + |t|) ^ n / rexp (2 * π * |t|)) := by
      rw [show 2 * π * |t| = (2 : ℕ) * (π * |t|) by push_cast; ring, exp_nat_mul]
      rw [mul_pow]
      dsimp [C]
      field_simp
      ring
    _ ≤ C * (1 / (1 + |t|) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      rw [div_le_div_iff₀ (exp_pos _) (by positivity), one_mul, ← pow_add]
      exact he
    _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]

/-- The Bernoulli polynomial Mellin–Barnes integrand is integrable on every line `Re z = -c`
with `0 < c < 1`. -/
theorem integrable_bernoulliPolyB_mellinBarnes (n : ℕ) (x : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Integrable (fun t : ℝ => (x + (-c + t * Complex.I)) ^ n *
      ((π : ℂ) / Complex.sin (π * (-c + t * Complex.I))) ^ 2) := by
  obtain ⟨C, T, hC⟩ := bernoulli_mellinBarnes_tail_bound n x (a := -c) (b := -c)
    (by linarith) (by linarith) le_rfl
  obtain ⟨K, hK⟩ := Complex.exists_bound_of_tail_bound
    (f := fun z => (x + z) ^ n * ((π : ℂ) / Complex.sin (π * z)) ^ 2)
    (fun z hza hzb =>
      (differentiable_bernoulli_mellinBarnes n x (by linarith) (by linarith)).continuousAt) hC
  have hcont : Continuous (fun t : ℝ => (x + (-c + t * Complex.I)) ^ n *
      ((π : ℂ) / Complex.sin (π * (-c + t * Complex.I))) ^ 2) := by
    have hs : ∀ t : ℝ, Complex.sin (π * (-c + t * Complex.I)) ≠ 0 := fun t =>
      bernoulli_mellinBarnes_sin_ne_zero (by simp; linarith) (by simp; linarith)
    exact (by fun_prop : Continuous (fun t : ℝ => (x + (-c + t * Complex.I)) ^ n)).mul
      ((continuous_const.div (by fun_prop) hs).pow 2)
  exact (integrable_one_add_abs_rpow_neg_two.const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      simpa only [Complex.ofReal_neg] using hK (-c) t le_rfl le_rfl)

/-- Moving the vertical line within `-1 < Re z < 0` preserves the polynomial Mellin–Barnes
integral, by Cauchy’s theorem and uniform decay at infinity. -/
private lemma bernoulli_mellinBarnes_line_eq (n : ℕ) (x : ℂ) {c d : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd0 : 0 < d) (hd1 : d < 1) :
    (∫ t : ℝ, (x + (-c + t * Complex.I)) ^ n *
      ((π : ℂ) / Complex.sin (π * (-c + t * Complex.I))) ^ 2) =
    ∫ t : ℝ, (x + (-d + t * Complex.I)) ^ n *
      ((π : ℂ) / Complex.sin (π * (-d + t * Complex.I))) ^ 2 := by
  suffices h : ∀ a b : ℝ, -1 < a → a ≤ b → b < 0 →
      (∫ t : ℝ, (x + (a + t * Complex.I)) ^ n *
        ((π : ℂ) / Complex.sin (π * (a + t * Complex.I))) ^ 2) =
      ∫ t : ℝ, (x + (b + t * Complex.I)) ^ n *
        ((π : ℂ) / Complex.sin (π * (b + t * Complex.I))) ^ 2 by
    rcases le_total (-c) (-d) with hcd | hdc
    · simpa only [Complex.ofReal_neg] using h (-c) (-d) (by linarith) hcd (by linarith)
    · simpa only [Complex.ofReal_neg] using (h (-d) (-c) (by linarith) hdc (by linarith)).symm
  intro a b ha hab hb
  obtain ⟨C, T, hC⟩ := bernoulli_mellinBarnes_tail_bound n x ha hb hab
  exact Complex.integral_vertical_eq_of_tail_bound hab
    (fun z hza hzb => differentiable_bernoulli_mellinBarnes n x (by linarith) (by linarith)) hC

/-- On the central line of the strip, the sine denominator becomes the real hyperbolic cosine. -/
private lemma bernoulli_mellinBarnes_central_sin (t : ℝ) :
    Complex.sin ((π : ℂ) * (-(1 / 2) + t * Complex.I)) = -(cosh (π * t) : ℂ) := by
  rw [show (π : ℂ) * (-(1 / 2) + t * Complex.I) = -(π / 2) + (π * t) * Complex.I by ring,
    Complex.sin_add_mul_I, Complex.sin_neg, Complex.sin_pi_div_two, Complex.cos_neg,
    Complex.cos_pi_div_two]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_cosh]

/-- The zeroth half-line moment of `sech²(πt)` follows from the logistic primitive. -/
private lemma bernoulli_mellinBarnes_integral_sech_sq :
    ∫ t in Ioi (0 : ℝ), 1 / cosh (π * t) ^ 2 = 1 / π := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 2 / π / (1 + rexp (-(2 * π * t))))
      (1 / cosh (π * t) ^ 2) t := by
    intro t
    have h := ((((hasDerivAt_id t).const_mul (-(2 * π))).exp).const_add 1).inv
      (by positivity : 1 + rexp (-(2 * π) * t) ≠ 0)
    have h := h.const_mul (2 / π)
    simp only [id_eq, mul_one] at h
    convert h using 1
    · ext t; simp only [div_eq_mul_inv]; congr 3; ring
    · rw [Real.cosh_eq, show -(2 * π) * t = -(π * t) + -(π * t) by ring, exp_add,
        exp_neg]
      have he : rexp (π * t) ≠ 0 := (exp_pos _).ne'
      have hp : π ≠ 0 := pi_ne_zero
      field_simp
  have hlim : Tendsto (fun t : ℝ => 2 / π / (1 + rexp (-(2 * π * t)))) atTop (𝓝 (2 / π)) := by
    have he : Tendsto (fun t : ℝ => rexp (-(2 * π * t))) atTop (𝓝 0) := by
      exact Real.tendsto_exp_atBot.comp (by
        convert (tendsto_id.const_mul_atTop_of_neg
          (neg_neg_of_pos (by positivity : 0 < 2 * π))) using 1
        ext t; simp only [id_eq]; ring)
    convert tendsto_const_nhds.div (tendsto_const_nhds.add he)
      (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    norm_num
  have hint : IntegrableOn (fun t : ℝ => 1 / cosh (π * t) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) (fun t _ => by positivity) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hint hlim]
  simp only [mul_zero, neg_zero, exp_zero]
  field_simp
  ring

/-- Every polynomial moment of the central `sech²` kernel is integrable. -/
private lemma bernoulli_mellinBarnes_integrable_moment (n : ℕ) :
    Integrable (fun t : ℝ => (t * Complex.I) ^ n / (cosh (π * t) : ℂ) ^ 2) := by
  have h := (integrable_bernoulliPolyB_mellinBarnes n (1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num)).const_mul
    ((π : ℂ) ^ 2)⁻¹
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  convert h using 1
  ext t
  rw [bernoulli_mellinBarnes_central_sin]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

/-- An even moment of the real `sech²` kernel is twice its integral over the positive half-line. -/
private lemma bernoulli_mellinBarnes_even_moment (m : ℕ) :
    (∫ t : ℝ, t ^ (2 * m) / cosh (π * t) ^ 2) =
      2 * ∫ t in Ioi (0 : ℝ), t ^ (2 * m) / cosh (π * t) ^ 2 := by
  rw [← integral_comp_abs]
  congr 1
  ext t
  rw [show π * |t| = |π * t| by rw [abs_mul, abs_of_pos pi_pos], Real.cosh_abs]
  congr 1
  rw [pow_mul, pow_mul, sq_abs]

/-- A moment along the imaginary axis is the corresponding real `sech²` moment multiplied by
the appropriate power of `I`. -/
private lemma bernoulli_mellinBarnes_moment_ofReal (n : ℕ) :
    (∫ t : ℝ, (t * Complex.I) ^ n / (cosh (π * t) : ℂ) ^ 2) =
      Complex.I ^ n * (∫ t : ℝ, t ^ n / cosh (π * t) ^ 2 : ℝ) := by
  rw [← integral_complex_ofReal, ← integral_const_mul]
  congr 1
  ext t
  push_cast
  rw [mul_pow]
  ring

/-- The normalized even moments of the central `sech²` kernel evaluate to the Bernoulli
polynomial values at `1/2`, by the known positive half-line integrals. -/
private lemma bernoulli_mellinBarnes_moment_two_mul (m : ℕ) :
    (π / 2 : ℂ) * (∫ t : ℝ, (t * Complex.I) ^ (2 * m) / (cosh (π * t) : ℂ) ^ 2) =
      bernoulliPolyB (2 * m) (1 / 2) := by
  rw [bernoulli_mellinBarnes_moment_ofReal]
  rcases m with _ | m
  · norm_num only [mul_zero, pow_zero, one_div, one_mul]
    have hr0 := bernoulli_mellinBarnes_even_moment 0
    simp only [mul_zero, pow_zero, one_div] at hr0
    rw [hr0]
    have hi0 : (∫ t in Ioi (0 : ℝ), (cosh (π * t) ^ 2)⁻¹) = 1 / π := by
      simpa only [one_div] using bernoulli_mellinBarnes_integral_sech_sq
    rw [hi0]
    norm_num [bernoulliPolyB]
    field_simp
  · have hb := bernoulli_two_mul_eq_integral_sech_sq (n := m + 1) (by omega)
    let q : ℝ := 1 - (2 : ℝ) ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))
    have hq : q ≠ 0 := by
      dsimp [q]
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      norm_cast
      have htwo : (2 : ℝ) < 2 ^ (2 * (m + 1)) := by
        calc
          (2 : ℝ) = 2 ^ 1 := by norm_num
          _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast htwo)))
    have hbq : q * (bernoulli (2 * (m + 1)) : ℝ) =
        (-1) ^ (m + 1 + 1) * π * ∫ t in Ioi (0 : ℝ),
          t ^ (2 * (m + 1)) / cosh (π * t) ^ 2 := by
      rw [hb]
      change q * ((-1) ^ (m + 1 + 1) * π / q * _) = _
      field_simp
    rw [bernoulliPolyB_half, bernoulli_mellinBarnes_even_moment,
      pow_mul, Complex.I_sq]
    have hbqc := congrArg (Complex.ofReal) hbq
    push_cast at hbqc
    rw [pow_succ (-1 : ℂ) (m + 1)] at hbqc
    have hqc : (1 - (2 : ℂ) ^ (1 - ((2 * (m + 1) : ℕ) : ℤ))) = (q : ℂ) := by
      dsimp [q]
      push_cast
      congr 2
    rw [hqc]
    push_cast
    linear_combination hbqc

/-- Odd moments of the central `sech²` kernel vanish by reflection of the real integration
variable. -/
private lemma bernoulli_mellinBarnes_moment_two_mul_add_one (m : ℕ) :
    (∫ t : ℝ, (t * Complex.I) ^ (2 * m + 1) / (cosh (π * t) : ℂ) ^ 2) = 0 := by
  rw [bernoulli_mellinBarnes_moment_ofReal]
  have hzero : (∫ t : ℝ, t ^ (2 * m + 1) / cosh (π * t) ^ 2) = 0 := by
    have h := integral_neg_eq_self (fun t : ℝ => t ^ (2 * m + 1) / cosh (π * t) ^ 2) volume
    simp only [neg_pow, (odd_two_mul_add_one m).neg_one_pow,
      show ∀ t : ℝ, π * -t = -(π * t) by intro t; ring, cosh_neg, neg_one_mul,
      neg_div, integral_neg] at h
    linarith
  rw [hzero, Complex.ofReal_zero, mul_zero]

/-- The normalized moments of the central `sech²` kernel are the Bernoulli polynomial values
at `1/2`; odd moments vanish by symmetry. -/
private lemma bernoulli_mellinBarnes_moment (n : ℕ) :
    (π / 2 : ℂ) * (∫ t : ℝ, (t * Complex.I) ^ n / (cosh (π * t) : ℂ) ^ 2) =
      bernoulliPolyB n (1 / 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [two_mul] using bernoulli_mellinBarnes_moment_two_mul m
  · rw [bernoulli_mellinBarnes_moment_two_mul_add_one, mul_zero]
    rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      bernoulliPolyB_ofReal, bernoulliFun_eval_half_eq_zero, Complex.ofReal_zero]

/-- Expanding a polynomial against the central `sech²` kernel gives the Bernoulli addition
formula centered at `1/2`. -/
private lemma bernoulli_mellinBarnes_central_polynomial (n : ℕ) (z : ℂ) :
    (π / 2 : ℂ) * (∫ t : ℝ, (z + t * Complex.I) ^ n / (cosh (π * t) : ℂ) ^ 2) =
      bernoulliPolyB n (z + 1 / 2) := by
  rw [add_comm z (1 / 2), bernoulliPolyB_add]
  have heq : (fun t : ℝ => (z + t * Complex.I) ^ n / (cosh (π * t) : ℂ) ^ 2) =
      fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * z ^ (n - k) *
        ((t * Complex.I) ^ k / (cosh (π * t) : ℂ) ^ 2) := by
    ext t
    rw [add_comm z _, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    ring
  rw [heq, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul]
    calc
      _ = (n.choose k : ℂ) * ((π / 2 : ℂ) *
          (∫ t : ℝ, (t * Complex.I) ^ k / (cosh (π * t) : ℂ) ^ 2)) * z ^ (n - k) := by ring
      _ = _ := by rw [bernoulli_mellinBarnes_moment]
  · intro k hk
    exact (bernoulli_mellinBarnes_integrable_moment k).const_mul _

/-- **Mellin–Barnes integral, DLMF 24.7.11**: for `0 < c < 1` and complex `x`,
`Bₙ(x) = (1/(2πi)) ∫_{-c-i∞}^{-c+i∞} (x+t)ⁿ (π/sin(πt))² dt`, written along `t = -c + is`. -/
@[dlmf 24.7.E11]
theorem bernoulliPolyB_eq_mellinBarnes (n : ℕ) (x : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    bernoulliPolyB n x = 1 / (2 * π) * ∫ s : ℝ, (x + (-c + s * Complex.I)) ^ n *
      ((π : ℂ) / Complex.sin (π * (-c + s * Complex.I))) ^ 2 := by
  rw [bernoulli_mellinBarnes_line_eq n x hc0 hc1 (d := 1 / 2) (by norm_num) (by norm_num)]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have heq : (fun t : ℝ => (x + (-(1 / 2) + t * Complex.I)) ^ n *
        ((π : ℂ) / Complex.sin (π * (-(1 / 2) + t * Complex.I))) ^ 2) =
      fun t : ℝ => (π : ℂ) ^ 2 * ((x - 1 / 2 + t * Complex.I) ^ n /
        (cosh (π * t) : ℂ) ^ 2) := by
    ext t
    rw [bernoulli_mellinBarnes_central_sin]
    ring
  rw [heq, integral_const_mul, ← mul_assoc,
    show (1 / (2 * π) : ℂ) * (π : ℂ) ^ 2 = π / 2 by field_simp,
    bernoulli_mellinBarnes_central_polynomial, sub_add_cancel]

end DLMF.BernoulliEuler
