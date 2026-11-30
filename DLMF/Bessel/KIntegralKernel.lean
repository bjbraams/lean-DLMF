/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import ToMathlib.Analysis.SpecialFunctions.RamanujanMaster
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# The kernel and moments of the `K_ν` integral representation

The kernel of the `K_ν` integrals, its bounds and its moments, the modified Bessel equation for
the moment integral and the constancy of its Wronskian combinations.

## Main definitions

* `besselKKernel`: the kernel `exp(-z cosh t + νt)`.
* `besselKMoment`: the moments `Ψ_j(ν, z) = ∫_ℝ cosh^j t · e^{-z cosh t + νt} dt`.
* `besselKMomentWronskian`: the combination `z (Φ g' - Φ' g)` with `Φ = Ψ₀`.

## Main results

* `hasDerivAt_besselKMoment`: `∂_z Ψ_j = -Ψ_{j+1}`.
* `besselKMoment_ode`: the moment integral solves the modified Bessel equation.
* `besselKMomentWronskian_const`: the Wronskian combination is constant on the right half-plane.
* `besselKMoment_neg_order`: the moments are even in the order.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Bessel

/-- The kernel `exp(-z cosh t + ν t)` of the integral `K_ν(z) = ½ ∫_ℝ e^{-z cosh t + νt} dt`. -/
@[expose]
def besselKKernel (ν z : ℂ) (t : ℝ) : ℂ := exp (-(z * (Real.cosh t : ℂ)) + ν * t)

/-- Identity under the stated parameter and domain assumptions: `‖besselKKernel ν z t‖ = Real.exp
(-(z.re * Real.cosh t) + ν.re * t)`. -/
theorem norm_besselKKernel (ν z : ℂ) (t : ℝ) :
    ‖besselKKernel ν z t‖ = Real.exp (-(z.re * Real.cosh t) + ν.re * t) := by
  simp [besselKKernel, Complex.norm_exp]

/-- The function `(besselKKernel ν z)` is continuous. -/
theorem continuous_besselKKernel (ν z : ℂ) : Continuous (besselKKernel ν z) := by
  unfold besselKKernel; fun_prop

/-- Estimate under the stated parameter and domain assumptions: `Real.cosh t ≤ Real.exp |t|`. -/
theorem BesselKIntegral.cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|t|) ≤ Real.exp |t| := Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  linarith

/-- Estimate under the stated parameter and domain assumptions: `t ^ 2 / 4 ≤ Real.cosh t`. -/
theorem BesselKIntegral.sq_div_four_le_cosh (t : ℝ) : t ^ 2 / 4 ≤ Real.cosh t := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  have := Real.exp_abs_div_two_le_cosh t
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [abs_nonneg t]

/-- The Gaussian majorant of the kernel. -/
theorem BesselKIntegral.exp_neg_mul_cosh_add_le {c M : ℝ} (hc : 0 < c) (t : ℝ) :
    Real.exp (-(c * Real.cosh t) + M * |t|) ≤
      Real.exp (2 * M ^ 2 / c) * Real.exp (-(c / 8) * t ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := BesselKIntegral.sq_div_four_le_cosh t
  have h2 : M * |t| ≤ c / 8 * t ^ 2 + 2 * M ^ 2 / c := by
    have h3 : 0 ≤ (c / 8) * (|t| - 4 * M / c) ^ 2 := by positivity
    have h4 : |t| ^ 2 = t ^ 2 := sq_abs t
    have : (c / 8) * (|t| - 4 * M / c) ^ 2 = c / 8 * t ^ 2 + 2 * M ^ 2 / c - M * |t| := by
      field_simp
      rw [← h4]
      ring
    linarith
  nlinarith

/-- The kernel `(fun t : ℝ => Real.exp (-(c * Real.cosh t) + M * |t|))` is integrable. -/
theorem BesselKIntegral.integrable_exp_neg_mul_cosh_add {c M : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * Real.cosh t) + M * |t|)) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 8)).const_mul
    (Real.exp (2 * M ^ 2 / c))).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simpa [neg_mul] using BesselKIntegral.exp_neg_mul_cosh_add_le (M := M) hc t

/-- Uniform bound for `cosh^j t · e^{-z cosh t + νt}`. -/
theorem norm_cosh_pow_mul_besselKKernel_le {ν z : ℂ} {c M : ℝ} (hz : c ≤ z.re)
    (hν : |ν.re| ≤ M) (j : ℕ) (t : ℝ) :
    ‖(Real.cosh t : ℂ) ^ j * besselKKernel ν z t‖ ≤
      Real.exp (-(c * Real.cosh t) + (M + j) * |t|) := by
  rw [norm_mul, norm_pow, norm_besselKKernel, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos t)]
  have hc1 : Real.cosh t ^ j ≤ Real.exp (j * |t|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.cosh_pos t).le (BesselKIntegral.cosh_le_exp_abs t) j
  have hc2 : Real.exp (-(z.re * Real.cosh t) + ν.re * t) ≤
      Real.exp (-(c * Real.cosh t) + M * |t|) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c * Real.cosh t ≤ z.re * Real.cosh t :=
      mul_le_mul_of_nonneg_right hz (Real.cosh_pos t).le
    have h2 : ν.re * t ≤ M * |t| := by
      calc ν.re * t ≤ |ν.re * t| := le_abs_self _
        _ = |ν.re| * |t| := abs_mul _ _
        _ ≤ M * |t| := mul_le_mul_of_nonneg_right hν (abs_nonneg t)
    linarith
  calc Real.cosh t ^ j * Real.exp (-(z.re * Real.cosh t) + ν.re * t)
      ≤ Real.exp (j * |t|) * Real.exp (-(c * Real.cosh t) + M * |t|) :=
        mul_le_mul hc1 hc2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(c * Real.cosh t) + (M + j) * |t|) := by rw [← Real.exp_add]; ring_nf

/-- The moments `Ψ_j(ν, z) = ∫_ℝ cosh^j t · e^{-z cosh t + νt} dt`. -/
@[expose]
def besselKMoment (j : ℕ) (ν z : ℂ) : ℂ := ∫ t : ℝ, (Real.cosh t : ℂ) ^ j * besselKKernel ν z t

/-- The kernel `(fun t : ℝ => (Real.cosh t : ℂ) ^ j * besselKKernel ν z t)` is integrable. -/
theorem integrable_cosh_pow_mul_besselKKernel {ν z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    Integrable (fun t : ℝ => (Real.cosh t : ℂ) ^ j * besselKKernel ν z t) :=
  (BesselKIntegral.integrable_exp_neg_mul_cosh_add (M := |ν.re| + j) hz).mono'
    (by unfold besselKKernel; fun_prop)
    (Eventually.of_forall fun t => norm_cosh_pow_mul_besselKKernel_le le_rfl le_rfl j t)

/-- The kernel `(besselKKernel ν z)` is integrable. -/
theorem integrable_besselKKernel {ν z : ℂ} (hz : 0 < z.re) :
    Integrable (besselKKernel ν z) := by
  simpa using integrable_cosh_pow_mul_besselKKernel (ν := ν) hz 0

/-- `∂_z Ψ_j = -Ψ_{j+1}` on the right half-plane. -/
theorem hasDerivAt_besselKMoment (j : ℕ) (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselKMoment j ν) (-besselKMoment (j + 1) ν z) z := by
  have hε : 0 < z.re / 2 := half_pos hz
  have hball : ∀ w ∈ Metric.ball z (z.re / 2), z.re / 2 ≤ w.re := by
    intro w hw
    have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa using Complex.abs_re_le_norm (w - z)
    have h2 : ‖w - z‖ < z.re / 2 := by simpa [dist_eq_norm] using hw
    have := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w t => (Real.cosh t : ℂ) ^ j * besselKKernel ν w t)
    (F' := fun w t => -((Real.cosh t : ℂ) ^ (j + 1) * besselKKernel ν w t))
    (x₀ := z) (bound := fun t =>
        Real.exp (-(z.re / 2 * Real.cosh t) + (|ν.re| + (j + 1 : ℕ)) * |t|))
    (Metric.ball_mem_nhds z hε) (Eventually.of_forall fun w => by unfold besselKKernel; fun_prop)
    (integrable_cosh_pow_mul_besselKKernel hz j)
    (by unfold besselKKernel; fun_prop)
    (Eventually.of_forall fun t w hw => by
      rw [norm_neg]
      exact norm_cosh_pow_mul_besselKKernel_le (hball w hw) le_rfl (j + 1) t)
    (BesselKIntegral.integrable_exp_neg_mul_cosh_add hε)
    (Eventually.of_forall fun t w _ => by
      have h1 : HasDerivAt (fun w : ℂ => -(w * (Real.cosh t : ℂ)) + ν * t)
          (-(Real.cosh t : ℂ)) w := by
        simpa using ((hasDerivAt_id w).mul_const (Real.cosh t : ℂ)).neg.add_const (ν * t)
      have h2 := (h1.cexp).const_mul ((Real.cosh t : ℂ) ^ j)
      unfold besselKKernel
      convert h2 using 1
      ring)
  rw [integral_neg] at h
  exact h.2

/-- `Ψ_j(ν, z)` is entire in `ν` for fixed `z` with `Re z > 0`. -/
theorem differentiable_besselKMoment_order (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ fun ν => besselKMoment j ν z := by
  rw [← differentiableOn_univ]
  refine Complex.differentiableOn_integral_of_locally_dominated isOpen_univ
    (fun ν _ => by unfold besselKKernel; fun_prop)
    (Eventually.of_forall fun t => ?_) (fun ν _ => ?_)
  · unfold besselKKernel
    exact (Differentiable.const_mul (by fun_prop) _).differentiableOn
  · refine ⟨Metric.ball ν 1, Metric.ball_mem_nhds ν one_pos,
      fun t => Real.exp (-(z.re * Real.cosh t) + (|ν.re| + 1 + j) * |t|),
      BesselKIntegral.integrable_exp_neg_mul_cosh_add hz, Eventually.of_forall fun t y hy => ?_⟩
    refine norm_cosh_pow_mul_besselKKernel_le le_rfl ?_ j t
    have h1 : |y.re - ν.re| ≤ ‖y - ν‖ := by simpa using Complex.abs_re_le_norm (y - ν)
    have h2 : ‖y - ν‖ < 1 := by simpa [dist_eq_norm] using hy
    have := abs_sub_abs_le_abs_sub y.re ν.re
    linarith

/-- Limit formula in the specified filter: `Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atTop (𝓝
0) ∧ Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atBot (𝓝 0)`. -/
theorem BesselKIntegral.tendsto_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h2 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
    have := h1.comp tendsto_neg_atBot_atTop
    refine this.congr fun t => ?_
    simp
  exact ⟨Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (h1.const_mul_atTop hb)).congr fun t => by simp),
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (h2.const_mul_atTop hb)).congr fun t => by simp)⟩

/-- Functions dominated by `C cosh t · |e^{-z cosh t + νt}|` vanish at both ends. -/
theorem tendsto_of_norm_le_cosh_mul_besselKKernel {ν z : ℂ} (hz : 0 < z.re) {f : ℝ → ℂ} {C : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ C * ‖(Real.cosh t : ℂ) ^ 1 * besselKKernel ν z t‖) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  have hb : ∀ t, ‖f t‖ ≤ C * (Real.exp (2 * (|ν.re| + (1 : ℕ)) ^ 2 / z.re) *
      Real.exp (-(z.re / 8) * t ^ 2)) := fun t => by
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hf 0)
      by_contra h
      push Not at h
      have h0 : 0 < ‖(Real.cosh 0 : ℂ) ^ 1 * besselKKernel ν z 0‖ := by
        simp [besselKKernel, Complex.exp_ne_zero]
      nlinarith
    refine (hf t).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (norm_cosh_pow_mul_besselKKernel_le le_rfl le_rfl 1 t).trans
      (BesselKIntegral.exp_neg_mul_cosh_add_le hz t)
  obtain ⟨h1, h2⟩ := BesselKIntegral.tendsto_exp_neg_mul_sq (by positivity : 0 < z.re / 8)
  constructor
  · refine squeeze_zero_norm hb ?_
    simpa using (h1.const_mul _).const_mul C
  · refine squeeze_zero_norm hb ?_
    simpa using (h2.const_mul _).const_mul C

/-- The boundary function `H(t) = -(z sinh t + ν) e^{-z cosh t + νt}` of the integration by
parts behind the modified Bessel equation. -/
theorem hasDerivAt_besselKKernel_boundary (ν z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(z * (Real.sinh s : ℂ) + ν) * besselKKernel ν z s)
      (z ^ 2 * (Real.cosh t : ℂ) ^ 2 * besselKKernel ν z t -
        z * ((Real.cosh t : ℂ) ^ 1 * besselKKernel ν z t) -
        (z ^ 2 + ν ^ 2) * ((Real.cosh t : ℂ) ^ 0 * besselKKernel ν z t)) t := by
  have hsinh : HasDerivAt (fun s : ℝ => (Real.sinh s : ℂ)) (Real.cosh t : ℂ) t := by
    simpa using (Real.hasDerivAt_sinh t).ofReal_comp
  have hcosh : HasDerivAt (fun s : ℝ => (Real.cosh s : ℂ)) (Real.sinh t : ℂ) t := by
    simpa using (Real.hasDerivAt_cosh t).ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hk : HasDerivAt (besselKKernel ν z)
      ((-(z * (Real.sinh t : ℂ)) + ν) * besselKKernel ν z t) t := by
    have := ((hcosh.const_mul z).neg.add (hlin.const_mul ν)).cexp
    unfold besselKKernel
    convert this using 1
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have := ((hsinh.const_mul z).add_const ν).neg.mul hk
  convert this using 1
  have hc : (Real.cosh t : ℂ) ^ 2 = (Real.sinh t : ℂ) ^ 2 + 1 := by
    have := Real.cosh_sq t
    exact_mod_cast this
  rw [hc]
  simp only [Pi.neg_apply]
  ring

/-- The moments satisfy the modified Bessel equation:
`z² Ψ₂ - z Ψ₁ - (z² + ν²) Ψ₀ = 0`. -/
theorem besselKMoment_ode (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * besselKMoment 2 ν z - z * besselKMoment 1 ν z -
      (z ^ 2 + ν ^ 2) * besselKMoment 0 ν z = 0 := by
  have hi := fun j => integrable_cosh_pow_mul_besselKKernel (ν := ν) hz j
  have hlim := tendsto_of_norm_le_cosh_mul_besselKKernel (ν := ν) hz
    (f := fun s : ℝ => -(z * (Real.sinh s : ℂ) + ν) * besselKKernel ν z s)
    (C := ‖z‖ + ‖ν‖) fun t => by
      rw [norm_mul, norm_neg, pow_one, norm_mul]
      have h1 : ‖z * (Real.sinh t : ℂ) + ν‖ ≤ (‖z‖ + ‖ν‖) * ‖(Real.cosh t : ℂ)‖ := by
        have hs : ‖(Real.sinh t : ℂ)‖ ≤ ‖(Real.cosh t : ℂ)‖ := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.cosh_pos t)]
          rw [Real.abs_sinh, ← Real.cosh_abs]
          exact (Real.sinh_lt_cosh (x := |t|)).le
        have hc1 : 1 ≤ ‖(Real.cosh t : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
          exact Real.one_le_cosh t
        calc ‖z * (Real.sinh t : ℂ) + ν‖ ≤ ‖z‖ * ‖(Real.sinh t : ℂ)‖ + ‖ν‖ := by
              simpa [norm_mul] using norm_add_le (z * (Real.sinh t : ℂ)) ν
          _ ≤ ‖z‖ * ‖(Real.cosh t : ℂ)‖ + ‖ν‖ * ‖(Real.cosh t : ℂ)‖ := by
              gcongr
              nlinarith [norm_nonneg ν]
          _ = _ := by ring
      calc ‖z * (Real.sinh t : ℂ) + ν‖ * ‖besselKKernel ν z t‖
          ≤ (‖z‖ + ‖ν‖) * ‖(Real.cosh t : ℂ)‖ * ‖besselKKernel ν z t‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_besselKKernel_boundary ν z)
    ((((hi 2).const_mul (z ^ 2)).sub ((hi 1).const_mul z)).sub ((hi 0).const_mul (z ^ 2 + ν ^ 2))
      |>.congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring))
    hlim.2 hlim.1
  have hA : Integrable (fun t : ℝ => z ^ 2 * (Real.cosh t : ℂ) ^ 2 * besselKKernel ν z t) :=
    ((hi 2).const_mul (z ^ 2)).congr (Eventually.of_forall fun t => by simp only; ring)
  have hB := (hi 1).const_mul z
  have hC := (hi 0).const_mul (z ^ 2 + ν ^ 2)
  have e1 := integral_sub (μ := volume) (hA.sub hB) hC
  have e2 := integral_sub (μ := volume) hA hB
  simp only [Pi.sub_apply] at e1 e2
  rw [sub_self, e1, e2, integral_const_mul, integral_const_mul] at h
  unfold besselKMoment
  rw [← h, ← integral_const_mul]
  congr 3
  funext t
  ring

/-- The open right half-plane. -/
abbrev kIntRightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

/-- The indicated domain is open: `IsOpen kIntRightHalfPlane`. -/
theorem isOpen_kIntRightHalfPlane : IsOpen kIntRightHalfPlane :=
    isOpen_lt continuous_const continuous_re

/-- The stated relation follows from the given hypotheses: `kIntRightHalfPlane ⊆ slitPlane`. -/
theorem kIntRightHalfPlane_subset_slitPlane : kIntRightHalfPlane ⊆ slitPlane :=
    fun _ hz => Or.inl hz

/-- The Wronskian-type combination `z (Φ g' - Φ' g)` of the moment integral `Φ = Ψ₀` with a
solution `g` of the modified Bessel equation. -/
@[expose]
def besselKMomentWronskian (ν : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (besselKMoment 0 ν z * deriv g z + besselKMoment 1 ν z * g z)

/-- For any solution `g` of the modified Bessel equation on the slit plane, the combination
`z (Φ g' - Φ' g)` is constant on the right half-plane. -/
theorem besselKMomentWronskian_const (ν : ℂ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g slitPlane)
    (hode : ∀ z ∈ slitPlane, z ^ 2 * iteratedDeriv 2 g z + z * deriv g z -
      (z ^ 2 + ν ^ 2) * g z = 0) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    besselKMomentWronskian ν g z = besselKMomentWronskian ν g w := by
  have hderiv : ∀ u ∈ kIntRightHalfPlane, HasDerivAt (besselKMomentWronskian ν g) 0 u := by
    intro u hu
    have hu' : (0 : ℝ) < u.re := hu
    have hus := kIntRightHalfPlane_subset_slitPlane hu
    have hu0 := slitPlane_ne_zero hus
    have hga : AnalyticAt ℂ g u := hg.analyticAt (isOpen_slitPlane.mem_nhds hus)
    have hg1 : HasDerivAt g (deriv g u) u := hga.differentiableAt.hasDerivAt
    have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hga.deriv.differentiableAt.hasDerivAt
    have h0 := hasDerivAt_besselKMoment 0 ν hu'
    have h1 := hasDerivAt_besselKMoment 1 ν hu'
    have hW := (hasDerivAt_id u).mul ((h0.mul hg2).add (h1.mul hg1))
    unfold besselKMomentWronskian
    refine hW.congr_deriv ?_
    have hode' := hode u hus
    have hmom := besselKMoment_ode ν hu'
    simp only [id, Pi.add_apply, Pi.mul_apply, zero_add, Nat.reduceAdd]
    refine mul_left_cancel₀ hu0 ?_
    linear_combination besselKMoment 0 ν u * hode' - g u * hmom
  exact isOpen_kIntRightHalfPlane.is_const_of_deriv_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected
    (fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hderiv u hu).deriv) hz hw

/-- `Φ_{-ν} = Φ_ν`. -/
theorem besselKMoment_neg_order (j : ℕ) (ν z : ℂ) :
    besselKMoment j (-ν) z = besselKMoment j ν z := by
  unfold besselKMoment
  rw [← integral_neg_eq_self]
  congr 1
  funext t
  simp only [besselKKernel, Real.cosh_neg, ofReal_neg]
  ring_nf

/-- The pointwise identity behind the shift `t ↦ t - log(x/2)` and the substitution `v = e^t`:
`e^u g(e^u) = (x/2)^ν e^{-x cosh(u - log(x/2)) + ν(u - log(x/2))}` for the Schläfli integrand `g`.
-/
theorem exp_smul_kSchlafli_eq {x : ℝ} (hx : 0 < x) (ν : ℂ) (u : ℝ) :
    Real.exp u • (exp (-((Real.exp u : ℝ) : ℂ) - (x : ℂ) ^ 2 / (4 * ((Real.exp u : ℝ) : ℂ))) *
      ((Real.exp u : ℝ) : ℂ) ^ (ν - 1)) =
      ((x : ℂ) / 2) ^ ν * besselKKernel ν x (u + -Real.log (x / 2)) := by
  set L := Real.log (x / 2) with hL
  have hx2 : (0 : ℝ) < x / 2 := by positivity
  have hpow : ((x : ℂ) / 2) ^ ν = exp (ν * L) := by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (by exact_mod_cast hx2.ne'), ← ofReal_log hx2.le, mul_comm]
  rw [hpow]
  have hexpL : Real.exp L = x / 2 := by rw [hL, Real.exp_log hx2]
  have hcosh : x * Real.cosh (u + -L) = Real.exp u + x ^ 2 / 4 * Real.exp (-u) := by
    rw [Real.cosh_eq, show -(u + -L) = -u + L by ring, Real.exp_add, Real.exp_add, Real.exp_neg L,
      hexpL]
    field_simp
    ring
  have hev : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  have hcp : ((Real.exp u : ℝ) : ℂ) ^ (ν - 1) = exp ((ν - 1) * u) := by
    rw [cpow_def_of_ne_zero hev, ← ofReal_log (Real.exp_pos u).le, Real.log_exp]
    ring_nf
  symm
  simp only [besselKKernel, real_smul]
  rw [hcp, ← exp_add, ← exp_add, ofReal_exp, ← exp_add]
  congr 1
  have hc : (x : ℂ) * (Real.cosh (u + -L) : ℂ) = exp u + (x : ℂ) ^ 2 / 4 * exp (-(u : ℂ)) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hcosh
    push_cast at this
    rw [← this]
    push_cast
    rfl
  rw [hc, Complex.exp_neg]
  have he : exp (u : ℂ) ≠ 0 := exp_ne_zero _
  push_cast
  field_simp
  ring

/-- After the shift `t ↦ t - log(x/2)` and the substitution `v = e^t`, the moment integral
becomes the Schläfli form `(x/2)^ν Φ_ν(x) = ∫₀^∞ e^{-v - x²/(4v)} v^{ν-1} dv`. -/
theorem cpow_mul_besselKMoment_eq {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((x : ℂ) / 2) ^ ν * besselKMoment 0 ν x =
      ∫ v : ℝ in Ioi 0, exp (-(v : ℂ) - (x : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1) := by
  unfold besselKMoment
  rw [← integral_const_mul, ← integral_add_right_eq_self (μ := volume) _ (-Real.log (x / 2)),
    ← integral_comp_exp]
  congr 1
  funext u
  rw [exp_smul_kSchlafli_eq hx ν u, pow_zero, one_mul]

/-- The Schläfli integrand is integrable on `(0, ∞)` for `x > 0` and every complex `ν`. -/
theorem integrableOn_kSchlafli_real {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    IntegrableOn (fun v : ℝ => exp (-(v : ℂ) - (x : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1))
      (Ioi 0) := by
  rw [← integrable_comp_exp]
  have hxr : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  refine (((integrable_besselKKernel (ν := ν) hxr).comp_add_right
    (-Real.log (x / 2))).const_mul (((x : ℂ) / 2) ^ ν)).congr (Eventually.of_forall fun u => ?_)
  exact (exp_smul_kSchlafli_eq hx ν u).symm

/-- The leading small-argument behaviour `(x/2)^ν Φ_ν(x) → Γ(ν)` for `Re ν > 0`. -/
theorem tendsto_cpow_mul_besselKMoment {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselKMoment 0 ν x) (𝓝[>] 0)
      (𝓝 (Gamma ν)) := by
  have heq : (fun x : ℝ => ∫ v : ℝ in Ioi 0,
      exp (-(v : ℂ) - (x : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1)) =ᶠ[𝓝[>] 0]
      (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselKMoment 0 ν x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (cpow_mul_besselKMoment_eq hx ν).symm
  refine Tendsto.congr' heq ?_
  rw [Gamma_eq_integral hν, GammaIntegral]
  have hint := Real.GammaIntegral_convergent (s := ν.re) hν
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => Real.exp (-v) * v ^ (ν.re - 1)) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable fun v : ℝ =>
      exp (-(v : ℂ) - (x : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : (0 : ℝ) < v := hv
    rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hv0]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ ((x : ℂ) ^ 2 / (4 * v)).re := by
      rw [show (x : ℂ) ^ 2 / (4 * v) = ((x ^ 2 / (4 * v) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      positivity
    simp only [sub_re, neg_re, ofReal_re]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hc : Continuous fun x : ℝ => exp (-(v : ℂ) - (x : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1) :=
      by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [ofReal_exp]

/-- The map `(fun x : ℝ => regularizedHGFun (∅ : Multiset ℂ) {c} ((x : ℂ) ^ 2 / 4))` tends to `(𝓝
(1 / Gamma c))` along `(𝓝[>] 0)`. -/
theorem BesselKIntegral.tendsto_regularized0F1_sq_div_four (c : ℂ) :
    Tendsto (fun x : ℝ => regularizedHGFun (∅ : Multiset ℂ) {c} ((x : ℂ) ^ 2 / 4)) (𝓝[>] 0)
      (𝓝 (1 / Gamma c)) := by
  have hc := continuous_regularized0F1.comp
    (by fun_prop : Continuous fun x : ℝ => (c, (x : ℂ) ^ 2 / 4))
  simp only [Function.comp_def] at hc
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : regularizedHGFun (∅ : Multiset ℂ) {c} (((0 : ℝ) : ℂ) ^ 2 / 4) = 1 / Gamma c := by
    rw [show (((0 : ℝ) : ℂ) ^ 2 / 4) = 0 by simp, Complex.regularizedHGFun_zero,
      regularizedHGFunCoeff_empty]
    simp
  rwa [h0] at this

/-- Nonvanishing under the stated hypotheses: `((x : ℂ) / 2) ^ ν ≠ 0`. -/
theorem BesselKIntegral.cpow_ofReal_div_two_ne_zero {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((x : ℂ) / 2) ^ ν ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (by exact_mod_cast hx.ne') two_ne_zero))

/-- `(x/2)^ν I_{-ν}(x) → 1/Γ(1-ν)` as `x → 0⁺`. -/
theorem tendsto_cpow_mul_besselI_neg (ν : ℂ) :
    Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselI (-ν) x) (𝓝[>] 0)
      (𝓝 (1 / Gamma (1 - ν))) := by
  have h := BesselKIntegral.tendsto_regularized0F1_sq_div_four (-ν + 1)
  rw [show -ν + 1 = 1 - ν by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  unfold besselI
  rw [cpow_neg, ← mul_assoc,
      mul_inv_cancel₀ (BesselKIntegral.cpow_ofReal_div_two_ne_zero hx' ν), one_mul,
    show -ν + 1 = 1 - ν by ring]

/-- `(x/2)^ν I_ν(x) → 0` as `x → 0⁺` when `Re ν > 0`. -/
theorem tendsto_cpow_mul_besselI {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselI ν x) (𝓝[>] 0) (𝓝 0) := by
  have h := BesselKIntegral.tendsto_regularized0F1_sq_div_four (ν + 1)
  have hp : Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun x : ℝ => (x / 2) ^ (2 * ν.re)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => (x / 2) ^ (2 * ν.re)) 0 :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp
          (continuousAt_id.div_const 2)
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow (by linarith : (2 * ν.re) ≠ 0)] using this
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have := hp.mul h
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  unfold besselI
  rw [← mul_assoc, ← cpow_add _ _ (div_ne_zero (by exact_mod_cast hx'.ne') two_ne_zero), two_mul]

/-- Differentiability throughout the specified domain: `DifferentiableOn ℂ (besselK ν) slitPlane`.
-/
theorem differentiableOn_besselK_slitPlane (ν : ℂ) : DifferentiableOn ℂ (besselK ν) slitPlane :=
  fun _ hz => (hasDerivAt_besselK ν hz).differentiableAt.differentiableWithinAt

/-- Differentiability throughout the specified domain: `DifferentiableOn ℂ (besselI ν) slitPlane`.
-/
theorem differentiableOn_besselI_slitPlane (ν : ℂ) : DifferentiableOn ℂ (besselI ν) slitPlane :=
  fun _ hz => (analyticAt_besselI ν hz).differentiableAt.differentiableWithinAt

end DLMF.Bessel
