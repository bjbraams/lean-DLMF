/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.VerticalBounds
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral

import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.BetaFunction.Cosine
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible

/-!
# Barnes integrals of the Gamma function (DLMF 5.13.1–5.13.3)

Barnes's beta integral, the vertical integral of `|Γ(a + it)|²`, and Barnes's first lemma.
Vertical integrals are taken along `s = σ + it`, so DLMF's `1/(2πi) ds` is `1/(2π) dt`.

## Main definitions

* `normSqHalfB`: `Γ(α + is/2) Γ(α - is/2)`, the integrand of 5.13.2 in the variable `s = 2t`.

## Main results

* `mellin_barnes_beta`: Barnes's beta integral (DLMF 5.13.1).
* `mellin_barnes_norm_sq`: `(1/2π) ∫ |Γ(a + it)|² e^{(2b - π)t} dt = Γ(2a)/(2 sin b)^{2a}`
  (DLMF 5.13.2).
* `mellin_barnes_four`: Barnes's first lemma (DLMF 5.13.3).
-/

public section

open Complex MeasureTheory Filter

open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.Gamma

/-- DLMF 5.13.1, Barnes's beta integral: `(1/2π) ∫ Γ(s + a) Γ(b - s) x^(-s) dt = Γ(a + b) x^a / (1 +
x)^(a+b)` along `s = σ + it` with `-Re a < σ < Re b`. -/
@[dlmf 5.13.E1]
theorem mellin_barnes_beta {a b : ℂ} {x σ : ℝ}
    (hx : 0 < x) (hσa : -a.re < σ) (hσb : σ < b.re) :
    (1 / (2 * π)) * ∫ t : ℝ,
        Complex.Gamma (σ + I * t + a) * Complex.Gamma (b - (σ + I * t)) *
          (x : ℂ) ^ (-(σ + I * t)) =
      Complex.Gamma (a + b) * (x : ℂ) ^ a / (1 + (x : ℂ)) ^ (a + b) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := Gamma_mul_one_add_cpow_neg (a := a + b) (σ := σ + a.re) (by linarith)
    (by simp only [add_re]; linarith) hx
  have htr := integral_add_right_eq_self (μ := volume) (fun y : ℝ =>
    Complex.Gamma (((σ + a.re : ℝ) : ℂ) + y * I) *
      Complex.Gamma (a + b - (((σ + a.re : ℝ) : ℂ) + y * I)) *
      (x : ℂ) ^ (-(((σ + a.re : ℝ) : ℂ) + y * I))) a.im
  rw [← htr] at h
  have hpt : ∀ t : ℝ, Complex.Gamma (((σ + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * I) *
      Complex.Gamma (a + b - (((σ + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * I)) *
      (x : ℂ) ^ (-(((σ + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * I)) =
      (x : ℂ) ^ (-a) * (Complex.Gamma (σ + I * t + a) * Complex.Gamma (b - (σ + I * t)) *
        (x : ℂ) ^ (-(σ + I * t))) := by
    intro t
    have e : ((σ + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * I = σ + I * t + a := by
      apply Complex.ext <;> simp
    rw [e, show a + b - (σ + I * t + a) = b - (σ + I * t) by ring,
      show -((σ : ℂ) + I * t + a) = -a + -(σ + I * t) by ring, cpow_add _ _ hx0]
    ring
  simp only [hpt] at h
  rw [integral_const_mul] at h
  have hxa : (x : ℂ) ^ a * (x : ℂ) ^ (-a) = 1 := by
    rw [← cpow_add _ _ hx0, add_neg_cancel, cpow_zero]
  have h1 : ((1 + x : ℝ) : ℂ) = 1 + (x : ℂ) := by push_cast; ring
  rw [h1, cpow_neg] at h
  generalize (∫ t : ℝ, Complex.Gamma (σ + I * t + a) * Complex.Gamma (b - (σ + I * t)) *
    (x : ℂ) ^ (-(σ + I * t))) = J at h ⊢
  linear_combination (-(x : ℂ) ^ a) * h - (1 / (2 * π) * J) * hxa

/-! ### The integral 5.13.2

With `s = 2t`, `mellin_barnes_beta` at `σ = 0`, `a = b = α` and `x = v⁻²` reads
`∫ Γ(α + is/2) Γ(α - is/2) v^{is} ds = 4π Γ(2α) (v + 1/v)^{-2α}` for `v > 0`. Both sides are
holomorphic for `re v > 0`, and 5.13.2 is the value at `v = e^{i(π/2 - b)}`. -/
/-- `Γ(α + is/2) Γ(α - is/2)`, the integrand of 5.13.2 in the variable `s = 2t`. -/
@[expose]
def normSqHalfB (α : ℝ) (s : ℝ) : ℂ :=
  Complex.Gamma (α + I * ((s : ℂ) / 2)) * Complex.Gamma (α - I * ((s : ℂ) / 2))

/-- `s ↦ Γ(α + is/2) Γ(α - is/2)` is continuous for `α > 0`. -/
theorem continuous_normSqHalfB {α : ℝ} (hα : 0 < α) : Continuous (normSqHalfB α) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : ContinuousAt Complex.Gamma ((α : ℂ) + I * ((s : ℂ) / 2)) :=
    continuousAt_Gamma_of_re_pos (by simpa using hα)
  have h2 : ContinuousAt Complex.Gamma ((α : ℂ) - I * ((s : ℂ) / 2)) :=
    continuousAt_Gamma_of_re_pos (by simpa using hα)
  exact (h1.comp (f := fun s : ℝ => (α : ℂ) + I * ((s : ℂ) / 2)) (by fun_prop)).mul
    (h2.comp (f := fun s : ℝ => (α : ℂ) - I * ((s : ℂ) / 2)) (by fun_prop))

/-- `Γ(α + is/2) Γ(α - is/2)` is bounded by `C(1 + |s|)^K e^(-π|s|/2)` for `α > 0`. -/
theorem exists_norm_normSqHalfB_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ s : ℝ,
      ‖normSqHalfB α s‖ ≤ C * (1 + |s|) ^ K * Real.exp (-(π * |s|) / 2) := by
  obtain ⟨C, K, hC⟩ := exists_norm_Gamma_le hα
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0); simpa using this
  refine ⟨C * C, 2 * K, fun s => ?_⟩
  have h1 := hC (s / 2)
  have h2 := hC (-(s / 2))
  have e1 : (α : ℂ) + I * ((s : ℂ) / 2) = α + I * ((s / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (α : ℂ) - I * ((s : ℂ) / 2) = α + I * ((-(s / 2) : ℝ) : ℂ) := by push_cast; ring
  have hs2 : |s / 2| = |s| / 2 := by rw [abs_div, abs_two]
  rw [abs_neg] at h2
  rw [normSqHalfB, norm_mul, e1, e2]
  calc _ ≤ (C * (1 + |s / 2|) ^ K * Real.exp (-(π * |s / 2|) / 2)) *
        (C * (1 + |s / 2|) ^ K * Real.exp (-(π * |s / 2|) / 2)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C * C * (1 + |s| / 2) ^ (2 * K) *
        Real.exp (-(π * (|s| / 2)) / 2 + -(π * (|s| / 2)) / 2) := by
      rw [hs2, Real.exp_add]; ring
    _ ≤ C * C * (1 + |s|) ^ (2 * K) * Real.exp (-(π * |s|) / 2) := by
      rw [show -(π * (|s| / 2)) / 2 + -(π * (|s| / 2)) / 2 = -(π * |s|) / 2 by ring]
      gcongr
      linarith [abs_nonneg s]

/-- The real-variable form of 5.13.2 before continuation: for `v > 0`,
`∫ B(s) v^{is} ds = 4π Γ(2α) (v + 1/v)^{-2α}`. -/
theorem integral_normSqHalfB_ofReal {α : ℝ} (hα : 0 < α) {v : ℝ} (hv : 0 < v) :
    ∫ s : ℝ, normSqHalfB α s * (v : ℂ) ^ (((0 : ℝ) : ℂ) + I * s) =
      4 * π * Complex.Gamma (2 * α) * ((v : ℂ) + (v : ℂ)⁻¹) ^ (-(2 * α : ℂ)) := by
  set x : ℝ := (v ^ 2)⁻¹ with hxdef
  have hx : 0 < x := by positivity
  have h := mellin_barnes_beta (a := (α : ℂ)) (b := (α : ℂ)) (σ := 0) hx (by simpa using hα)
      (by simpa using hα)
  have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv.ne'
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  -- substitute `s = 2t`
  have hsub := Measure.integral_comp_mul_left
    (fun s : ℝ => normSqHalfB α s * (v : ℂ) ^ (((0 : ℝ) : ℂ) + I * s)) 2
  have hpt : ∀ t : ℝ, normSqHalfB α (2 * t) * (v : ℂ) ^ (((0 : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ)) =
      Complex.Gamma (((0 : ℝ) : ℂ) + I * t + α) * Complex.Gamma (α - (((0 : ℝ) : ℂ) + I * t)) *
        (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + I * t)) := by
    intro t
    have e1 : (α : ℂ) + I * (((2 * t : ℝ) : ℂ) / 2) = ((0 : ℝ) : ℂ) + I * t + α := by
      push_cast; ring
    have e2 : (α : ℂ) - I * (((2 * t : ℝ) : ℂ) / 2) = α - (((0 : ℝ) : ℂ) + I * t) := by
      push_cast; ring
    have e3 : (v : ℂ) ^ (((0 : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ)) =
        (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + I * t)) := by
      rw [cpow_def_of_ne_zero hv0, cpow_def_of_ne_zero hx0, ← ofReal_log hv.le,
        ← ofReal_log hx.le, hxdef, Real.log_inv, Real.log_pow]
      congr 1
      push_cast; ring
    rw [normSqHalfB, e1, e2, e3]
  simp only [hpt] at hsub
  have hJ : ∫ s : ℝ, normSqHalfB α s * (v : ℂ) ^ (((0 : ℝ) : ℂ) + I * s) =
      2 * ∫ t : ℝ, Complex.Gamma (((0 : ℝ) : ℂ) + I * t + α) *
        Complex.Gamma (α - (((0 : ℝ) : ℂ) + I * t)) * (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + I * t)) := by
    rw [hsub, Complex.real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    push_cast; ring
  -- the real identity `x^α / (1+x)^{2α} = (v + 1/v)^{-2α}`
  have hreal : x ^ α / (1 + x) ^ (α + α) = (v + v⁻¹) ^ (-(2 * α)) := by
    have hvx : v + v⁻¹ = v * (1 + x) := by rw [hxdef]; field_simp
    have hxa : x ^ α = v ^ (-(2 * α)) := by
      rw [hxdef, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hv.le,
        Real.rpow_neg hv.le]
      norm_num
    rw [hvx, Real.mul_rpow hv.le (by positivity), hxa,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + x),
      show α + α = 2 * α by ring, div_eq_mul_inv]
  have hRHS : Complex.Gamma ((α : ℂ) + α) * (x : ℂ) ^ (α : ℂ) / (1 + (x : ℂ)) ^ ((α : ℂ) + α) =
      Complex.Gamma (2 * α) * ((v : ℂ) + (v : ℂ)⁻¹) ^ (-(2 * α : ℂ)) := by
    have e : (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    have e' : (v : ℂ) + (v : ℂ)⁻¹ = ((v + v⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e, e', show (α : ℂ) + α = ((α + α : ℝ) : ℂ) by push_cast; ring,
      show (-(2 * α : ℂ)) = ((-(2 * α) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hx.le, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
      mul_div_assoc, ← ofReal_div, hreal, show ((α + α : ℝ) : ℂ) = 2 * α by push_cast; ring]
  rw [hJ]
  rw [hRHS] at h
  have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hπ] at h
  rw [h]; ring

/-- The continuation of `integral_normSqHalfB_ofReal` to the right half-plane. -/
theorem integral_normSqHalfB {α : ℝ} (hα : 0 < α) {v : ℂ} (hv : 0 < v.re) :
    ∫ s : ℝ, normSqHalfB α s * v ^ (((0 : ℝ) : ℂ) + I * s) =
      4 * π * Complex.Gamma (2 * α) * (v + v⁻¹) ^ (-(2 * α : ℂ)) := by
  obtain ⟨C, K, hCK⟩ := exists_norm_normSqHalfB_le hα
  have hG := differentiableOn_integral_mul_cpow (continuous_normSqHalfB hα) hCK 0
  have hslit : ∀ w : ℂ, 0 < w.re → w + w⁻¹ ∈ slitPlane := by
    intro w hw
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [add_re, inv_re]
    have : 0 ≤ w.re / normSq w := div_nonneg hw.le (normSq_nonneg w)
    linarith
  have hR : DifferentiableOn ℂ (fun w : ℂ => 4 * π * Complex.Gamma (2 * α) *
      (w + w⁻¹) ^ (-(2 * α : ℂ))) {w | 0 < w.re} := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    exact (differentiableAt_id.add (differentiableAt_inv hw0)).cpow_const (hslit w hw)
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have h1 : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 1)
    (hG.analyticOnNhd hU) (hR.analyticOnNhd hU) hconv.isPreconnected h1 ?_ hv
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1, (∫ s : ℝ, normSqHalfB α s * (x : ℂ) ^ (((0 : ℝ) : ℂ) + I * s)) =
      4 * π * Complex.Gamma (2 * α) * ((x : ℂ) + (x : ℂ)⁻¹) ^ (-(2 * α : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x hx
    exact integral_normSqHalfB_ofReal hα hx
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa using Complex.tendsto_ofReal_nhdsNE 1
  exact ht.frequently hev.frequently

/-- DLMF 5.13.2: `(1/2π) ∫ |Γ(a + it)|² e^((2b - π)t) dt = Γ(2a)/(2 sin b)^(2a)` for `a > 0`, `0 < b
< π/2`. -/
@[dlmf 5.13.E2]
theorem mellin_barnes_norm_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hbπ : b < π / 2) :
    (1 / (2 * π)) * ∫ t : ℝ,
        ‖Complex.Gamma (a + I * t)‖ ^ 2 * Real.exp ((2 * b - π) * t) =
      Real.Gamma (2 * a) / (2 * Real.sin b) ^ (2 * a) := by
  set ψ : ℝ := π / 2 - b with hψ
  set v : ℂ := exp (I * ψ) with hvdef
  have hsinb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])
  have hvre : 0 < v.re := by
    rw [hvdef, show I * (ψ : ℂ) = (ψ : ℂ) * I by ring, exp_mul_I]
    simp only [add_re, ← ofReal_cos, ← ofReal_sin, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    rw [hψ, Real.cos_pi_div_two_sub]; simpa using hsinb
  have hmain := integral_normSqHalfB ha hvre
  have hlog : log v = I * ψ := by
    rw [hvdef, log_exp] <;> simp [hψ] <;> linarith [Real.pi_pos]
  have hv0 : v ≠ 0 := exp_ne_zero _
  have hpow : ∀ s : ℝ, v ^ (((0 : ℝ) : ℂ) + I * s) = ((Real.exp (-(ψ * s)) : ℝ) : ℂ) := by
    intro s
    rw [cpow_def_of_ne_zero hv0, hlog, ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]; ring
  have hsum : v + v⁻¹ = ((2 * Real.sin b : ℝ) : ℂ) := by
    rw [hvdef, ← exp_neg, show I * (ψ : ℂ) = (ψ : ℂ) * I by ring,
      show -((ψ : ℂ) * I) = (-ψ : ℂ) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg,
      ← ofReal_cos, hψ, Real.cos_pi_div_two_sub]
    push_cast; ring
  simp only [hpow, hsum] at hmain
  -- substitute `s = 2t`
  have hsub := Measure.integral_comp_mul_left
    (fun s : ℝ => normSqHalfB a s * ((Real.exp (-(ψ * s)) : ℝ) : ℂ)) 2
  have hpt : ∀ t : ℝ, normSqHalfB a (2 * t) * ((Real.exp (-(ψ * (2 * t))) : ℝ) : ℂ) =
      ((‖Complex.Gamma (a + I * t)‖ ^ 2 * Real.exp ((2 * b - π) * t) : ℝ) : ℂ) := by
    intro t
    have e1 : (a : ℂ) + I * (((2 * t : ℝ) : ℂ) / 2) = a + I * t := by push_cast; ring
    have e2 : (a : ℂ) - I * (((2 * t : ℝ) : ℂ) / 2) = conj ((a : ℂ) + I * t) := by
      simp only [map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring
    rw [normSqHalfB, e1, e2, Complex.Gamma_conj, mul_conj, normSq_eq_norm_sq, hψ]
    push_cast
    congr 2
    ring
  simp only [hpt] at hsub
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hmain, integral_complex_ofReal] at hsub
  have hreal : (∫ t : ℝ, ‖Complex.Gamma (a + I * t)‖ ^ 2 * Real.exp ((2 * b - π) * t)) =
      2 * π * Real.Gamma (2 * a) * (2 * Real.sin b) ^ (-(2 * a)) := by
    have e : ((2 * Real.sin b : ℝ) : ℂ) ^ (-(2 * a : ℂ)) =
        (((2 * Real.sin b) ^ (-(2 * a)) : ℝ) : ℂ) := by
      rw [ofReal_cpow (by positivity)]; push_cast; ring_nf
    rw [e, show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal] at hsub
    apply ofReal_injective
    rw [hsub, Complex.real_smul]
    push_cast; ring
  rw [hreal, Real.rpow_neg (by positivity)]
  field_simp

open Set in
/-- The vertical-line integrand `t ↦ Γ(a + it) Γ(c - it)` is integrable for `re a, re c > 0`. -/
theorem integrable_Gamma_add_mul_Gamma_sub {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    Integrable (fun t : ℝ => Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t)) := by
  have h := (integrable_Gamma_mul_Gamma_vertical (a := a + c) (σ := a.re) ha
    (by simp only [add_re]; linarith)).comp_add_right a.im
  refine h.congr (Eventually.of_forall fun t => ?_)
  have e : ((a.re : ℂ) + ((t + a.im : ℝ) : ℂ) * I) = a + I * t := by
    apply Complex.ext <;> simp; ring
  simp only [e]
  ring_nf

open Set in
/-- Inner integral in Barnes' first lemma: for `u > 0`,
`∫ Γ(a+it) Γ(c-it) u^{it} dt = 2π Γ(a+c) u^c (1+u)^{-(a+c)}`. -/
theorem integral_Gamma_mul_Gamma_mul_cpow {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) {u : ℝ}
    (hu : 0 < u) :
    ∫ t : ℝ, Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t) * (u : ℂ) ^ (I * t) =
      2 * π * Complex.Gamma (a + c) * (u : ℂ) ^ c * ((1 + u : ℝ) : ℂ) ^ (-(a + c)) := by
  have hu' : (0 : ℝ) < u⁻¹ := inv_pos.mpr hu
  have h := Gamma_mul_one_add_cpow_neg (a := a + c) (σ := a.re) ha
    (by simp only [add_re]; linarith) hu'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have harg : (u : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hu.le]; exact Real.pi_ne_zero.symm
  -- rewrite the integrand of `h` as a translate
  have hshift : ∀ y : ℝ, Complex.Gamma (a.re + y * I) *
      Complex.Gamma (a + c - (a.re + y * I)) * ((u⁻¹ : ℝ) : ℂ) ^ (-((a.re : ℂ) + y * I)) =
      (u : ℂ) ^ a * (fun t : ℝ => Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t) *
        (u : ℂ) ^ (I * t)) (y - a.im) := by
    intro y
    have e : (a.re : ℂ) + y * I = a + I * ((y - a.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e, show a + c - (a + I * ((y - a.im : ℝ) : ℂ)) = c - I * ((y - a.im : ℝ) : ℂ) by ring,
      ofReal_inv, inv_cpow _ _ harg, cpow_neg, inv_inv, cpow_add _ _ huC]
    ring
  simp_rw [hshift] at h
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun t : ℝ => Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t) * (u : ℂ) ^ (I * t))
    a.im] at h
  -- simplify `(1 + u⁻¹)^{-(a+c)} = (1+u)^{-(a+c)} u^{a+c}`
  have h1 : ((1 + u⁻¹ : ℝ) : ℂ) ^ (-(a + c)) =
      ((1 + u : ℝ) : ℂ) ^ (-(a + c)) * (u : ℂ) ^ (a + c) := by
    rw [show (1 + u⁻¹ : ℝ) = (1 + u) * u⁻¹ by field_simp; ring, ofReal_mul,
      mul_cpow_ofReal_nonneg (by linarith) (by positivity), ofReal_inv, inv_cpow _ _ harg,
      cpow_neg (u : ℂ), inv_inv]
  rw [h1] at h
  have hua : (u : ℂ) ^ a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl huC)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [cpow_add _ _ huC] at h
  generalize (∫ t : ℝ, Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t) *
    (u : ℂ) ^ (I * t)) = J at h ⊢
  field_simp at h ⊢
  exact h.symm

open Set in
/-- DLMF 5.13.3, Barnes's first lemma: `(1/2π) ∫ Γ(a + it) Γ(b + it) Γ(c - it) Γ(d - it) dt = Γ(a +
c) Γ(a + d) Γ(b + c) Γ(b + d) / Γ(a + b + c + d)` for positive real parts. -/
@[dlmf 5.13.E3]
theorem mellin_barnes_four {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    (1 / (2 * π)) * ∫ t : ℝ,
        Complex.Gamma (a + I * t) * Complex.Gamma (b + I * t) *
          Complex.Gamma (c - I * t) * Complex.Gamma (d - I * t) =
      Complex.Gamma (a + c) * Complex.Gamma (a + d) * Complex.Gamma (b + c) *
        Complex.Gamma (b + d) / Complex.Gamma (a + b + c + d) := by
  set G : ℝ → ℂ := fun t => Complex.Gamma (a + I * t) * Complex.Gamma (c - I * t) with hG
  set K : ℝ → ℝ → ℂ := fun t u =>
    G t * ((u : ℂ) ^ (b + I * t - 1) * ((1 + u : ℝ) : ℂ) ^ (-(b + d))) with hK
  have hbd : Complex.Gamma (b + d) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re]; linarith)
  -- Step 1: `Γ(b+it) Γ(d-it) = Γ(b+d) · ∫ u^{b+it-1} (1+u)^{-(b+d)} du`
  have hrow : ∀ t : ℝ, Complex.Gamma (a + I * t) * Complex.Gamma (b + I * t) *
      Complex.Gamma (c - I * t) * Complex.Gamma (d - I * t) =
      Complex.Gamma (b + d) * ∫ u in Ioi (0 : ℝ), K t u := by
    intro t
    have hm := mellin_one_add_cpow_neg (a := b + d) (s := b + I * t) (by simp [hb])
      (by simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; linarith)
    rw [mellin, show b + d - (b + I * t) = d - I * t by ring] at hm
    simp only [smul_eq_mul] at hm
    simp only [hK]
    rw [integral_const_mul, hm]
    simp only [hG]
    field_simp
  -- Step 2: integrability on the product, for Fubini
  have hGi : Integrable G := integrable_Gamma_add_mul_Gamma_sub ha hc
  have hHi : IntegrableOn (fun u : ℝ => u ^ (b.re - 1) * (1 + u) ^ (-(b + d).re)) (Ioi 0) :=
    integrableOn_rpow_mul_one_add_rpow hb (by simp only [add_re]; linarith)
  have hμ : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hKcont : ContinuousOn (Function.uncurry K) (univ ×ˢ Ioi (0 : ℝ)) := by
    rintro ⟨t, u⟩ ⟨-, hu⟩
    have hu0 : (0 : ℝ) < u := hu
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hK, hG, Function.uncurry_def]
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (ContinuousAt.mul ?_ ?_)
    · exact (continuousAt_Gamma_of_re_pos (by simp [ha])).comp (by fun_prop)
    · exact (continuousAt_Gamma_of_re_pos (by simp [hc])).comp (by fun_prop)
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (ofReal_mem_slitPlane.mpr hu0)
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
        (ofReal_mem_slitPlane.mpr (by linarith))
  have hKint : Integrable (Function.uncurry K) ((volume : Measure ℝ).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
    have hbound := hGi.norm.mul_prod hHi
    refine hbound.mono' ?_ ?_
    · rw [hμ]; exact hKcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    · rw [hμ]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
        (Eventually.of_forall fun ⟨t, u⟩ ⟨_, hu⟩ => ?_)
      have hu0 : (0 : ℝ) < u := hu
      simp only [Function.uncurry_apply_pair, hK, norm_mul]
      rw [norm_cpow_eq_rpow_re_of_pos hu0, norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp
  -- Step 3: swap and evaluate the inner integral
  have hswap := integral_integral_swap hKint
  have hinner : ∀ u ∈ Ioi (0 : ℝ), ∫ t : ℝ, K t u =
      2 * π * Complex.Gamma (a + c) *
        ((u : ℂ) ^ ((b + c) - 1) * ((1 + u : ℝ) : ℂ) ^ (-(a + b + c + d))) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have h1u : ((1 + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + u).ne'
    have hsplit : ∀ t : ℝ, K t u = ((u : ℂ) ^ (b - 1) * ((1 + u : ℝ) : ℂ) ^ (-(b + d))) *
        (G t * (u : ℂ) ^ (I * t)) := by
      intro t
      simp only [hK]
      rw [show b + I * t - 1 = (b - 1) + I * t by ring, cpow_add _ _ huC]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    simp only [hG]
    rw [integral_Gamma_mul_Gamma_mul_cpow ha hc hu0]
    rw [show -(a + b + c + d) = -(b + d) + -(a + c) by ring, cpow_add _ _ h1u,
      show b + c - 1 = (b - 1) + c by ring, cpow_add _ _ huC]
    ring
  rw [show (∫ t : ℝ, Complex.Gamma (a + I * t) * Complex.Gamma (b + I * t) *
      Complex.Gamma (c - I * t) * Complex.Gamma (d - I * t)) =
      Complex.Gamma (b + d) * ∫ t : ℝ, ∫ u in Ioi (0 : ℝ), K t u by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall hrow)]
  rw [hswap, setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  -- Step 4: the remaining Beta integral
  have hm := mellin_one_add_cpow_neg (a := a + b + c + d) (s := b + c)
    (by simp only [add_re]; linarith) (by simp only [add_re]; linarith)
  rw [mellin, show a + b + c + d - (b + c) = a + d by ring] at hm
  simp only [smul_eq_mul] at hm
  rw [hm]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end DLMF.Gamma

end

end
