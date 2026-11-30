/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
import DLMF.IncompleteGamma.Representations.LowerBarnes
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Confluent.IntegralRepresentations.BarnesAndConnections
import DLMF.Confluent.IntegralRepresentations.Barnes
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.Gamma.VerticalBounds
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gamma strip bounds for the upper Barnes integral

Gamma bounds in strips and the integrand of the continued upper Barnes integral.

## Main definitions

* `IncompleteGammaBarnes.integrand`: the DLMF 8.6.12 integrand `Γ(s+1-a) π/sin(πs) e^{-sw}`.
* `IncompleteGammaBarnes.residue`: its residue at `s = a-1-n`.
* `IncompleteGammaBarnes.upperRhs`: the right-hand side of DLMF 8.6.12 without residues.

## Main results

* `IncompleteGammaBarnes.Gamma_bound`, `IncompleteGammaBarnes.Gamma_bound_point`: uniform vertical
  bounds for `Γ` on strips.
* `IncompleteGammaBarnes.shift_none`, `IncompleteGammaBarnes.shift_one`: shifting the line of
  integration across no pole or one pole.
* `IncompleteGammaBarnes.base_real`: DLMF 8.6.12 for real `w` in the base regime `Re a < 1 + c`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-! ### Tools for DLMF 8.6.12 -/

/-- Uniform vertical bounds for `Γ` on a strip `|Re w| ≤ X`: with the factor `|sin(π Re w)|`
for all heights, and without it for `|Im w| ≥ 1`. -/
theorem IncompleteGammaBarnes.Gamma_bound (X : ℝ) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ ∀ x ∈ Icc (-X) X, ∀ y : ℝ,
      ‖Gamma (x + I*y)‖ * |Real.sin (π*x)| ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2) ∧
      (1 ≤ |y| → ‖Gamma (x + I*y)‖ ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2)) := by
  obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le (X+1)
  set C0 : ℝ := max C 0
  refine ⟨4*π*C0, K, by positivity, fun x hx y => ?_⟩
  set E : ℝ := Real.exp (π*|y|/2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (π*|y|) = E*E := by rw [hE, ← Real.exp_add]; ring_nf
  have hEi : Real.exp (-(π*|y|)/2) = E⁻¹ := by rw [hE, ← Real.exp_neg]; ring_nf
  have hP : 0 ≤ (1+|y|)^K := by positivity
  have h1 : ‖(Gamma (1 - (x + I*y)))⁻¹‖ ≤ C0 * (1+|y|)^K * E := by
    have := hC (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
    rw [show ((1-x:ℝ):ℂ) + I*((-y:ℝ):ℂ) = 1 - (x + I*y) by push_cast; ring, abs_neg] at this
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  have h2 := (Complex.BarnesResidue.norm_Gamma_mul_sin_le (x + I*y)).trans
      (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  have hw : (π:ℂ)*(x + I*y) = ((π*x:ℝ):ℂ) + ((π*y:ℝ):ℂ)*I := by push_cast; ring
  rw [hw] at h2
  have hcosh : E*E/2 ≤ Real.cosh (π*y) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq, ← hE2]
    have := Real.exp_pos (-(π*|y|)); linarith
  have hG0 := norm_nonneg (Gamma (x + I*y))
  constructor
  · have hs := Complex.BarnesResidue.abs_sin_mul_cosh_le_norm_sin (π*x) (π*y)
    have h3 : ‖Gamma (x + I*y)‖ * |Real.sin (π*x)| * (E*E/2) ≤ π * (C0 * (1+|y|)^K * E) := by
      refine le_trans ?_ h2
      rw [mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_left hcosh (abs_nonneg _)).trans hs
    rw [hEi]
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have e : π * (C0 * (1+|y|)^K * E) / (E*E/2) = 2*(π*C0*(1+|y|)^K*E⁻¹) := by field_simp
    have : 0 ≤ π*C0*(1+|y|)^K*E⁻¹ := by positivity
    rw [e]; linarith
  · intro hy
    have hs := Complex.BarnesResidue.abs_sinh_le_norm_sin (π*x) (π*y)
    have hsinh : E*E/4 ≤ |Real.sinh (π*y)| := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq, ← hE2]
      have hu : π ≤ π*|y| := by nlinarith [Real.pi_pos]
      have h4 := Real.add_one_le_exp (π*|y|)
      have h5 : Real.exp (-(π*|y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      nlinarith [Real.pi_gt_three]
    have h3 : ‖Gamma (x + I*y)‖ * (E*E/4) ≤ π * (C0 * (1+|y|)^K * E) := by
      refine le_trans ?_ h2
      gcongr
      exact hsinh.trans hs
    rw [hEi]
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp

/-- Vertical bound for `Γ` on a line `Re w = x` missing the poles. -/
theorem IncompleteGammaBarnes.Gamma_bound_point {x : ℝ} (hx : ∀ n : ℕ, x ≠ -n) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖Gamma (x + I*y)‖ ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2) := by
  by_cases hx0 : 0 < x
  · obtain ⟨C, K, h⟩ := DLMF.Gamma.exists_norm_Gamma_le hx0
    exact ⟨C, K, (norm_nonneg _).trans (by simpa using h 0), h⟩
  · push Not at hx0
    have hs := Complex.BarnesResidue.real_sin_ne_zero hx0 hx
    have hs0 : 0 < |Real.sin (π*x)| := abs_pos.mpr hs
    obtain ⟨C, K, hC0, h⟩ := IncompleteGammaBarnes.Gamma_bound |x|
    refine ⟨C / |Real.sin (π*x)|, K, by positivity, fun y => ?_⟩
    have := (h x ⟨neg_abs_le x, le_abs_self x⟩ y).1
    rw [← le_div_iff₀ hs0] at this
    refine this.trans (le_of_eq ?_)
    field_simp

/-- The DLMF 8.6.12 integrand `Γ(s+1-a) π/sin(πs) e^{-sw}`. -/
@[expose]
def IncompleteGammaBarnes.integrand (a w s : ℂ) : ℂ := Gamma (s+1-a)*π/Complex.sin (π*s)*exp (-s*w)

/-- Pointwise bound for the 8.6.12 integrand. -/
theorem IncompleteGammaBarnes.norm_integrand_le {a w : ℂ} (x y : ℝ) {C S : ℝ} {K : ℕ}
    (hC : 0 ≤ C) (hS : 0 < S)
    (g : ‖Gamma ((x+1-a.re : ℝ) + I*(y - a.im : ℝ))‖ ≤
      C * (1+|y - a.im|)^K * Real.exp (-(π*|y - a.im|)/2))
    (gs : S * Real.exp (π*|y|) ≤ ‖Complex.sin (π*((x:ℂ) + y*I))‖) :
    ‖IncompleteGammaBarnes.integrand a w (x + y*I)‖ ≤ C * (1+|a.im|)^K *
        Real.exp (π*|a.im|/2) * (π/S) *
      Real.exp (-(x*w.re)) * ((1+|y|)^K * Real.exp (-((3*π/2 - |w.im|)*|y|))) := by
  have e1 : (x:ℂ) + y*I + 1 - a = ((x+1-a.re : ℝ) : ℂ) + I*((y - a.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hp : (1 + |y - a.im|)^K ≤ (1+|a.im|)^K * (1+|y|)^K := by
    rw [← mul_pow]; gcongr
    have := abs_sub y a.im
    nlinarith [abs_nonneg a.im, abs_nonneg y]
  have he : Real.exp (-(π * |y - a.im|) / 2) ≤ Real.exp (π*|a.im|/2) * Real.exp (-(π*|y|)/2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := abs_sub_abs_le_abs_sub y a.im
    nlinarith [Real.pi_pos]
  have hE : ‖exp (-((x:ℂ) + y*I)*w)‖ ≤ Real.exp (-(x*w.re)) * Real.exp (|w.im| * |y|) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (-((x:ℂ) + y*I)*w).re = -(x*w.re) + y*w.im := by simp
    rw [this]
    have := neg_abs_le (y*w.im); have := le_abs_self (y*w.im)
    rw [abs_mul] at *; nlinarith [abs_nonneg y, abs_nonneg w.im]
  have hsin0 : 0 < ‖Complex.sin (π*((x:ℂ) + y*I))‖ :=
    lt_of_lt_of_le (by positivity) gs
  have hpis : ‖(π:ℂ) / Complex.sin (π*((x:ℂ) + y*I))‖ ≤ π/S * Real.exp (-(π*|y|)) := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_le_iff₀ hsin0]
    calc π = π/S * Real.exp (-(π*|y|)) * (S * Real.exp (π*|y|)) := by
          rw [show π/S * Real.exp (-(π*|y|)) * (S * Real.exp (π*|y|)) =
            π * (Real.exp (-(π*|y|)) * Real.exp (π*|y|)) * (S/S) by ring, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, div_self hS.ne']; ring
      _ ≤ _ := by gcongr
  unfold IncompleteGammaBarnes.integrand
  rw [mul_div_assoc, norm_mul, norm_mul, e1]
  calc ‖Gamma (((x+1-a.re : ℝ) : ℂ) + I*((y - a.im : ℝ) : ℂ))‖ *
        ‖(π:ℂ) / Complex.sin (π*((x:ℂ) + y*I))‖ * ‖exp (-((x:ℂ) + y*I)*w)‖
      ≤ (C * ((1+|a.im|)^K * (1+|y|)^K) * (Real.exp (π*|a.im|/2) * Real.exp (-(π*|y|)/2))) *
          (π/S * Real.exp (-(π*|y|))) * (Real.exp (-(x*w.re)) * Real.exp (|w.im| * |y|)) := by
        gcongr
        exact g.trans (by gcongr)
    _ = C * (1+|a.im|)^K * Real.exp (π*|a.im|/2) * (π/S) * Real.exp (-(x*w.re)) *
          ((1+|y|)^K * (Real.exp (-(π*|y|)/2) * Real.exp (-(π*|y|)) *
              Real.exp (|w.im| * |y|))) := by
        ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (IncompleteGammaBarnes.integrand a w) s`. -/
theorem IncompleteGammaBarnes.integrand_differentiableAt {a w s : ℂ} (hs : Complex.sin (π*s) ≠ 0)
    (hA : ∀ m : ℕ, s+1-a ≠ -m) : DifferentiableAt ℂ (IncompleteGammaBarnes.integrand a w) s := by
  unfold IncompleteGammaBarnes.integrand
  exact ((((differentiableAt_Gamma _ hA).comp s (by fun_prop)).mul_const _).div
    ((Complex.differentiable_sin _).comp s (by fun_prop)) hs).mul (by fun_prop)

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (fun a => IncompleteGammaBarnes.integrand a w s) a`.
-/
theorem IncompleteGammaBarnes.integrand_differentiableAt_param {a w s : ℂ}
    (hA : ∀ m : ℕ, s+1-a ≠ -m) :
    DifferentiableAt ℂ (fun a => IncompleteGammaBarnes.integrand a w s) a := by
  unfold IncompleteGammaBarnes.integrand
  exact ((((differentiableAt_Gamma _ hA).comp a (by fun_prop)).mul_const _).div_const _).mul_const _

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (fun w => IncompleteGammaBarnes.integrand a w s) w`.
-/
theorem IncompleteGammaBarnes.integrand_differentiableAt_w {a w s : ℂ} : DifferentiableAt ℂ
    (fun w => IncompleteGammaBarnes.integrand a w s) w := by
  unfold IncompleteGammaBarnes.integrand; fun_prop

/-- Nonvanishing under the stated hypotheses: `∀ m : ℕ, (x:ℂ) + y*I + 1 - a ≠ -m`. -/
theorem IncompleteGammaBarnes.ne_pole {a : ℂ} {x : ℝ} (hav : ∀ n : ℕ, a.re - 1 - n ≠ x) (y : ℝ) :
    ∀ m : ℕ, (x:ℂ) + y*I + 1 - a ≠ -m := fun m h => by
  have := congrArg re h; simp at this; exact hav m (by linarith)

/-- Continuity of the indicated function:
`Continuous fun y : ℝ => IncompleteGammaBarnes.integrand a w (c + y*I)`. -/
theorem IncompleteGammaBarnes.integrand_continuous {a w : ℂ} {c : ℝ} (hs : Real.sin (π*c) ≠ 0)
    (hav : ∀ n : ℕ, a.re - 1 - n ≠ c) : Continuous fun y : ℝ =>
        IncompleteGammaBarnes.integrand a w (c + y*I) :=
  continuous_iff_continuousAt.mpr fun y => by
    have h := (IncompleteGammaBarnes.integrand_differentiableAt (w := w)
        (Complex.BarnesResidue.sin_ne_zero_of_re (by simpa using hs))
      (IncompleteGammaBarnes.ne_pole hav y)).continuousAt
    exact h.comp (f := fun y : ℝ => (c:ℂ) + y*I) (by fun_prop)

/-- The 8.6.12 integrand is integrable on admissible lines. -/
theorem IncompleteGammaBarnes.integrand_integrable {a w : ℂ} (hw : |w.im| < 3*π/2) {c : ℝ}
    (hs : Real.sin (π*c) ≠ 0)
    (hav : ∀ n : ℕ, a.re - 1 - n ≠ c) : Integrable fun y : ℝ =>
        IncompleteGammaBarnes.integrand a w (c + y*I) := by
  obtain ⟨C, K, hC, h⟩ :=
      IncompleteGammaBarnes.Gamma_bound_point (x := c+1-a.re) (fun n h => hav n (by linarith))
  have hS : 0 < |Real.sin (π*c)|/2 := by positivity
  refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (c := 3*π/2 - |w.im|)
    (by linarith) K).const_mul _).mono'
        (IncompleteGammaBarnes.integrand_continuous hs hav).aestronglyMeasurable
    (Eventually.of_forall fun y =>
        IncompleteGammaBarnes.norm_integrand_le c y hC hS (h _)
            (Complex.BarnesResidue.abs_sin_mul_exp_le_norm_sin c y))

open scoped Interval in
/-- Horizontal cross-sections of the 8.6.12 integrand vanish at `±i∞`. -/
theorem IncompleteGammaBarnes.integrand_horizontal {a w : ℂ} (hw : |w.im| < 3*π/2) {c₁ c₂ : ℝ}
    (h12 : c₁ ≤ c₂) :
    Tendsto (fun T : ℝ => ∫ x in c₁..c₂,
        IncompleteGammaBarnes.integrand a w (x + T*I)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => ∫ x in c₁..c₂, IncompleteGammaBarnes.integrand a w (x + T*I))
        atBot (𝓝 0) := by
  obtain ⟨C, K, hC, h⟩ := IncompleteGammaBarnes.Gamma_bound (|c₁| + |c₂| + 1 + |a.re|)
  set b : ℝ := 3*π/2 - |w.im|
  have hb : 0 < b := by simp only [b]; linarith
  set M : ℝ := C * (1+|a.im|)^K * Real.exp (π*|a.im|/2) * (π/(1/4)) *
    Real.exp ((|c₁| + |c₂|) * |w.re|)
  have key : ∀ T : ℝ, 1 ≤ |T| → 1 ≤ |T - a.im| → ‖∫ x in c₁..c₂,
      IncompleteGammaBarnes.integrand a w (x + T*I)‖ ≤
      (c₂ - c₁) * (M * ((1 + |T|) ^ K * Real.exp (-(b * |T|)))) := by
    intro T hT hTa
    have hpt : ∀ x ∈ Ι c₁ c₂, ‖IncompleteGammaBarnes.integrand a w (x + T*I)‖ ≤
        M * ((1 + |T|) ^ K * Real.exp (-(b * |T|))) := by
      intro x hx
      rw [uIoc_of_le h12] at hx
      have hX : x + 1 - a.re ∈ Icc (-(|c₁| + |c₂| + 1 + |a.re|)) (|c₁| + |c₂| + 1 + |a.re|) := by
        have := abs_le.mp (le_refl |c₁|); have := abs_le.mp (le_refl |c₂|)
        have := abs_le.mp (le_refl |a.re|)
        constructor <;> linarith [hx.1, hx.2]
      refine (IncompleteGammaBarnes.norm_integrand_le x T hC (by norm_num) ((h _ hX _).2 hTa)
        (Complex.BarnesResidue.exp_div_four_le_norm_sin x hT)).trans ?_
      have hxw : Real.exp (-(x*w.re)) ≤ Real.exp ((|c₁| + |c₂|) * |w.re|) := by
        apply Real.exp_le_exp.mpr
        have h1 : |x| ≤ |c₁| + |c₂| := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, abs_le.mp (le_refl |c₁|),
            abs_le.mp (le_refl |c₂|)]
        have := neg_abs_le (x*w.re); rw [abs_mul] at this
        nlinarith [abs_nonneg w.re, abs_nonneg x]
      simp only [M, b]
      gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr h12)] at this
    linarith
  have hlim := Complex.BarnesResidue.tendsto_one_add_pow_mul_exp_neg hb K
  have l1 := ((hlim.comp tendsto_abs_atTop_atTop).const_mul M).const_mul (c₂ - c₁)
  have l2 := ((hlim.comp tendsto_abs_atBot_atTop).const_mul M).const_mul (c₂ - c₁)
  simp only [mul_zero] at l1 l2
  constructor
  · refine squeeze_zero_norm' ?_ l1
    filter_upwards [eventually_ge_atTop (|a.im| + 1)] with T hT
    have h0 := abs_nonneg a.im
    exact key T (by rw [abs_of_nonneg (by linarith)]; linarith) (by
      rw [abs_of_nonneg (by linarith [le_abs_self a.im])]; linarith [le_abs_self a.im])
  · refine squeeze_zero_norm' ?_ l2
    filter_upwards [eventually_le_atBot (-(|a.im| + 1))] with T hT
    have h0 := abs_nonneg a.im
    exact key T (by rw [abs_of_nonpos (by linarith)]; linarith) (by
      rw [abs_of_nonpos (by linarith [neg_abs_le a.im])]; linarith [neg_abs_le a.im])

/-- Shifting the 8.6.12 line when no pole lies in the closed strip. -/
theorem IncompleteGammaBarnes.shift_none {a w : ℂ} (hw : |w.im| < 3*π/2) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hsin : ∀ x ∈ Icc c₁ c₂, Real.sin (π*x) ≠ 0) (hno : ∀ n : ℕ, a.re - 1 - n ∉ Icc c₁ c₂) :
    (∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c₂ + y*I)) = ∫ y : ℝ,
        IncompleteGammaBarnes.integrand a w (c₁ + y*I) := by
  have hav : ∀ c ∈ Icc c₁ c₂, ∀ n : ℕ, a.re - 1 - n ≠ c := fun c hcI n h => hno n (h ▸ hcI)
  obtain ⟨ht, hb⟩ := IncompleteGammaBarnes.integrand_horizontal (a := a) hw h12.le
  have h1I : c₁ ∈ Icc c₁ c₂ := ⟨le_rfl, h12.le⟩
  have h2I : c₂ ∈ Icc c₁ c₂ := ⟨h12.le, le_rfl⟩
  refine Complex.BarnesResidue.vertical_shift_of_differentiableOn h12 (fun t htS => ?_)
    (IncompleteGammaBarnes.integrand_integrable hw (hsin c₁ h1I) (hav c₁ h1I))
    (IncompleteGammaBarnes.integrand_integrable hw (hsin c₂ h2I) (hav c₂ h2I)) ht hb
  have htS' : t.re ∈ Icc c₁ c₂ := htS
  refine (IncompleteGammaBarnes.integrand_differentiableAt
      (Complex.BarnesResidue.sin_ne_zero_of_re (hsin _ htS')) fun m h => ?_
    ).differentiableWithinAt
  have := congrArg re h; simp at this
  exact hno m (by rw [show a.re - 1 - m = t.re by linarith]; exact htS')

/-- The residue of the 8.6.12 integrand at `s = a-1-n`. -/
@[expose]
def IncompleteGammaBarnes.residue (a w : ℂ) (n : ℕ) : ℂ :=
  (-1)^n/(n.factorial:ℂ) * (π/Complex.sin (π*(a-1-n))) * exp (-(a-1-n)*w)

/-- The removable-singularity form `(s - (a-1-n)) f(s)`. -/
@[expose]
def IncompleteGammaBarnes.residueForm (a w : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  Gamma (s+1-a+n+1) / (∏ j ∈ Finset.range n, (s+1-a+j)) * (π/Complex.sin (π*s)) * exp (-s*w)

/-- The removable form `(s - (a-1-n)) f(s)` of the 8.6.12 integrand takes the residue value
`IncompleteGammaBarnes.residue a w n` at the pole `s = a - 1 - n`. -/
theorem IncompleteGammaBarnes.residueForm_pole (a w : ℂ) (n : ℕ) : IncompleteGammaBarnes.residueForm
    a w n (a-1-n) = IncompleteGammaBarnes.residue a w n := by
  unfold IncompleteGammaBarnes.residueForm IncompleteGammaBarnes.residue
  have h1 : a-1-n+1-a+n+1 = (1:ℂ) := by ring
  have h2 : ∏ j ∈ Finset.range n, (a-1-n+1-a+(j:ℂ)) = (-1)^n * n.factorial := by
    rw [← Complex.BarnesResidue.prod_sub_nat n]; exact Finset.prod_congr rfl fun j _ => by ring
  rw [h1, h2, Gamma_one]
  have hinv : ((-1:ℂ)^n)⁻¹ = (-1)^n := by rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv (1:ℂ), one_mul, mul_inv, hinv]
  ring

/-- `φ(s)/(s - p) = f(s)` away from the pole `p = a-1-n` and from the poles of index `< n`. -/
theorem IncompleteGammaBarnes.residueForm_div {a w s : ℂ} {n : ℕ} (hs : s ≠ a-1-n)
    (hj : ∀ j : ℕ, j < n → s+1-a+j ≠ 0) :
    IncompleteGammaBarnes.residueForm a w n s / (s - (a-1-n)) =
        IncompleteGammaBarnes.integrand a w s := by
  have hn : s+1-a+n ≠ 0 := fun h => hs (by linear_combination h)
  have hall : ∀ j : ℕ, j ≤ n → s+1-a+j ≠ 0 := fun j hjn => by
    rcases lt_or_eq_of_le hjn with h | rfl
    · exact hj j h
    · exact hn
  have hG := Complex.BarnesResidue.Gamma_add_nat_succ (s+1-a) n hall
  rw [Finset.prod_range_succ] at hG
  have hP : ∏ j ∈ Finset.range n, (s+1-a+j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj' => hj j (Finset.mem_range.mp hj')
  have hd : s - (a-1-n) ≠ 0 := sub_ne_zero.mpr hs
  unfold IncompleteGammaBarnes.residueForm IncompleteGammaBarnes.integrand
  rw [hG, show s+1-a+(n:ℂ) = s - (a-1-n) by ring]
  field_simp

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (IncompleteGammaBarnes.residueForm a w n) s`. -/
theorem IncompleteGammaBarnes.residueForm_differentiableAt {a w s : ℂ} {n : ℕ}
    (hs : Complex.sin (π*s) ≠ 0)
    (hA : ∀ m : ℕ, s+1-a+n+1 ≠ -m) (hj : ∀ j : ℕ, j < n → s+1-a+j ≠ 0) :
    DifferentiableAt ℂ (IncompleteGammaBarnes.residueForm a w n) s := by
  have hP : ∏ j ∈ Finset.range n, (s+1-a+j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj' => hj j (Finset.mem_range.mp hj')
  unfold IncompleteGammaBarnes.residueForm
  refine ((((differentiableAt_Gamma _ hA).comp s (by fun_prop)).div (by fun_prop) hP).mul
    ((differentiableAt_const _).div ((Complex.differentiable_sin _).comp s (by fun_prop)) hs)).mul
    (by fun_prop)

/-- Shifting the 8.6.12 line across exactly one pole `s = a-1-n`. -/
theorem IncompleteGammaBarnes.shift_one {a w : ℂ} (hw : |w.im| < 3*π/2) {c₁ c₂ : ℝ}
    (hsin : ∀ x ∈ Icc c₁ c₂, Real.sin (π*x) ≠ 0) {n : ℕ} (hn₁ : c₁ < a.re - 1 - n)
    (hn₂ : a.re - 1 - n < c₂) (hno : ∀ m : ℕ, m ≠ n → a.re - 1 - m ∉ Icc c₁ c₂) :
    (∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c₂ + y*I)) -
        (∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c₁ + y*I)) =
      2*π*IncompleteGammaBarnes.residue a w n := by
  have h12 : c₁ < c₂ := hn₁.trans hn₂
  set p : ℂ := a-1-n with hp
  have hpre : p.re = a.re - 1 - n := by simp [hp]
  have hpim : p.im = a.im := by simp [hp]
  have hj : ∀ t : ℂ, t.re ∈ Icc c₁ c₂ → ∀ j : ℕ, j < n → t+1-a+j ≠ 0 := by
    intro t htS j hjn h
    have := congrArg re h; simp at this
    exact hno j hjn.ne (by rw [show a.re - 1 - j = t.re by linarith]; exact htS)
  have hdiv : ∀ t : ℂ, t.re ∈ Icc c₁ c₂ → t ≠ p → IncompleteGammaBarnes.residueForm a w n t /
      (t - p) = IncompleteGammaBarnes.integrand a w t :=
    fun t htS htp => IncompleteGammaBarnes.residueForm_div htp (hj t htS)
  have hav : ∀ c ∈ Icc c₁ c₂, c ≠ a.re - 1 - n → ∀ m : ℕ, a.re - 1 - m ≠ c := by
    intro c hcI hcn m h
    by_cases hm : m = n
    · subst hm; exact hcn h.symm
    · exact hno m hm (h ▸ hcI)
  have hline : ∀ c ∈ Icc c₁ c₂, c ≠ a.re - 1 - n →
      (fun y : ℝ => IncompleteGammaBarnes.residueForm a w n (c + y*I) / (c + y*I - p)) =
        fun y : ℝ => IncompleteGammaBarnes.integrand a w (c + y*I) := by
    intro c hcI hcn
    funext y
    exact hdiv _ (by simpa using hcI) (fun h => hcn (by
      have := congrArg re h; simp at this; rw [this, hpre]))
  have h1I : c₁ ∈ Icc c₁ c₂ := ⟨le_rfl, h12.le⟩
  have h2I : c₂ ∈ Icc c₁ c₂ := ⟨h12.le, le_rfl⟩
  have hn1 : c₁ ≠ a.re - 1 - n := hn₁.ne
  have hn2 : c₂ ≠ a.re - 1 - n := hn₂.ne'
  obtain ⟨ht, hb⟩ := IncompleteGammaBarnes.integrand_horizontal (a := a) hw h12.le
  have hH : ∀ T : ℝ, T ≠ a.im →
      (∫ x in c₁..c₂, IncompleteGammaBarnes.residueForm a w n (x + T*I) / (x + T*I - p)) =
      ∫ x in c₁..c₂, IncompleteGammaBarnes.integrand a w (x + T*I) := by
    intro T hT
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h12.le] at hx
    exact hdiv _ (by simpa using hx) (fun h => hT (by
      have := congrArg im h; simp at this; rw [this, hpim]))
  have hΦ : DifferentiableOn ℂ (IncompleteGammaBarnes.residueForm a w n) (re ⁻¹' Icc c₁ c₂) := by
    intro t htS
    have htS' : t.re ∈ Icc c₁ c₂ := htS
    refine (IncompleteGammaBarnes.residueForm_differentiableAt
        (Complex.BarnesResidue.sin_ne_zero_of_re (hsin _ htS'))
      (fun m h => ?_) (hj t htS')).differentiableWithinAt
    have := congrArg re h; simp at this
    exact hno (n+1+m) (by omega) (by
      rw [show a.re - 1 - ((n+1+m : ℕ) : ℝ) = t.re by push_cast; linarith]; exact htS')
  have key := Complex.BarnesResidue.vertical_shift (p := p)
    (by rw [hpre]; exact hn₁) (by rw [hpre]; exact hn₂) hΦ
    (by rw [hline c₁ h1I hn1];
        exact IncompleteGammaBarnes.integrand_integrable hw (hsin c₁ h1I) (hav c₁ h1I hn1))
    (by rw [hline c₂ h2I hn2];
        exact IncompleteGammaBarnes.integrand_integrable hw (hsin c₂ h2I) (hav c₂ h2I hn2))
    (ht.congr' (by
      filter_upwards [eventually_gt_atTop a.im] with T hT
      exact (hH T hT.ne').symm))
    (hb.congr' (by
      filter_upwards [eventually_lt_atBot a.im] with T hT
      exact (hH T hT.ne).symm))
  rw [hline c₁ h1I hn1, hline c₂ h2I hn2, hp, IncompleteGammaBarnes.residueForm_pole] at key
  exact key

/-- The `limUnder` residue of `gammaBarnesResidueSum` is the explicit residue. -/
theorem IncompleteGammaBarnes.limUnder_residue {a w : ℂ} {n : ℕ}
    (hs : Complex.sin (π*(a-1-n)) ≠ 0) :
    limUnder (𝓝[≠] (a-1-n)) (fun s : ℂ => (s-(a-1-n))*Gamma (s+1-a)*π/Complex.sin (π*s)*
      exp (-s*w)) = IncompleteGammaBarnes.residue a w n := by
  set p : ℂ := a-1-n with hp
  have hjp : ∀ j : ℕ, j < n → p+1-a+j ≠ 0 := fun j hj h => by
    have : (j:ℂ) = n := by linear_combination h
    exact hj.ne (by exact_mod_cast this)
  have hd := IncompleteGammaBarnes.residueForm_differentiableAt (a := a) (w := w) (n := n) hs
    (fun m h => by
      have : (m:ℂ) = -1 := by rw [hp] at h; linear_combination h
      have := congrArg re this; simp at this; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]) hjp
  have hc := hd.continuousAt
  rw [← IncompleteGammaBarnes.residueForm_pole]
  refine Tendsto.limUnder_eq ?_
  have hev : ∀ᶠ s in 𝓝[≠] p, IncompleteGammaBarnes.residueForm a w n s =
      (s-p)*Gamma (s+1-a)*π/Complex.sin (π*s)*exp (-s*w) := by
    have hcj : ∀ j ∈ Finset.range n, ∀ᶠ s in 𝓝 p, s+1-a+j ≠ 0 := fun j hj =>
      ((continuous_id.add continuous_const).sub continuous_const |>.add
        continuous_const).continuousAt.eventually_ne (hjp j (Finset.mem_range.mp hj))
    have hall := (Finset.eventually_all (Finset.range n)).mpr hcj
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with s hs1 hs2
    have := IncompleteGammaBarnes.residueForm_div (w := w) hs2
        (fun j hj => hs1 j (Finset.mem_range.mpr hj))
    rw [div_eq_iff (sub_ne_zero.mpr hs2)] at this
    rw [this]; unfold IncompleteGammaBarnes.integrand; ring
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- `sin(πc) ≠ 0` for `-1 < c < 0`. -/
theorem IncompleteGammaBarnes.sin_ne_zero_strip {c : ℝ} (h0 : -1 < c) (h1 : c < 0) : Real.sin
    (π*c) ≠ 0 := by
  have : 0 < Real.sin (-(π*c)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  rw [Real.sin_neg] at this; linarith

/-- The right-hand side of DLMF 8.6.12 (without residues). -/
@[expose]
def IncompleteGammaBarnes.upperRhs (a w : ℂ) : ℂ :=
    -Gamma (1-a)*exp ((1-a)*w+exp w)*upperIncompleteGammaOnLog a w

/-- DLMF 8.6.12 for real `w` and `Re a < 1 + c`, from the Barnes integral for `U` (13.4.17). -/
theorem IncompleteGammaBarnes.base_real {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c < 0)
    (hac : a.re < 1 + c) (w : ℝ) :
    ∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I) =
        2*π*IncompleteGammaBarnes.upperRhs a w := by
  set x : ℝ := Real.exp w with hx
  have hx0 : 0 < x := Real.exp_pos w
  have hb := kummerU_barnes (a := 1-a) (b := 1-a) (σ := c) hx0 (by simp; linarith)
    (by simp; linarith) hc1
  have hG1 : Gamma (1-a) ≠ 0 := Gamma_ne_zero fun m h => ha m (by linear_combination -h)
  have hxc : ∀ s : ℂ, (x:ℂ)^s = exp (s*w) := fun s => by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), hx, ofReal_exp,
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]; ring_nf
  have hpt : ∀ t : ℝ, Gamma (1-a + c + I*t) * Gamma (1 + (1-a) - (1-a) + c + I*t) *
      Gamma (-(c + I*t)) / (Gamma (1-a) * Gamma (1 + (1-a) - (1-a))) * (x:ℂ)^(-(c + I*t)) * I =
      (-I/Gamma (1-a)) * IncompleteGammaBarnes.integrand a w (c + t*I) := by
    intro t
    have hr := Complex.Gamma_mul_Gamma_one_sub (-(c + I*t))
    rw [show 1 - -((c:ℂ) + I*t) = 1 + (1-a) - (1-a) + c + I*t by ring,
      show (π:ℂ) * -((c:ℂ) + I*t) = -(π*(c + t*I)) by ring, Complex.sin_neg] at hr
    rw [show 1 + (1-a) - (1-a) = (1:ℂ) by ring, Gamma_one, mul_one, hxc]
    unfold IncompleteGammaBarnes.integrand
    rw [show (1:ℂ) + c + I*t = 1 + (1-a) - (1-a) + c + I*t by ring,
      show (1-a + c + I*t : ℂ) = c + t*I + 1 - a by ring, show -((c:ℂ) + I*t) = -(c + t*I) by ring]
    rw [show (c:ℂ) + t*I + 1 - a = (c + t*I) + 1 - a by ring] at *
    have hrr : Gamma (1 + (1-a) - (1-a) + c + I*t) * Gamma (-(c + t*I)) =
        -(π / Complex.sin (π*(c + t*I))) := by
      rw [show -((c:ℂ) + t*I) = -(c + I*t) by ring, mul_comm, hr, div_neg]
    rw [div_mul_eq_mul_div, mul_assoc (Gamma _), hrr]
    field_simp
  simp only [hpt] at hb
  rw [integral_const_mul] at hb
  rw [IncompleteGammaBarnes.upperRhs,
      upperIncompleteGammaOnLog_eq_upperIncompleteGamma a (by simp [Real.pi_pos])
    (by simp [Real.pi_pos.le]), upperIncompleteGamma, ← ofReal_exp, ← hx, hb, hxc]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : exp (-(1-a)*w) * exp ((1-a)*w) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (-(x:ℂ)) * exp (x:ℂ) = 1 := by rw [← Complex.exp_add]; simp
  rw [show (1-a)*(w:ℂ) + (x:ℂ) = (1-a)*w + x by ring, Complex.exp_add]
  field_simp
  have hI : (∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + I*y)) = ∫ y : ℝ,
      IncompleteGammaBarnes.integrand a w (c + y*I) := by
    congr 1; funext y; ring_nf
  rw [hI]
  have he3 : exp ((1-a)*(w:ℂ)) * exp (-((1-a)*(w:ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  set J := ∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I)
  linear_combination (-J) * he3 - (J * exp ((1-a)*(w:ℂ)) * exp (-((1-a)*(w:ℂ)))) * he2

end DLMF.Confluent

end
