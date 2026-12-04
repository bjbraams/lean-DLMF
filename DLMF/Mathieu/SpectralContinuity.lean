/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Spectral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration

import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration

import DLMF.Mathieu.Properties.BasicSolutions
import DLMF.Mathieu.ParameterAnalyticity
import TauCeti.Analysis.Analytic.Inverse
import DLMF.Mathieu.SturmBridge
import DLMFMathlib.Analysis.ODE.SturmDeformationContinuity
import DLMF.Mathieu.Basic.SpectralExistence
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMFMathlib.Analysis.ODE.SturmSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Continuity of the Mathieu eigenvalues and of the zeros of `ce_n`, `se_n` in `q`

For real `q` the eigenvalues `a_n(q)`, `b_n(q)` (DLMF §28.2(v)) are the ordered real roots of
the four characteristic functions `w_I'(π/2; a, q)`, `w_I(π/2; a, q)`, `w_II'(π/2; a, q)`,
`w_II(π/2; a, q)` of Table 28.2.1. Lagrange's identity on `[0, π/2]` gives a difference formula
`characteristicValue(a', q) - characteristicValue(a, q) = (a' - a) g(a, a', q)` with `g` jointly
continuous, and the Wronskian shows
that `g(a, a, q) ≠ 0` at a root: all roots are simple. Since no root lies below `-(2|q| + 1)`,
the `k`-th root depends continuously on `q`
(`ODE.SturmDeformation.eventually_exists_zero_encard_inter_Iio_eq`).

The zeros of `w_I(x; a_n(q), q)` and `w_II(x; b_n(q), q)` in `0 < x < π/2` are simple and their
number does not depend on `q` (Sturm oscillation, `DLMF.Mathieu.encard_zeros_mathieuWI_mathieuA`),
so the same argument, now in the variable `x`, shows that they are continuous functions of `q`
(DLMF §28.9).

## Main results

* `continuous_mathieuA`, `continuous_mathieuB`: `a_n(q)`, `b_n(q)` are continuous in real `q`.
* `exists_continuous_zeros_mathieuWI_mathieuA`, `exists_continuous_zeros_mathieuWII_mathieuB`:
  the zeros of `w_I(x; a_n(q), q)` and `w_II(x; b_n(q), q)` in `(0, π/2)` are continuous
  functions of `q`.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Mathieu

namespace SpectralContinuity

/-! ### The real basic solutions -/

/-- The basic solution `w_I` (`b = false`) or `w_II` (`b = true`). -/
private def fundamentalSolution (b : Bool) (a q : ℂ) : ℂ → ℂ := if b then mathieuWII a q else
    mathieuWI a q

/-- Each selected fundamental solution satisfies Mathieu's equation. -/
private lemma isMathieuSolution_fundamentalSolution (b : Bool) (a q : ℂ) : IsMathieuSolution a q
    (fundamentalSolution b a q) := by
  cases b
  · exact isMathieuSolution_mathieuWI a q
  · exact isMathieuSolution_mathieuWII a q

/-- The selected fundamental solution has its normalized initial value. -/
private lemma fundamentalSolution_zero (b : Bool) (a q : ℂ) : fundamentalSolution b a q 0 = ((if b
    then 0 else 1 : ℝ) : ℂ) := by
  cases b
  · simp [fundamentalSolution, (mathieuWI_spec a q).2.1]
  · simp [fundamentalSolution, (mathieuWII_spec a q).2.1]

/-- The selected fundamental derivative has its normalized initial value. -/
private lemma deriv_fundamentalSolution_zero (b : Bool) (a q : ℂ) :
    deriv (fundamentalSolution b a q) 0 = ((if b then 1 else 0 : ℝ) : ℂ) := by
  cases b
  · simp [fundamentalSolution, (mathieuWI_spec a q).2.2]
  · simp [fundamentalSolution, (mathieuWII_spec a q).2.2]

/-- The selected fundamental family is real on the real line and has the stated derivatives. -/
private lemma realFamily (b : Bool) (Q : ℝ) :
    (∀ (a x : ℝ), fundamentalSolution b a Q x = ((fundamentalSolution b a Q x).re : ℂ) ∧
      deriv (fundamentalSolution b a Q) x = ((deriv (fundamentalSolution b a Q) x).re : ℂ)) ∧
    (∀ (a x : ℝ), HasDerivAt (fun x : ℝ => (fundamentalSolution b a Q x).re) (deriv
      (fundamentalSolution b a Q) x).re x) ∧
    (∀ (a x : ℝ), HasDerivAt (fun x : ℝ => (deriv (fundamentalSolution b a Q) x).re)
      ((2 * Q * Real.cos (2 * x) - a) * (fundamentalSolution b a Q x).re) x) ∧
    ∀ (x : ℝ), (Differentiable ℂ fun a => fundamentalSolution b a Q x) ∧
      Differentiable ℂ fun a => deriv (fundamentalSolution b a Q) x :=
  real_family_of_isMathieuSolution Q (w := fun a => fundamentalSolution b a Q)
    (fun a => isMathieuSolution_fundamentalSolution b a Q) (fundamentalSolution_zero b · Q)
      (deriv_fundamentalSolution_zero b · Q)

/-- Real restriction of the basic solution. -/
private def realFundamentalSolution (b : Bool) (a Q x : ℝ) : ℝ := (fundamentalSolution b a Q x).re
/-- Real restriction of its derivative. -/
private def realFundamentalDerivative (b : Bool) (a Q x : ℝ) : ℝ := (deriv (fundamentalSolution b a
    Q) x).re

/-- The fundamental solution equals the complex embedding of its real restriction. -/
private lemma fundamentalSolution_eq_ofReal (b : Bool) (a Q x : ℝ) : fundamentalSolution b a Q x =
    (realFundamentalSolution b a Q x : ℂ) := ((realFamily b Q).1 a x).1
/-- The fundamental derivative equals the complex embedding of its real restriction. -/
private lemma deriv_fundamentalSolution_eq_ofReal (b : Bool) (a Q x : ℝ) : deriv
    (fundamentalSolution b a Q) x = (realFundamentalDerivative b a Q x : ℂ) :=
  ((realFamily b Q).1 a x).2

/-- The real fundamental solution has the real fundamental derivative. -/
private lemma hasDerivAt_realFundamentalSolution (b : Bool) (a Q x : ℝ) : HasDerivAt
    (realFundamentalSolution b a Q) (realFundamentalDerivative b a Q x) x :=
  (realFamily b Q).2.1 a x
/-- The real fundamental derivative satisfies Mathieu's equation. -/
private lemma hasDerivAt_realFundamentalDerivative (b : Bool) (a Q x : ℝ) :
    HasDerivAt (realFundamentalDerivative b a Q) ((2 * Q * Real.cos (2 * x) - a) *
      realFundamentalSolution b a Q x) x :=
  (realFamily b Q).2.2.1 a x

/-- The real fundamental solution has its normalized initial value. -/
private lemma realFundamentalSolution_zero (b : Bool) (a Q : ℝ) : realFundamentalSolution b a Q 0 =
    if b then 0 else 1 := by
  simp only [realFundamentalSolution]
  rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, fundamentalSolution_zero, Complex.ofReal_re]
/-- The real fundamental derivative has its normalized initial value. -/
private lemma realFundamentalDerivative_zero (b : Bool) (a Q : ℝ) : realFundamentalDerivative b a Q
    0 = if b then 1 else 0 := by
  simp only [realFundamentalDerivative]
  rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, deriv_fundamentalSolution_zero,
    Complex.ofReal_re]

/-- The sign of the Wronskian `R_b D_{¬b} - D_b R_{¬b}`. -/
private def wronskianSign (b : Bool) : ℝ := if b then -1 else 1

/-- The square of the Wronskian sign is one. -/
private lemma wronskianSign_mul_self (b : Bool) : wronskianSign b * wronskianSign b = 1 := by cases
    b <;> norm_num [wronskianSign]

/-- The selected real fundamental pair has its prescribed Wronskian sign. -/
private lemma wronskian (b : Bool) (a Q x : ℝ) :
    realFundamentalSolution b a Q x * realFundamentalDerivative (!b) a Q x -
      realFundamentalDerivative b a Q x * realFundamentalSolution (!b) a Q x = wronskianSign b := by
  have h := mathieuWI_wronskian (a := (a : ℂ)) (q := (Q : ℂ)) (x : ℂ)
  have e1 := fundamentalSolution_eq_ofReal false a Q x
  have e2 := fundamentalSolution_eq_ofReal true a Q x
  have e3 := deriv_fundamentalSolution_eq_ofReal false a Q x
  have e4 := deriv_fundamentalSolution_eq_ofReal true a Q x
  simp only [fundamentalSolution, Bool.false_eq_true, ↓reduceIte] at e1 e2 e3 e4
  rw [e1, e2, e3, e4] at h
  have h' : realFundamentalSolution false a Q x * realFundamentalDerivative true a Q x -
    realFundamentalDerivative false a Q x * realFundamentalSolution true a Q x = 1 := by
    exact_mod_cast h
  cases b
  · simpa [wronskianSign] using h'
  · simp only [Bool.not_true, wronskianSign, ↓reduceIte]; linarith

/-- The real fundamental solution is jointly continuous. -/
private lemma continuous_realFundamentalSolution (b : Bool) :
    Continuous (fun p : ℝ × ℝ × ℝ => realFundamentalSolution b p.1 p.2.1 p.2.2) := by
  have hm : Continuous (fun p : ℝ × ℝ × ℝ => (((p.2.2 : ℝ) : ℂ), ((p.1 : ℝ) : ℂ),
      ((p.2.1 : ℝ) : ℂ))) := by fun_prop
  cases b
  · exact Complex.continuous_re.comp (differentiable_mathieuWI_mathieuWII.1.continuous.comp hm)
  · exact Complex.continuous_re.comp (differentiable_mathieuWI_mathieuWII.2.continuous.comp hm)

/-- The real fundamental derivative equals its initial value plus the integral of its equation. -/
private lemma realFundamentalDerivative_eq_initial_add_integral (b : Bool) (a Q x : ℝ) :
    realFundamentalDerivative b a Q x = realFundamentalDerivative b a Q 0 + ∫ s in (0 : ℝ)..x, (2 *
      Q * Real.cos (2 * s) - a) * realFundamentalSolution b a Q s := by
  have hc : Continuous (fun s => (2 * Q * Real.cos (2 * s) - a) * realFundamentalSolution b a Q s)
    := by
    have : Continuous (realFundamentalSolution b a Q) := (continuous_realFundamentalSolution b).comp
      (by fun_prop :
      Continuous (fun x : ℝ => (a, Q, x)))
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ =>
    hasDerivAt_realFundamentalDerivative b a Q s)
    (hc.intervalIntegrable _ _)]
  ring

/-- The real fundamental derivative is jointly continuous. -/
private lemma continuous_realFundamentalDerivative (b : Bool) :
    Continuous (fun p : ℝ × ℝ × ℝ => realFundamentalDerivative b p.1 p.2.1 p.2.2) := by
  have e : (fun p : ℝ × ℝ × ℝ => realFundamentalDerivative b p.1 p.2.1 p.2.2) = fun p =>
      (if b then 1 else 0) + ∫ s in (0 : ℝ)..p.2.2,
        (2 * p.2.1 * Real.cos (2 * s) - p.1) * realFundamentalSolution b p.1 p.2.1 s := by
    funext p; rw [realFundamentalDerivative_eq_initial_add_integral, realFundamentalDerivative_zero]
  rw [e]
  refine continuous_const.add ?_
  have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) =>
      (2 * p.2 * Real.cos (2 * s) - p.1) * realFundamentalSolution b p.1 p.2 s) := by
    have : Continuous (fun p : (ℝ × ℝ) × ℝ => realFundamentalSolution b p.1.1 p.1.2 p.2) :=
      (continuous_realFundamentalSolution b).comp (by fun_prop :
        Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)))
    exact (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (2 * p.1.2 * Real.cos (2 * p.2) - p.1.1))).mul this
  have := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := MeasureTheory.volume) (a₀ := 0) hf
  exact this.comp (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)))

/-! ### Lagrange's identity and the difference formula -/

/-- Lagrange's identity on `[0, X]` for solutions with parameters `a` and `a'`. -/
private lemma integral_cross {a a' Q X : ℝ} {y y' z z' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((2 * Q * Real.cos (2 * x) - a) * y x) x)
    (hz : ∀ x, HasDerivAt z (z' x) x)
    (hz' : ∀ x, HasDerivAt z' ((2 * Q * Real.cos (2 * x) - a') * z x) x) :
    (a' - a) * ∫ x in (0 : ℝ)..X, z x * y x =
      (z X * y' X - z' X * y X) - (z 0 * y' 0 - z' 0 * y 0) := by
  have hc : Continuous (fun x => (a' - a) * (z x * y x)) := by
    have := continuous_iff_continuousAt.2 fun x => (hz x).continuousAt
    have := continuous_iff_continuousAt.2 fun x => (hy x).continuousAt
    fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => z x * y' x - z' x * y x)
    (fun x _ => ?_) (hc.intervalIntegrable _ _)
  convert ((hz x).mul (hy' x)).sub ((hz' x).mul (hy x)) using 1
  ring

/-- `∫₀^X R_b(a') R_c(a)`. -/
private def productIntegral (b c : Bool) (a a' Q X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X,
    realFundamentalSolution b a' Q x * realFundamentalSolution c a Q x

/-- **Difference formulas** for the basic solutions at `X`. -/
private lemma realFundamentalSolution_sub_and_realFundamentalDerivative_sub (b : Bool) (a a' Q X :
    ℝ) :
    realFundamentalSolution b a' Q X - realFundamentalSolution b a Q X = (a' - a) * (wronskianSign b
      * (realFundamentalSolution b a Q X * productIntegral b (!b) a a' Q X -
        realFundamentalSolution (!b) a Q X * productIntegral b b a a' Q X)) ∧
      realFundamentalDerivative b a' Q X - realFundamentalDerivative b a Q X = (a' - a) *
        (wronskianSign b * (realFundamentalDerivative b a Q X * productIntegral b (!b) a a' Q X -
        realFundamentalDerivative (!b) a Q X * productIntegral b b a a' Q X)) := by
  have h1 := integral_cross (X := X) (hasDerivAt_realFundamentalSolution b a Q)
    (hasDerivAt_realFundamentalDerivative b a Q)
    (hasDerivAt_realFundamentalSolution b a' Q) (hasDerivAt_realFundamentalDerivative b a' Q)
  have h2 := integral_cross (X := X) (hasDerivAt_realFundamentalSolution (!b) a Q)
    (hasDerivAt_realFundamentalDerivative (!b) a Q)
    (hasDerivAt_realFundamentalSolution b a' Q) (hasDerivAt_realFundamentalDerivative b a' Q)
  have hW0 := wronskian b a Q 0
  have hWX := wronskian b a Q X
  have hs := wronskianSign_mul_self b
  have e1 : realFundamentalSolution b a' Q 0 = realFundamentalSolution b a Q 0 := by rw
    [realFundamentalSolution_zero, realFundamentalSolution_zero]
  have e2 : realFundamentalDerivative b a' Q 0 = realFundamentalDerivative b a Q 0 := by rw
    [realFundamentalDerivative_zero, realFundamentalDerivative_zero]
  rw [e1, e2] at h1 h2
  simp only [productIntegral]
  constructor
  · linear_combination (-(wronskianSign b * realFundamentalSolution b a Q X)) * h2 + (wronskianSign
    b * realFundamentalSolution (!b) a Q X) * h1 +
      (-(wronskianSign b * realFundamentalSolution b a' Q X)) * hWX + (wronskianSign b *
        realFundamentalSolution b a Q X) * hW0 +
      (-(realFundamentalSolution b a' Q X - realFundamentalSolution b a Q X)) * hs
  · linear_combination (-(wronskianSign b * realFundamentalDerivative b a Q X)) * h2 +
    (wronskianSign b * realFundamentalDerivative (!b) a Q X) * h1 +
      (-(wronskianSign b * realFundamentalDerivative b a' Q X)) * hWX + (wronskianSign b *
        realFundamentalDerivative b a Q X) * hW0 +
      (-(realFundamentalDerivative b a' Q X - realFundamentalDerivative b a Q X)) * hs

/-- The product integral of the real fundamental solutions is jointly continuous. -/
private lemma continuous_productIntegral (b c : Bool) (X : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => productIntegral b c p.1 p.2.1 p.2.2 X) := by
  simp only [productIntegral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h1 : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => realFundamentalSolution b p.1.2.1 p.1.2.2 p.2) :=
    (continuous_realFundamentalSolution b).comp (by fun_prop :
      Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.2.1, p.1.2.2, p.2)))
  have h2 : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => realFundamentalSolution c p.1.1 p.1.2.2 p.2) :=
    (continuous_realFundamentalSolution c).comp (by fun_prop :
      Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.2, p.2)))
  exact h1.mul h2

/-! ### The characteristic functions at `π/2` -/

/-- The characteristic function: `w_b'(π/2; a, Q)` (`e = true`) or `w_b(π/2; a, Q)`. -/
private def characteristicValue (e b : Bool) (a Q : ℝ) : ℝ := if e then realFundamentalDerivative b
    a Q (π / 2) else realFundamentalSolution b a Q (π / 2)

/-- The slope in the difference formula for `characteristicValue`. -/
private def differenceSlope (e b : Bool) (a a' Q : ℝ) : ℝ :=
  wronskianSign b * (characteristicValue e b a Q * productIntegral b (!b) a a' Q (π / 2) -
    characteristicValue e (!b) a Q * productIntegral b b a a' Q (π / 2))

/-- The difference of characteristic values factors through its difference slope. -/
private lemma characteristicValue_sub (e b : Bool) (a a' Q : ℝ) :
    characteristicValue e b a' Q - characteristicValue e b a Q = (a' - a) * differenceSlope e b a a'
      Q := by
  obtain ⟨h1, h2⟩ := realFundamentalSolution_sub_and_realFundamentalDerivative_sub b a a' Q (π / 2)
  cases e
  · simpa [characteristicValue, differenceSlope] using h1
  · simpa [characteristicValue, differenceSlope] using h2

/-- The characteristic value is jointly continuous in spectral and potential parameters. -/
private lemma continuous_characteristicValue (e b : Bool) : Continuous (fun p : ℝ × ℝ =>
    characteristicValue e b p.1 p.2) := by
  cases e
  · exact (continuous_realFundamentalSolution b).comp (by fun_prop : Continuous (fun p : ℝ × ℝ =>
    (p.1, p.2, π / 2)))
  · exact (continuous_realFundamentalDerivative b).comp (by fun_prop : Continuous (fun p : ℝ × ℝ =>
    (p.1, p.2, π / 2)))

/-- The characteristic difference slope is jointly continuous. -/
private lemma continuous_differenceSlope (e b : Bool) :
    Continuous (fun p : ℝ × ℝ × ℝ => differenceSlope e b p.1 p.2.1 p.2.2) := by
  have hF : ∀ c : Bool, Continuous (fun p : ℝ × ℝ × ℝ => characteristicValue e c p.1 p.2.2) := fun c
    =>
    (continuous_characteristicValue e c).comp (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => (p.1,
      p.2.2)))
  simp only [differenceSlope]
  exact continuous_const.mul (((hF b).mul (continuous_productIntegral b (!b) _)).sub
    ((hF (!b)).mul (continuous_productIntegral b b _)))

/-- The derivative of `a ↦ characteristicValue(a, Q)` is `differenceSlope(a, a, Q)`. -/
private lemma hasDerivAt_characteristicValue (e b : Bool) (a Q : ℝ) :
    HasDerivAt (fun a => characteristicValue e b a Q) (differenceSlope e b a a Q) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Tendsto (fun a' => differenceSlope e b a a' Q) (𝓝[≠] a) (𝓝 (differenceSlope e b a a Q))
    := by
    have : Continuous (fun a' => differenceSlope e b a a' Q) :=
      (continuous_differenceSlope e b).comp (by fun_prop : Continuous (fun a' : ℝ => (a, a', Q)))
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' (eventually_nhdsWithin_of_forall fun a' ha' => ?_)
  have hne : a' - a ≠ 0 := sub_ne_zero.mpr ha'
  rw [slope_def_field, characteristicValue_sub]
  field_simp

/-- A solution with nonzero initial data has `∫₀^X y² > 0`. -/
private lemma integral_mul_self_pos {y y' : ℝ → ℝ} (hy : ∀ x, HasDerivAt y (y' x) x)
    (hne : y 0 ≠ 0 ∨ y' 0 ≠ 0) {X : ℝ} (hX : 0 < X) : 0 < ∫ x in (0 : ℝ)..X, y x * y x := by
  have hc : Continuous y := continuous_iff_continuousAt.2 fun x => (hy x).continuousAt
  obtain ⟨p, hp, hyp⟩ : ∃ p ∈ Ioo 0 X, y p ≠ 0 := by
    by_cases h0 : y 0 = 0
    · have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), y x ≠ y 0 :=
        ((hy 0).eventually_ne (hne.resolve_left (not_not.mpr h0))).filter_mono
          (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
      obtain ⟨p, hp1, hp2⟩ := (h1.and (Ioo_mem_nhdsGT hX)).exists
      exact ⟨p, hp2, h0 ▸ hp1⟩
    · have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), y x ≠ 0 :=
        nhdsWithin_le_nhds (hc.continuousAt.eventually_ne h0)
      obtain ⟨p, hp1, hp2⟩ := (h1.and (Ioo_mem_nhdsGT hX)).exists
      exact ⟨p, hp2, hp1⟩
  have hcont : Continuous (fun x => y x * y x) := hc.mul hc
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (MeasureTheory.ae_of_all _ fun x => mul_self_nonneg _) (hcont.intervalIntegrable _ _)]
  refine ⟨hX, ?_⟩
  have hopen : IsOpen (Function.support fun x => y x * y x) := hcont.isOpen_support
  have hpS : p ∈ Function.support fun x => y x * y x := by simpa using hyp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hpS
  set r := min ε (min p (X - p)) with hr
  have hr0 : 0 < r := lt_min hε (lt_min hp.1 (by linarith [hp.2]))
  have hsub : Ioo (p - r) (p + r) ⊆ (Function.support fun x => y x * y x) ∩ Ioc 0 X := by
    intro x hx
    have h1 : r ≤ ε := min_le_left _ _
    have h2 : r ≤ p := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : r ≤ X - p := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨hball ?_, by linarith [hx.1], by linarith [hx.2]⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- **Simple roots**: at a root of `characteristicValue`, the derivative `differenceSlope(a, a, Q)`
does not vanish. -/
private lemma differenceSlope_ne_zero (e b : Bool) {a Q : ℝ} (h : characteristicValue e b a Q = 0) :
    differenceSlope e b a a Q ≠ 0 := by
  have hW := wronskian b a Q (π / 2)
  have hF' : characteristicValue e (!b) a Q ≠ 0 := by
    intro h'
    cases e <;> simp only [characteristicValue, Bool.false_eq_true, ↓reduceIte] at h h' <;>
      rw [h, h'] at hW <;> cases b <;> norm_num [wronskianSign] at hW
  have hI : 0 < productIntegral b b a a Q (π / 2) := integral_mul_self_pos
    (hasDerivAt_realFundamentalSolution b a Q)
    (by cases b <;> simp [realFundamentalSolution_zero, realFundamentalDerivative_zero]) (by
      positivity)
  simp only [differenceSlope, h, zero_mul, zero_sub, mul_neg, neg_ne_zero]
  refine mul_ne_zero (by cases b <;> norm_num [wronskianSign]) (mul_ne_zero hF' hI.ne')

/-- No roots below `-(2|Q| + 1)`. -/
private lemma characteristicValue_ne_zero_of_lt (e b : Bool) {a Q : ℝ} (ha : a < -(2 * |Q| + 1)) :
    characteristicValue e b a Q ≠ 0 := by
  have hQ : ∀ x ∈ Icc (0 : ℝ) (π / 2), |2 * Q * Real.cos (2 * x)| ≤ 2 * |Q| + 1 := by
    intro x _
    rw [abs_mul, abs_mul, abs_two]
    have := Real.abs_cos_le_one (2 * x)
    nlinarith [abs_nonneg Q]
  have h := ODE.endpoint_ne_zero_of_lt_neg (Q := fun x => 2 * Q * Real.cos (2 * x))
    (by positivity) hQ ha (hasDerivAt_realFundamentalSolution b a Q)
      (hasDerivAt_realFundamentalDerivative b a Q)
    (by cases b <;> simp [realFundamentalSolution_zero, realFundamentalDerivative_zero]) (by cases b
      <;> simp [realFundamentalSolution_zero, realFundamentalDerivative_zero])
  cases e
  · exact h.1
  · exact h.2

/-- **Continuity of the `k`-th root** of `characteristicValue(·, Q)` in `Q`. -/
private lemma continuous_nthLeast (e b : Bool) (k : ℕ)
    (hex : ∀ Q, ∃ x ∈ {a : ℝ | characteristicValue e b a Q = 0}, ({a : ℝ | characteristicValue e b a
      Q = 0} ∩ Iio x).encard = k) :
    Continuous fun Q => Set.nthLeast {a : ℝ | characteristicValue e b a Q = 0} k := by
  rw [continuous_iff_continuousAt]
  intro Q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hz, hzk⟩ := Set.nthLeast_spec (hex Q₀)
  set z := Set.nthLeast {a : ℝ | characteristicValue e b a Q₀ = 0} k with hzdef
  set A := -(2 * (|Q₀| + 1) + 1) - 1 with hA
  have hnear : ∀ᶠ Q in 𝓝 Q₀, |Q| < |Q₀| + 1 := by
    filter_upwards [Metric.ball_mem_nhds Q₀ one_pos] with Q hQ
    rw [Metric.mem_ball, Real.dist_eq] at hQ
    have := abs_sub_abs_le_abs_sub Q Q₀
    linarith
  have hlow : ∀ Q, |Q| < |Q₀| + 1 → ∀ a, a ≤ A + 1 → characteristicValue e b a Q ≠ 0 := fun Q hQ a
    ha =>
    characteristicValue_ne_zero_of_lt e b (by linarith)
  have hset : ∀ Q, |Q| < |Q₀| + 1 → {a | A < a ∧ characteristicValue e b a Q = 0} = {a |
    characteristicValue e b a Q = 0} := by
    intro Q hQ
    ext a
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hle
    exact hlow Q hQ a (by linarith) h
  have hQ₀ : |Q₀| < |Q₀| + 1 := by linarith
  have hzA : A < z := by
    by_contra hle
    exact hlow Q₀ hQ₀ z (by linarith) hz
  have hcY : ContinuousOn (Function.uncurry fun Q a => characteristicValue e b a Q) (univ ×ˢ univ)
    :=
    ((continuous_characteristicValue e b).comp continuous_swap).continuousOn
  have hcY' : ContinuousOn (Function.uncurry fun Q a => differenceSlope e b a a Q) (univ ×ˢ univ) :=
    ((continuous_differenceSlope e b).comp (by fun_prop :
      Continuous (fun p : ℝ × ℝ => (p.2, p.2, p.1)))).continuousOn
  have hev := ODE.SturmDeformation.eventually_exists_zero_encard_inter_Iio_eq
    (Y := fun Q a => characteristicValue e b a Q) (Y' := fun Q a => differenceSlope e b a a Q)
      isOpen_univ hcY hcY'
    (fun Q _ a _ => hasDerivAt_characteristicValue e b a Q) (fun Q _ a _ h =>
      differenceSlope_ne_zero e b h) (mem_univ Q₀)
    (A := A) one_pos (by
      filter_upwards [hnear] with Q hQ x hx
      exact hlow Q hQ x hx.2) hzA hz (by rw [hset Q₀ hQ₀]; exact hzk) hε
  filter_upwards [hev, hnear] with Q hx hQ
  obtain ⟨x, hxz, -, hx0, hxk⟩ := hx
  rw [hset Q hQ] at hxk
  rw [Set.nthLeast_eq_of hx0 hxk, Real.dist_eq]
  exact hxz

/-- `((π / 2 : ℝ) : ℂ) = π / 2`. -/
private lemma ofReal_pi_div_two' : ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 := by push_cast; ring

/-- The characteristic function is analytic in the spectral and deformation parameters. -/
private lemma analyticAt_characteristicValue (e b : Bool) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun v : ℝ × ℝ => characteristicValue e b v.2 v.1) p := by
  let E (v : ℝ × ℝ) : (ℂ × ℂ) × ℂ := (((v.2 : ℂ), (v.1 : ℂ)), (π / 2 : ℝ))
  let W (v : (ℂ × ℂ) × ℂ) :=
    (fundamentalSolution b v.1.1 v.1.2 v.2, deriv (fundamentalSolution b v.1.1 v.1.2) v.2)
  have hW : AnalyticAt ℂ W (E p) := by
    cases b
    · exact analyticAt_mathieuWI_jet (E p)
    · exact analyticAt_mathieuWII_jet (E p)
  have hE : AnalyticAt ℝ E p :=
    (((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd).prod
      ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst)).prod analyticAt_const
  have h := hW.restrictScalars.comp hE
  cases e
  · exact (Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp h)
  · exact (Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp h)

/-- A continuous branch of real characteristic roots is analytic by simplicity. -/
private lemma analyticAt_of_continuous_characteristicRoot (e b : Bool) {f : ℝ → ℝ}
    (hf : Continuous f) (hroot : ∀ q, characteristicValue e b (f q) q = 0) (q : ℝ) :
    AnalyticAt ℝ f q := by
  have hsimple : deriv (fun a => characteristicValue e b a q) (f q) ≠ 0 := by
    rw [(hasDerivAt_characteristicValue e b (f q) q).deriv]
    exact differenceSlope_ne_zero e b (hroot q)
  obtain ⟨g, hg, -, -, hgraph⟩ :=
    (analyticAt_characteristicValue e b (q, f q)).exists_analyticAt_eventually_eq_zero_iff
      (hroot q) hsimple
  have h := (continuous_id.prodMk hf).continuousAt (x := q).tendsto.eventually hgraph
  exact hg.congr (h.mono fun t ht => ht.mp (hroot t))

/-- The even characteristic spectrum equals the corresponding zero set. -/
private lemma mathieuSpecA_eq (n : ℕ) (q : ℝ) :
    mathieuSpecA n q = {a : ℝ | characteristicValue (decide (Even n)) false a q = 0} := by
  unfold mathieuSpecA
  have e1 := fun a : ℝ => fundamentalSolution_eq_ofReal false a q (π / 2)
  have e2 := fun a : ℝ => deriv_fundamentalSolution_eq_ofReal false a q (π / 2)
  simp only [fundamentalSolution, Bool.false_eq_true, ↓reduceIte, ofReal_pi_div_two'] at e1 e2
  split_ifs with h
  · ext a; simp [characteristicValue, h, e2 a]
  · ext a; simp [characteristicValue, h, e1 a]

/-- The odd characteristic spectrum equals the corresponding zero set. -/
private lemma mathieuSpecB_eq (n : ℕ) (q : ℝ) :
    mathieuSpecB n q = {a : ℝ | characteristicValue (!decide (Even n)) true a q = 0} := by
  unfold mathieuSpecB
  have e1 := fun a : ℝ => fundamentalSolution_eq_ofReal true a q (π / 2)
  have e2 := fun a : ℝ => deriv_fundamentalSolution_eq_ofReal true a q (π / 2)
  simp only [fundamentalSolution, ↓reduceIte, ofReal_pi_div_two'] at e1 e2
  split_ifs with h
  · ext a; simp [characteristicValue, h, e1 a]
  · ext a; simp [characteristicValue, h, e2 a]

end SpectralContinuity

open SpectralContinuity

/-- **Continuity of `a_n(q)`** in real `q` (DLMF §28.2(v), §28.7: the eigenvalues are analytic,
in particular continuous, functions of real `q`). -/
theorem continuous_mathieuA (n : ℕ) : Continuous (mathieuA n) := by
  have e : mathieuA n = fun q => Set.nthLeast {a : ℝ | characteristicValue (decide (Even n)) false a
    q = 0} (n / 2) :=
    funext fun q => by simp only [mathieuA, mathieuSpecA_eq]
  rw [e]
  exact continuous_nthLeast _ _ _ fun q => by
    rw [← mathieuSpecA_eq]; exact mathieuSpecA_exists n q _

/-- **Continuity of `b_n(q)`** in real `q` (DLMF §28.2(v)); `b_0` is the junk value `0`. -/
theorem continuous_mathieuB (n : ℕ) : Continuous (mathieuB n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have e : mathieuB 0 = fun _ => 0 := funext fun q => by simp [mathieuB]
    rw [e]; exact continuous_const
  have e : mathieuB n = fun q =>
      Set.nthLeast {a : ℝ | characteristicValue (!decide (Even n)) true a q = 0} ((n - 1) / 2) :=
    funext fun q => by simp only [mathieuB, hn, ↓reduceIte, mathieuSpecB_eq]
  rw [e]
  exact continuous_nthLeast _ _ _ fun q => by
    rw [← mathieuSpecB_eq]; exact mathieuSpecB_exists n q _

/-- Each real spectral branch of the first fundamental solution is real analytic. -/
theorem analyticAt_mathieuA (n : ℕ) (q : ℝ) : AnalyticAt ℝ (mathieuA n) q := by
  refine analyticAt_of_continuous_characteristicRoot (decide (Even n)) false
    (continuous_mathieuA n) (fun t => ?_) q
  have h := (mathieuA_spec n t).1
  rw [mathieuSpecA_eq] at h
  exact h

/-- Each real spectral branch of the second fundamental solution is real analytic. -/
theorem analyticAt_mathieuB {n : ℕ} (hn : n ≠ 0) (q : ℝ) : AnalyticAt ℝ (mathieuB n) q := by
  refine analyticAt_of_continuous_characteristicRoot (!decide (Even n)) true
    (continuous_mathieuB n) (fun t => ?_) q
  have h := (mathieuB_spec hn t).1
  rw [mathieuSpecB_eq] at h
  exact h

namespace SpectralContinuity

/-! ### Zeros in `x` -/

/-- Zeros of the first fundamental solution are zeros of its real characteristic expression. -/
private lemma mathieuWI_eq_zero_iff (a q x : ℝ) : mathieuWI a q x = 0 ↔ realFundamentalSolution
    false a q x = 0 := by
  have := fundamentalSolution_eq_ofReal false a q x
  simp only [fundamentalSolution, Bool.false_eq_true, ↓reduceIte] at this
  rw [this, Complex.ofReal_eq_zero]

/-- Zeros of the second fundamental solution are zeros of its real characteristic expression. -/
private lemma mathieuWII_eq_zero_iff (a q x : ℝ) : mathieuWII a q x = 0 ↔ realFundamentalSolution
    true a q x = 0 := by
  have := fundamentalSolution_eq_ofReal true a q x
  simp only [fundamentalSolution, ↓reduceIte] at this
  rw [this, Complex.ofReal_eq_zero]

/-- The real fundamental solution and its derivative cannot vanish simultaneously. -/
private lemma realFundamentalDerivative_ne_zero_of_solution_eq_zero (b : Bool) {a q x : ℝ} (h :
    realFundamentalSolution b a q x = 0) : realFundamentalDerivative b a q x ≠ 0 := by
  intro h'
  have := wronskian b a q x
  rw [h, h'] at this
  cases b <;> norm_num [wronskianSign] at this

end SpectralContinuity

/-- **Continuity of the zeros of `w_I(x; a_m(q), q)`** in `(0, π/2)`: with `n = ⌊m/2⌋`, they are
`n` continuous functions of real `q` (DLMF §28.9). -/
theorem exists_continuous_zeros_mathieuWI_mathieuA (m : ℕ) {n : ℕ} (hmn : m / 2 = n) :
    ∃ Z : Fin n → ℝ → ℝ, (∀ k, Continuous (Z k)) ∧ ∀ q : ℝ,
      {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWI (mathieuA m q) q x = 0} =
        range fun k => Z k q := by
  set Y : ℝ → ℝ → ℝ := fun q x => realFundamentalSolution false (mathieuA m q) q x
  have hcY : Continuous (Function.uncurry Y) := (continuous_realFundamentalSolution false).comp
    (((continuous_mathieuA m).comp continuous_fst).prodMk continuous_id)
  have hcY' : Continuous (Function.uncurry fun q x => realFundamentalDerivative false (mathieuA m q)
    q x) :=
    (continuous_realFundamentalDerivative false).comp (((continuous_mathieuA m).comp
      continuous_fst).prodMk continuous_id)
  have hset : ∀ q : ℝ, {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWI (mathieuA m q) q x = 0} =
      {x | x ∈ Ioo 0 (π / 2) ∧ Y q x = 0} := fun q => by
    ext x; simp only [mem_ofPred_eq, Y, mathieuWI_eq_zero_iff]
  simp_rw [hset]
  refine Real.exists_continuous_zero_enumeration hcY hcY' (fun q x =>
    hasDerivAt_realFundamentalSolution false _ q x)
    (fun q x h => realFundamentalDerivative_ne_zero_of_solution_eq_zero false h) (fun t₀ =>
      Real.exists_Ioc_eventually_ne_zero_of_ne hcY (by
      simp [Y, realFundamentalSolution_zero])) fun q => ?_
  rw [← hset, encard_zeros_mathieuWI_mathieuA, hmn]

/-- **Continuity of the zeros of `w_II(x; b_m(q), q)`** in `(0, π/2)`, `m ≥ 1`: with
`n = ⌊(m-1)/2⌋`, they are `n` continuous functions of real `q` (DLMF §28.9). -/
theorem exists_continuous_zeros_mathieuWII_mathieuB {m : ℕ} (hm : m ≠ 0) {n : ℕ}
    (hmn : (m - 1) / 2 = n) :
    ∃ Z : Fin n → ℝ → ℝ, (∀ k, Continuous (Z k)) ∧ ∀ q : ℝ,
      {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWII (mathieuB m q) q x = 0} =
        range fun k => Z k q := by
  set Y : ℝ → ℝ → ℝ := fun q x => realFundamentalSolution true (mathieuB m q) q x
  have hcY : Continuous (Function.uncurry Y) := (continuous_realFundamentalSolution true).comp
    (((continuous_mathieuB m).comp continuous_fst).prodMk continuous_id)
  have hcY' : Continuous (Function.uncurry fun q x => realFundamentalDerivative true (mathieuB m q)
    q x) :=
    (continuous_realFundamentalDerivative true).comp (((continuous_mathieuB m).comp
      continuous_fst).prodMk continuous_id)
  have hset : ∀ q : ℝ, {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWII (mathieuB m q) q x = 0} =
      {x | x ∈ Ioo 0 (π / 2) ∧ Y q x = 0} := fun q => by
    ext x; simp only [mem_ofPred_eq, Y, mathieuWII_eq_zero_iff]
  simp_rw [hset]
  refine Real.exists_continuous_zero_enumeration hcY hcY' (fun q x =>
    hasDerivAt_realFundamentalSolution true _ q x)
    (fun q x h => realFundamentalDerivative_ne_zero_of_solution_eq_zero true h) (fun t₀ =>
      Real.exists_Ioc_eventually_ne_zero_of_eq_zero hcY hcY'
      (fun q x => hasDerivAt_realFundamentalSolution true _ q x) (fun q => by simp [Y,
        realFundamentalSolution_zero])
      (by simp [realFundamentalDerivative_zero])) fun q => ?_
  rw [← hset, encard_zeros_mathieuWII_mathieuB hm, hmn]

/-- Joint continuity of the derivative of `w_I` for real parameters and argument. -/
theorem continuous_deriv_mathieuWI_ofReal :
    Continuous (fun p : ℝ × ℝ × ℝ => deriv (mathieuWI p.1 p.2.1) p.2.2) := by
  have h := Complex.continuous_ofReal.comp (SpectralContinuity.continuous_realFundamentalDerivative
    false)
  exact h.congr fun p => (SpectralContinuity.deriv_fundamentalSolution_eq_ofReal false p.1 p.2.1
    p.2.2).symm

/-- Joint continuity of the derivative of `w_II` for real parameters and argument. -/
theorem continuous_deriv_mathieuWII_ofReal :
    Continuous (fun p : ℝ × ℝ × ℝ => deriv (mathieuWII p.1 p.2.1) p.2.2) := by
  have h := Complex.continuous_ofReal.comp (SpectralContinuity.continuous_realFundamentalDerivative
    true)
  exact h.congr fun p => (SpectralContinuity.deriv_fundamentalSolution_eq_ofReal true p.1 p.2.1
    p.2.2).symm

end DLMF.Mathieu
