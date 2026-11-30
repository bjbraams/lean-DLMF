/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMF.Bessel.Basic.Definitions
import Mathlib.Topology.Instances.Irrational
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Real cylinder functions on the positive axis

For real order, `Y` and the derivative of `J` are real at positive real arguments. Real linear
combinations of `J` and `Y` have Wronskian `2(AD-BC)/(πx)`, following DLMF 10.5.2.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- For real order and positive real argument, the complex derivative of
`J_ν` is real. -/
theorem deriv_besselJ_ofReal_eq_re (ν x : ℝ) (hx : 0 < x) :
    deriv (besselJ ν) x = (((deriv (besselJ ν) x).re : ℝ) : ℂ) := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ := besselJ_ofReal_eq_re ν x hx
  have hnext : besselJ ((ν : ℂ) + 1) x = (((besselJ ((ν : ℂ) + 1) x).re : ℝ) : ℂ) := by
    simpa only [ofReal_add, ofReal_one] using besselJ_ofReal_eq_re (ν + 1) x hx
  rw [(hasDerivAt_besselJ (ν := (ν : ℂ)) hs).deriv, hJ, hnext, ← ofReal_div,
    ← ofReal_mul, ← ofReal_sub, ofReal_re]

/-- The real parts of two real linear combinations of `J_ν` and `Y_ν` have
Wronskian `2(AD-BC)/(πx)` on the positive real axis, for every real order. -/
theorem Real.wronskian_cylinder_combination (ν A B C D : ℝ) {x : ℝ} (hx : 0 < x) :
    ODE.wronskian (fun t : ℝ => A * (besselJ ν t).re + B * (besselY ν t).re)
      (fun t : ℝ => C * (besselJ ν t).re + D * (besselY ν t).re) x =
      (A * D - B * C) * 2 / (Real.pi * x) := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ := (hasDerivAt_besselJ (ν := (ν : ℂ)) hs).differentiableAt.hasDerivAt.real_of_complex
  have hY := (hasDerivAt_besselY (ν : ℂ) hs).differentiableAt.hasDerivAt.real_of_complex
  have hU := (hJ.const_mul A).add (hY.const_mul B)
  have hV := (hJ.const_mul C).add (hY.const_mul D)
  simp only [Pi.add_def] at hU hV
  rw [ODE.wronskian, hU.deriv, hV.deriv]
  have hJim : (besselJ ν x).im = 0 := by
    rw [besselJ_ofReal_eq_re ν x hx, ofReal_im]
  have hnext : (besselJ ((ν : ℂ) + 1) x).im = 0 := by
    have h := besselJ_ofReal_eq_re (ν + 1) x hx
    rw [ofReal_add, ofReal_one] at h
    rw [h, ofReal_im]
  have hJdim : (deriv (besselJ ν) x).im = 0 := by
    rw [(hasDerivAt_besselJ (ν := (ν : ℂ)) hs).deriv, ← ofReal_div]
    simp only [sub_im, mul_im, hJim, hnext, ofReal_im, mul_zero, zero_mul,
      add_zero, sub_zero]
  have hw := congrArg Complex.re (wronskian_besselJ_besselY (ν : ℂ) hs)
  simp only [sub_re, mul_re, hJim, hJdim, zero_mul, sub_zero] at hw
  have hrhs : (2 / ((Real.pi : ℂ) * x)).re = 2 / (Real.pi * x) := by
    rw [← ofReal_mul, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
  rw [hrhs] at hw
  linear_combination (A * D - B * C) * hw

/-- For every real order and positive real argument, the second-kind Bessel function
is real-valued. Integer orders follow by continuity in the order. -/
theorem besselY_ofReal_eq_re (ν x : ℝ) (hx : 0 < x) :
    besselY ν x = (((besselY ν x).re : ℝ) : ℂ) := by
  have hcont : Continuous (fun ρ : ℝ => (besselY ρ x).im) := by
    apply continuous_iff_continuousAt.mpr
    intro ρ
    have hc : ContinuousAt (fun τ : ℝ => besselY τ x) ρ :=
      (continuousAt_besselY (ρ : ℂ) (z := (x : ℂ)) (Or.inl hx)).comp_of_eq
        (by fun_prop : ContinuousAt (fun τ : ℝ => ((τ : ℂ),(x : ℂ))) ρ) rfl
    exact Complex.continuous_im.continuousAt.comp hc
  have hdense : EqOn (fun ρ : ℝ => (besselY ρ x).im) (fun _ => 0) {ρ | Irrational ρ} := by
    intro ρ hρ
    have hρc : ∀ k : ℤ, (ρ : ℂ) ≠ k := by
      intro k heq
      have hr : ρ = (k : ℝ) := by exact_mod_cast heq
      exact hρ.ne_int k hr
    dsimp only
    rw [besselY_eq_of_not_int hρc,besselD,besselJ_ofReal_eq_re ρ x hx]
    have hJneg : besselJ (-(ρ : ℂ)) x = (((besselJ (-(ρ : ℂ)) x).re : ℝ) : ℂ) := by
      simpa only [ofReal_neg] using besselJ_ofReal_eq_re (-ρ) x hx
    rw [hJneg,show (ρ : ℂ) * Real.pi = ((ρ * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cos,← ofReal_sin,← ofReal_mul,← ofReal_sub,← ofReal_div,ofReal_im]
  have he := hcont.ext_on dense_irrational continuous_const hdense
  apply Complex.ext
  · rfl
  · simpa only [ofReal_im] using congrFun he ν


end DLMF.Bessel
