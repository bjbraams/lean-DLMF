/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.SpectralContinuity
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Properties.BasicSolutions
import DLMF.Mathieu.Basic.Eigenfunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of Mathieu second-solution normalizations

Continuity in the real parameter of the secular coefficients and normalized second
solutions of DLMF §28.5, obtained from the joint continuity of the fundamental solutions
and Mathlib's continuity of parameter-dependent interval integrals.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Mathieu

/-- The basic solutions at a continuously varying real eigenvalue are jointly continuous. -/
theorem continuous_mathieuWI_mathieuWII_of_continuous {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun p : ℝ × ℂ => mathieuWI (a p.1) p.1 p.2) ∧
      Continuous (fun p : ℝ × ℂ => mathieuWII (a p.1) p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℂ =>
      (p.2, ((a p.1 : ℝ) : ℂ), ((p.1 : ℝ) : ℂ))) :=
    continuous_snd.prodMk ((Complex.continuous_ofReal.comp (ha.comp continuous_fst)).prodMk
      (Complex.continuous_ofReal.comp continuous_fst))
  exact ⟨differentiable_mathieuWI_mathieuWII.1.continuous.comp hc,
    differentiable_mathieuWI_mathieuWII.2.continuous.comp hc⟩

/-- Continuity of the even Mathieu normalization in the real parameter. -/
theorem continuous_mathieuCeZero (n : ℕ) : Continuous (mathieuCeZero n) := by
  have hw := (continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuA n)).1
  have hc : Continuous (fun p : ℝ × ℝ => ‖mathieuWI (mathieuA n p.1) p.1 p.2‖ ^ 2) :=
    (hw.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).norm.pow 2
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q x : ℝ => ‖mathieuWI (mathieuA n q) q x‖ ^ 2)
    (μ := MeasureTheory.volume) hc 0 (2 * π)
  refine Real.continuous_sqrt.comp (continuous_const.div hi fun q => ?_)
  intro h
  have hp := mathieuCeZero_pos n q
  simp [mathieuCeZero, h] at hp

/-- Continuity of the odd Mathieu normalization in the real parameter. -/
theorem continuous_mathieuSeDerivZero (n : ℕ) : Continuous (mathieuSeDerivZero n) := by
  have hw := (continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuB n)).2
  have hc : Continuous (fun p : ℝ × ℝ => ‖mathieuWII (mathieuB n p.1) p.1 p.2‖ ^ 2) :=
    (hw.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).norm.pow 2
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q x : ℝ => ‖mathieuWII (mathieuB n q) q x‖ ^ 2)
    (μ := MeasureTheory.volume) hc 0 (2 * π)
  refine Real.continuous_sqrt.comp (continuous_const.div hi fun q => ?_)
  intro h
  have hp := mathieuSeDerivZero_pos n q
  simp [mathieuSeDerivZero, h] at hp

/-- Continuity of the secular coefficient of the odd second solution. -/
theorem continuous_mathieuFeMu (n : ℕ) : Continuous (mathieuFeMu n) := by
  obtain ⟨h₁, h₂⟩ := continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuA n)
  exact ((h₁.comp (continuous_id.prodMk continuous_const)).mul
    (h₂.comp (continuous_id.prodMk continuous_const))).div_const _

/-- Continuity of the secular coefficient of the even second solution. -/
theorem continuous_mathieuGeMu (n : ℕ) : Continuous (mathieuGeMu n) := by
  have hc : Continuous (fun q : ℝ => (mathieuB n q, q, π)) :=
    (continuous_mathieuB n).prodMk (continuous_id.prodMk continuous_const)
  exact ((continuous_deriv_mathieuWI_ofReal.comp hc).mul
    (continuous_deriv_mathieuWII_ofReal.comp hc)).div_const _

/-- Joint continuity of the periodic part of the odd fundamental solution. -/
theorem continuous_mathieuFeU (n : ℕ) :
    Continuous (fun p : ℝ × ℂ => mathieuFeU n p.2 p.1) := by
  obtain ⟨h₁, h₂⟩ := continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuA n)
  exact h₂.sub ((((continuous_mathieuFeMu n).comp continuous_fst).mul continuous_snd).mul h₁)

/-- Joint continuity of the periodic part of the even fundamental solution. -/
theorem continuous_mathieuGeU (n : ℕ) :
    Continuous (fun p : ℝ × ℂ => mathieuGeU n p.2 p.1) := by
  obtain ⟨h₁, h₂⟩ := continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuB n)
  exact h₁.sub ((((continuous_mathieuGeMu n).comp continuous_fst).mul continuous_snd).mul h₂)

/-- The odd secular coefficient vanishes at zero parameter for positive order. -/
theorem mathieuFeMu_zero {n : ℕ} (hn : n ≠ 0) : mathieuFeMu n 0 = 0 := by
  rw [mathieuFeMu, mathieuA_zero, mathieuWII_natCast_sq_q_zero hn]
  simp [Complex.sin_nat_mul_pi]

/-- The even secular coefficient vanishes at zero parameter for positive order. -/
theorem mathieuGeMu_zero {n : ℕ} (hn : n ≠ 0) : mathieuGeMu n 0 = 0 := by
  rw [mathieuGeMu, mathieuB_zero hn, mathieuWI_natCast_sq_q_zero n]
  rw [(hasDerivAt_cos_const_mul (n : ℂ) π).deriv]
  simp [Complex.sin_nat_mul_pi]

/-- Continuity at zero parameter of the odd second-solution normalization. -/
theorem continuousAt_mathieuFeDerivZero_zero {n : ℕ} (hn : n ≠ 0) :
    ContinuousAt (mathieuFeDerivZero n) 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => ‖mathieuFeU n p.2 p.1‖ ^ 2) :=
    ((continuous_mathieuFeU n).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).norm.pow 2
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q x : ℝ => ‖mathieuFeU n x q‖ ^ 2)
    (μ := MeasureTheory.volume) hc 0 (2 * π)
  refine (continuousAt_const.div hi.continuousAt ?_).sqrt
  have hU : ∀ x : ℂ, mathieuFeU n x 0 = Complex.sin (n * x) / n := by
    intro x
    rw [mathieuFeU, mathieuFeMu_zero hn, mathieuA_zero, mathieuWII_natCast_sq_q_zero hn]
    ring
  simp only [hU, norm_sin_natCast_mul_ofReal_div_sq, intervalIntegral.integral_div,
    integral_sin_natCast_mul_sq hn]
  exact div_ne_zero Real.pi_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn))

/-- Continuity at zero parameter of the even second-solution normalization. -/
theorem continuousAt_mathieuGeZero_zero {n : ℕ} (hn : n ≠ 0) :
    ContinuousAt (mathieuGeZero n) 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => ‖mathieuGeU n p.2 p.1‖ ^ 2) :=
    ((continuous_mathieuGeU n).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).norm.pow 2
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q x : ℝ => ‖mathieuGeU n x q‖ ^ 2)
    (μ := MeasureTheory.volume) hc 0 (2 * π)
  refine (continuousAt_const.div hi.continuousAt ?_).sqrt
  have hU : ∀ x : ℂ, mathieuGeU n x 0 = Complex.cos (n * x) := by
    intro x
    rw [mathieuGeU, mathieuGeMu_zero hn, mathieuB_zero hn, mathieuWI_natCast_sq_q_zero n]
    ring
  simpa only [hU, norm_cos_natCast_mul_ofReal_sq, integral_cos_natCast_mul_sq hn]
    using Real.pi_ne_zero

end DLMF.Mathieu
