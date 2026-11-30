/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen

import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The complex Liouville normal transformation

The analytic fourth-root amplitude and square-root phase give the exact residual
identity, with the perturbation written explicitly in the original coefficient
and its derivatives. Source: Olver, *Asymptotics and Special Functions*,
Chapter 10, §1, pp. 362–363.
-/

public noncomputable section

open Set Filter
open scoped Topology

namespace Complex

/-- The exact normal transformation for `w''=(u^2*f+g)w`. The phase derivative
is nonzero by the fourth-root normalization; a local inverse turns the displayed
perturbation into a function of the phase. Olver, Chapter 10, §1, pp. 362–363. -/
theorem liouville_normal_equation {D : Set ℂ} (hD : IsOpen D)
    {f g amplitude phase control : ℂ → ℂ}
    (hdata : IsComplexLiouvilleGreenData f g amplitude phase control D)
    (u : ℂ) {z : ℂ} (hz : z ∈ D) {W : ℂ → ℂ} (hW : AnalyticAt ℂ W (phase z)) :
    let w := fun t => amplitude t * W (phase t)
    let ψ := g z / f z + (4 * f z * deriv (deriv f) z - 5 * deriv f z ^ 2) /
      (16 * f z ^ 3)
    deriv (deriv w) z - (u ^ 2 * f z + g z) * w z = amplitude z ^ (-3 : ℤ) *
      (deriv (deriv W) (phase z) - (u ^ 2 + ψ) * W (phase z)) := by
  have hane (t : ℂ) (ht : t ∈ D) : amplitude t ≠ 0 := by
    intro hzero
    have he := hdata.amplitude_fourth_mul t ht
    rw [hzero, zero_pow (by decide : 4 ≠ 0), zero_mul] at he
    exact zero_ne_one he
  have hfne (t : ℂ) (ht : t ∈ D) : f t ≠ 0 := by
    intro hzero
    have he := hdata.amplitude_fourth_mul t ht
    rw [hzero, mul_zero] at he
    exact zero_ne_one he
  have hA1 (t : ℂ) (ht : t ∈ D) :
      deriv amplitude t = -(amplitude t * deriv f t) / (4 * f t) := by
    have heq : (fun w => amplitude w ^ 4 * f w) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [hD.mem_nhds ht] with w hw
      exact hdata.amplitude_fourth_mul w hw
    have hd := (((hdata.analytic_amplitude t ht).differentiableAt.hasDerivAt.pow 4).mul
      (hdata.analytic_f t ht).differentiableAt.hasDerivAt).deriv
    simp only [Pi.mul_def, Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub] at hd
    have he := heq.deriv_eq
    rw [hd, deriv_const] at he
    apply mul_left_cancel₀ (pow_ne_zero 3 (hane t ht))
    field_simp [hfne t ht]
    linear_combination he
  have hA := hdata.analytic_amplitude z hz
  have hf := hdata.analytic_f z hz
  have hphase := hdata.analytic_phase z hz
  have hAeq : deriv amplitude =ᶠ[𝓝 z]
      (fun t => -(amplitude t * deriv f t) / (4 * f t)) := by
    filter_upwards [hD.mem_nhds hz] with t ht
    exact hA1 t ht
  have hA2 : deriv (deriv amplitude) z = amplitude z *
      (5 * deriv f z ^ 2 - 4 * f z * deriv (deriv f) z) / (16 * f z ^ 2) := by
    have hd := ((hA.differentiableAt.hasDerivAt.mul
      hf.deriv.differentiableAt.hasDerivAt).neg).div
        (hf.differentiableAt.hasDerivAt.const_mul 4) (mul_ne_zero (by norm_num) (hfne z hz))
    simp only [Pi.div_def, Pi.neg_def, Pi.mul_def] at hd
    rw [hAeq.deriv_eq, hd.deriv, hA1 z hz]
    field_simp [hfne z hz]
    ring
  have hphaseeq : deriv phase =ᶠ[𝓝 z] fun t => (amplitude t ^ 2)⁻¹ := by
    filter_upwards [hD.mem_nhds hz] with t ht
    exact hdata.deriv_phase t ht
  have hphase2 : deriv (deriv phase) z =
      -(2 * amplitude z * deriv amplitude z) / (amplitude z ^ 2) ^ 2 := by
    rw [hphaseeq.deriv_eq]
    simpa only [Pi.pow_def, Pi.inv_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hA.differentiableAt.hasDerivAt.pow 2).inv (pow_ne_zero 2 (hane z hz))).deriv
  have hchain := deriv_deriv_smul_scomp hA.contDiffAt hphase.contDiffAt hW.contDiffAt
  simp only [smul_eq_mul] at hchain
  have hfval : f z = 1 / amplitude z ^ 4 := by
    apply (eq_div_iff (pow_ne_zero 4 (hane z hz))).2
    simpa only [mul_comm] using hdata.amplitude_fourth_mul z hz
  dsimp only
  rw [hchain, hA2, hdata.deriv_phase z hz, hphase2, hA1 z hz, hfval]
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hane z hz]
  ring

end Complex
