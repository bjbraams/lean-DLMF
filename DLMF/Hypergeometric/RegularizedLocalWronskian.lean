/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.CutPlane
public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.SpecialValues

/-!
# The regularized Gauss local-pair Wronskian for every lower parameter

Olver, *Asymptotics and Special Functions*, Chapter 5, §10, pp. 163–168.
Factoring out the singular power leaves an analytic function at zero.
The Gauss equation gives a first-order equation for this factor, and the
regularized values at zero determine its constant by Mathlib's Gamma reflection formula.

## Main results

* `wronskian_regularizedGauss_zero_pair`: The regularized zero-basis Wronskian on its full common
  principal branch domain
-/

public noncomputable section

open Complex
open scoped Topology
open scoped Real

namespace DLMF.Hypergeometric

/-- The regularized zero-basis Wronskian on its full common principal branch domain.
All parameters are retained, including the vanishing Wronskian at integer `c`.
Olver, Chapter 5, §10, pp. 163–168. -/
theorem wronskian_regularizedGauss_zero_pair (a b c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (h₁z : 1 - z ∈ slitPlane) :
    ODE.wronskian (regularizedGaussHypergeometric a b c)
      (fun w => w ^ (1 - c) *
        regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z =
      sin (π * c) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  let F := regularizedGaussHypergeometric a b c
  let G := regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c)
  let k := a + b + 1 - c
  let B (w : ℂ) := (1 - c) * F w * G w + w * ODE.wronskian F G w
  let H (w : ℂ) := B w * (1 - w) ^ k
  have hF (w : ℂ) (hw : w ∈ cutPlane) : AnalyticAt ℂ F w :=
    analyticAt_regularizedGaussHypergeometric a b c hw
  have hG (w : ℂ) (hw : w ∈ cutPlane) : AnalyticAt ℂ G w :=
    analyticAt_regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) hw
  have hD (u v p : ℂ) {w : ℂ} (hw : w ∈ cutPlane) :
      gaussOperator u v p (regularizedGaussHypergeometric u v p) w = 0 := by
    have h := regularizedGaussHypergeometric_ode u v p hw
    rw [gaussOperator, iteratedDeriv_regularizedGaussHypergeometric _ _ _ 2 hw,
      deriv_regularizedGaussHypergeometric _ _ _ hw]
    exact h
  have hHd (w : ℂ) (hw : w ∈ cutPlane) : HasDerivAt H 0 w := by
    have hF' := (hF w hw).differentiableAt.hasDerivAt
    have hG' := (hG w hw).differentiableAt.hasDerivAt
    have hF'' := (hF w hw).deriv.differentiableAt.hasDerivAt
    have hG'' := (hG w hw).deriv.differentiableAt.hasDerivAt
    have hB := ((hF'.const_mul (1 - c)).mul hG').add ((hasDerivAt_id w).fun_mul
      (ODE.hasDerivAt_wronskian hF' hG' hF'' hG''))
    have hp := ((hasDerivAt_id w).const_sub 1).cpow_const (c := k) hw
    apply (hB.fun_mul hp).congr_deriv
    have hw1 := one_sub_ne_zero_of_mem_cutPlane hw
    have hFe : gaussOperator a b c F w = 0 := hD a b c hw
    have hGe : gaussOperator (a - c + 1) (b - c + 1) (2 - c) G w = 0 := hD _ _ _ hw
    simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero] at hFe hGe
    simp only [k, id_eq, one_mul, ODE.wronskian, Pi.add_apply, Pi.mul_apply,
      cpow_sub (a + b + 1 - c) 1 hw1, cpow_one]
    field_simp [hw1]
    linear_combination (1 - w) ^ (a + b + 1 - c) * (F w * hGe - G w * hFe)
  have hHz := isOpen_cutPlane.is_const_of_deriv_eq_zero isPreconnected_cutPlane
    (fun w hw => (hHd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hHd w hw).deriv) (x := z) (y := 0) h₁z zero_mem_cutPlane
  have hnorm : (1 - c) * (Gamma c)⁻¹ * (Gamma (2 - c))⁻¹ = sin (π * c) / π := by
    by_cases hc : c = 1
    · subst c
      simp
    have hc' : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    rw [show 2 - c = (1 - c) + 1 by ring, Gamma_add_one _ hc', mul_inv, ← mul_assoc]
    calc
      _ = (Gamma c * Gamma (1 - c))⁻¹ := by
        rw [mul_inv]
        field_simp [hc']
      _ = _ := by rw [Gamma_mul_Gamma_one_sub, inv_div]
  have hH0 : H 0 = sin (π * c) / π := by
    simpa only [H, B, F, G, sub_zero, one_cpow, zero_mul, add_zero, mul_one,
      regularizedGaussHypergeometric_zero] using hnorm
  rw [hH0] at hHz
  have hz0 := slitPlane_ne_zero hz
  have h1z := one_sub_ne_zero_of_mem_cutPlane h₁z
  have hpower : (1 - z) ^ k ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1z)
  have hBz : B z = sin (π * c) / π * (1 - z) ^ (c - a - b - 1) := by
    rw [show c - a - b - 1 = -k by dsimp only [k]; ring, cpow_neg,
      eq_mul_inv_iff_mul_eq₀ hpower]
    exact hHz
  have hS := ((hasDerivAt_id z).cpow_const (c := 1 - c) hz).fun_mul
    (hG z h₁z).differentiableAt.hasDerivAt
  simp only [id_eq] at hS
  -- Fold the two regularized functions into the names used in the factor identity.
  change ODE.wronskian F (fun w => w ^ (1 - c) * G w) z = _
  calc
    _ = z ^ (-c) * B z := by
      rw [ODE.wronskian, hS.deriv, show 1 - c - 1 = -c by ring,
        show z ^ (1 - c) = z * z ^ (-c) by
          rw [show 1 - c = 1 + -c by ring, cpow_add _ _ hz0, cpow_one]]
      simp only [mul_one, B, ODE.wronskian]
      ring
    _ = _ := by rw [hBz]; ring

end DLMF.Hypergeometric
