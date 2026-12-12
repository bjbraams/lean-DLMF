/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Riemann
public import DLMF.Hypergeometric.Basic.PrincipalBranch

import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Papperitz solutions with specified local logarithms

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 3,
(3.14)–(3.18), pp. 3-6–3-7. Both prefactor logarithms are
specified as analytic functions. The Gauss factor is its principal continuation
on the full cut plane, rather than a divergent totalized series.

## Main results

* `riemann_hypergeometric_solution_exp_log`: The local Papperitz solution with arbitrary specified
  analytic logarithms of its two prefactor ratios, on the full principal domain of the Gauss
  argument
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- Differentiate a local logarithm of the ratio of two linear factors. -/
private theorem hasDerivAt_of_exp_eq_ratio {α γ z : ℂ} {L : ℂ → ℂ}
    (hα : z ≠ α) (hγ : z ≠ γ) (hL : AnalyticAt ℂ L z)
    (heq : (fun w => exp (L w)) =ᶠ[𝓝 z] fun w => (w - α) / (w - γ)) :
    HasDerivAt L ((z - α)⁻¹ - (z - γ)⁻¹) z := by
  have ha := sub_ne_zero.mpr hα
  have hg := sub_ne_zero.mpr hγ
  have hratio : HasDerivAt (fun w => (w - α) / (w - γ)) ((α - γ) / (z - γ) ^ 2) z := by
    refine (((hasDerivAt_id z).sub_const α).div ((hasDerivAt_id z).sub_const γ) hg).congr_deriv ?_
    simp only [id_eq, one_mul, mul_one]
    ring
  have hL' := hL.differentiableAt.hasDerivAt
  have H := hL'.cexp.deriv.symm.trans (heq.deriv_eq.trans hratio.deriv)
  refine hL'.congr_deriv ?_
  calc
    deriv L z = ((α - γ) / (z - γ) ^ 2) / exp (L z) :=
      (eq_div_iff (exp_ne_zero _)).mpr (by simpa only [mul_comm] using H)
    _ = (z - α)⁻¹ - (z - γ)⁻¹ := by
      rw [heq.eq_of_nhds]
      field_simp
      ring

/-- The Gauss operator commutes with multiplication by a constant. -/
private theorem gaussOperator_mul_const_left (a b c k z : ℂ) (f : ℂ → ℂ) :
    gaussOperator a b c (fun w => k * f w) z = k * gaussOperator a b c f z := by
  simp only [gaussOperator, iteratedDeriv_const_mul_field, deriv_const_mul_field]
  ring

/-- The local Papperitz solution with arbitrary specified analytic logarithms of its
two prefactor ratios, on the full principal domain of the Gauss argument.
Rao–Lakshminarayanan (3.14)–(3.18), pp. 3-6–3-7. -/
theorem riemann_hypergeometric_solution_exp_log
    {α β γ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    {U : Set ℂ} (hU : IsOpen U) {Lα Lβ : ℂ → ℂ}
    (hLα : AnalyticOnNhd ℂ Lα U) (hLβ : AnalyticOnNhd ℂ Lβ U)
    (hreg : ∀ z ∈ U, z ≠ α ∧ z ≠ β ∧ z ≠ γ)
    (hαlog : ∀ z ∈ U, exp (Lα z) = (z - α) / (z - γ))
    (hβlog : ∀ z ∈ U, exp (Lβ z) = (z - β) / (z - γ))
    (hT : ∀ z ∈ U, (z - α) * (β - γ) / ((z - γ) * (β - α)) ∈ cutPlane) :
    let y := fun z => exp (a₁ * Lα z + b₁ * Lβ z) * Gamma (1 + a₁ - a₂) *
      regularizedGaussHypergeometric (a₁ + b₁ + c₁) (a₁ + b₁ + c₂)
        (1 + a₁ - a₂) ((z - α) * (β - γ) / ((z - γ) * (β - α)))
    AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
      riemannOperator α β γ a₁ a₂ b₁ b₂ c₁ c₂ y z = 0 := by
  -- The regularized equation gives the solution even when the displayed Gamma factor is zero.
  intro y
  let T (w : ℂ) := (w - α) * (β - γ) / ((w - γ) * (β - α))
  let P (w : ℂ) := exp (a₁ * Lα w + b₁ * Lβ w)
  let A := a₁ + b₁ + c₁
  let B := a₁ + b₁ + c₂
  let C := 1 + a₁ - a₂
  let f (w : ℂ) := Gamma C * regularizedGaussHypergeometric A B C w
  have hy : y = fun w => P w * f (T w) := funext fun _ => mul_assoc _ _ _
  rw [hy]
  have hPa (z) (hz : z ∈ U) : AnalyticAt ℂ P z :=
    ((analyticAt_const.mul (hLα z hz)).add (analyticAt_const.mul (hLβ z hz))).cexp
  have hTa (z) (hz : z ∈ U) : AnalyticAt ℂ T z :=
    (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).div
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
      (mul_ne_zero (sub_ne_zero.mpr (hreg z hz).2.2) (sub_ne_zero.mpr hαβ.symm)))
  have hFa (z) (hz : z ∈ U) : AnalyticAt ℂ f (T z) :=
    analyticAt_const.mul (analyticAt_regularizedGaussHypergeometric A B C (hT z hz))
  refine ⟨fun z hz => (hPa z hz).mul ((hFa z hz).comp (hTa z hz)), fun z hz => ?_⟩
  have hPd : ∀ᶠ w in 𝓝 z, HasDerivAt P (P w *
      (a₁ * ((w - α)⁻¹ - (w - γ)⁻¹) + b₁ * ((w - β)⁻¹ - (w - γ)⁻¹))) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    obtain ⟨ha, hb, hg⟩ := hreg w hw
    have heα : (fun v => exp (Lα v)) =ᶠ[𝓝 w] fun v => (v - α) / (v - γ) := by
      filter_upwards [hU.mem_nhds hw] using hαlog
    have heβ : (fun v => exp (Lβ v)) =ᶠ[𝓝 w] fun v => (v - β) / (v - γ) := by
      filter_upwards [hU.mem_nhds hw] using hβlog
    have dα := hasDerivAt_of_exp_eq_ratio ha hg (hLα w hw) heα
    have dβ := hasDerivAt_of_exp_eq_ratio hb hg (hLβ w hw) heβ
    exact ((dα.const_mul a₁).add (dβ.const_mul b₁)).cexp
  obtain ⟨ha, hb, hg⟩ := hreg z hz
  have hoe := riemannOperator_eq_gaussOperator_of_logDeriv hαβ hαγ hβγ ha hb hg hfuchs
    (hPa z hz) hPd f (hFa z hz).contDiffAt
  have hTz : T z ∈ cutPlane := hT z hz
  have hReg : gaussOperator A B C (regularizedGaussHypergeometric A B C) (T z) = 0 := by
    rw [gaussOperator, iteratedDeriv_regularizedGaussHypergeometric A B C 2 hTz,
      deriv_regularizedGaussHypergeometric A B C hTz]
    exact regularizedGaussHypergeometric_ode A B C hTz
  have hode : gaussOperator A B C f (T z) = 0 := by
    rw [gaussOperator_mul_const_left, hReg, mul_zero]
  rw [hoe, hode, mul_zero]

end DLMF.Hypergeometric
