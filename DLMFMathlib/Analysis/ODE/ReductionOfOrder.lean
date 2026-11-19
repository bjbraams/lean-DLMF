/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Reduction of order for analytic second-order equations

Kristensson, *Second Order Differential Equations*, §2.3.1, pp. 10–11, and
Olver, *Asymptotics and Special Functions*, Chapter 5, §1. The two primitives
are normalized at an interior point, making the Wronskian normalization explicit.
The global primitives use `IsSimplyConnected.filledHull_subset` and
`TauCeti.Contour.isExactOn_of_filledHull_subset` from pinned TauCeti.
-/

@[expose] public section

open Set Filter
open scoped Topology

noncomputable section

namespace Complex

/-- Kristensson, §2.3.1: if `F′=p` and `G′=exp(-F)/u²`, then `uG` is a
second solution with Wronskian `exp(-F)`, provided `u` is a nonvanishing solution.
The explicit primitive assumptions also apply on an arbitrary branch domain. -/
theorem reduction_of_order_of_primitives {D : Set ℂ} {p q u F G : ℂ → ℂ}
    (hD : IsOpen D)
    (hu : AnalyticOnNhd ℂ u D) (hF : AnalyticOnNhd ℂ F D) (hG : AnalyticOnNhd ℂ G D)
    (hne : ∀ z ∈ D, u z ≠ 0)
    (hode : ∀ z ∈ D, deriv (deriv u) z + p z * deriv u z + q z * u z = 0)
    (hFp : ∀ z ∈ D, deriv F z = p z)
    (hGp : ∀ z ∈ D, deriv G z = exp (-F z) / (u z) ^ 2) :
    ∀ z ∈ D,
      deriv (deriv (fun t => u t * G t)) z +
        p z * deriv (fun t => u t * G t) z + q z * (u z * G z) = 0 ∧
      u z * deriv (fun t => u t * G t) z - deriv u z * (u z * G z) = exp (-F z) := by
  intro z hz
  have huz := hu z hz
  have hFz := hF z hz
  have hGz := hG z hz
  have hfirst := (huz.differentiableAt.hasDerivAt.mul hGz.differentiableAt.hasDerivAt).deriv
  simp only [Pi.mul_def] at hfirst
  have hsecond := iteratedDeriv_fun_mul (n := 2) huz.contDiffAt hGz.contDiffAt
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hsecond
  have he : deriv G =ᶠ[𝓝 z] (fun t => exp (-F t) / u t ^ 2) :=
    eventually_of_mem (hD.mem_nhds hz) hGp
  have hdK := ((hFz.differentiableAt.hasDerivAt.neg).cexp).div
    (huz.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 (hne z hz))
  simp only [Pi.neg_def, Pi.pow_def, Pi.div_def] at hdK
  have hGdd := he.deriv_eq.trans hdK.deriv
  constructor
  · calc
      deriv (deriv (fun t => u t * G t)) z +
          p z * deriv (fun t => u t * G t) z + q z * (u z * G z) =
          G z * (deriv (deriv u) z + p z * deriv u z + q z * u z) := by
        rw [hsecond, hfirst, hGdd, hGp z hz, hFp z hz]
        field_simp [hne z hz]
        ring
      _ = 0 := by rw [hode z hz, mul_zero]
  · rw [hfirst, hGp z hz]
    field_simp [hne z hz]
    ring

-- Retain the original public base-point membership hypothesis.
set_option linter.unusedVariables false in
/-- Kristensson, §2.3.1, and Olver, Chapter 5, §1: on a simply connected
nonvanishing-solution domain the two normalized analytic primitives exist and give
a second solution with nowhere-zero Wronskian. -/
theorem exists_reduction_of_order {D : Set ℂ} {p q u : ℂ → ℂ} {b : ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hb : b ∈ D)
    (hp : AnalyticOnNhd ℂ p D)
    (hu : AnalyticOnNhd ℂ u D) (hne : ∀ z ∈ D, u z ≠ 0)
    (hode : ∀ z ∈ D, deriv (deriv u) z + p z * deriv u z + q z * u z = 0) :
    ∃ F G : ℂ → ℂ, AnalyticOnNhd ℂ F D ∧ AnalyticOnNhd ℂ G D ∧ F b = 0 ∧ G b = 0 ∧
      ∀ z ∈ D, deriv F z = p z ∧ deriv G z = exp (-F z) / (u z) ^ 2 ∧
        deriv (deriv (fun t => u t * G t)) z +
          p z * deriv (fun t => u t * G t) z + q z * (u z * G z) = 0 ∧
        u z * deriv (fun t => u t * G t) z - deriv u z * (u z * G z) = exp (-F z) ∧
        exp (-F z) ≠ 0 := by
  -- TauCeti's primitive criterion applies on every simply connected open domain.
  have hHull := hsc.filledHull_subset hD
  obtain ⟨F, hF0, hFp⟩ :=
    (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull hp.differentiableOn).with_val_at b 0
  have hFD : DifferentiableOn ℂ F D := fun z hz =>
    (hFp z hz).differentiableAt.differentiableWithinAt
  have hFa : AnalyticOnNhd ℂ F D := hFD.analyticOnNhd hD
  have hkernel : AnalyticOnNhd ℂ (fun z => exp (-F z) / u z ^ 2) D := fun z hz =>
    ((hFa z hz).neg.cexp).div ((hu z hz).pow 2) (pow_ne_zero 2 (hne z hz))
  obtain ⟨G, hG0, hGp⟩ :=
    (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
      hkernel.differentiableOn).with_val_at b 0
  have hGD : DifferentiableOn ℂ G D := fun z hz =>
    (hGp z hz).differentiableAt.differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ G D := hGD.analyticOnNhd hD
  have hresult := reduction_of_order_of_primitives hD hu hFa hGa hne hode
    (fun z hz => (hFp z hz).deriv) (fun z hz => (hGp z hz).deriv)
  exact ⟨F, G, hFa, hGa, hF0, hG0, fun z hz =>
    ⟨(hFp z hz).deriv, (hGp z hz).deriv, (hresult z hz).1, (hresult z hz).2,
      exp_ne_zero _⟩⟩

end Complex
