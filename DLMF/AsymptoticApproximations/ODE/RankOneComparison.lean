/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMF.AsymptoticApproximations.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The computable rank-one residual comparison pair

Olver, *Asymptotics and Special Functions*, Chapter 7, Theorem 12.1,
pp. 265–270. The comparison functions, their normalized Wronskian and the finite formal
truncation are given in closed form. Substitution
in `Complex.complexGreen_derivative_coupling_error` gives finite initial-error
bounds; its endpoint counterpart gives absolutely convergent infinite-tail bounds.
The full weighted progressive alternative is `ODE.WeightedVolterra.Data`.
The derivative of the chosen logarithm branch and the shifted slit-plane inclusion use
`TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp` and `TauCeti.one_add_div_mem_slitPlane`.
-/

public noncomputable section

open Set Complex Filter
open scoped BigOperators Topology

namespace DLMF.AsymptoticApproximations.RankOneComparison

/-- The rational parameter of the source's comparison pair. -/
@[expose]
def shift (pc qc : ℕ → ℂ) : ℂ :=
  (pc 0 * pc 1 - 2 * qc 1) / (pc 0 ^ 2 - 4 * qc 0)

/-- The defining comparison shift. -/
theorem shift_def (pc qc : ℕ → ℂ) :
    shift pc qc = (pc 0 * pc 1 - 2 * qc 1) / (pc 0 ^ 2 - 4 * qc 0) := rfl

/-- A comparison solution on a specified analytic logarithm branch. The other factor
uses its principal logarithm outside the circle containing the shift. -/
@[expose]
def comparisonFunction (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-log (1 + shift pc qc / z) / 2 + lam * z + rankOneExponent pc qc lam * L z)

/-- The defining comparison function, with both power branches explicit. -/
theorem comparisonFunction_def (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (z : ℂ) :
    comparisonFunction pc qc lam L z =
      exp (-log (1 + shift pc qc / z) / 2 + lam * z + rankOneExponent pc qc lam * L z) := rfl

/-- The exact first-derivative comparison coefficient. -/
@[expose]
def coefficientP (pc : ℕ → ℂ) (z : ℂ) : ℂ := pc 0 + pc 1 / z

/-- The defining comparison coefficient. -/
theorem coefficientP_def (pc : ℕ → ℂ) (z : ℂ) :
    coefficientP pc z = pc 0 + pc 1 / z := rfl

/-- The second comparison coefficient, obtained from the first nowhere-zero member. -/
@[expose]
def coefficientQ (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(deriv (deriv (comparisonFunction pc qc lam L)) z +
    coefficientP pc z * deriv (comparisonFunction pc qc lam L) z) /
      comparisonFunction pc qc lam L z

/-- The defining second comparison coefficient. -/
theorem coefficientQ_def (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (z : ℂ) :
    coefficientQ pc qc lam L z =
      -(deriv (deriv (comparisonFunction pc qc lam L)) z +
        coefficientP pc z * deriv (comparisonFunction pc qc lam L) z) /
          comparisonFunction pc qc lam L z := rfl

/-- The source's finite formal truncation in its logarithmic normalization. -/
@[expose]
def truncation (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  exp (lam * z + rankOneExponent pc qc lam * L z) *
    ∑ n ∈ Finset.range N, rankOneCoeff pc qc lam n / z ^ n

/-- The defining finite truncation. -/
theorem truncation_def (pc qc : ℕ → ℂ) (lam : ℂ) (L : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    truncation pc qc lam L N z = exp (lam * z + rankOneExponent pc qc lam * L z) *
      ∑ n ∈ Finset.range N, rankOneCoeff pc qc lam n / z ^ n := rfl

/-- The differential residual of an approximant. -/
@[expose]
def residual (p q F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv F) z + p z * deriv F z + q z * F z

/-- The defining computable residual. -/
theorem residual_def (p q F : ℂ → ℂ) (z : ℂ) :
    residual p q F z = deriv (deriv F) z + p z * deriv F z + q z * F z := rfl

/-- The comparison exponents of the two roots sum to `-pc 1`. -/
private lemma rankOneExponent_add_rankOneExponent {pc qc : ℕ → ℂ} {lam₁ lam₂ : ℂ}
    (hne : lam₁ ≠ lam₂) (hsum : lam₁ + lam₂ = -pc 0) :
    rankOneExponent pc qc lam₁ + rankOneExponent pc qc lam₂ = -pc 1 := by
  have hδ : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden₁ : pc 0 + 2 * lam₁ = -(lam₂ - lam₁) := by linear_combination hsum
  have hden₂ : pc 0 + 2 * lam₂ = lam₂ - lam₁ := by linear_combination hsum
  dsimp only [rankOneExponent]
  rw [hden₁, hden₂]
  field_simp
  ring

/-- The comparison exponents of the two roots differ by `(lam₂ - lam₁) * shift`. -/
private lemma rankOneExponent_sub_rankOneExponent {pc qc : ℕ → ℂ} {lam₁ lam₂ : ℂ}
    (hne : lam₁ ≠ lam₂) (hsum : lam₁ + lam₂ = -pc 0) (hprod : lam₁ * lam₂ = qc 0) :
    rankOneExponent pc qc lam₂ - rankOneExponent pc qc lam₁ =
      (lam₂ - lam₁) * shift pc qc := by
  have hδ : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden₁ : pc 0 + 2 * lam₁ = -(lam₂ - lam₁) := by linear_combination hsum
  have hden₂ : pc 0 + 2 * lam₂ = lam₂ - lam₁ := by linear_combination hsum
  have hdisc : pc 0 ^ 2 - 4 * qc 0 = (lam₂ - lam₁) ^ 2 := by
    rw [show pc 0 = -(lam₁ + lam₂) by linear_combination hsum, ← hprod]
    ring_nf
  dsimp only [rankOneExponent, shift]
  rw [hden₁, hden₂, hdisc]
  field_simp
  linear_combination -hsum * pc 1

/-- Points outside the circle through the shift are nonzero. -/
private lemma ne_zero_of_norm_shift_lt {pc qc : ℕ → ℂ} {z : ℂ}
    (h : ‖shift pc qc‖ < ‖z‖) : z ≠ 0 := by
  intro he
  rw [he, norm_zero] at h
  exact (norm_nonneg _).not_gt h

/-- Each comparison function is analytic on the domain. -/
private lemma analyticOnNhd_comparisonFunction {D : Set ℂ} {pc qc : ℕ → ℂ}
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L D)
    (hshift : ∀ z ∈ D, ‖shift pc qc‖ < ‖z‖) (lam : ℂ) :
    AnalyticOnNhd ℂ (comparisonFunction pc qc lam L) D := by
  have hs (z : ℂ) (hzD : z ∈ D) : 1 + shift pc qc / z ∈ slitPlane :=
    TauCeti.one_add_div_mem_slitPlane (hshift z hzD)
  have hla : AnalyticOnNhd ℂ (fun z => log (1 + shift pc qc / z)) D :=
    (analyticOnNhd_const.add (analyticOnNhd_const.div analyticOnNhd_id
      fun z hz => ne_zero_of_norm_shift_lt (hshift z hz))).clog hs
  rw [show comparisonFunction pc qc lam L = fun z => exp (-log (1 + shift pc qc / z) / 2 +
      lam * z + rankOneExponent pc qc lam * L z) from
    funext fun z => comparisonFunction_def pc qc lam L z]
  exact (((hla.neg.div_const (c := 2)).add
    (analyticOnNhd_const.mul analyticOnNhd_id)).add (analyticOnNhd_const.mul hL)).cexp

/-- An analytic logarithm branch has derivative `z⁻¹`. -/
private lemma hasDerivAt_branch {D : Set ℂ} (hD : IsOpen D) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L D) (hexp : ∀ z ∈ D, exp (L z) = z) {z : ℂ} (hzD : z ∈ D) :
    HasDerivAt L (z⁻¹) z := by
  -- TauCeti differentiates an arbitrary analytic branch from its exponential identity.
  have he := TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hD hL.differentiableOn hexp hzD
  simp only [logDeriv, deriv_id'', Pi.div_apply, one_div] at he
  exact (hL z hzD).differentiableAt.hasDerivAt.congr_deriv he

/-- The logarithmic derivative of a comparison function. -/
private lemma hasDerivAt_comparisonFunction {D : Set ℂ} (hD : IsOpen D) {pc qc : ℕ → ℂ}
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L D) (hexp : ∀ z ∈ D, exp (L z) = z)
    (hshift : ∀ z ∈ D, ‖shift pc qc‖ < ‖z‖) (lam : ℂ) {z : ℂ} (hzD : z ∈ D) :
    HasDerivAt (comparisonFunction pc qc lam L)
      ((lam + rankOneExponent pc qc lam / z +
        shift pc qc / (2 * z ^ 2 * (1 + shift pc qc / z))) *
          comparisonFunction pc qc lam L z) z := by
  set d := shift pc qc
  have hz := ne_zero_of_norm_shift_lt (hshift z hzD)
  have hs : 1 + d / z ∈ slitPlane := TauCeti.one_add_div_mem_slitPlane (hshift z hzD)
  have hsn : 1 + d / z ≠ 0 := slitPlane_ne_zero hs
  have hi := ((hasDerivAt_const z d).div (hasDerivAt_id z) hz)
  have hl := ((hasDerivAt_const z (1 : ℂ)).add hi).clog hs
  have hbase := (((hl.neg.div_const 2).add ((hasDerivAt_id z).const_mul lam)).add
    ((hasDerivAt_branch hD hL hexp hzD).const_mul (rankOneExponent pc qc lam))).cexp
  have hb : HasDerivAt
      (fun z => exp (-log (1 + d / z) / 2 + lam * z + rankOneExponent pc qc lam * L z))
      (exp (-log (1 + d / z) / 2 + lam * z + rankOneExponent pc qc lam * L z) *
        (-((-d / z ^ 2) / (1 + d / z)) / 2 + lam +
          rankOneExponent pc qc lam * z⁻¹)) z := by
    simpa only [Pi.add_apply, Pi.div_apply, Pi.neg_apply, id_eq,
      zero_mul, zero_add, zero_sub, mul_one] using hbase
  have heq : -((-d / z ^ 2) / (1 + d / z)) / 2 + lam +
      rankOneExponent pc qc lam * z⁻¹ =
        lam + rankOneExponent pc qc lam / z + d / (2 * z ^ 2 * (1 + d / z)) := by
    field_simp [hz, hsn]
    ring_nf
  rw [heq, mul_comm] at hb
  rw [show comparisonFunction pc qc lam L = fun z => exp (-log (1 + d / z) / 2 +
      lam * z + rankOneExponent pc qc lam * L z) from
    funext fun z => comparisonFunction_def pc qc lam L z]
  exact hb

/-- The Wronskian of the comparison pair in closed form. -/
private lemma comparison_wronskian_eq {D : Set ℂ} (hD : IsOpen D)
    {pc qc : ℕ → ℂ} {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (hsum : lam₁ + lam₂ = -pc 0) (hprod : lam₁ * lam₂ = qc 0)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L D) (hexp : ∀ z ∈ D, exp (L z) = z)
    (hshift : ∀ z ∈ D, ‖shift pc qc‖ < ‖z‖) {z : ℂ} (hzD : z ∈ D) :
    comparisonFunction pc qc lam₁ L z * deriv (comparisonFunction pc qc lam₂ L) z -
        deriv (comparisonFunction pc qc lam₁ L) z * comparisonFunction pc qc lam₂ L z =
      (lam₂ - lam₁) * exp (-pc 0 * z - pc 1 * L z) := by
  set V₁ := comparisonFunction pc qc lam₁ L
  set V₂ := comparisonFunction pc qc lam₂ L
  set d := shift pc qc
  set δ := lam₂ - lam₁
  set μ₁ := rankOneExponent pc qc lam₁
  set μ₂ := rankOneExponent pc qc lam₂
  have hμsum : μ₁ + μ₂ = -pc 1 := rankOneExponent_add_rankOneExponent hne hsum
  have hμsub : μ₂ - μ₁ = δ * d := rankOneExponent_sub_rankOneExponent hne hsum hprod
  have hsn : 1 + d / z ≠ 0 :=
    slitPlane_ne_zero (TauCeti.one_add_div_mem_slitPlane (hshift z hzD))
  rw [(hasDerivAt_comparisonFunction hD hL hexp hshift lam₁ hzD).deriv,
    (hasDerivAt_comparisonFunction hD hL hexp hshift lam₂ hzD).deriv]
  set A := fun (lam : ℂ) => lam + rankOneExponent pc qc lam / z +
    d / (2 * z ^ 2 * (1 + d / z))
  have hAdiff : A lam₂ - A lam₁ = δ * (1 + d / z) := by
    calc
      A lam₂ - A lam₁ = δ + (μ₂ - μ₁) / z := by
        dsimp only [A, δ, μ₁, μ₂]
        ring_nf
      _ = δ * (1 + d / z) := by rw [hμsub]; ring_nf
  calc
    V₁ z * (A lam₂ * V₂ z) - (A lam₁ * V₁ z) * V₂ z =
        (A lam₂ - A lam₁) * (V₁ z * V₂ z) := by ring_nf
    _ = δ * (1 + d / z) * exp (-log (1 + d / z) +
        ((lam₁ + lam₂) * z + (μ₁ + μ₂) * L z)) := by
      rw [hAdiff]
      congr 1
      dsimp only [V₁, V₂, comparisonFunction]
      rw [← Complex.exp_add]
      congr 1
      dsimp only [d, μ₁, μ₂]
      ring_nf
    _ = δ * exp (-pc 0 * z - pc 1 * L z) := by
      rw [hsum, hμsum, show -pc 0 * z + -pc 1 * L z = -pc 0 * z - pc 1 * L z by ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_log hsn]
      field_simp [hsn]

/-- The comparison pair has an explicit nowhere-zero Wronskian and solves the same
comparison equation. Consequently its computed coefficient is exactly `-W'/W`.
No zero of either comparison exponential is silently excluded.
Olver, Chapter 7, Theorem 12.1 construction -/
theorem comparison_pair_equations {D : Set ℂ} (hD : IsOpen D)
    {pc qc : ℕ → ℂ} {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (hsum : lam₁ + lam₂ = -pc 0) (hprod : lam₁ * lam₂ = qc 0)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L D) (hexp : ∀ z ∈ D, exp (L z) = z)
    (hshift : ∀ z ∈ D, ‖shift pc qc‖ < ‖z‖) :
    let V₁ := comparisonFunction pc qc lam₁ L
    let V₂ := comparisonFunction pc qc lam₂ L
    let W := fun z => V₁ z * deriv V₂ z - deriv V₁ z * V₂ z
    AnalyticOnNhd ℂ V₁ D ∧ AnalyticOnNhd ℂ V₂ D ∧
      AnalyticOnNhd ℂ (coefficientQ pc qc lam₁ L) D ∧
      (∀ z ∈ D, V₁ z ≠ 0 ∧ V₂ z ≠ 0 ∧ W z ≠ 0 ∧
        W z = (lam₂ - lam₁) * exp (-pc 0 * z - pc 1 * L z) ∧
        coefficientP pc z = -deriv W z / W z ∧
        deriv (deriv V₁) z + coefficientP pc z * deriv V₁ z +
          coefficientQ pc qc lam₁ L z * V₁ z = 0 ∧
        deriv (deriv V₂) z + coefficientP pc z * deriv V₂ z +
          coefficientQ pc qc lam₁ L z * V₂ z = 0) := by
  intro V₁ V₂ W
  have hδ : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hz (z : ℂ) (hzD : z ∈ D) : z ≠ 0 := ne_zero_of_norm_shift_lt (hshift z hzD)
  have hWformula (z : ℂ) (hzD : z ∈ D) :
      W z = (lam₂ - lam₁) * exp (-pc 0 * z - pc 1 * L z) :=
    comparison_wronskian_eq hD hne hsum hprod hL hexp hshift hzD
  have hLd (z : ℂ) (hzD : z ∈ D) : HasDerivAt L (z⁻¹) z := hasDerivAt_branch hD hL hexp hzD
  have hV₁a : AnalyticOnNhd ℂ V₁ D := analyticOnNhd_comparisonFunction hL hshift lam₁
  have hV₂a : AnalyticOnNhd ℂ V₂ D := analyticOnNhd_comparisonFunction hL hshift lam₂
  have hV₁ne (z : ℂ) : V₁ z ≠ 0 := Complex.exp_ne_zero _
  have hV₂ne (z : ℂ) : V₂ z ≠ 0 := Complex.exp_ne_zero _
  have hQa : AnalyticOnNhd ℂ (coefficientQ pc qc lam₁ L) D := by
    have hp : AnalyticOnNhd ℂ (coefficientP pc) D :=
      analyticOnNhd_const.add (analyticOnNhd_const.div analyticOnNhd_id hz)
    have heq : coefficientQ pc qc lam₁ L =
        fun z => -(deriv (deriv V₁) z + coefficientP pc z * deriv V₁ z) / V₁ z :=
      funext fun z => coefficientQ_def pc qc lam₁ L z
    rw [heq]
    exact ((hV₁a.deriv.deriv.add (hp.mul hV₁a.deriv)).neg).div hV₁a
      (fun z _ => hV₁ne z)
  refine ⟨hV₁a, hV₂a, hQa, fun z hzD => ?_⟩
  have hWne : W z ≠ 0 := by
    rw [hWformula z hzD]
    exact mul_ne_zero hδ (Complex.exp_ne_zero _)
  have hWd : HasDerivAt W (-coefficientP pc z * W z) z := by
    have he := ((((hasDerivAt_id z).const_mul (-pc 0)).sub
      ((hLd z hzD).const_mul (pc 1))).cexp).const_mul (lam₂ - lam₁)
    have heq : W =ᶠ[𝓝 z] (fun z => (lam₂ - lam₁) * exp (-pc 0 * z - pc 1 * L z)) :=
      eventually_of_mem (hD.mem_nhds hzD) fun t ht => hWformula t ht
    apply (he.congr_of_eventuallyEq heq).congr_deriv
    simp only [Pi.sub_apply, id_eq, neg_mul, mul_one]
    rw [hWformula z hzD, coefficientP_def]
    ring_nf
  have hpW : coefficientP pc z = -deriv W z / W z := by
    rw [hWd.deriv]
    field_simp
  have hfirst : deriv (deriv V₁) z + coefficientP pc z * deriv V₁ z +
      coefficientQ pc qc lam₁ L z * V₁ z = 0 := by
    rw [coefficientQ_def, div_mul_cancel₀ _ (hV₁ne z), add_neg_cancel]
  have hsecond : deriv (deriv V₂) z + coefficientP pc z * deriv V₂ z +
      coefficientQ pc qc lam₁ L z * V₂ z = 0 := by
    have H := ODE.hasDerivAt_wronskian
      (hV₁a z hzD).differentiableAt.hasDerivAt
      (hV₂a z hzD).differentiableAt.hasDerivAt
      (hV₁a.deriv z hzD).differentiableAt.hasDerivAt
      (hV₂a.deriv z hzD).differentiableAt.hasDerivAt
    have hWF : ODE.wronskian V₁ V₂ = W := by
      funext t
      rw [ODE.wronskian]
      dsimp only [W]
      ring_nf
    rw [hWF] at H
    have he := H.deriv.symm.trans hWd.deriv
    apply mul_left_cancel₀ (hV₁ne z)
    rw [mul_zero]
    dsimp only [W] at he
    linear_combination he + hfirst * V₂ z
  exact ⟨hV₁ne z, hV₂ne z, hWne, hWformula z hzD, hpW, hfirst, hsecond⟩

end DLMF.AsymptoticApproximations.RankOneComparison
