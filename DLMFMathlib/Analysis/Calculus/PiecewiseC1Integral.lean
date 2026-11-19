/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Order.Interval.Finite
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel

/-!
# Fundamental theorem along piecewise continuously differentiable curves

The integral of the derivative of a piecewise `C¹` curve in a complete real normed
space is its endpoint difference. The chain rule gives the corresponding formula
for a `C¹` real or complex map composed with such a curve. Equal endpoints and both
interval orientations are included.

The proof applies Mathlib's FTC on the finitely many `C¹` pieces supplied by
TauCeti's `IsPiecewiseC1On.exists_breakpoints` and glues them using
`TauCeti.Icc_induction_of_disjoint_Ioo`. The chain rule uses TauCeti's
`ContDiffOn.comp_isPiecewiseC1On` and its finite exceptional-set derivative API.

## Main results

* `TauCeti.IsPiecewiseC1On.integral_deriv_eq_sub`: the endpoint formula.
* `TauCeti.IsPiecewiseC1On.integral_deriv_smul_deriv_comp`: the chain-rule formula.
-/

public noncomputable section
open Set MeasureTheory
namespace TauCeti

/-- The integral of the derivative of a piecewise `C¹` curve is its endpoint difference.
The parameter interval may have either orientation or equal endpoints, and the target
is any complete real normed vector space. -/
theorem IsPiecewiseC1On.integral_deriv_eq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) :
    (∫ t in a..b, deriv γ t) = γ b - γ a := by
  wlog hab : a ≤ b generalizing a b
  · have H := this hγ.symm (le_of_not_ge hab)
    rw [intervalIntegral.integral_symm, H]
    abel
  obtain ⟨p, -, hp⟩ := hγ.exists_breakpoints
  -- TauCeti splits the interval at finitely many breakpoints; Mathlib supplies FTC on each piece.
  refine Icc_induction_of_disjoint_Ioo (p := p) (s := uIcc a b)
    (Q := fun c d => (∫ t in c..d, deriv γ t) = γ d - γ c) ?_ ?_ hab ?_
  · intro c d hcd hsub hdisj
    have hc := hp c d hsub hdisj
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hc.continuousOn
    · intro t ht
      exact ((hc.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    · exact (hc.mono (uIcc_of_le hcd).le).intervalIntegrable_deriv le_rfl
  · intro c m d hcm hmd hsub hleft hright
    have hi1 : IntervalIntegrable (deriv γ) volume c m :=
      hγ.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le hcm]
        exact (Icc_subset_Icc_right hmd).trans hsub)
    have hi2 : IntervalIntegrable (deriv γ) volume m d :=
      hγ.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le hmd]
        exact (Icc_subset_Icc_left hcm).trans hsub)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft, hright]
    abel
  · rw [uIcc_of_le hab]

/-- A `C¹` map on an open real or complex domain satisfies the fundamental theorem along
every piecewise `C¹` curve in that domain. The target may be any complete normed space
over the scalar field, and either parameter orientation is allowed. -/
theorem IsPiecewiseC1On.integral_deriv_smul_deriv_comp
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {γ : ℝ → 𝕜} {F : 𝕜 → E} {U : Set 𝕜} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (hU : IsOpen U)
    (hF : ContDiffOn 𝕜 1 F U) (him : MapsTo γ (uIcc a b) U) :
    (∫ t in a..b, deriv γ t • deriv F (γ t)) = F (γ b) - F (γ a) := by
  have hc : IsPiecewiseC1On (F ∘ γ) a b :=
    (hF.restrict_scalars ℝ).comp_isPiecewiseC1On hγ him
  have he : (∫ t in a..b, deriv (F ∘ γ) t) = F (γ b) - F (γ a) := by
    simpa only [Function.comp_def] using hc.integral_deriv_eq_sub
  rw [← he]
  apply intervalIntegral.integral_congr_ae
  obtain ⟨p, hp⟩ := hγ.exists_finset_differentiableAt
  have hnull : ∀ᵐ t : ℝ, t ∉ (p : Set ℝ) := by
    simp only [ae_iff, not_not, ofPred_mem_eq]
    exact p.finite_toSet.measure_zero volume
  have hend : ∀ᵐ t : ℝ, t ≠ max a b := by simp [ae_iff]
  filter_upwards [hnull, hend] with t htp hte ht
  have ht' : t ∈ Ioo (min a b) (max a b) :=
    ⟨ht.1, lt_of_le_of_ne ht.2 hte⟩
  have hγd := hp t ⟨ht', htp⟩
  have hFd := (hF.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (him (uIoc_subset_uIcc ht)))
  have hd := (hFd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    hγd.hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply] using hd.deriv.symm

end TauCeti