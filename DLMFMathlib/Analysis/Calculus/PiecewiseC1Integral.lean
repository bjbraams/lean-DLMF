/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Order.Interval.Finite
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
* `Complex.integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc`: the complex primitive formula.
* `TauCeti.IsPiecewiseC1On.exists_concat_progressive_with_variation`: variation under
  progressive concatenation.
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

/-- Concatenation with a translated path preserves monotonicity of the progressive
quantity and adds the variations of any control on the two paths. -/
theorem IsPiecewiseC1On.exists_concat_progressive_with_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [PseudoEMetricSpace F] {D : Set E} {g : E → ℝ}
    {γ₀ γ : ℝ → E} {a s : ℝ} (has : a ≤ s)
    (hγ₀ : TauCeti.IsPiecewiseC1On γ₀ a s) (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hbase : γ 0 = γ₀ s) (hi₀ : MapsTo γ₀ (Icc a s) D) (hi : MapsTo γ (Icc 0 1) D)
    (hp₀ : MonotoneOn (g ∘ γ₀) (Icc a s)) (hp : MonotoneOn (g ∘ γ) (Icc 0 1)) :
    ∃ Γ : ℝ → E, TauCeti.IsPiecewiseC1On Γ a (s + 1) ∧ Γ a = γ₀ a ∧ Γ (s + 1) = γ 1 ∧
      MapsTo Γ (Icc a (s + 1)) D ∧ MonotoneOn (g ∘ Γ) (Icc a (s + 1)) ∧
      EqOn Γ γ₀ (Icc a s) ∧ EqOn Γ (fun t => γ (t - s)) (Icc s (s + 1)) ∧
      ∀ C : E → F, eVariationOn (C ∘ Γ) (Icc a (s + 1)) =
        eVariationOn (C ∘ γ₀) (Icc a s) + eVariationOn (C ∘ γ) (Icc 0 1) := by
  let δ := fun t => γ (t - s)
  let Γ := fun t => if t ≤ s then γ₀ t else δ t
  have hs : s ≤ s + 1 := by linarith
  have hδ : TauCeti.IsPiecewiseC1On δ s (s + 1) := by
    simpa only [zero_sub, neg_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg, δ, add_zero] using
      hγ.comp_add_const (-s)
  have hm : MapsTo (fun t => t - s) (Icc s (s + 1)) (Icc 0 1) :=
    fun t ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by simpa only [add_comm] using ht.2)⟩
  have he₀ : EqOn Γ γ₀ (Icc a s) := fun t ht => ite_eq_left ht.2
  have he₁ : EqOn Γ δ (Icc s (s + 1)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simpa only [Γ, δ, sub_self, ite_eq_left le_rfl] using hbase.symm
    · exact ite_eq_right hlt.not_ge
  refine ⟨Γ, hγ₀.if_le hδ has hs (by simpa only [δ, sub_self] using hbase.symm),
    he₀ ⟨le_rfl, has⟩, ?_, ?_, ?_, he₀, he₁, ?_⟩
  · rw [he₁ ⟨hs, le_rfl⟩]
    simp [δ]
  · rw [← Icc_union_Icc_eq_Icc has hs]
    exact ((hi₀.congr he₀.symm).union ((hi.comp hm).congr he₁.symm))
  · intro l hl r hr hlr
    by_cases hls : l ≤ s
    · rw [Function.comp_apply, Function.comp_apply, he₀ ⟨hl.1, hls⟩]
      by_cases hrs : r ≤ s
      · rw [he₀ ⟨hr.1, hrs⟩]
        exact hp₀ ⟨hl.1, hls⟩ ⟨hr.1, hrs⟩ hlr
      · rw [he₁ ⟨le_of_not_ge hrs, hr.2⟩]
        have H := hp (left_mem_Icc.mpr zero_le_one) (hm ⟨le_of_not_ge hrs, hr.2⟩)
          (sub_nonneg.mpr (le_of_not_ge hrs))
        simpa only [Function.comp_apply, hbase] using
          (hp₀ ⟨hl.1, hls⟩ ⟨has, le_rfl⟩ hls).trans
            (by simpa only [Function.comp_apply, hbase] using H)
    · rw [Function.comp_apply, Function.comp_apply, he₁ ⟨le_of_not_ge hls, hl.2⟩,
        he₁ ⟨(le_of_not_ge hls).trans hlr, hr.2⟩]
      exact hp (hm ⟨le_of_not_ge hls, hl.2⟩) (hm ⟨(le_of_not_ge hls).trans hlr, hr.2⟩)
        (sub_le_sub_right hlr s)
  · intro C
    have hadd := eVariationOn.Icc_add_Icc (C ∘ Γ) (s := univ) has hs (mem_univ s)
    simp only [univ_inter] at hadd
    rw [← hadd, eVariationOn.congr he₀.comp_left, eVariationOn.congr he₁.comp_left]
    have hV := eVariationOn.comp_eq_of_monotoneOn (C ∘ γ)
      (t := Icc s (s + 1)) (fun t => t - s) (fun _ _ _ _ hle => sub_le_sub_right hle s)
    have him : (fun t : ℝ => t - s) '' Icc s (s + 1) = Icc 0 1 := by
      refine le_antisymm (image_subset_iff.mpr hm) ?_
      intro t ht
      exact ⟨t + s, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    rw [him] at hV
    exact congrArg (_ + ·) hV

end TauCeti

namespace Complex

/-- Fundamental theorem of calculus for a complex analytic primitive along a
piecewise continuously differentiable path. -/
theorem integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc {D : Set ℂ} (hD : IsOpen D)
    {G G' : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G D) (hG' : ∀ z ∈ D, HasDerivAt G (G' z) z)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (uIcc a b) D) :
    (∫ t in a..b, G' (γ t) * deriv γ t) = G (γ b) - G (γ a) := by
  rw [← hγ.integral_deriv_smul_deriv_comp hD
    (fun z hz => (hG z hz).contDiffAt.contDiffWithinAt) himage]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [smul_eq_mul, (hG' _ (himage ht)).deriv]
  ring

end Complex
