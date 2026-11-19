/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel

import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Liouville–Green solutions at arbitrary references

The endpoint error jets join at a finite interior reference with the required twice
continuous regularity. Reflection gives the opposite orientation and signed frequencies
give both oscillatory solutions. Their exact variation bounds and normalized derivative
limits hold at every finite or improper reference. For a real perturbation the two
solutions and errors can be chosen as conjugates. Olver, *Asymptotics and Special
Functions*, Chapter 6, Theorem 2.2 and §5, synopsis O-6.04 and O-6.07.

The finite-reference gluing uses Mathlib's one-sided derivative-extension lemmas through
`hasDerivAt_of_continuousAt_of_tendsto_deriv`.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval.Data
/-- Oscillatory error jets normalized at an interior real reference on its right half
retain the original density and variation. -/
theorem exists_oscillatory_error_right_of_mem {a b : EReal} (D : Data a b) {u c : ℝ}
    (hu : u ≠ 0) (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ ε η : ℝ → ℂ,
      ContinuousOn ε (ODE.WeightedVolterra.interval c b) ∧
      ContinuousOn η (ODE.WeightedVolterra.interval c b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval c b,
        HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        HasDerivAt η (-D.density x * (1 + ε x) -
          2 * I * u * (Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        ‖ε x‖ ≤ Real.exp (D.variation c x / |u|) - 1 ∧
        ‖η x‖ / |u| ≤ Real.exp (D.variation c x / |u|) - 1) ∧
      Tendsto ε (𝓝[>] c) (𝓝 0) ∧ Tendsto η (𝓝[>] c) (𝓝 0) := by
  have hsub : ODE.WeightedVolterra.interval c b ⊆ ODE.WeightedVolterra.interval a b :=
    fun t ht => (show t ∈ ODE.WeightedVolterra.interval a b from
      ⟨hc.1.trans ht.1, ht.2⟩)
  let R := D.restrict hc.2 hsub
  have hFR : ∀ x ∈ ODE.WeightedVolterra.interval c b,
      IntegrableOn R.density (R.referenceSegment c x) := by
    intro x hx
    rw [D.referenceSegment_restrict_right hc hx]
    exact (hF x (hsub hx)).mono_set sdiff_subset
  obtain ⟨ε, η, hεc, hηc, hjet, hlim⟩ := R.exists_oscillatory_error_left hu hFR
  have hfilter : R.approach c = 𝓝[>] c := D.approach_restrict_right hc
  rw [hfilter] at hlim
  refine ⟨ε, η, hεc, hηc, fun x hx => ?_, hlim⟩
  have hV : R.variation c x = D.variation c x := D.variation_restrict_right hc hx
  have hcoef : R.coefficient = D.coefficient := (D.restrict_def hc.2 hsub).1
  have hdensity : R.density = D.density := (D.restrict_def hc.2 hsub).2.2.2.2
  simpa only [hV, hcoef, hdensity] using hjet x hx
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Oscillatory error jets normalized at an interior reference exist on its left half,
with the same original density and unoriented variation. -/
theorem exists_oscillatory_error_left_of_mem {a b : EReal} (D : Data a b) {u c : ℝ}
    (hu : u ≠ 0) (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ ε η : ℝ → ℂ,
      ContinuousOn ε (ODE.WeightedVolterra.interval a c) ∧
      ContinuousOn η (ODE.WeightedVolterra.interval a c) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a c,
        HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        HasDerivAt η (-D.density x * (1 + ε x) -
          2 * I * u * (Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        ‖ε x‖ ≤ Real.exp (D.variation c x / |u|) - 1 ∧
        ‖η x‖ / |u| ≤ Real.exp (D.variation c x / |u|) - 1) ∧
      Tendsto ε (𝓝[<] c) (𝓝 0) ∧ Tendsto η (𝓝[<] c) (𝓝 0) := by
  let R := D.reflection
  have hcR : -c ∈ ODE.WeightedVolterra.interval (-b) (-a) :=
    ODE.WeightedVolterra.mem_interval_neg_iff.mpr (by simpa only [neg_neg] using hc)
  have hFR : ∀ x ∈ ODE.WeightedVolterra.interval (-b) (-a),
      IntegrableOn R.density (R.referenceSegment (-c) x) := by
    intro x hx
    simpa only [EReal.coe_neg, neg_neg] using
      (D.integrableOn_density_reflection_iff c (-x)).mpr
        (hF (-x) (ODE.WeightedVolterra.mem_interval_neg_iff.mp hx))
  obtain ⟨ε, η, hεc, hηc, hjet, hlim0, hlim1⟩ :=
    R.exists_oscillatory_error_right_of_mem (neg_ne_zero.mpr hu) hcR hFR
  have hmap : MapsTo (fun x : ℝ => -x) (ODE.WeightedVolterra.interval a c)
      (ODE.WeightedVolterra.interval (-c) (-a)) := fun _ hx =>
    ODE.WeightedVolterra.mem_interval_neg_iff.mpr (by simpa only [neg_neg] using hx)
  have hcoef (x : ℝ) : R.coefficient (-x) = D.coefficient x := by
    rw [D.reflection_def.1]
    simp only [neg_neg]
  have hdensity (x : ℝ) : R.density (-x) = D.density x := by
    rw [D.density_reflection]
    simp only [neg_neg]
  refine ⟨fun x => ε (-x), fun x => -η (-x),
    hεc.comp continuous_neg.continuousOn hmap,
    (hηc.comp continuous_neg.continuousOn hmap).neg, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨hεd, hηd, hεb, hηb⟩ := hjet (-x) (hmap hx)
    have hV : R.variation (-(c : EReal)) (-x) = D.variation c x :=
      D.variation_reflection c x
    simp only [EReal.coe_neg] at hεb hηb
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (hεd.scomp x (hasDerivAt_neg x)).congr_deriv
      rw [hcoef]
      simp only [neg_one_smul]
      ring
    · apply ((hηd.scomp x (hasDerivAt_neg x)).neg).congr_deriv
      rw [hcoef, hdensity]
      simp only [neg_one_smul]
      push_cast
      ring
    · simpa only [hV, abs_neg] using hεb
    · simpa only [hV, abs_neg, norm_neg] using hηb
  · simpa only [Function.comp_def] using hlim0.comp tendsto_neg_nhdsLT
  · simpa only [Function.comp_def, Pi.neg_apply, neg_zero] using
      (hlim1.comp tendsto_neg_nhdsLT).neg
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Oscillatory error jets normalized at an interior real reference join across that
reference as a twice continuously differentiable value and a continuously differentiable
phase derivative, with the original two-sided variation bound. -/
theorem exists_oscillatory_error_of_mem {a b : EReal} (D : Data a b) {u c : ℝ}
    (hu : u ≠ 0) (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ ε η : ℝ → ℂ,
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 1 η (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        HasDerivAt η (-D.density x * (1 + ε x) -
          2 * I * u * (Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        ‖ε x‖ ≤ Real.exp (D.variation c x / |u|) - 1 ∧
        ‖η x‖ / |u| ≤ Real.exp (D.variation c x / |u|) - 1) ∧
      ε c = 0 ∧ η c = 0 := by
  obtain ⟨εL, ηL, hεLc, hηLc, hjetL, hεLl, hηLl⟩ :=
    D.exists_oscillatory_error_left_of_mem hu hc hF
  obtain ⟨εR, ηR, hεRc, hηRc, hjetR, hεRl, hηRl⟩ :=
    D.exists_oscillatory_error_right_of_mem hu hc hF
  let S := ODE.WeightedVolterra.interval a b
  let HL := fun x => (εL x, ηL x)
  let HR := fun x => (εR x, ηR x)
  let H : ℝ → ℂ × ℂ := fun x => if x < c then HL x else if c < x then HR x else 0
  let r := fun x => (Real.sqrt (D.coefficient x) : ℂ)
  let G := fun x => (r x * (H x).2,
    -D.density x * (1 + (H x).1) - 2 * I * u * r x * (H x).2)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hzero : H c = 0 := by simp only [H, lt_self_iff_false, ↓reduceIte]
  have hLL {x : ℝ} (hx : x < c) : H =ᶠ[𝓝 x] HL := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    have htc : t < c := ht
    simp only [H, ite_eq_left htc]
  have hRR {x : ℝ} (hx : c < x) : H =ᶠ[𝓝 x] HR := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have hct : c < t := ht
    simp only [H, ite_eq_right (not_lt.mpr hct.le), ite_eq_left hct]
  have hLc : Tendsto H (𝓝[<] c) (𝓝 0) := by
    apply (hεLl.prodMk_nhds hηLl).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc : t < c := ht
    simp only [H, HL, ite_eq_left htc]
  have hRc : Tendsto H (𝓝[>] c) (𝓝 0) := by
    apply (hεRl.prodMk_nhds hηRl).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hct : c < t := ht
    simp only [H, HR, ite_eq_right (not_lt.mpr hct.le), ite_eq_left hct]
  have hCc : ContinuousAt H c := by
    rw [continuousAt_iff_punctured_nhds, hzero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    exact ⟨hLc, hRc⟩
  have hHc : ContinuousOn H S := by
    intro x hx
    by_cases hxc : x < c
    · have hxL : x ∈ ODE.WeightedVolterra.interval a c := ⟨hx.1,
        EReal.coe_lt_coe_iff.mpr hxc⟩
      exact (((hεLc.prodMk hηLc).continuousAt
        ((ODE.WeightedVolterra.isOpen_interval a c).mem_nhds hxL)).congr_of_eventuallyEq
          (hLL hxc)).continuousWithinAt
    · by_cases hcx : c < x
      · have hxR : x ∈ ODE.WeightedVolterra.interval c b :=
          ⟨EReal.coe_lt_coe_iff.mpr hcx, hx.2⟩
        exact (((hεRc.prodMk hηRc).continuousAt
          ((ODE.WeightedVolterra.isOpen_interval c b).mem_nhds hxR)).congr_of_eventuallyEq
            (hRR hcx)).continuousWithinAt
      · have heq : x = c := le_antisymm (le_of_not_gt hcx) (le_of_not_gt hxc)
        simpa only [heq] using hCc.continuousWithinAt
  have hr : ContDiffOn ℝ 2 r S := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (D.contDiffOn_coefficient.sqrt fun x hx => (D.coefficient_pos x hx).ne')
  have hGc : ContinuousOn G S :=
    (hr.continuousOn.mul hHc.snd).prodMk
      ((D.continuousOn_density.neg.mul (continuousOn_const.add hHc.fst)).sub
        ((continuousOn_const.mul hr.continuousOn).mul hHc.snd))
  have hHd {x : ℝ} (hx : x ∈ S) (hne : x ≠ c) : HasDerivAt H (G x) x := by
    rcases lt_or_gt_of_ne hne with hxc | hcx
    · have hxL : x ∈ ODE.WeightedVolterra.interval a c :=
        ⟨hx.1, EReal.coe_lt_coe_iff.mpr hxc⟩
      have hd := (HasDerivAt.prodMk (hjetL x hxL).1 (hjetL x hxL).2.1).congr_of_eventuallyEq
        (hLL hxc)
      apply hd.congr_deriv
      simp only [G, H, ite_eq_left hxc]
      rfl
    · have hxR : x ∈ ODE.WeightedVolterra.interval c b :=
        ⟨EReal.coe_lt_coe_iff.mpr hcx, hx.2⟩
      have hd := (HasDerivAt.prodMk (hjetR x hxR).1 (hjetR x hxR).2.1).congr_of_eventuallyEq
        (hRR hcx)
      apply hd.congr_deriv
      simp only [G, H, ite_eq_right (not_lt.mpr hcx.le), ite_eq_left hcx]
      rfl
  have hHdc : HasDerivAt H (G c) c := by
    have hderiv : deriv H =ᶠ[𝓝[≠] c] G := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hc),
        self_mem_nhdsWithin] with x hx hne
      exact (hHd hx hne).deriv
    apply hasDerivAt_of_continuousAt_of_tendsto_deriv hCc
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hc),
        self_mem_nhdsWithin] with x hx hne
      exact (hHd hx hne).differentiableAt
    · exact ((hGc.continuousAt (hopen.mem_nhds hc)).tendsto.mono_left
        nhdsWithin_le_nhds).congr' hderiv.symm
  have hHall {x : ℝ} (hx : x ∈ S) : HasDerivAt H (G x) x := by
    by_cases hne : x = c
    · simpa only [hne] using hHdc
    · exact hHd hx hne
  have hεall {x : ℝ} (hx : x ∈ S) :
      HasDerivAt (fun t => (H t).1) (G x).1 x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hHall hx)
  have hηall {x : ℝ} (hx : x ∈ S) :
      HasDerivAt (fun t => (H t).2) (G x).2 x :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hHall hx)
  have hHone : ContDiffOn ℝ 1 H S := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun x hx => (hHall hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hGc.congr fun x hx => (hHall hx).deriv)⟩
  have hεtwo : ContDiffOn ℝ 2 (fun x => (H x).1) S := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun x hx => (hεall hx).differentiableAt.differentiableWithinAt,
      by simp, ((hr.of_le (by norm_num)).mul hHone.snd).congr fun x hx => (hεall hx).deriv⟩
  refine ⟨fun x => (H x).1, fun x => (H x).2, hεtwo, hHone.snd,
    fun x hx => ⟨(hεall hx), (hηall hx), ?_⟩,
    congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩
  by_cases hxc : x < c
  · have hxL : x ∈ ODE.WeightedVolterra.interval a c :=
      ⟨hx.1, EReal.coe_lt_coe_iff.mpr hxc⟩
    simpa only [H, ite_eq_left hxc] using (hjetL x hxL).2.2
  · by_cases hcx : c < x
    · have hxR : x ∈ ODE.WeightedVolterra.interval c b :=
        ⟨EReal.coe_lt_coe_iff.mpr hcx, hx.2⟩
      simpa only [H, ite_eq_right (not_lt.mpr hcx.le), ite_eq_left hcx] using (hjetR x hxR).2.2
    · have heq : x = c := le_antisymm (le_of_not_gt hcx) (le_of_not_gt hxc)
      have hV : 0 ≤ D.variation c c := integral_nonneg (fun _ => norm_nonneg _)
      have he : 0 ≤ Real.exp (D.variation c c / |u|) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg hV (abs_nonneg u)))
      simpa only [heq, hzero, Prod.fst_zero, Prod.snd_zero, norm_zero, zero_div]
        using And.intro he he
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- An oscillatory Liouville–Green solution normalized at an interior real reference has
the original phase, amplitude and sharp unoriented variation bounds. -/
theorem exists_oscillatory_of_mem {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    {c : ℝ} (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((-(u ^ 2 * D.coefficient x) : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) * exp (I * u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation c x / |u|) - 1 ∧
        ‖deriv ε x‖ / (|u| * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation c x / |u|) - 1) ∧
      Tendsto ε (D.approach c) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x)) (D.approach c) (𝓝 0) := by
  obtain ⟨ε, η, hεc, hηc, hjet, hε0, hη0⟩ := D.exists_oscillatory_error_of_mem hu hc hF
  let S := ODE.WeightedVolterra.interval a b
  let w := fun x => (D.amplitude x : ℂ) * exp (I * u * D.phase x) * (1 + ε x)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hAc : ContDiffOn ℝ 2 (fun x => (D.amplitude x : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn D.contDiffOn_amplitude
  have hEc : ContDiffOn ℝ 2 (fun x => exp (I * u * D.phase x)) S :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn D.contDiffOn_phase)).cexp
  have hwc : ContDiffOn ℝ 2 w S := (hAc.mul hEc).mul (contDiffOn_const.add hεc)
  have hεlim : Tendsto ε (D.approach c) (𝓝 0) := by
    rw [D.approach_coe]
    simpa only [hε0] using (hεc.continuousOn.continuousAt (hopen.mem_nhds hc)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hηlim : Tendsto η (D.approach c) (𝓝 0) := by
    rw [D.approach_coe]
    simpa only [hη0] using (hηc.continuousOn.continuousAt (hopen.mem_nhds hc)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨w, ε, hwc, hεc, fun x hx => ?_, hεlim, ?_⟩
  · refine ⟨?_, rfl, (hjet x hx).2.2.1, ?_⟩
    · have hηd ⦃t : ℝ⦄ (ht : t ∈ S) :
          HasDerivAt η (-D.density t * (1 + ε t) -
            2 * (I * u) * (Real.sqrt (D.coefficient t) : ℂ) * η t) t :=
        (hjet t ht).2.1.congr_deriv (by ring)
      have hd := D.iteratedDeriv_two_approximation (κ := I * u)
        (fun _ ht => (hjet _ ht).1) hηd hx
      rw [mul_pow, I_sq] at hd
      convert hd using 1; push_cast; ring
    · have hs : 0 < Real.sqrt (D.coefficient x) := Real.sqrt_pos.mpr (D.coefficient_pos x hx)
      rw [(hjet x hx).1.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have heq : Real.sqrt (D.coefficient x) * ‖η x‖ /
          (|u| * Real.sqrt (D.coefficient x)) = ‖η x‖ / |u| := by field_simp
      rw [heq]
      exact (hjet x hx).2.2.2
  · apply hηlim.congr'
    rw [D.approach_coe]
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hjet x hx).1.deriv]
    exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (D.coefficient_pos x hx)).ne')).symm
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The oscillatory Liouville–Green solution normalized at the right extended endpoint,
with the original amplitude, phase and sharp variation constants. -/
theorem exists_oscillatory_right {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment b x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((-(u ^ 2 * D.coefficient x) : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) * exp (I * u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation b x / |u|) - 1 ∧
        ‖deriv ε x‖ / (|u| * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation b x / |u|) - 1) ∧
      Tendsto ε (D.approach b) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x)) (D.approach b) (𝓝 0) := by
  let R := D.reflection
  have hmap : MapsTo (fun x : ℝ => -x) (ODE.WeightedVolterra.interval a b)
      (ODE.WeightedVolterra.interval (-b) (-a)) := fun _ hx =>
    ODE.WeightedVolterra.mem_interval_neg_iff.mpr (by simpa only [neg_neg] using hx)
  have hFR : ∀ y ∈ ODE.WeightedVolterra.interval (-b) (-a),
      IntegrableOn R.density (R.referenceSegment (-b) y) := by
    intro y hy
    have h := (D.integrableOn_density_reflection_iff b (-y)).mpr
      (hF (-y) (ODE.WeightedVolterra.mem_interval_neg_iff.mp hy))
    simpa only [neg_neg] using h
  obtain ⟨w, ε, hw, hε, hsol, hlim, hdlim⟩ :=
    R.exists_oscillatory_left (neg_ne_zero.mpr hu) hFR
  obtain ⟨hRcoef, hRpert, hRphase⟩ := D.reflection_def
  have hc (x : ℝ) : R.coefficient (-x) = D.coefficient x := by
    rw [hRcoef]
    simp only [neg_neg]
  have hg (x : ℝ) : R.perturbation (-x) = D.perturbation x := by
    rw [hRpert]
    simp only [neg_neg]
  have hp (x : ℝ) : R.phase (-x) = -D.phase x := by
    rw [hRphase]
    simp only [neg_neg]
  have hA (x : ℝ) : R.amplitude (-x) = D.amplitude x := by
    rw [D.amplitude_reflection]
    simp only [neg_neg]
  have hV (x : ℝ) : R.variation (-b) (-x) = D.variation b x :=
    D.variation_reflection b x
  refine ⟨fun x => w (-x), fun x => ε (-x), hw.comp contDiff_neg.contDiffOn hmap,
    hε.comp contDiff_neg.contDiffOn hmap, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨hode, hrepr, he0, he1⟩ := hsol (-x) (hmap hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_comp_neg]
      norm_num only [neg_one_sq, one_smul]
      simpa only [hc, hg, neg_sq] using hode
    · simpa only [hA, hp, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using hrepr
    · simpa only [hV, abs_neg] using he0
    · rw [deriv_comp_neg, norm_neg]
      simpa only [hc, hV, abs_neg] using he1
  · simpa only [Function.comp_def] using hlim.comp (D.tendsto_neg_approach b)
  · have hl := (hdlim.comp (D.tendsto_neg_approach b)).neg
    simpa only [Function.comp_def, hc, neg_zero, deriv_comp_neg, neg_div] using hl
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- An oscillatory solution normalized at any finite or improper reference has the
original phase, amplitude, sharp variation bounds and vanishing error components. -/
theorem exists_oscillatory {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    {c : EReal} (hc : c ∈ Icc a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((-(u ^ 2 * D.coefficient x) : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) * exp (I * u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation c x / |u|) - 1 ∧
        ‖deriv ε x‖ / (|u| * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation c x / |u|) - 1) ∧
      Tendsto ε (D.approach c) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x)) (D.approach c) (𝓝 0) := by
  by_cases hca : c = a
  · subst c
    exact D.exists_oscillatory_left hu hF
  by_cases hcb : c = b
  · subst c
    exact D.exists_oscillatory_right hu hF
  have hac : a < c := lt_of_le_of_ne hc.1 (Ne.symm hca)
  have hbc : c < b := lt_of_le_of_ne hc.2 hcb
  have heq : (c.toReal : EReal) = c :=
    EReal.coe_toReal (ne_top_of_lt hbc) (bot_lt_of_lt hac).ne'
  have hmem : c.toReal ∈ ODE.WeightedVolterra.interval a b := by
    rw [ODE.WeightedVolterra.mem_interval_iff, heq]
    exact ⟨hac, hbc⟩
  have hFc : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c.toReal x) := by
    simpa only [heq] using hF
  simpa only [heq] using D.exists_oscillatory_of_mem hu hmem hFc
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
variable {a b : EReal}
/-- The two oscillatory solutions from any finite or improper reference, with conjugate
choices when the perturbation is real. Olver, Theorem 2.2, synopsis O-6.04 and O-6.07. -/
theorem exists_oscillatory_pair (D : Data a b) {u : ℝ} (hu : 0 < u)
    {c : EReal} (hc : c ∈ Icc a b)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment c x)) :
    ∃ w ε : Bool → ℝ → ℂ,
      (∀ sign, ContDiffOn ℝ 2 (w sign) (ODE.WeightedVolterra.interval a b) ∧
        ContDiffOn ℝ 2 (ε sign) (ODE.WeightedVolterra.interval a b) ∧
        (∀ x ∈ ODE.WeightedVolterra.interval a b,
          iteratedDeriv 2 (w sign) x =
            ((-(u ^ 2 * D.coefficient x) : ℝ) + D.perturbation x) * w sign x ∧
          w sign x = (D.amplitude x : ℂ) *
            exp ((if sign then I else -I) * u * D.phase x) * (1 + ε sign x) ∧
          ‖ε sign x‖ ≤ Real.exp (D.variation c x / u) - 1 ∧
          ‖deriv (ε sign) x‖ / (u * Real.sqrt (D.coefficient x)) ≤
            Real.exp (D.variation c x / u) - 1) ∧
        Tendsto (ε sign) (D.approach c) (𝓝 0) ∧
        Tendsto (fun x => deriv (ε sign) x / Real.sqrt (D.coefficient x))
          (D.approach c) (𝓝 0)) ∧
      ((∀ x ∈ ODE.WeightedVolterra.interval a b, (D.perturbation x).im = 0) →
        ∀ x ∈ ODE.WeightedVolterra.interval a b,
          w false x = conj (w true x) ∧ ε false x = conj (ε true x)) := by
  obtain ⟨w, ε, hw, hε, hsol, hlim, hdlim⟩ := D.exists_oscillatory hu.ne' hc hF
  simp only [abs_of_pos hu] at hsol
  have hconj (f : ℝ → ℂ) : deriv (fun x => conj (f x)) = fun x => conj (deriv f x) := by
    simpa only [starRingEnd_apply] using (deriv.star' (f := f))
  classical
  by_cases hreal : ∀ x ∈ ODE.WeightedVolterra.interval a b, (D.perturbation x).im = 0
  · let W : Bool → ℝ → ℂ := fun sign => if sign then w else fun x => conj (w x)
    let E : Bool → ℝ → ℂ := fun sign => if sign then ε else fun x => conj (ε x)
    refine ⟨W, E, ?_, ?_⟩
    · intro sign
      cases sign with
      | true =>
        simp only [W, E, ↓reduceIte]
        exact ⟨hw, hε, hsol, hlim, hdlim⟩
      | false =>
        simp only [W, E, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hw,
          Complex.conjCLE.contDiff.comp_contDiffOn hε, fun x hx => ?_,
          by simpa only [map_zero, Function.comp_def] using
            (Complex.continuous_conj.tendsto 0).comp hlim, ?_⟩
        · obtain ⟨hode, hrepr, he0, he1⟩ := hsol x hx
          refine ⟨?_, ?_, ?_, ?_⟩
          · have hs : iteratedDeriv 2 (fun t => conj (w t)) x = conj (iteratedDeriv 2 w x) := by
              simp only [iteratedDeriv_succ, iteratedDeriv_zero, hconj]
            rw [hs, hode, map_mul, map_add, Complex.conj_ofReal,
              Complex.conj_eq_iff_im.mpr (hreal x hx)]
          · have hr := congrArg conj hrepr
            rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
              map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
              Complex.conj_ofReal, map_add, map_one] at hr
            exact hr
          · simpa only [Complex.norm_conj] using he0
          · simpa only [hconj, Complex.norm_conj] using he1
        · have hl := (Complex.continuous_conj.tendsto 0).comp hdlim
          simpa only [Function.comp_def, map_div₀, Complex.conj_ofReal, hconj, map_zero] using hl
    · intro _ x _
      simp only [W, E, Bool.false_eq_true, ↓reduceIte, and_self]
  · obtain ⟨wm, εm, hwm, hεm, hsolm, hlimm, hdlimm⟩ :=
      D.exists_oscillatory (neg_ne_zero.mpr hu.ne') hc hF
    let W : Bool → ℝ → ℂ := fun sign => if sign then w else wm
    let E : Bool → ℝ → ℂ := fun sign => if sign then ε else εm
    refine ⟨W, E, ?_, fun hr => (hreal hr).elim⟩
    intro sign
    cases sign with
    | true =>
      simp only [W, E, ↓reduceIte]
      exact ⟨hw, hε, hsol, hlim, hdlim⟩
    | false =>
      simp only [W, E, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hwm, hεm, fun x hx => ?_, hlimm, hdlimm⟩
      simpa only [neg_sq, Complex.ofReal_neg, mul_neg, neg_mul, abs_neg, abs_of_pos hu]
        using hsolm x hx
end LiouvilleGreen.RealInterval.Data
