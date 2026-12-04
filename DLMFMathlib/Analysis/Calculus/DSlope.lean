/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.DSlope.Integral

/-!
# Central derivatives of analytic divided differences

For a function analytic at the center, its divided difference shifts the Taylor
coefficients by one: its `n`-th derivative times `n+1` is the original derivative
of order `n+1`. In particular, twice the first derivative is the second derivative.
The target is any complete normed vector space over a nontrivially normed field.
The identities use multiplication by natural numbers,
so no characteristic restriction or completeness assumption on the base field is needed.

`AnalyticAt.succ_smul_iteratedDeriv_dslope_same` and its second-derivative
corollary `AnalyticAt.two_smul_deriv_dslope_same` follow directly from Mathlib's shifted
power series `HasFPowerSeriesAt.dslope_fslope` and its factorial derivative formula.

`continuousOn_dslope_parametric` gives joint continuity when the displayed first derivative
is jointly continuous in an arbitrary topological parameter and the real argument.
TauCeti's `dslope_eq_integral_deriv` from `TauCeti.Analysis.Calculus.DSlope.Integral` supplies
the Banach-space integral representation; embedding into the completion removes completeness
from the final continuity theorem. No continuity of the parameter-dependent integration
constants is needed.
-/

public noncomputable section

/-- The central derivatives of an analytic divided difference shift the Taylor
coefficients by one, over any nontrivially normed field. -/
theorem AnalyticAt.succ_smul_iteratedDeriv_dslope_same
    {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [CompleteSpace E] {f : K → E} {a : K}
    (hf : AnalyticAt K f a) (n : ℕ) :
    (n + 1 : ℕ) • iteratedDeriv n (dslope f a) a = iteratedDeriv (n + 1) f a := by
  obtain ⟨p, hp⟩ := hf
  have hps := hp.dslope_fslope
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := hps
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    ← hs.factorial_smul (1 : K) n, ← hr.factorial_smul (1 : K) (n + 1)]
  simpa only [FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_fslope,
    Nat.factorial_succ, mul_smul, Pi.one_def] using
    congrArg (fun z : E => (n + 1 : ℕ) • n.factorial • z)
      (show p.fslope n (fun _ => (1 : K)) = p (n + 1) (fun _ => (1 : K)) from
        FormalMultilinearSeries.coeff_fslope (p := p) (n := n))

/-- Twice the derivative of an analytic divided difference at its center is the second
derivative of the original function; no characteristic restriction is needed. -/
theorem AnalyticAt.two_smul_deriv_dslope_same
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {a : 𝕜}
    (hf : AnalyticAt 𝕜 f a) :
    (2 : 𝕜) • deriv (dslope f a) a = iteratedDeriv 2 f a := by
  simpa only [Nat.reduceAdd, iteratedDeriv_one, two_smul] using
    hf.succ_smul_iteratedDeriv_dslope_same 1

open Set Filter MeasureTheory
open scoped Topology

universe u

/-- Continuous parameter dependence of the derivative makes fixed-center divided slopes
jointly continuous. Integration constants may depend arbitrarily on the topological parameter;
no completeness of the target is required. -/
theorem continuousOn_dslope_parametric
    {X : Type*} {E : Type u} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I) {a : ℝ} (ha : a ∈ I)
    {f fp : X → ℝ → E}
    (hd : ∀ x u, u ∈ I → HasDerivAt (f x) (fp x u) u)
    (hfp : ContinuousOn (Function.uncurry fp) (univ ×ˢ I)) :
    ContinuousOn (fun p : X × ℝ => dslope (f p.1) a p.2) (univ ×ˢ I) := by
  have hcomplete {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (g gp : X → ℝ → F)
      (hgd : ∀ x u, u ∈ I → HasDerivAt (g x) (gp x u) u)
      (hgp : ContinuousOn (Function.uncurry gp) (univ ×ˢ I)) :
      ContinuousOn (fun p : X × ℝ => dslope (g p.1) a p.2) (univ ×ˢ I) := by
    let B := X × I
    let clamp := fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
    have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
    have hsegment (u : I) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        a + s • ((u : ℝ) - a) ∈ I :=
      hconv.segment_subset ha u.property (segment_eq_image' ℝ a u ▸ mem_image_of_mem _ hs)
    let G := fun p : B => fun s : ℝ => gp p.1 (a + clamp s * ((p.2 : ℝ) - a))
    have hmap : Continuous (fun z : B × ℝ =>
        (z.1.1, a + clamp z.2 * ((z.1.2 : ℝ) - a))) := by
      dsimp only [B]
      fun_prop
    have hG : Continuous (Function.uncurry G) :=
      hgp.comp_continuous hmap (fun z => ⟨mem_univ _, by
        simpa only [smul_eq_mul] using hsegment z.1.2 _
          (projIcc (0 : ℝ) 1 zero_le_one z.2).property⟩)
    have hInt : Continuous (fun p : B => ∫ s in (0 : ℝ)..1, G p s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG 0 1
    have hC1 (x : X) : ContDiffOn ℝ 1 (g x) I := by
      have hgc : ContinuousOn (gp x) I := hgp.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨mem_univ _, hu⟩)
      refine (contDiffOn_one_iff_derivWithin hI.uniqueDiffOn).2
        ⟨fun u hu => (hgd x u hu).differentiableAt.differentiableWithinAt, hgc.congr ?_⟩
      intro u hu
      exact (hgd x u hu).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn u hu)
    have heq (p : B) : dslope (g p.1) a p.2 = ∫ s in (0 : ℝ)..1, G p s := by
      -- TauCeti represents the divided slope by its actual derivative integral.
      rw [TauCeti.dslope_eq_integral_deriv hI (hC1 p.1) (hconv.segment_subset ha p.2.property)]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
      dsimp only
      rw [(hgd p.1 _ (hsegment p.2 s hs01)).deriv]
      dsimp only [G]
      rw [show clamp s = s from congrArg Subtype.val (projIcc_of_mem zero_le_one hs01)]
      rfl
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun p : (univ ×ˢ I : Set (X × ℝ)) =>
        (p.1.1, (⟨p.1.2, p.2.2⟩ : I))) := by fun_prop
    refine (hInt.comp hm).congr fun p => ?_
    exact (heq (p.1.1, ⟨p.1.2, p.2.2⟩)).symm
  let L : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hpc : ContinuousOn (Function.uncurry fun x u => L (fp x u)) (univ ×ˢ I) :=
    L.continuous.comp_continuousOn hfp
  have hdc : ∀ x u, u ∈ I → HasDerivAt (fun v => L (f x v)) (L (fp x u)) u := by
    intro x u hu
    simpa only [Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt u (hd x u hu)
  have hc := hcomplete (fun x u => L (f x u)) (fun x u => L (fp x u)) hdc hpc
  apply (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)).isometry.comp_continuousOn_iff.mp
  refine hc.congr fun p hp => ?_
  simpa only [Function.comp_def, L, UniformSpace.Completion.coe_toComplₗᵢ,
    UniformSpace.Completion.coe_toComplL] using (L.dslope_comp (f p.1) a p.2
    (fun _ => (hd p.1 a ha).differentiableAt)).symm

/-- Reflection of the argument changes the sign of a divided difference based at zero. -/
theorem dslope_reflect_zero {f g : ℝ → ℝ} (he : ∀ w, f (-w) = g w) (w : ℝ) :
    dslope f 0 (-w) = -dslope g 0 w := by
  by_cases hw : w = 0
  · subst w
    have H : (fun x => f (-x)) = g := funext he
    have hd := deriv_comp_neg (f := f) (x := (0 : ℝ))
    rw [H, neg_zero] at hd
    simpa only [neg_zero, dslope_same, neg_neg] using congrArg Neg.neg hd.symm
  · have h₀ : f 0 = g 0 := by simpa only [neg_zero] using he 0
    rw [dslope_of_ne _ (neg_ne_zero.mpr hw), dslope_of_ne _ hw,
      slope_def_field, slope_def_field, sub_zero, sub_zero, he, h₀, div_neg]
