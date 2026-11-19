/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-!
# Continuous families of affine linear differential equations

Continuous coefficient, forcing, and initial-data families give jointly continuous
Banach-space solutions on a closed real time interval. The topological parameter may vary
on any subset, and the initial time may be either endpoint. Time coefficients need no
derivatives. The explicit clamped propagator comes from TauCeti's
`continuous_parametric_dysonSeriesLeft` and
`hasDerivAt_dysonSeriesLeft_apply_add_integral` in `TauCeti.Analysis.ODE.DysonSeries`.
Mathlib's parameter-dependent primitive gives joint continuity of the forcing integral.

A separate Lipschitz uniqueness theorem covers initial times anywhere in the interval and
arbitrary varying solution tubes. It uses Mathlib's two endpoint uniqueness theorems from
`Mathlib.Analysis.ODE.ExistUnique` and needs no completeness of the target. Its continuous
operator-coefficient corollary permits arbitrary forcing when both curves are supplied.
-/

public noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace ODE
/-- Lipschitz uniqueness on a closed interval holds with the initial time at either endpoint
or any interior point. The common solution tube may vary with time. -/
theorem eqOn_Icc_of_hasDerivWithinAt_of_lipschitzOnWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {V : ℝ → E → E}
    {K : ℝ≥0} {s : ℝ → Set E}
    (hV : ∀ t ∈ Icc a b, LipschitzOnWith K (V t) (s t))
    {f g : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (V t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (V t (g t)) (Icc a b) t)
    (hfs : ∀ t ∈ Icc a b, f t ∈ s t) (hgs : ∀ t ∈ Icc a b, g t ∈ s t)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  have hL : EqOn f g (Icc a t₀) := by
    have hs : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    refine ODE_solution_unique_of_mem_Icc_left
      (fun t ht => hV t (hs (Ioc_subset_Icc_self ht)))
      (hfc.mono hs) (fun t ht => ?_) (fun t ht => hfs t (hs (Ioc_subset_Icc_self ht)))
      (hgc.mono hs) (fun t ht => ?_) (fun t ht => hgs t (hs (Ioc_subset_Icc_self ht))) heq
    · exact (hf t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE_of_mem ht) hs)
    · exact (hg t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE_of_mem ht) hs)
  have hR : EqOn f g (Icc t₀ b) := by
    have hs : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    refine ODE_solution_unique_of_mem_Icc_right
      (fun t ht => hV t (hs (Ico_subset_Icc_self ht)))
      (hfc.mono hs) (fun t ht => ?_) (fun t ht => hfs t (hs (Ico_subset_Icc_self ht)))
      (hgc.mono hs) (fun t ht => ?_) (fun t ht => hgs t (hs (Ico_subset_Icc_self ht))) heq
    · exact (hf t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE_of_mem ht) hs)
    · exact (hg t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE_of_mem ht) hs)
  have h := hL.union hR
  rwa [Icc_union_Icc_eq_Icc ht₀.1 ht₀.2] at h

/-- Continuous families of affine linear Banach-space equations have jointly continuous
solutions with prescribed continuous initial data at any point of the time interval.
Only continuity in time and in the topological parameter is required. -/
theorem exists_continuousOn_parametric_affine_linear_ode
    {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set A} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {M : A → ℝ → E →L[ℝ] E} {F : A → ℝ → E} {initial : A → E}
    (hM : ContinuousOn (Function.uncurry M) (U ×ˢ Icc a b))
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (hinit : ContinuousOn initial U) :
    ∃ y : A → ℝ → E, ContinuousOn (Function.uncurry y) (U ×ˢ Icc a b) ∧
      (∀ u ∈ U, y u t₀ = initial u) ∧
      ∀ u ∈ U, ∀ t ∈ Icc a b,
        HasDerivWithinAt (y u) (M u t (y u t) + F u t) (Icc a b) t := by
  classical
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let clamp := fun t : ℝ => (projIcc a b hab t : ℝ)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  let m : U → ℝ → E →L[ℝ] E := fun u t => M u (clamp (t + t₀))
  let f : U → ℝ → E := fun u t => F u (clamp (t + t₀))
  have hmap : Continuous (fun z : U × ℝ => ((z.1 : A), clamp (z.2 + t₀))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (hclamp.comp (continuous_snd.add_const t₀))
  have hmaps (z : U × ℝ) : ((z.1 : A), clamp (z.2 + t₀)) ∈ U ×ˢ Icc a b :=
    ⟨z.1.property, (projIcc a b hab (z.2 + t₀)).property⟩
  have hmc : Continuous (Function.uncurry m) := hM.comp_continuous hmap hmaps
  have hfc : Continuous (Function.uncurry f) := hF.comp_continuous hmap hmaps
  have hneg : Continuous (Function.uncurry fun u t => -m u t) := hmc.neg
  -- TauCeti gives the jointly continuous propagator and its inverse.
  have hleft := TauCeti.continuous_parametric_dysonSeriesLeft (p := m) hmc
  have hinverse := TauCeti.continuous_parametric_dysonSeries (p := fun u t => -m u t) hneg
  let G := fun u : U => fun s : ℝ => TauCeti.dysonSeries (fun t => -m u t) s (f u s)
  have hGc : Continuous (Function.uncurry G) := by
    simpa only [G, Function.uncurry_def] using hinverse.clm_apply hfc
  have hprimitive : Continuous (fun z : U × ℝ => ∫ s in 0..z.2, G z.1 s) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hGc
  have hshift : Continuous (fun z : U × ℝ => (z.1, z.2 - t₀)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  let Z := fun u : U => fun t : ℝ => TauCeti.dysonSeriesLeft (m u) (t - t₀)
    (initial u + ∫ s in 0..t - t₀, G u s)
  have hZ : Continuous (Function.uncurry Z) := by
    have hi : Continuous (fun z : U × ℝ => initial z.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hinit).comp continuous_fst
    have hl : Continuous (fun z : U × ℝ => TauCeti.dysonSeriesLeft (m z.1) (z.2 - t₀)) := by
      simpa only [Function.comp_def] using hleft.comp hshift
    have hr : Continuous (fun z : U × ℝ => initial z.1 + ∫ s in 0..z.2 - t₀, G z.1 s) := by
      simpa only [Function.comp_def, Pi.add_def] using hi.add (hprimitive.comp hshift)
    simpa only [Z, Function.uncurry_def] using hl.clm_apply hr
  have hZ0 (u : U) : Z u t₀ = initial u := by
    simp only [Z, sub_self, intervalIntegral.integral_same, add_zero,
      TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
  have hZd (u : U) (t : ℝ) : HasDerivAt (Z u)
      (M u (clamp t) (Z u t) + F u (clamp t)) t := by
    have hpoint : Continuous (fun s : ℝ => (u, s)) := continuous_const.prodMk continuous_id
    have hmu : Continuous (m u) := by
      simpa only [Function.comp_def, Function.uncurry_def] using hmc.comp hpoint
    have hfu : Continuous (f u) := by
      simpa only [Function.comp_def, Function.uncurry_def] using hfc.comp hpoint
    have hs : HasDerivAt (fun r : ℝ => r - t₀) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const t₀
    -- TauCeti's variation-of-constants formula solves the actual forced equation.
    have h := (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hmu hfu
      (initial u) (t - t₀)).scomp t hs
    simpa only [Function.comp_def, one_smul, sub_add_cancel, Pi.neg_def, Z, G, m, f] using h
  let y := fun u : A => if hu : u ∈ U then Z ⟨u, hu⟩ else fun _ => 0
  have hy (u : A) (hu : u ∈ U) : y u = Z ⟨u, hu⟩ := dite_eq_left hu
  refine ⟨y, ?_, fun u hu => ?_, fun u hu t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun z : U ×ˢ Icc a b =>
        ((⟨z.1.1, z.2.1⟩ : U), z.1.2)) := by fun_prop
    refine (hZ.comp hm).congr fun z => ?_
    exact congrFun (hy z.1.1 z.2.1) z.1.2 |>.symm
  · rw [hy]
    exact hZ0 ⟨u, hu⟩
  · rw [hy]
    have h := hZd ⟨u, hu⟩ t
    rw [show clamp t = t from congrArg Subtype.val (projIcc_of_mem hab ht)] at h
    exact h.hasDerivWithinAt
end ODE

/-- Continuous operator coefficients give uniqueness of affine linear curves on a closed
interval with any initial time. The forcing need not be continuous, and the target need not
be complete, because both curves are supplied. -/
theorem ContinuousOn.eqOn_Icc_of_hasDerivWithinAt_clm_apply_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} {M : ℝ → E →L[ℝ] E} (hM : ContinuousOn M (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (F : ℝ → E) {f g : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (M t (f t) + F t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (M t (g t) + F t) (Icc a b) t)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ht₀)
  have hV (t : ℝ) (ht : t ∈ Icc a b) :
      LipschitzOnWith ⟨C, hC0⟩ (fun x => M t x + F t) univ := by
    refine lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ => ?_
    rw [dist_add_right]
    exact ((M t).lipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (hC t ht) dist_nonneg)
  exact ODE.eqOn_Icc_of_hasDerivWithinAt_of_lipschitzOnWith ht₀ hV hf hg
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) heq

