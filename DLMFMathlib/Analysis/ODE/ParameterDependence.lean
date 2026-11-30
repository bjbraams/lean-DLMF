/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Complex.Basic

import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.ODE.ParametricLinear
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import TauCeti.Analysis.ODE.DysonSeries
import DLMFMathlib.Analysis.ODE.ParamHolomorphic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dependence of linear initial-value problems on parameters

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorems 2.1–2.2,
pp. 143–144. Coefficients need only be continuous in the real independent variable;
parameter derivatives are not replaced by unnecessary time derivatives. Solutions
and their first derivatives are supplied as functions, so the statements apply to
any construction of the initial-value problem.

Joint continuity uses TauCeti's `continuous_parametric_dysonSeriesLeft` and
`hasDerivAt_dysonSeriesLeft_apply` from `TauCeti.Analysis.ODE.DysonSeries`.
Time clamping extends the supplied coefficients continuously; closed-interval uniqueness
identifies their propagated curves with the given solutions. The companion operator is
available over every real normed algebra. Holomorphic dependence with only continuous time
coefficients is obtained by lifting the coefficient and initial-data families into the
bounded holomorphic Banach algebra of `ODE.ParamHolomorphic`, then evaluating its propagated
solution and applying the same closed-interval uniqueness theorem. Real differentiability
uses the continuously varying divided slopes from `DLMFMathlib.Analysis.Calculus.DSlope`: the
actual secants solve an affine linear system, whose continuous limit is the variational
equation. No time derivatives of the coefficients are needed.
-/

@[expose] public noncomputable section

open Set Filter Metric BoundedContinuousFunction
open scoped Topology

namespace ODE

namespace SecondOrderSystem
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
/-- The continuous linear companion operator for a second-order scalar equation. -/
def coefficient (p q : R) : (R × R) →L[ℝ] (R × R) :=
  (ContinuousLinearMap.snd ℝ R R).prod
    (-((ContinuousLinearMap.mul ℝ R p).comp (ContinuousLinearMap.snd ℝ R R)) -
      (ContinuousLinearMap.mul ℝ R q).comp (ContinuousLinearMap.fst ℝ R R))
/-- The defining companion operator, assembled from bounded left-multiplication maps. -/
theorem coefficient_def (p q : R) : coefficient p q =
    (ContinuousLinearMap.snd ℝ R R).prod
      (-((ContinuousLinearMap.mul ℝ R p).comp (ContinuousLinearMap.snd ℝ R R)) -
        (ContinuousLinearMap.mul ℝ R q).comp (ContinuousLinearMap.fst ℝ R R)) := rfl

/-- The companion operator acts by the value and derivative equations. -/
theorem coefficient_apply (p q : R) (z : R × R) :
    coefficient p q z = (z.2, -p * z.2 - q * z.1) := by
  simp only [coefficient, ContinuousLinearMap.prod_apply, sub_apply,
    neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.mul_apply', neg_mul]
/-- The companion operator depends continuously on its two scalar coefficients. -/
theorem continuous_coefficient : Continuous (Function.uncurry (coefficient (R := R))) := by
  have hp : Continuous (fun z : R × R => (ContinuousLinearMap.mul ℝ R z.1).comp
      (ContinuousLinearMap.snd ℝ R R)) :=
    ((ContinuousLinearMap.mul ℝ R).continuous.comp continuous_fst).clm_comp continuous_const
  have hq : Continuous (fun z : R × R => (ContinuousLinearMap.mul ℝ R z.2).comp
      (ContinuousLinearMap.fst ℝ R R)) :=
    ((ContinuousLinearMap.mul ℝ R).continuous.comp continuous_snd).clm_comp continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := R × R) (F := R) (G := R)).continuous.comp
    (continuous_const.prodMk (hp.neg.sub hq))
end SecondOrderSystem

/-- Joint continuity of a second-order linear initial-value problem with a topological
parameter. Continuity of the coefficients and initial data suffices; no parameter
smoothness is assumed. Olver, Chapter 5, Theorem 2.1, pp. 143–144. -/
theorem continuousOn_parametric_linear_ode {A : Type*} [TopologicalSpace A]
    {U : Set A} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hab : a < b)
    {p q w v : A → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (h₀ : ContinuousOn (fun u => w u t₀) U)
    (h₁ : ContinuousOn (fun u => v u t₀) U)
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t) :
    ContinuousOn (Function.uncurry w) (U ×ˢ Icc a b) ∧
    ContinuousOn (Function.uncurry v) (U ×ˢ Icc a b) ∧
    ContinuousOn (fun ut => -p ut.1 ut.2 * v ut.1 ut.2 - q ut.1 ut.2 * w ut.1 ut.2)
      (U ×ˢ Icc a b) := by
  let clamp := fun t : ℝ => (projIcc a b hab.le t : ℝ)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  let M : U → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun u t =>
    SecondOrderSystem.coefficient (p u (clamp (t + t₀))) (q u (clamp (t + t₀)))
  have hmap : Continuous (fun z : U × ℝ => ((z.1 : A), clamp (z.2 + t₀))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (hclamp.comp (continuous_snd.add_const t₀))
  have hmem (z : U × ℝ) : ((z.1 : A), clamp (z.2 + t₀)) ∈ U ×ˢ Icc a b :=
    ⟨z.1.property, (projIcc a b hab.le (z.2 + t₀)).property⟩
  have hpc : Continuous (fun z : U × ℝ => p z.1 (clamp (z.2 + t₀))) :=
    hp.comp_continuous hmap hmem
  have hqc : Continuous (fun z : U × ℝ => q z.1 (clamp (z.2 + t₀))) :=
    hq.comp_continuous hmap hmem
  have hMc : Continuous (Function.uncurry M) := by
    have h := SecondOrderSystem.continuous_coefficient.comp (hpc.prodMk hqc)
    simpa only [Function.comp_def, Function.uncurry_def, M] using h
  let Z : U → ℝ → ℂ × ℂ := fun u t =>
    TauCeti.dysonSeriesLeft (M u) (t - t₀) (w u t₀, v u t₀)
  have hZc : Continuous (Function.uncurry Z) := by
    have hshift : Continuous (fun z : U × ℝ => (z.1, z.2 - t₀)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_const)
    have hp : Continuous (fun z : U × ℝ => TauCeti.dysonSeriesLeft (M z.1) (z.2 - t₀)) := by
      simpa only [Function.comp_def] using
        -- TauCeti's locally uniform Dyson series gives joint continuity.
      (TauCeti.continuous_parametric_dysonSeriesLeft (p := M) hMc).comp hshift
    have hinit : Continuous (fun z : U × ℝ => (w z.1 t₀, v z.1 t₀)) :=
      ((continuousOn_iff_continuous_domRestrict.mp h₀).comp continuous_fst).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp h₁).comp continuous_fst)
    simpa only [Function.uncurry_def, Z] using hp.clm_apply hinit
  have hZd (u : U) (t : ℝ) : HasDerivAt (Z u)
      (SecondOrderSystem.coefficient (p u (clamp t)) (q u (clamp t)) (Z u t)) t := by
    have hpoint : Continuous (fun t : ℝ => (u, t)) := continuous_const.prodMk continuous_id
    have hMu : Continuous (M u) := by
      simpa only [Function.comp_def, Function.uncurry_def] using hMc.comp hpoint
    have hs : HasDerivAt (fun r : ℝ => r - t₀) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const t₀
    -- The propagated curve solves the actual clamped equation.
    have ht := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hMu (w u t₀, v u t₀)
      (t - t₀)).scomp t hs
    simpa only [Function.comp_def, one_smul, sub_add_cancel, Z, M] using ht
  have hZ0 (u : U) : Z u t₀ = (w u t₀, v u t₀) := by
    simp only [Z, sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
  have heq (u : U) : EqOn (fun t => (Z u t).1) (w u) (Icc a b) ∧
      EqOn (fun t => (Z u t).2) (v u) (Icc a b) := by
    have hpu : ContinuousOn (p u) (Icc a b) := hp.comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨u.property, ht⟩)
    have hqu : ContinuousOn (q u) (Icc a b) := hq.comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨u.property, ht⟩)
    apply eqOn_Icc_of_linear_system (𝕜 := ℂ) ht₀ (a₁₁ := fun _ => 0)
      (a₁₂ := fun _ => 1) (a₂₁ := fun t => -q u t) (a₂₂ := fun t => -p u t)
      continuousOn_const continuousOn_const hqu.neg hpu.neg
    · intro t ht
      have hd := hZd u t
      rw [show clamp t = t from congrArg Subtype.val (projIcc_of_mem hab.le ht)] at hd
      have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
      have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
      constructor
      · simpa only [ContinuousLinearMap.coe_fst', Function.comp_def,
          SecondOrderSystem.coefficient_apply, zero_smul, one_smul, zero_add]
          using hfst.hasDerivWithinAt
      · have hs : HasDerivAt (fun r => (Z u r).2)
            (-p u t * (Z u t).2 - q u t * (Z u t).1) t := by
          simpa only [ContinuousLinearMap.coe_snd', Function.comp_def,
            SecondOrderSystem.coefficient_apply] using hsnd
        exact hs.hasDerivWithinAt.congr_deriv (by simp only [smul_eq_mul]; ring)
    · intro t ht
      constructor
      · simpa only [zero_smul, one_smul, zero_add] using (hode u u.property t ht).1
      · convert (hode u u.property t ht).2 using 1
        simp only [smul_eq_mul]
        ring
    · exact congrArg Prod.fst (hZ0 u)
    · exact congrArg Prod.snd (hZ0 u)
  have hwc : ContinuousOn (Function.uncurry w) (U ×ˢ Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun z : U ×ˢ Icc a b =>
        ((⟨z.1.1, z.2.1⟩ : U), z.1.2)) := by fun_prop
    refine ((hZc.comp hm).fst).congr ?_
    intro z
    exact (heq ⟨z.1.1, z.2.1⟩).1 z.2.2
  have hvc : ContinuousOn (Function.uncurry v) (U ×ˢ Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun z : U ×ˢ Icc a b =>
        ((⟨z.1.1, z.2.1⟩ : U), z.1.2)) := by fun_prop
    refine ((hZc.comp hm).snd).congr ?_
    intro z
    exact (heq ⟨z.1.1, z.2.1⟩).2 z.2.2
  exact ⟨hwc, hvc, (hp.neg.mul hvc).sub (hq.mul hwc)⟩

/-- Joint continuity of the parameter `dslope` at a fixed centre `u₀ ∈ I`: on a convex open `I`
and a time interval `[a, b]`, if `u ↦ f u t` has derivative `fp u t` and `fp` is jointly
continuous, then `(u, t) ↦ dslope (f · t) u₀ u` is jointly continuous on `I × [a, b]`. -/
theorem continuousOn_dslope_parametric_Icc {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) {a b : ℝ} {f fp : ℝ → ℝ → ℂ}
    (hd : ∀ u ∈ I, ∀ t ∈ Icc a b, HasDerivAt (fun u => f u t) (fp u t) u)
    (hfp : ContinuousOn (Function.uncurry fp) (I ×ˢ Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ => dslope (fun u => f u z.2) u₀ z.1)
      (I ×ˢ Icc a b) := by
  have hmap : Continuous (fun z : Icc a b × ℝ => (z.2, (z.1 : ℝ))) := by fun_prop
  have hfp' : ContinuousOn
      (Function.uncurry (fun t : Icc a b => fun u => fp u t)) (univ ×ˢ I) :=
    hfp.comp hmap.continuousOn (fun z hz => ⟨hz.2, z.1.property⟩)
  have h := continuousOn_dslope_parametric (f := fun t : Icc a b => fun u => f u t)
    hI hconv hu₀
    (fun t u hu => hd u hu t t.property) hfp'
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous (fun z : I ×ˢ Icc a b =>
      ((⟨z.1.2, z.2.2⟩ : Icc a b), z.1.1)) := by fun_prop
  exact h.comp_continuous hm (fun z => ⟨mem_univ _, z.2.1⟩)

/-- A function whose secants `(u - u₀)⁻¹ • (f u - f u₀)` near `u₀` agree with a function `g`
continuous at `u₀` has derivative `g u₀` at `u₀`. -/
theorem hasDerivAt_of_continuousAt_of_eq_slope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {I : Set ℝ} {u₀ : ℝ} {L : E} (hI : I ∈ 𝓝 u₀)
    (hg : ContinuousAt g u₀) (hg0 : g u₀ = L)
    (heq : ∀ u ∈ I, u ≠ u₀ → g u = (u - u₀)⁻¹ • (f u - f u₀)) :
    HasDerivAt f L u₀ := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hlim : Tendsto g (𝓝[≠] u₀) (𝓝 L) := hg0 ▸ hg.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with u hne hu
  exact heq u hu hne

/-- Local secant system for `differentiable_parametric_linear_ode`: near `u₀` the parameter
secants of `(w, v)` extend jointly continuously to `u = u₀`, where they solve the
parameter-differentiated equation with the parameter derivative of the data as initial value. -/
private theorem parametric_linear_ode_secant_solution {U : Set ℝ} (hU : IsOpen U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {p q pParam qParam w v : ℝ → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (hpp : ContinuousOn (Function.uncurry pParam) (U ×ˢ Icc a b))
    (hqp : ContinuousOn (Function.uncurry qParam) (U ×ˢ Icc a b))
    (hdp : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => p u t) (pParam u t) u)
    (hdq : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => q u t) (qParam u t) u)
    (h₀ : DifferentiableOn ℝ (fun u => w u t₀) U)
    (h₁ : DifferentiableOn ℝ (fun u => v u t₀) U)
    (hwc : ContinuousOn (Function.uncurry w) (U ×ˢ Icc a b))
    (hvc : ContinuousOn (Function.uncurry v) (U ×ˢ Icc a b))
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t)
    {u₀ : ℝ} (hu₀ : u₀ ∈ U) :
    ∃ I ∈ 𝓝 u₀, ∃ Z : ℝ → ℝ → ℂ × ℂ, ContinuousOn (Function.uncurry Z) (I ×ˢ Icc a b) ∧
      Z u₀ t₀ = (deriv (fun u => w u t₀) u₀, deriv (fun u => v u t₀) u₀) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (Z u₀)
        (SecondOrderSystem.coefficient (p u₀ s) (q u₀ s) (Z u₀ s) +
          (0, -pParam u₀ s * v u₀ s - qParam u₀ s * w u₀ s)) (Icc a b) s) ∧
      ∀ u ∈ I, u ≠ u₀ →
        EqOn (Z u) (fun s => (u - u₀)⁻¹ • ((w u s, v u s) - (w u₀ s, v u₀ s))) (Icc a b) := by
  let S : ℝ → ℝ → ℂ × ℂ := fun u t => (w u t, v u t)
  let M : ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun u t =>
    SecondOrderSystem.coefficient (p u t) (q u t)
  have hM : ContinuousOn (Function.uncurry M) (U ×ˢ Icc a b) := by
    have h := (SecondOrderSystem.continuous_coefficient (R := ℂ)).comp_continuousOn
      (hp.prodMk hq)
    simpa only [Function.comp_def, Function.uncurry_def, M] using h
  have hSd (u : ℝ) (hu : u ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (S u) (M u t (S u t)) (Icc a b) t := by
    simpa only [S, M, SecondOrderSystem.coefficient_apply] using
      (hode u hu t ht).1.prodMk (hode u hu t ht).2
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let I := ball u₀ R
  have hI : IsOpen I := isOpen_ball
  have huI : u₀ ∈ I := mem_ball_self hR
  have hIU : I ⊆ U := hRU
  let dp := fun u t => dslope (fun u => p u t) u₀ u
  let dq := fun u t => dslope (fun u => q u t) u₀ u
  let G : ℝ → ℝ → ℂ × ℂ := fun u t => (0, -dp u t * v u₀ t - dq u t * w u₀ t)
  have hdpc : ContinuousOn (Function.uncurry dp) (I ×ˢ Icc a b) :=
    continuousOn_dslope_parametric_Icc hI (convex_ball u₀ R) huI
      (fun u hu t ht => hdp u (hIU hu) t ht) (hpp.mono (prod_mono hIU Subset.rfl))
  have hdqc : ContinuousOn (Function.uncurry dq) (I ×ˢ Icc a b) :=
    continuousOn_dslope_parametric_Icc hI (convex_ball u₀ R) huI
      (fun u hu t ht => hdq u (hIU hu) t ht) (hqp.mono (prod_mono hIU Subset.rfl))
  have hw₀ : ContinuousOn (fun z : ℝ × ℝ => w u₀ z.2) (I ×ˢ Icc a b) :=
    hwc.comp (continuousOn_const.prodMk continuousOn_snd) (fun z hz => ⟨hu₀, hz.2⟩)
  have hv₀ : ContinuousOn (fun z : ℝ × ℝ => v u₀ z.2) (I ×ˢ Icc a b) :=
    hvc.comp (continuousOn_const.prodMk continuousOn_snd) (fun z hz => ⟨hu₀, hz.2⟩)
  have hGc : ContinuousOn (Function.uncurry G) (I ×ˢ Icc a b) :=
    continuousOn_const.prodMk ((hdpc.neg.mul hv₀).sub (hdqc.mul hw₀))
  have hwinit : ContinuousOn (dslope (fun u => w u t₀) u₀) I :=
    (continuousOn_dslope (hI.mem_nhds huI)).2
      ⟨h₀.continuousOn.mono hIU, (h₀ u₀ hu₀).differentiableAt (hU.mem_nhds hu₀)⟩
  have hvinit : ContinuousOn (dslope (fun u => v u t₀) u₀) I :=
    (continuousOn_dslope (hI.mem_nhds huI)).2
      ⟨h₁.continuousOn.mono hIU, (h₁ u₀ hu₀).differentiableAt (hU.mem_nhds hu₀)⟩
  obtain ⟨Z, hZ, hZ0, hZd⟩ := exists_continuousOn_parametric_affine_linear_ode
    (M := M) (F := G) ht₀ (hM.mono (prod_mono hIU Subset.rfl)) hGc
    (hwinit.prodMk hvinit)
  have hMt (u : ℝ) (hu : u ∈ U) : ContinuousOn (M u) (Icc a b) := by
    have hm : ContinuousOn (fun s : ℝ => (u, s)) (Icc a b) :=
      continuousOn_const.prodMk continuousOn_id
    have h := hM.comp hm (fun s hs => ⟨hu, hs⟩)
    simpa only [Function.comp_def, Function.uncurry_def] using h
  have hG0 (s : ℝ) (hs : s ∈ Icc a b) :
      G u₀ s = (0, -pParam u₀ s * v u₀ s - qParam u₀ s * w u₀ s) := by
    simp only [G, dp, dq, dslope_same, (hdp u₀ hu₀ s hs).deriv, (hdq u₀ hu₀ s hs).deriv]
  refine ⟨I, ball_mem_nhds u₀ hR, Z, hZ, ?_, fun s hs => ?_, fun u hu hne => ?_⟩
  · rw [hZ0 u₀ huI]
    simp only [dslope_same]
  · simpa only [hG0 s hs] using hZd u₀ huI s hs
  -- Actual parameter secants solve the same forced equation away from the center.
  have hdiff (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun s => (u - u₀)⁻¹ • (S u s - S u₀ s))
        (M u s ((u - u₀)⁻¹ • (S u s - S u₀ s)) + G u s) (Icc a b) s := by
    have hd := ((hSd u (hIU hu) s hs).sub (hSd u₀ hu₀ s hs)).const_smul
      ((u - u₀)⁻¹ : ℝ)
    convert hd using 1
    ext <;> simp only [M, G, dp, dq, S, SecondOrderSystem.coefficient_apply,
      dslope_of_ne _ hne, slope_def_module, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Complex.real_smul] <;> ring
  refine (hMt u (hIU hu)).eqOn_Icc_of_hasDerivWithinAt_clm_apply_add ht₀ (G u)
    (hZd u hu) hdiff ?_
  rw [hZ0 u hu]
  ext <;> simp only [dslope_of_ne _ hne, slope_def_module, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]

/-- The parameter derivative in `differentiable_parametric_linear_ode`: a jointly continuous
`Y` with `∂ᵤ (w, v) = Y` that solves the parameter-differentiated equation. -/
private theorem parametric_linear_ode_exists_paramDeriv {U : Set ℝ} (hU : IsOpen U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {p q pParam qParam w v : ℝ → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (hpp : ContinuousOn (Function.uncurry pParam) (U ×ˢ Icc a b))
    (hqp : ContinuousOn (Function.uncurry qParam) (U ×ˢ Icc a b))
    (hdp : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => p u t) (pParam u t) u)
    (hdq : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => q u t) (qParam u t) u)
    (h₀ : DifferentiableOn ℝ (fun u => w u t₀) U)
    (h₁ : DifferentiableOn ℝ (fun u => v u t₀) U)
    (h₀' : ContinuousOn (deriv (fun u => w u t₀)) U)
    (h₁' : ContinuousOn (deriv (fun u => v u t₀)) U)
    (hwc : ContinuousOn (Function.uncurry w) (U ×ˢ Icc a b))
    (hvc : ContinuousOn (Function.uncurry v) (U ×ˢ Icc a b))
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t) :
    ∃ Y : ℝ → ℝ → ℂ × ℂ, ContinuousOn (Function.uncurry Y) (U ×ˢ Icc a b) ∧
      (∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => w u t) (Y u t).1 u ∧
        HasDerivAt (fun u => v u t) (Y u t).2 u) ∧
      ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivWithinAt (Y u)
        (SecondOrderSystem.coefficient (p u t) (q u t) (Y u t) +
          (0, -pParam u t * v u t - qParam u t * w u t)) (Icc a b) t := by
  let M : ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun u t =>
    SecondOrderSystem.coefficient (p u t) (q u t)
  let F : ℝ → ℝ → ℂ × ℂ := fun u t => (0, -pParam u t * v u t - qParam u t * w u t)
  have hM : ContinuousOn (Function.uncurry M) (U ×ˢ Icc a b) := by
    have h := (SecondOrderSystem.continuous_coefficient (R := ℂ)).comp_continuousOn
      (hp.prodMk hq)
    simpa only [Function.comp_def, Function.uncurry_def, M] using h
  have hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b) :=
    continuousOn_const.prodMk ((hpp.neg.mul hvc).sub (hqp.mul hwc))
  have hinit : ContinuousOn (fun u =>
      (deriv (fun u => w u t₀) u, deriv (fun u => v u t₀) u)) U := h₀'.prodMk h₁'
  obtain ⟨Y, hY, hY0, hYd⟩ := exists_continuousOn_parametric_affine_linear_ode
    (M := M) (F := F) ht₀ hM hF hinit
  have hparam (u₀ : ℝ) (hu₀ : u₀ ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => (w u t, v u t)) (Y u₀ t) u₀ := by
    obtain ⟨I, hI, Z, hZ, hZ0, hZd, hZD⟩ := parametric_linear_ode_secant_solution hU ht₀ hp hq
      hpp hqp hdp hdq h₀ h₁ hwc hvc hode hu₀
    have hMt : ContinuousOn (M u₀) (Icc a b) := by
      have hm : ContinuousOn (fun s : ℝ => (u₀, s)) (Icc a b) :=
        continuousOn_const.prodMk continuousOn_id
      simpa only [Function.comp_def, Function.uncurry_def] using
        hM.comp hm (fun s hs => ⟨hu₀, hs⟩)
    have hZY : EqOn (Z u₀) (Y u₀) (Icc a b) := by
      refine hMt.eqOn_Icc_of_hasDerivWithinAt_clm_apply_add ht₀ (F u₀) hZd (hYd u₀ hu₀) ?_
      rw [hZ0, hY0 u₀ hu₀]
    -- Joint continuity of the propagated secants identifies their center limit.
    have hZt : ContinuousAt (fun u => Z u t) u₀ :=
      (hZ.comp (continuousOn_id.prodMk continuousOn_const)
        (fun u hu => ⟨hu, ht⟩)).continuousAt hI
    exact hasDerivAt_of_continuousAt_of_eq_slope hI hZt (hZY ht)
      (fun u hu hne => hZD u hu hne ht)
  refine ⟨Y, hY, fun u hu t ht => ⟨?_, ?_⟩, hYd⟩
  · simpa only [ContinuousLinearMap.coe_fst', Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u (hparam u hu t ht)
  · simpa only [ContinuousLinearMap.coe_snd', Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u (hparam u hu t ht)

/-- Continuously differentiable real parameter dependence, including the differentiated
inhomogeneous equation and continuity of all three parameter derivatives. The coefficients
need only be continuous in time. Olver, Chapter 5, Theorem 2.1, pp. 143–144. -/
theorem differentiable_parametric_linear_ode {U : Set ℝ} (hU : IsOpen U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hab : a < b)
    {p q pParam qParam w v : ℝ → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (hpp : ContinuousOn (Function.uncurry pParam) (U ×ˢ Icc a b))
    (hqp : ContinuousOn (Function.uncurry qParam) (U ×ˢ Icc a b))
    (hdp : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => p u t) (pParam u t) u)
    (hdq : ∀ u ∈ U, ∀ t ∈ Icc a b, HasDerivAt (fun u => q u t) (qParam u t) u)
    (h₀ : DifferentiableOn ℝ (fun u => w u t₀) U)
    (h₁ : DifferentiableOn ℝ (fun u => v u t₀) U)
    (h₀' : ContinuousOn (deriv (fun u => w u t₀)) U)
    (h₁' : ContinuousOn (deriv (fun u => v u t₀)) U)
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t) :
    (∀ t ∈ Icc a b, DifferentiableOn ℝ (fun u => w u t) U ∧
      DifferentiableOn ℝ (fun u => v u t) U ∧
      DifferentiableOn ℝ (fun u => -p u t * v u t - q u t * w u t) U) ∧
    ContinuousOn (fun ut => deriv (fun u => w u ut.2) ut.1) (U ×ˢ Icc a b) ∧
    ContinuousOn (fun ut => deriv (fun u => v u ut.2) ut.1) (U ×ˢ Icc a b) ∧
    ContinuousOn
      (fun ut => deriv (fun u => -p u ut.2 * v u ut.2 - q u ut.2 * w u ut.2) ut.1)
      (U ×ˢ Icc a b) ∧
    ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => deriv (fun u => w u t) u)
        (deriv (fun u => v u t) u) (Icc a b) t ∧
      HasDerivWithinAt (fun t => deriv (fun u => v u t) u)
        (-p u t * deriv (fun u => v u t) u - q u t * deriv (fun u => w u t) u -
          pParam u t * v u t - qParam u t * w u t) (Icc a b) t := by
  have hcont := ODE.continuousOn_parametric_linear_ode ht₀ hab hp hq
    h₀.continuousOn h₁.continuousOn hode
  obtain ⟨Y, hY, hwvd, hYd⟩ := parametric_linear_ode_exists_paramDeriv hU ht₀ hp hq hpp hqp
    hdp hdq h₀ h₁ h₀' h₁' hcont.1 hcont.2.1 hode
  have hwd (u : ℝ) (hu : u ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => w u t) (Y u t).1 u := (hwvd u hu t ht).1
  have hvd (u : ℝ) (hu : u ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => v u t) (Y u t).2 u := (hwvd u hu t ht).2
  have hrd (u : ℝ) (hu : u ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => -p u t * v u t - q u t * w u t)
        (-(pParam u t * v u t + p u t * (Y u t).2) -
          (qParam u t * w u t + q u t * (Y u t).1)) u := by
    convert ((hdp u hu t ht).neg.mul (hvd u hu t ht)).sub
      ((hdq u hu t ht).mul (hwd u hu t ht)) using 1
    simp only [Pi.neg_apply]
    ring
  refine ⟨fun t ht => ⟨fun u hu => (hwd u hu t ht).differentiableAt.differentiableWithinAt,
    fun u hu => (hvd u hu t ht).differentiableAt.differentiableWithinAt,
    fun u hu => (hrd u hu t ht).differentiableAt.differentiableWithinAt⟩, ?_, ?_, ?_, ?_⟩
  · exact hY.fst.congr fun z hz => (hwd z.1 hz.1 z.2 hz.2).deriv
  · exact hY.snd.congr fun z hz => (hvd z.1 hz.1 z.2 hz.2).deriv
  · exact (((hpp.mul hcont.2.1).add (hp.mul hY.snd)).neg.sub
      ((hqp.mul hcont.1).add (hq.mul hY.fst))).congr
        (fun z hz => (hrd z.1 hz.1 z.2 hz.2).deriv)
  · intro u hu t ht
    have hdw := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t
      (hYd u hu t ht)
    have hdv := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t
      (hYd u hu t ht)
    have hw' : HasDerivWithinAt (fun s => (Y u s).1) ((Y u t).2) (Icc a b) t := by
      simpa only [ContinuousLinearMap.coe_fst', Function.comp_def,
        ODE.SecondOrderSystem.coefficient_apply, Prod.fst_add, add_zero] using hdw
    have hv' : HasDerivWithinAt (fun s => (Y u s).2)
        (-p u t * (Y u t).2 - q u t * (Y u t).1 +
          (-pParam u t * v u t - qParam u t * w u t)) (Icc a b) t := by
      simpa only [ContinuousLinearMap.coe_snd', Function.comp_def,
        ODE.SecondOrderSystem.coefficient_apply, Prod.snd_add] using hdv
    constructor
    · rw [(hvd u hu t ht).deriv]
      exact hw'.congr_of_mem (fun s hs => (hwd u hu s hs).deriv) ht
    · rw [(hwd u hu t ht).deriv, (hvd u hu t ht).deriv]
      exact (hv'.congr_of_mem (fun s hs => (hvd u hu s hs).deriv) ht).congr_deriv (by ring)

/-- Lift of a family `f u t`, jointly continuous and holomorphic in `u` on a set containing the
closed disc of radius `R` about `u₀`, to a continuous curve in the bounded holomorphic algebra
that agrees with `z ↦ f (u₀ + z) t` on the closed disc for `t ∈ [a, b]`. -/
private theorem exists_continuous_boundedHolomorphicOnBallAlgebra_Icc {U : Set ℂ} {u₀ : ℂ}
    {R : ℝ} (hR : 0 < R) (hshift : ∀ z : ℂ, ‖z‖ ≤ R → u₀ + z ∈ U) {a b : ℝ} (hab : a ≤ b)
    {f : ℂ → ℝ → ℂ} (hfc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc a b))
    (hfd : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun u => f u t) U) :
    ∃ F : ℝ → boundedHolomorphicOnBallAlgebra R, Continuous F ∧
      ∀ t ∈ Icc a b, ∀ z, ‖z‖ ≤ R → (F t : ℂ →ᵇ ℂ) z = f (u₀ + z) t := by
  let clamp := fun t : ℝ => (projIcc a b hab t : ℝ)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  let g := fun t : ℝ => fun z : ℂ => f (u₀ + z) (clamp t)
  have hgc : ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall 0 R) := by
    have hm : Continuous (fun x : ℝ × ℂ => (u₀ + x.2, clamp x.1)) :=
      (continuous_const.add continuous_snd).prodMk (hclamp.comp continuous_fst)
    exact hfc.comp hm.continuousOn fun x hx =>
      ⟨hshift x.2 (mem_closedBall_zero_iff.mp hx.2), (projIcc a b hab x.1).property⟩
  have hgd (t : ℝ) : DifferentiableOn ℂ (g t) (ball 0 R) :=
    (hfd (clamp t) (projIcc a b hab t).property).comp
      ((differentiableOn_const u₀).add differentiableOn_id)
      (fun z hz => hshift z (mem_ball_zero_iff.mp hz).le)
  obtain ⟨F, hF, heq⟩ := exists_continuous_boundedHolomorphicOnBallAlgebra hR hgc hgd
  refine ⟨F, hF, fun t ht z hz => ?_⟩
  have he := heq t z hz
  dsimp only [g] at he
  rwa [show clamp t = t from congrArg Subtype.val (projIcc_of_mem hab ht)] at he

/-- An element of the bounded holomorphic algebra on the disc of radius `R > 0`, recentred at
`u₀`, is complex differentiable at `u₀`. -/
private theorem differentiableAt_boundedHolomorphicOnBallAlgebra_sub {R : ℝ} (hR : 0 < R)
    (F : boundedHolomorphicOnBallAlgebra R) (u₀ : ℂ) :
    DifferentiableAt ℂ (fun u => (F : ℂ →ᵇ ℂ) (u - u₀)) u₀ := by
  have hF : DifferentiableOn ℂ (F : ℂ →ᵇ ℂ) (ball 0 R) := F.property
  have hF0 : DifferentiableAt ℂ (F : ℂ →ᵇ ℂ) 0 :=
    hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hFshift : DifferentiableAt ℂ (F : ℂ →ᵇ ℂ) (u₀ - u₀) := by
    simpa only [sub_self] using hF0
  have hi : DifferentiableAt ℂ (fun u : ℂ => u - u₀) u₀ := by
    simpa only [id_eq] using (differentiableAt_id (𝕜 := ℂ) (x := u₀)).sub_const u₀
  exact hFshift.comp (f := fun u : ℂ => u - u₀) u₀ hi

/-- The holomorphic-algebra propagator of `differentiable_complex_parametric_linear_ode`
evaluates, at each point `z` of the closed disc, to the scalar solution with parameter
`u₀ + z`. -/
private theorem complex_parametric_linear_ode_eval_eqOn {U : Set ℂ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {u₀ : ℂ} {R : ℝ} (hshift : ∀ z : ℂ, ‖z‖ ≤ R → u₀ + z ∈ U)
    {p q w v : ℂ → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t)
    {P Q : ℝ → boundedHolomorphicOnBallAlgebra R}
    (hPeq : ∀ t ∈ Icc a b, ∀ z, ‖z‖ ≤ R → (P t : ℂ →ᵇ ℂ) z = p (u₀ + z) t)
    (hQeq : ∀ t ∈ Icc a b, ∀ z, ‖z‖ ≤ R → (Q t : ℂ →ᵇ ℂ) z = q (u₀ + z) t)
    {Z : ℝ → boundedHolomorphicOnBallAlgebra R × boundedHolomorphicOnBallAlgebra R}
    (hZd : ∀ t, HasDerivAt Z ((Z t).2, -P t * (Z t).2 - Q t * (Z t).1) t)
    (hW₀ : ∀ z, ‖z‖ ≤ R → ((Z t₀).1 : ℂ →ᵇ ℂ) z = w (u₀ + z) t₀)
    (hV₀ : ∀ z, ‖z‖ ≤ R → ((Z t₀).2 : ℂ →ᵇ ℂ) z = v (u₀ + z) t₀)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    EqOn (fun t => ((Z t).1 : ℂ →ᵇ ℂ) z) (w (u₀ + z)) (Icc a b) ∧
      EqOn (fun t => ((Z t).2 : ℂ →ᵇ ℂ) z) (v (u₀ + z)) (Icc a b) := by
  let H := boundedHolomorphicOnBallAlgebra R
  let L : H →L[ℝ] ℂ := ((evalCLM ℂ z).comp
    (boundedHolomorphicOnBallAlgebra R).toSubmodule.subtypeL).restrictScalars ℝ
  have hL (F : H) : L F = (F : ℂ →ᵇ ℂ) z := rfl
  have hLmul (F G : H) : L (F * G) = L F * L G := rfl
  have hLsub (F G : H) : L (F - G) = L F - L G := rfl
  have hLneg (F : H) : L (-F) = -L F := rfl
  have hproj (t : ℝ) :=
    ((ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hZd t))
  have hproj' (t : ℝ) :=
    ((ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hZd t))
  have hY (t : ℝ) : HasDerivAt (fun r => ((Z r).1 : ℂ →ᵇ ℂ) z)
      (((Z t).2 : ℂ →ᵇ ℂ) z) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hL] using
      L.hasFDerivAt.comp_hasDerivAt t (hproj t)
  have hV (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun r => ((Z r).2 : ℂ →ᵇ ℂ) z)
        (-p (u₀ + z) t * ((Z t).2 : ℂ →ᵇ ℂ) z -
          q (u₀ + z) t * ((Z t).1 : ℂ →ᵇ ℂ) z) t := by
    have hd : HasDerivAt (fun r => L ((Z r).2))
        (L (-P t * (Z t).2 - Q t * (Z t).1)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
        L.hasFDerivAt.comp_hasDerivAt t (hproj' t)
    have hdv : L (-P t * (Z t).2 - Q t * (Z t).1) =
        -p (u₀ + z) t * ((Z t).2 : ℂ →ᵇ ℂ) z -
          q (u₀ + z) t * ((Z t).1 : ℂ →ᵇ ℂ) z := by
      rw [hLsub, hLmul, hLmul, hLneg, hL (P t), hL (Q t), hPeq t ht z hz,
        hQeq t ht z hz, hL ((Z t).1), hL ((Z t).2)]
    simpa only [hL] using hd.congr_deriv hdv
  have hpc : ContinuousOn (p (u₀ + z)) (Icc a b) := hp.comp
    (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hshift z hz, ht⟩)
  have hqc : ContinuousOn (q (u₀ + z)) (Icc a b) := hq.comp
    (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hshift z hz, ht⟩)
  apply eqOn_Icc_of_linear_system (𝕜 := ℂ) ht₀ (a₁₁ := fun _ => 0)
    (a₁₂ := fun _ => 1) (a₂₁ := fun t => -q (u₀ + z) t)
    (a₂₂ := fun t => -p (u₀ + z) t)
    continuousOn_const continuousOn_const hqc.neg hpc.neg
  · intro t ht
    refine ⟨by simpa only [zero_smul, one_smul, zero_add] using (hY t).hasDerivWithinAt,
      (hV t ht).hasDerivWithinAt.congr_deriv ?_⟩
    simp only [smul_eq_mul]
    ring
  · intro t ht
    refine ⟨by simpa only [zero_smul, one_smul, zero_add] using
        (hode (u₀ + z) (hshift z hz) t ht).1,
      (hode (u₀ + z) (hshift z hz) t ht).2.congr_deriv ?_⟩
    simp only [smul_eq_mul]
    ring
  · exact hW₀ z hz
  · exact hV₀ z hz

/-- Holomorphic parameter dependence with a real independent variable and only
continuous time coefficients. Unlike an affine-parameter specialization, this allows
arbitrary jointly continuous holomorphic coefficient families and holomorphic initial
data. Olver, Chapter 5, Theorem 2.2, p. 144. -/
theorem differentiable_complex_parametric_linear_ode {U : Set ℂ} (hU : IsOpen U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hab : a < b)
    {p q w v : ℂ → ℝ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ Icc a b))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ Icc a b))
    (hpu : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun u => p u t) U)
    (hqu : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun u => q u t) U)
    (h₀ : DifferentiableOn ℂ (fun u => w u t₀) U)
    (h₁ : DifferentiableOn ℂ (fun u => v u t₀) U)
    (hode : ∀ u ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (w u) (v u t) (Icc a b) t ∧
      HasDerivWithinAt (v u) (-p u t * v u t - q u t * w u t) (Icc a b) t) :
    ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun u => w u t) U ∧
      DifferentiableOn ℂ (fun u => v u t) U ∧
      DifferentiableOn ℂ (fun u => -p u t * v u t - q u t * w u t) U := by
  suffices ∀ u₀ ∈ U, ∀ t ∈ Icc a b,
      DifferentiableAt ℂ (fun u => w u t) u₀ ∧
        DifferentiableAt ℂ (fun u => v u t) u₀ by
    intro t ht
    have hw : DifferentiableOn ℂ (fun u => w u t) U :=
      fun u hu => (this u hu t ht).1.differentiableWithinAt
    have hv : DifferentiableOn ℂ (fun u => v u t) U :=
      fun u hu => (this u hu t ht).2.differentiableWithinAt
    exact ⟨hw, hv, ((hpu t ht).neg.mul hv).sub ((hqu t ht).mul hw)⟩
  intro u₀ hu₀
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hu₀)
  have hshift (z : ℂ) (hz : ‖z‖ ≤ R) : u₀ + z ∈ U := by
    apply hsub
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hz
  have hlift (f : ℂ → ℝ → ℂ)
      (hfc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc a b))
      (hfd : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun u => f u t) U) :=
    exists_continuous_boundedHolomorphicOnBallAlgebra_Icc hR hshift hab.le hfc hfd
  -- Compact-disc lifting retains arbitrary holomorphic coefficient families.
  obtain ⟨P, hP, hPeq⟩ := hlift p hp hpu
  obtain ⟨Q, hQ, hQeq⟩ := hlift q hq hqu
  have hinit (f : ℂ → ℝ → ℂ) (hf : DifferentiableOn ℂ (fun u => f u t₀) U) :
      ∃ F : boundedHolomorphicOnBallAlgebra R,
        ∀ z, ‖z‖ ≤ R → (F : ℂ →ᵇ ℂ) z = f (u₀ + z) t₀ := by
    obtain ⟨F, -, heq⟩ := hlift (fun u _ => f u t₀)
      (hf.continuousOn.comp continuous_fst.continuousOn (fun x hx => hx.1)) (fun _ _ => hf)
    exact ⟨F t₀, heq t₀ ht₀⟩
  obtain ⟨W₀, hW₀⟩ := hinit w h₀
  obtain ⟨V₀, hV₀⟩ := hinit v h₁
  let H := boundedHolomorphicOnBallAlgebra R
  let M : ℝ → (H × H) →L[ℝ] (H × H) := fun t =>
    SecondOrderSystem.coefficient (P (t + t₀)) (Q (t + t₀))
  have hPQ : Continuous (fun t : ℝ => (P (t + t₀), Q (t + t₀))) :=
    (hP.comp (continuous_id.add_const t₀)).prodMk
      (hQ.comp (continuous_id.add_const t₀))
  have hM : Continuous M := by
    simpa only [M, Function.comp_def, Function.uncurry_def] using
      (SecondOrderSystem.continuous_coefficient (R := H)).comp hPQ
  -- TauCeti supplies the actual propagator in the holomorphic Banach algebra.
  let Z : ℝ → H × H := fun t => TauCeti.dysonSeriesLeft M (t - t₀) (W₀, V₀)
  have hZd (t : ℝ) : HasDerivAt Z
      ((Z t).2, -P t * (Z t).2 - Q t * (Z t).1) t := by
    have hs : HasDerivAt (fun r : ℝ => r - t₀) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const t₀
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM (W₀, V₀) (t - t₀)).scomp t hs
    simpa only [Function.comp_def, one_smul, sub_add_cancel, M, Z,
      SecondOrderSystem.coefficient_apply] using hd
  have hZ0 : Z t₀ = (W₀, V₀) := by simp only [Z, sub_self, TauCeti.dysonSeriesLeft_zero,
    one_apply_eq_self]
  have heq := complex_parametric_linear_ode_eval_eqOn ht₀ hshift hp hq hode hPeq hQeq hZd
    (fun z hz => by rw [hZ0]; exact hW₀ z hz) (fun z hz => by rw [hZ0]; exact hV₀ z hz)
  intro t ht
  have hdiff (F : H) := differentiableAt_boundedHolomorphicOnBallAlgebra_sub hR F u₀
  constructor
  · refine (hdiff (Z t).1).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds u₀ hR] with u hu
    have h := (heq (u - u₀) (by simpa only [dist_eq_norm] using (mem_ball.mp hu).le)).1 ht
    rw [show u₀ + (u - u₀) = u by ring] at h
    exact h.symm
  · refine (hdiff (Z t).2).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds u₀ hR] with u hu
    have h := (heq (u - u₀) (by simpa only [dist_eq_norm] using (mem_ball.mp hu).le)).2 ht
    rw [show u₀ + (u - u₀) = u by ring] at h
    exact h.symm

end ODE
