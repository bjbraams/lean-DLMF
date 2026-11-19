/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LinearGlobal

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Linear initial-value problems on an open interval

Continuous coefficients on any open order-connected real set give a solution throughout
that set with arbitrary interior initial data. Compact-interval solutions agree by
uniqueness on their common intervals, so their pointwise gluing has ordinary derivatives.
The resulting second-order solution is twice continuously differentiable.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ODE

variable {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedSpace 𝕜 E]

/-- A continuous linear system has a solution on an open bounded interval with data at any
interior point. -/
theorem exists_linear_system_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → 𝕜} (c₁₁ : ContinuousOn a₁₁ (Ioo a b))
    (c₁₂ : ContinuousOn a₁₂ (Ioo a b)) (c₂₁ : ContinuousOn a₂₁ (Ioo a b))
    (c₂₂ : ContinuousOn a₂₂ (Ioo a b)) (u₀ v₀ : E) :
    ∃ u v : ℝ → E, u t₀ = u₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo a b,
      HasDerivAt u (a₁₁ t • u t + a₁₂ t • v t) t ∧
      HasDerivAt v (a₂₁ t • u t + a₂₂ t • v t) t := by
  let l (x : Ioo a b) := (a + min t₀ (x : ℝ)) / 2
  let r (x : Ioo a b) := (b + max t₀ (x : ℝ)) / 2
  let J (x : Ioo a b) := Icc (l x) (r x)
  have hl (x : Ioo a b) : a < l x ∧ l x < min t₀ (x : ℝ) := by
    have h : a < min t₀ (x : ℝ) := lt_min ht₀.1 x.property.1
    dsimp only [l]
    constructor <;> linarith
  have hr (x : Ioo a b) : max t₀ (x : ℝ) < r x ∧ r x < b := by
    have h : max t₀ (x : ℝ) < b := max_lt ht₀.2 x.property.2
    dsimp only [r]
    constructor <;> linarith
  have hJ (x : Ioo a b) : J x ⊆ Ioo a b := fun y hy =>
    ⟨(hl x).1.trans_le hy.1, hy.2.trans_lt (hr x).2⟩
  have ht (x : Ioo a b) : t₀ ∈ J x :=
    ⟨((hl x).2.trans_le (min_le_left _ _)).le,
      ((le_max_left _ _).trans_lt (hr x).1).le⟩
  have hx (x : Ioo a b) : (x : ℝ) ∈ Ioo (l x) (r x) :=
    ⟨(hl x).2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt (hr x).1⟩
  choose U V hU hV hUV using fun x : Ioo a b =>
    exists_linear_system_Icc_of_mem (E := E) (ht x) (c₁₁.mono (hJ x))
      (c₁₂.mono (hJ x)) (c₂₁.mono (hJ x)) (c₂₂.mono (hJ x)) u₀ v₀
  have hcons (x y : Ioo a b) (hy : (y : ℝ) ∈ J x) :
      U y y = U x y ∧ V y y = V x y := by
    let K := Icc (min t₀ (y : ℝ)) (max t₀ (y : ℝ))
    have hkx : K ⊆ J x := uIcc_subset_Icc (ht x) hy
    have hky : K ⊆ J y := uIcc_subset_Icc (ht y) ⟨(hx y).1.le, (hx y).2.le⟩
    have hkin : K ⊆ Ioo a b := hkx.trans (hJ x)
    have hk₀ : t₀ ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
    have hky' : (y : ℝ) ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
    have H := eqOn_Icc_of_linear_system hk₀ (c₁₁.mono hkin) (c₁₂.mono hkin)
      (c₂₁.mono hkin) (c₂₂.mono hkin)
      (fun t ht => ⟨(hUV y t (hky ht)).1.mono hky, (hUV y t (hky ht)).2.mono hky⟩)
      (fun t ht => ⟨(hUV x t (hkx ht)).1.mono hkx, (hUV x t (hkx ht)).2.mono hkx⟩)
      (by rw [hU, hU]) (by rw [hV, hV])
    exact ⟨H.1 hky', H.2 hky'⟩
  let u (t : ℝ) := if h : t ∈ Ioo a b then U ⟨t, h⟩ t else 0
  let v (t : ℝ) := if h : t ∈ Ioo a b then V ⟨t, h⟩ t else 0
  have huv (x : Ioo a b) {t : ℝ} (ht : t ∈ J x) :
      u t = U x t ∧ v t = V x t := by
    have htin := hJ x ht
    simpa only [u, v, dite_eq_left htin] using hcons x ⟨t, htin⟩ ht
  refine ⟨u, v, ?_, ?_, fun t htin => ?_⟩
  · simpa only [u, dite_eq_left ht₀] using hU ⟨t₀, ht₀⟩
  · simpa only [v, dite_eq_left ht₀] using hV ⟨t₀, ht₀⟩
  let x : Ioo a b := ⟨t, htin⟩
  have hnhds : J x ∈ 𝓝 t := Icc_mem_nhds (hx x).1 (hx x).2
  have hmem : t ∈ J x := mem_of_mem_nhds hnhds
  have heu : u =ᶠ[𝓝 t] U x := eventually_of_mem hnhds fun s hs => (huv x hs).1
  have hev : v =ᶠ[𝓝 t] V x := eventually_of_mem hnhds fun s hs => (huv x hs).2
  rw [(huv x hmem).1, (huv x hmem).2]
  exact ⟨((hUV x t hmem).1.hasDerivAt hnhds).congr_of_eventuallyEq heu,
    ((hUV x t hmem).2.hasDerivAt hnhds).congr_of_eventuallyEq hev⟩

/-- A second-order linear equation with continuous coefficients has a solution throughout
an open bounded interval for arbitrary interior initial data. -/
theorem exists_linear_ode_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {p q : ℝ → 𝕜} (hp : ContinuousOn p (Ioo a b)) (hq : ContinuousOn q (Ioo a b))
    (y₀ y₁ : E) :
    ∃ f f' : ℝ → E, f t₀ = y₀ ∧ f' t₀ = y₁ ∧ ∀ t ∈ Ioo a b,
      HasDerivAt f (f' t) t ∧ HasDerivAt f' (p t • f' t + q t • f t) t := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_linear_system_Ioo (E := E) ht₀
    (a₁₁ := fun _ => (0 : 𝕜)) (a₁₂ := fun _ => (1 : 𝕜))
    continuousOn_const continuousOn_const hq hp y₀ y₁
  refine ⟨u, v, hu, hv, fun t ht => ⟨?_, ?_⟩⟩
  · simpa using (h t ht).1
  · simpa [add_comm] using (h t ht).2

/-- A continuous linear system has a solution on any open order-connected real set,
with its initial value prescribed at an interior point. -/
theorem exists_linear_system_ordConnected {D : Set ℝ} (hD : IsOpen D)
    (hconn : D.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → 𝕜} (c₁₁ : ContinuousOn a₁₁ D)
    (c₁₂ : ContinuousOn a₁₂ D) (c₂₁ : ContinuousOn a₂₁ D) (c₂₂ : ContinuousOn a₂₂ D)
    (u₀ v₀ : E) :
    ∃ u v : ℝ → E, u t₀ = u₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ D,
      HasDerivAt u (a₁₁ t • u t + a₁₂ t • v t) t ∧
      HasDerivAt v (a₂₁ t • u t + a₂₂ t • v t) t := by
  classical
  have hend (x : D) : ∃ l r : ℝ, l ∈ D ∧ r ∈ D ∧
      l < min t₀ (x : ℝ) ∧ max t₀ (x : ℝ) < r := by
    have hmin : min t₀ (x : ℝ) ∈ D := by
      rcases le_total t₀ (x : ℝ) with h | h
      · simpa only [min_eq_left h] using ht₀
      · simpa only [min_eq_right h] using x.property
    have hmax : max t₀ (x : ℝ) ∈ D := by
      rcases le_total t₀ (x : ℝ) with h | h
      · simpa only [max_eq_right h] using x.property
      · simpa only [max_eq_left h] using ht₀
    obtain ⟨a, b, hab, habD⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hmin)
    obtain ⟨c, d, hcd, hcdD⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hmax)
    refine ⟨(a + min t₀ (x : ℝ)) / 2, (max t₀ (x : ℝ) + d) / 2, ?_, ?_, ?_, ?_⟩
    · apply habD
      constructor <;> linarith [hab.1, hab.2]
    · apply hcdD
      constructor <;> linarith [hcd.1, hcd.2]
    · linarith [hab.1]
    · linarith [hcd.2]
  choose l r hlD hrD hl hr using hend
  let J (x : D) := Icc (l x) (r x)
  have hJ (x : D) : J x ⊆ D := hconn.out (hlD x) (hrD x)
  have ht (x : D) : t₀ ∈ J x :=
    ⟨((hl x).trans_le (min_le_left _ _)).le,
      ((le_max_left _ _).trans_lt (hr x)).le⟩
  have hx (x : D) : (x : ℝ) ∈ Ioo (l x) (r x) :=
    ⟨(hl x).trans_le (min_le_right _ _), (le_max_right _ _).trans_lt (hr x)⟩
  choose U V hU hV hUV using fun x : D =>
    exists_linear_system_Icc_of_mem (E := E) (ht x) (c₁₁.mono (hJ x))
      (c₁₂.mono (hJ x)) (c₂₁.mono (hJ x)) (c₂₂.mono (hJ x)) u₀ v₀
  have hcons (x y : D) (hy : (y : ℝ) ∈ J x) : U y y = U x y ∧ V y y = V x y := by
    let K := Icc (min t₀ (y : ℝ)) (max t₀ (y : ℝ))
    have hkx : K ⊆ J x := uIcc_subset_Icc (ht x) hy
    have hky : K ⊆ J y := uIcc_subset_Icc (ht y) ⟨(hx y).1.le, (hx y).2.le⟩
    have hkin : K ⊆ D := hkx.trans (hJ x)
    have hk₀ : t₀ ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
    have hky' : (y : ℝ) ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
    have H := eqOn_Icc_of_linear_system hk₀ (c₁₁.mono hkin) (c₁₂.mono hkin)
      (c₂₁.mono hkin) (c₂₂.mono hkin)
      (fun t ht => ⟨(hUV y t (hky ht)).1.mono hky, (hUV y t (hky ht)).2.mono hky⟩)
      (fun t ht => ⟨(hUV x t (hkx ht)).1.mono hkx, (hUV x t (hkx ht)).2.mono hkx⟩)
      (by rw [hU, hU]) (by rw [hV, hV])
    exact ⟨H.1 hky', H.2 hky'⟩
  let u (t : ℝ) := if h : t ∈ D then U ⟨t, h⟩ t else 0
  let v (t : ℝ) := if h : t ∈ D then V ⟨t, h⟩ t else 0
  have huv (x : D) {t : ℝ} (ht : t ∈ J x) : u t = U x t ∧ v t = V x t := by
    have htin := hJ x ht
    simpa only [u, v, dite_eq_left htin] using hcons x ⟨t, htin⟩ ht
  refine ⟨u, v, ?_, ?_, fun t htin => ?_⟩
  · simpa only [u, dite_eq_left ht₀] using hU ⟨t₀, ht₀⟩
  · simpa only [v, dite_eq_left ht₀] using hV ⟨t₀, ht₀⟩
  let x : D := ⟨t, htin⟩
  have hnhds : J x ∈ 𝓝 t := Icc_mem_nhds (hx x).1 (hx x).2
  have hmem : t ∈ J x := mem_of_mem_nhds hnhds
  have heu : u =ᶠ[𝓝 t] U x := eventually_of_mem hnhds fun s hs => (huv x hs).1
  have hev : v =ᶠ[𝓝 t] V x := eventually_of_mem hnhds fun s hs => (huv x hs).2
  rw [(huv x hmem).1, (huv x hmem).2]
  exact ⟨((hUV x t hmem).1.hasDerivAt hnhds).congr_of_eventuallyEq heu,
    ((hUV x t hmem).2.hasDerivAt hnhds).congr_of_eventuallyEq hev⟩

/-- Continuous homogeneous second-order equations have solutions with arbitrary initial
position and velocity throughout an open order-connected real set. -/
theorem exists_linear_ode_ordConnected {D : Set ℝ} (hD : IsOpen D)
    (hconn : D.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ D) {p q : ℝ → 𝕜}
    (hp : ContinuousOn p D) (hq : ContinuousOn q D) (y₀ y₁ : E) :
    ∃ f f' : ℝ → E, f t₀ = y₀ ∧ f' t₀ = y₁ ∧ ∀ t ∈ D,
      HasDerivAt f (f' t) t ∧ HasDerivAt f' (p t • f' t + q t • f t) t := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_linear_system_ordConnected (E := E) hD hconn ht₀
    (a₁₁ := fun _ => (0 : 𝕜)) (a₁₂ := fun _ => (1 : 𝕜))
    continuousOn_const continuousOn_const hq hp y₀ y₁
  refine ⟨u, v, hu, hv, fun t ht => ⟨?_, ?_⟩⟩
  · simpa only [zero_smul, one_smul, zero_add] using (h t ht).1
  · simpa only [add_comm] using (h t ht).2

/-- Continuous coefficients admit a twice continuously differentiable solution with arbitrary
initial position and velocity on any open order-connected real set. -/
theorem exists_contDiffOn_linear_ode_ordConnected
    {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E] {D : Set ℝ} (hD : IsOpen D)
    (hconn : D.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ D) {p q : ℝ → 𝕜}
    (hp : ContinuousOn p D) (hq : ContinuousOn q D) (y₀ y₁ : E) :
    ∃ f : ℝ → E, ContDiffOn ℝ 2 f D ∧ f t₀ = y₀ ∧ deriv f t₀ = y₁ ∧
      ∀ t ∈ D, iteratedDeriv 2 f t = p t • deriv f t + q t • f t := by
  obtain ⟨f, v, hf₀, hv₀, h⟩ := exists_linear_ode_ordConnected hD hconn ht₀ hp hq y₀ y₁
  have hfc : ContinuousOn f D := fun t ht => (h t ht).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn v D := fun t ht => (h t ht).2.continuousAt.continuousWithinAt
  have hcont : ContDiffOn ℝ 2 f D := contDiffOn_two_of_hasDerivAt_of_hasDerivAt hD
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
    ((hp.smul hvc).add (hq.smul hfc))
  refine ⟨f, hcont, hf₀, (h t₀ ht₀).1.deriv.trans hv₀, fun t ht => ?_⟩
  have he : deriv f =ᶠ[𝓝 t] v :=
    eventually_of_mem (hD.mem_nhds ht) fun s hs => (h s hs).1.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [he.deriv_eq, (h t ht).2.deriv, (h t ht).1.deriv]

end ODE
