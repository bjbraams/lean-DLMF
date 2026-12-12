/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG

import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for Meijer G integrals on a fixed contour

With fixed block lengths, the parameters vary in a finite product of complex
planes. Pole avoidance gives joint continuity of the integrand in the parameters
and the curve variable. Uniform integrable tail bounds and compactness of the
remaining parameter and curve intervals then give joint parameter continuity.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- The parameter coordinates for the fixed dimensions of a Meijer G kernel. -/
abbrev MeijerGParameters.Coordinates (P : MeijerGParameters) :=
  (Fin P.p → ℂ) × (Fin P.q → ℂ)

/-- Replace the entries of the two parameter lists, keeping their dimensions and Gamma blocks. -/
@[expose]
def withCoordinates (P : MeijerGParameters) (a : Fin P.p → ℂ) (b : Fin P.q → ℂ) :
    MeijerGParameters :=
  {P with a := List.ofFn a, b := List.ofFn b}

/-- Prefixes of lists supplied by finite coordinates retain the corresponding initial indices. -/
theorem take_ofFn_eq_castLE {p n : ℕ} (h : n ≤ p) (a : Fin p → ℂ) :
    (List.ofFn a).take n = List.ofFn (fun j => a (Fin.castLE h j)) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

/-- Index of a suffix entry in the original finite family. -/
private def suffixIndex {p n : ℕ} (h : n ≤ p) (j : Fin (p - n)) : Fin p :=
  ⟨n + j, by omega⟩

/-- Represent the dropped list by the suffix family. -/
private theorem drop_ofFn_eq_suffix {p n : ℕ} (h : n ≤ p) (a : Fin p → ℂ) :
    (List.ofFn a).drop n = List.ofFn (fun j => a (suffixIndex h j)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_drop, List.getElem_ofFn]
    rfl

/-- Replacing the list entries leaves all four counts unchanged. -/
theorem counts_withCoordinates (P : MeijerGParameters) (a : Fin P.p → ℂ) (b : Fin P.q → ℂ) :
    (withCoordinates P a b).p = P.p ∧ (withCoordinates P a b).q = P.q ∧
      (withCoordinates P a b).m = P.m ∧ (withCoordinates P a b).n = P.n := by
  constructor
  · change (List.ofFn a).length = P.p
    exact List.length_ofFn
  constructor
  · change (List.ofFn b).length = P.q
    exact List.length_ofFn
  · exact ⟨rfl, rfl⟩

/-- For a fixed contour kind, the convergence region uses only the block sizes. -/
theorem meijerGContourRegion_withCoordinates_iff (P : MeijerGParameters)
    (a : Fin P.p → ℂ) (b : Fin P.q → ℂ) (kind : MeijerContourKind) (w : ℂ) :
    MeijerGContourRegion (withCoordinates P a b) kind w ↔ MeijerGContourRegion P kind w := by
  obtain ⟨hp, hq, hm, hn⟩ := counts_withCoordinates P a b
  cases kind <;> simp only [MeijerGContourRegion, hp, hq, hm, hn]

/-- The integrand on the contour, expressed in the finite parameter coordinates. -/
@[expose]
def meijerGCoordinateIntegrand (P : MeijerGParameters) (L : MeijerGContour) (w : ℂ)
    (x : P.Coordinates) (t : ℝ) : ℂ :=
  deriv L.path t * meijerGKernelLog (withCoordinates P x.1 x.2) w (L.path t)

/-- Pole avoidance gives joint continuity at every point of the parameter and curve space
whose Gamma numerator arguments are regular. -/
theorem continuousAt_meijerGCoordinateIntegrand (P : MeijerGParameters) (hP : P.Valid)
    (L : MeijerGContour) (w : ℂ) (x : P.Coordinates × ℝ)
    (hx : L.AvoidsPoles (withCoordinates P x.1.1 x.1.2)) :
    ContinuousAt (fun y : P.Coordinates × ℝ => meijerGCoordinateIntegrand P L w y.1 y.2) x := by
  have ha (i : Fin P.p) : Continuous (fun y : P.Coordinates × ℝ => y.1.1 i) :=
    (continuous_apply i).comp continuous_fst.fst
  have hb (i : Fin P.q) : Continuous (fun y : P.Coordinates × ℝ => y.1.2 i) :=
    (continuous_apply i).comp continuous_fst.snd
  have hc : Continuous (fun y : P.Coordinates × ℝ => L.path y.2) :=
    L.smooth.continuous.comp continuous_snd
  have hd : Continuous (fun y : P.Coordinates × ℝ => deriv L.path y.2) :=
    (L.smooth.continuous_deriv le_rfl).comp continuous_snd
  have hB : ContinuousAt (fun y : P.Coordinates × ℝ =>
      ∏ j : Fin P.m, Gamma (y.1.2 (Fin.castLE hP.1 j) - L.path y.2)) x := by
    refine tendsto_finsetProd _ fun j _ => ?_
    have hj : x.1.2 (Fin.castLE hP.1 j) ∈ (List.ofFn x.1.2).take P.m := by
      rw [take_ofFn_eq_castLE hP.1, List.mem_ofFn']
      exact ⟨j, rfl⟩
    exact (continuousAt_Gamma _ fun k hk =>
      hx.1 _ hj k x.2 (by linear_combination -hk)).comp
      ((hb (Fin.castLE hP.1 j)).sub hc).continuousAt
  have hA : ContinuousAt (fun y : P.Coordinates × ℝ =>
      ∏ i : Fin P.n, Gamma (1 - y.1.1 (Fin.castLE hP.2.1 i) + L.path y.2)) x := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi : x.1.1 (Fin.castLE hP.2.1 i) ∈ (List.ofFn x.1.1).take P.n := by
      rw [take_ofFn_eq_castLE hP.2.1, List.mem_ofFn']
      exact ⟨i, rfl⟩
    exact (continuousAt_Gamma _ fun k hk =>
      hx.2 _ hi k x.2 (by linear_combination hk)).comp
      ((continuous_const.sub (ha (Fin.castLE hP.2.1 i))).add hc).continuousAt
  have hC : ContinuousAt (fun y : P.Coordinates × ℝ =>
      ∏ j : Fin (P.q - P.m), (Gamma (1 - y.1.2 (suffixIndex hP.1 j) + L.path y.2))⁻¹) x :=
    tendsto_finsetProd _ fun j _ => (differentiable_one_div_Gamma.continuous.comp
      ((continuous_const.sub (hb (suffixIndex hP.1 j))).add hc)).continuousAt
  have hD : ContinuousAt (fun y : P.Coordinates × ℝ =>
      ∏ i : Fin (P.p - P.n), (Gamma (y.1.1 (suffixIndex hP.2.1 i) - L.path y.2))⁻¹) x :=
    tendsto_finsetProd _ fun i _ => (differentiable_one_div_Gamma.continuous.comp
      ((ha (suffixIndex hP.2.1 i)).sub hc)).continuousAt
  have hE : ContinuousAt (fun y : P.Coordinates × ℝ => exp (L.path y.2 * w)) x :=
    ((hc.mul continuous_const).cexp).continuousAt
  convert hd.continuousAt.mul ((((hB.mul hA).mul hC).mul hD).mul hE) using 1
  funext y
  simp only [meijerGCoordinateIntegrand, meijerGKernelLog, withCoordinates,
    take_ofFn_eq_castLE hP.1, take_ofFn_eq_castLE hP.2.1,
    drop_ofFn_eq_suffix hP.1, drop_ofFn_eq_suffix hP.2.1, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, Pi.mul_apply]

/-- Closed coordinate balls for both parameter arrays. -/
@[expose]
def MeijerGParameters.coordinateNeighborhood (P : MeijerGParameters)
    (x : P.Coordinates) (ε : ℝ) : Set P.Coordinates :=
  Set.pi univ (fun i => Metric.closedBall (x.1 i) ε) ×ˢ
    Set.pi univ (fun j => Metric.closedBall (x.2 j) ε)

/-- The closed coordinate neighborhood has the indicated pointwise distances. -/
theorem MeijerGParameters.mem_coordinateNeighborhood {P : MeijerGParameters}
    {x y : P.Coordinates} {ε : ℝ} : y ∈ P.coordinateNeighborhood x ε ↔
      (∀ i, dist (y.1 i) (x.1 i) ≤ ε) ∧ (∀ j, dist (y.2 j) (x.2 j) ≤ ε) := by
  simp [MeijerGParameters.coordinateNeighborhood, mem_prod, Set.mem_pi, Metric.mem_closedBall]

/-- Closed coordinate neighborhoods are compact. -/
theorem MeijerGParameters.isCompact_coordinateNeighborhood (P : MeijerGParameters)
    (x : P.Coordinates) (ε : ℝ) : IsCompact (P.coordinateNeighborhood x ε) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- Coordinatewise continuity puts the varying parameters in every closed neighborhood
of positive radius about the limiting parameters. -/
theorem MeijerGParameters.eventually_mem_coordinateNeighborhood (P : MeijerGParameters)
    {X : Type*} [TopologicalSpace X] {ε : ℝ} (hε : 0 < ε)
    {x : X → P.Coordinates} {t₀ : X} (hx : ContinuousAt x t₀) :
    ∀ᶠ u in 𝓝 t₀, x u ∈ P.coordinateNeighborhood (x t₀) ε := by
  have hu : ∀ i, ∀ᶠ u in 𝓝 t₀, dist ((x u).1 i) ((x t₀).1 i) ≤ ε :=
    fun i => (continuous_apply i).continuousAt.comp hx.fst |>.eventually
      (Metric.closedBall_mem_nhds _ hε)
  have hv : ∀ j, ∀ᶠ u in 𝓝 t₀, dist ((x u).2 j) ((x t₀).2 j) ≤ ε :=
    fun j => (continuous_apply j).continuousAt.comp hx.snd |>.eventually
      (Metric.closedBall_mem_nhds _ hε)
  filter_upwards [eventually_all.mpr hu, eventually_all.mpr hv] with u hu' hv'
  exact MeijerGParameters.mem_coordinateNeighborhood.mpr ⟨hu', hv'⟩

/-- A common integrable majorant on a closed coordinate neighborhood follows from
uniform bounds on the two tails and compactness on the remaining parameter interval. -/
theorem exists_integrable_bound_meijerGCoordinateIntegrand (P : MeijerGParameters) (hP : P.Valid)
    (L : MeijerGContour) (w : ℂ) {ε : ℝ} {x : P.Coordinates}
    (hL : ∀ c ∈ P.coordinateNeighborhood x ε, L.Admissible (withCoordinates P c.1 c.2))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hp : ∀ᶠ t : ℝ in atTop, ∀ c ∈ P.coordinateNeighborhood x ε,
      ‖meijerGCoordinateIntegrand P L w c t‖ ≤ g₁ t)
    (hm : ∀ᶠ t : ℝ in atBot, ∀ c ∈ P.coordinateNeighborhood x ε,
      ‖meijerGCoordinateIntegrand P L w c t‖ ≤ g₂ t) :
    ∃ H : ℝ → ℝ, Integrable H ∧ ∀ c ∈ P.coordinateNeighborhood x ε, ∀ t : ℝ,
      ‖meijerGCoordinateIntegrand P L w c t‖ ≤ H t := by
  let K := P.coordinateNeighborhood x ε
  have hK : IsCompact K := P.isCompact_coordinateNeighborhood x ε
  obtain ⟨a, ha⟩ := eventually_atBot.mp hm
  obtain ⟨b, hb⟩ := eventually_atTop.mp hp
  let S := Icc a b
  have hc : ContinuousOn (fun y : P.Coordinates × ℝ =>
      meijerGCoordinateIntegrand P L w y.1 y.2) (K ×ˢ S) :=
    fun y hy => (continuousAt_meijerGCoordinateIntegrand P hP L w y
      (hL _ hy.1).2.2.1).continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let H (t : ℝ) := |g₁ t| + |g₂ t| + S.indicator (fun _ => max 0 B) t
  have hS : MeasurableSet S := measurableSet_Icc
  have hH : Integrable H := (hg₁.abs.add hg₂.abs).add
    ((integrable_indicator_iff hS).mpr (integrableOn_const measure_Icc_lt_top.ne))
  refine ⟨H, hH, fun c hu t => ?_⟩
  have h0 : 0 ≤ S.indicator (fun _ => max 0 B) t := by
    by_cases ht : t ∈ S <;> simp [ht]
  by_cases hta : t ≤ a
  · have h := (ha t hta _ hu).trans (le_abs_self (g₂ t))
    dsimp only [H]
    linarith [abs_nonneg (g₁ t)]
  by_cases htb : b ≤ t
  · have h := (hb t htb _ hu).trans (le_abs_self (g₁ t))
    dsimp only [H]
    linarith [abs_nonneg (g₂ t)]
  have ht : t ∈ S := ⟨(lt_of_not_ge hta).le, (lt_of_not_ge htb).le⟩
  have h := (hB (c, t) ⟨hu, ht⟩).trans (le_max_right 0 B)
  dsimp only [H]
  rw [indicator_of_mem ht]
  linarith [abs_nonneg (g₁ t), abs_nonneg (g₂ t)]

/-- A fixed admissible contour integral is continuous under parameter perturbations
with uniform integrable majorants on both tails. -/
theorem tendsto_integral_meijerGCoordinateIntegrand (P : MeijerGParameters) (hP : P.Valid)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (L : MeijerGContour) (w : ℂ) {ε : ℝ} (hε : 0 < ε) {x : X → P.Coordinates} {t₀ : X}
    (hx : ContinuousAt x t₀)
    (hL : ∀ c ∈ P.coordinateNeighborhood (x t₀) ε, L.Admissible (withCoordinates P c.1 c.2))
    (hw : MeijerGContourRegion P L.kind w) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hp : ∀ᶠ t : ℝ in atTop, ∀ c ∈ P.coordinateNeighborhood (x t₀) ε,
      ‖meijerGCoordinateIntegrand P L w c t‖ ≤ g₁ t)
    (hm : ∀ᶠ t : ℝ in atBot, ∀ c ∈ P.coordinateNeighborhood (x t₀) ε,
      ‖meijerGCoordinateIntegrand P L w c t‖ ≤ g₂ t) :
    Tendsto (fun u : X => ∫ t : ℝ, meijerGCoordinateIntegrand P L w (x u) t)
      (𝓝 t₀) (𝓝 (∫ t : ℝ, meijerGCoordinateIntegrand P L w (x t₀) t)) := by
  let K := P.coordinateNeighborhood (x t₀) ε
  have hx₀ : x t₀ ∈ K := MeijerGParameters.mem_coordinateNeighborhood.mpr
    ⟨fun _ => by simpa only [dist_self] using hε.le, fun _ => by simpa only [dist_self] using hε.le⟩
  have hX := P.eventually_mem_coordinateNeighborhood hε hx
  obtain ⟨H, hH, hBound⟩ := exists_integrable_bound_meijerGCoordinateIntegrand P hP L w hL
    hg₁ hg₂ hp hm
  refine tendsto_integral_filter_of_dominated_convergence H (hX.mono fun u hu => ?_)
    (hX.mono fun u hu => Eventually.of_forall (hBound (x u) hu)) hH
    (Eventually.of_forall fun t => ?_)
  · exact (integrable_meijerG_contour (hL _ hu)
      ((meijerGContourRegion_withCoordinates_iff P _ _ L.kind w).mpr hw)).aestronglyMeasurable
  · exact ContinuousAt.comp (f := fun u : X => (x u, t))
      (continuousAt_meijerGCoordinateIntegrand P hP L w (x t₀, t) (hL _ hx₀).2.2.1)
      (hx.prodMk continuousAt_const)

end DLMF.Hypergeometric
