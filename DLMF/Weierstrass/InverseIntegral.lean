/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# The inverse Weierstrass integral

The integral of the given branch lifts the path through the Weierstrass
function. The local inverse and continuity of the square root identify
the branch on the whole path. A periodic continuous cutoff bounds the
Weierstrass function away from any fixed neighborhood of its lattice.
Consequently the lift of the escaping path tends to one lattice point.
-/

public noncomputable section

open Complex Filter MeasureTheory PeriodPair Set
open scoped Topology

namespace DLMF.Weierstrass

/-- The norm of ℘ diverges at every lattice pole. -/
private theorem tendsto_norm_weierstrassP_pole (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    Tendsto (fun u => ‖℘[L] u‖) (𝓝[≠] w) atTop := by
  rw [tendsto_norm_atTop_iff_cobounded]
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [L.order_weierstrassP _ hw]
  exact WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)

/-- Every finite point of the cubic has a nonlattice preimage. -/
private theorem exists_weierstrassP_deriv_eq (L : PeriodPair) {z s : ℂ}
    (hs : s ^ 2 = 4 * z ^ 3 - L.g₂ * z - L.g₃) :
    ∃ w ∉ L.lattice, ℘[L] w = z ∧ ℘'[L] w = s := by
  obtain ⟨w, hw, hP⟩ := L.exists_weierstrassP_eq z
  have hd := L.derivWeierstrassP_sq w hw
  rw [hP, ← hs] at hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
  · exact ⟨w, hw, hP, h⟩
  · refine ⟨-w, fun h' => hw (by simpa using neg_mem h'), ?_, ?_⟩
    · simpa only [weierstrassP_neg] using hP
    · rw [derivWeierstrassP_neg, h, neg_neg]

/-- For continuous data the lifting conditions define a closed set of times. -/
private theorem isClosed_weierstrass_path_lift (L : PeriodPair) {W γ s : ℝ → ℂ}
    (hW : Continuous W) (hγ : Continuous γ) (hs : ContinuousOn s (Ici 0)) :
    IsClosed {t : ℝ | 0 ≤ t ∧ W t ∉ L.lattice ∧ ℘[L] (W t) = γ t ∧ ℘'[L] (W t) = s t} := by
  let S := {t : ℝ | 0 ≤ t ∧ W t ∉ L.lattice ∧ ℘[L] (W t) = γ t ∧ ℘'[L] (W t) = s t}
  have hsub : S ⊆ Ici 0 := fun _ h => h.1
  change IsClosed S
  apply isClosed_of_closure_subset
  intro t ht
  have ht0 : t ∈ Ici (0 : ℝ) := closure_minimal hsub isClosed_Ici ht
  have : NeBot (𝓝[S] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hS : ∀ᶠ u in 𝓝[S] t, u ∈ S := self_mem_nhdsWithin
  have hWe : Tendsto W (𝓝[S] t) (𝓝 (W t)) := hW.continuousAt.continuousWithinAt.tendsto
  have hPe : ∀ᶠ u in 𝓝[S] t, ℘[L] (W u) = γ u := hS.mono fun _ h => h.2.2.1
  have hDe : ∀ᶠ u in 𝓝[S] t, ℘'[L] (W u) = s u := hS.mono fun _ h => h.2.2.2
  have hγt : Tendsto γ (𝓝[S] t) (𝓝 (γ t)) := hγ.continuousAt.continuousWithinAt.tendsto
  have hst : Tendsto s (𝓝[S] t) (𝓝 (s t)) := (hs t ht0).tendsto.mono_left (nhdsWithin_mono _ hsub)
  have hn : W t ∉ L.lattice := by
    intro hn
    have hW' : Tendsto W (𝓝[S] t) (𝓝[≠] (W t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hWe, ?_⟩
      exact hS.mono fun u hu => show W u ≠ W t from fun e => hu.2.1 (e.symm ▸ hn)
    have h := (tendsto_norm_weierstrassP_pole L hn).comp hW'
    have h' : Tendsto (fun u => ‖γ u‖) (𝓝[S] t) atTop :=
      h.congr' (hPe.mono fun _ he => congrArg norm he)
    exact not_tendsto_atTop_of_tendsto_nhds hγt.norm h'
  have hP := (L.analyticOnNhd_weierstrassP _ hn).continuousAt.tendsto.comp hWe
  have hD := (L.analyticOnNhd_derivWeierstrassP _ hn).continuousAt.tendsto.comp hWe
  exact ⟨ht0, hn, tendsto_nhds_unique (hP.congr' hPe) hγt,
    tendsto_nhds_unique (hD.congr' hDe) hst⟩

/-- Strict differentiability of ℘ away from the lattice. -/
private theorem hasStrictDerivAt_weierstrassP (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasStrictDerivAt ℘[L] (℘'[L] w) w := by
  simpa only [L.deriv_weierstrassP] using (L.analyticOnNhd_weierstrassP w hw).hasStrictDerivAt

/-- Local persistence of a lift at a regular point. -/
private theorem eventually_weierstrass_path_lift (L : PeriodPair) {W γ s : ℝ → ℂ} {t : ℝ}
    (ht : 0 < t) (hγ : Differentiable ℝ γ) (hs : ContinuousOn s (Ici 0))
    (hsq : ∀ u ≥ 0, s u ^ 2 = 4 * γ u ^ 3 - L.g₂ * γ u - L.g₃)
    (hD : ∀ u > 0, HasDerivAt W (deriv γ u / s u) u)
    (hw : W t ∉ L.lattice) (hP : ℘[L] (W t) = γ t) (hPD : ℘'[L] (W t) = s t)
    (hs0 : s t ≠ 0) :
    ∀ᶠ u in 𝓝 t, W u ∉ L.lattice ∧ ℘[L] (W u) = γ u ∧ ℘'[L] (W u) = s u := by
  let h := (hasStrictDerivAt_weierstrassP L hw).hasStrictFDerivAt_equiv (hPD ▸ hs0)
  let e := h.toOpenPartialHomeomorph _
  have hsource : W t ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have htarget : γ t ∈ e.target := hP ▸ h.image_mem_toOpenPartialHomeomorph_target
  have hep : (e : ℂ → ℂ) = ℘[L] := rfl
  let V : ℝ → ℂ := e.symm ∘ γ
  have heV : V t = W t := by
    change e.symm (γ t) = W t
    rw [← hP, ← hep, e.left_inv hsource]
  have hγt : ContinuousAt γ t := (hγ t).continuousAt
  have hV : ContinuousAt V t := (e.symm.continuousAt htarget).comp hγt
  have hVT : ∀ᶠ u in 𝓝 t, γ u ∈ e.target :=
    hγt.tendsto (e.open_target.mem_nhds htarget)
  have hVn : ∀ᶠ u in 𝓝 t, V u ∉ L.lattice := hV.tendsto
    (L.isClosed_lattice.isOpen_compl.mem_nhds (show V t ∉ L.lattice by rw [heV]; exact hw))
  have hsC : ContinuousAt s t := (hs t ht.le).continuousAt (Ici_mem_nhds ht)
  have hCD : ContinuousAt (fun u => ℘'[L] (V u)) t :=
    (L.analyticOnNhd_derivWeierstrassP _ (show V t ∉ L.lattice by rwa [heV])).continuousAt.comp hV
  have hsum : ∀ᶠ u in 𝓝 t, (℘'[L] (V u) + s u) ≠ 0 :=
    (hCD.add hsC).eventually_ne (by
      change ℘'[L] (V t) + s t ≠ 0
      rw [heV, hPD, ← two_mul]
      exact mul_ne_zero (by norm_num) hs0)
  have hev : ∀ᶠ u in 𝓝 t, 0 < u ∧ γ u ∈ e.target ∧ V u ∉ L.lattice ∧
      ℘[L] (V u) = γ u ∧ ℘'[L] (V u) = s u ∧ s u ≠ 0 := by
    filter_upwards [Ioi_mem_nhds ht, hVT, hVn, hsum, hsC.eventually_ne hs0]
      with u hu htu hnu hsu hsne
    have hp : ℘[L] (V u) = γ u := by rw [← hep]; exact e.right_inv htu
    have hd := L.derivWeierstrassP_sq (V u) hnu
    rw [hp, ← hsq u hu.le] at hd
    have hmul : (℘'[L] (V u) - s u) * (℘'[L] (V u) + s u) = 0 := by
      linear_combination hd
    exact ⟨hu, htu, hnu, hp, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsu), hsne⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hDerivV (u : ℝ) (hu : u ∈ Metric.ball t ε) : HasDerivAt V (deriv γ u / s u) u := by
    obtain ⟨_, htu, hnu, _, hdu, hsne⟩ := hball u hu
    have hInv := e.hasDerivAt_symm htu (hdu ▸ hsne)
      (by rw [hep]; exact (hasStrictDerivAt_weierstrassP L hnu).hasDerivAt)
    convert hInv.comp u ((hγ u).hasDerivAt) using 1
    rw [hdu, div_eq_mul_inv, mul_comm]
  have hDerivW (u : ℝ) (hu : u ∈ Metric.ball t ε) := hD u (hball u hu).1
  have heq : EqOn V W (Metric.ball t ε) := Metric.isOpen_ball.eqOn_of_deriv_eq
    (convex_ball _ _).isPreconnected
    (fun u hu => (hDerivV u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hDerivW u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hDerivV u hu).deriv.trans (hDerivW u hu).deriv.symm)
    (Metric.mem_ball_self hε) heV
  filter_upwards [Metric.ball_mem_nhds t hε] with u hu
  obtain ⟨_, _, hnu, hpu, hdu, _⟩ := hball u hu
  rw [← heq hu]
  exact ⟨hnu, hpu, hdu⟩

/-- Lattice translations preserve distance to the lattice. -/
private theorem infDist_lattice_add (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) (z : ℂ) :
    Metric.infDist (z + w) (L.lattice : Set ℂ) = Metric.infDist z L.lattice := by
  have he : (fun u : ℂ => u + w) '' (L.lattice : Set ℂ) = L.lattice := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact add_mem hu hw
    · intro hx
      exact ⟨x - w, sub_mem hx hw, sub_add_cancel _ _⟩
  have ht := Metric.infDist_image (t := (L.lattice : Set ℂ)) (x := z) (isometry_add_right w)
  rwa [he] at ht

/-- Divergence of the norm of ℘ forces approach to the lattice. -/
private theorem eventually_near_lattice_of_tendsto_norm_weierstrassP (L : PeriodPair)
    {W : ℝ → ℂ} (hW : Tendsto (fun t => ‖℘[L] (W t)‖) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∃ l ∈ L.lattice, dist (W t) l < ε := by
  let d (z : ℂ) := Metric.infDist z (L.lattice : Set ℂ)
  let F (z : ℂ) := max (d z - ε / 2) 0 * ‖℘[L] z‖
  have hd : Continuous d := Metric.continuous_infDist_pt _
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ L.lattice
    · have hsmall : d z < ε / 2 := by
        rw [show d z = 0 from Metric.infDist_zero_of_mem hz]
        positivity
      have hev : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hd.continuousAt.eventually_lt continuousAt_const hsmall] with y hy
        have hle : d y - ε / 2 ≤ 0 := by linarith
        simp only [F, max_eq_right hle, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hP := (L.analyticOnNhd_weierstrassP z hz).continuousAt.norm
      exact ((hd.continuousAt.sub continuousAt_const).max continuousAt_const).mul hP
  have hper (z w : ℂ) (hw : w ∈ L.lattice) : F (z + w) = F z := by
    unfold F d
    rw [infDist_lattice_add L hw, L.weierstrassP_add_coe z ⟨w, hw⟩]
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice F hF hper
  obtain ⟨C, hC⟩ := hcompact.isBounded.exists_norm_le
  filter_upwards [hW.eventually_gt_atTop (C / (ε / 2))] with t ht
  apply (Metric.infDist_lt_iff ⟨0, zero_mem _⟩).mp
  by_contra hn
  have hD : ε / 2 ≤ max (d (W t) - ε / 2) 0 := by
    have := le_of_not_gt hn
    exact (by linarith : ε / 2 ≤ d (W t) - ε / 2).trans (le_max_left _ _)
  have hc := hC (F (W t)) (show F (W t) ∈ range F from ⟨W t, rfl⟩)
  rw [Real.norm_of_nonneg (show 0 ≤ F (W t) by unfold F; positivity)] at hc
  have hb : ε / 2 * ‖℘[L] (W t)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans hc
  have hlt : C < ‖℘[L] (W t)‖ * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp ht
  linarith

/-- Distinct lattice points have uniform positive separation. -/
private theorem exists_lattice_separation (L : PeriodPair) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℂ, u ∈ L.lattice → v ∈ L.lattice → u ≠ v → ε ≤ dist u v := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_discrete ({0} : Set L.lattice)).mem_nhds (mem_singleton (0 : L.lattice)))
  refine ⟨ε, hε, fun u v hu hv hne => le_of_not_gt fun hlt => ?_⟩
  have hx : (⟨u - v, sub_mem hu hv⟩ : L.lattice) ∈ Metric.ball 0 ε := by
    change dist (u - v) (0 : ℂ) < ε
    simpa [dist_eq_norm] using hlt
  have hz : (⟨u - v, sub_mem hu hv⟩ : L.lattice) = 0 := hb hx
  exact hne (sub_eq_zero.mp (congrArg Subtype.val hz))

/-- A continuous curve approaching the lattice converges to one lattice point. -/
private theorem exists_tendsto_lattice_of_eventually_near (L : PeriodPair) {W : ℝ → ℂ}
    (hW : Continuous W) (hnear : ∀ ε > 0, ∀ᶠ t in atTop, ∃ l ∈ L.lattice, dist (W t) l < ε) :
    ∃ l ∈ L.lattice, Tendsto W atTop (𝓝 l) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_lattice_separation L
  let ρ := δ / 3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hnear ρ hρ)
  obtain ⟨l, hl, hTl⟩ := hT T le_rfl
  have hnever (t : ℝ) (ht : T ≤ t) : dist (W t) l ≠ ρ := by
    intro he
    obtain ⟨w, hw, htw⟩ := hT t ht
    by_cases hwl : w = l
    · rw [hwl, he] at htw
      exact (lt_irrefl _ htw)
    have h := hsep w l hw hl hwl
    have htri := dist_triangle w (W t) l
    rw [dist_comm w (W t), he] at htri
    unfold ρ at he htw htri
    linarith
  have hstay (t : ℝ) (ht : T ≤ t) : dist (W t) l < ρ := by
    by_contra hn
    have hcont : Continuous fun u => dist (W u) l := hW.dist continuous_const
    have huv := intermediate_value_Icc ht hcont.continuousOn
    obtain ⟨u, hu, he⟩ := huv ⟨hTl.le, le_of_not_gt hn⟩
    exact hnever u hu.1 he
  refine ⟨l, hl, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop T, hnear (min ε ρ) (lt_min hε hρ)]
    with t ht ⟨w, hw, htw⟩
  have hwl : w = l := by
    by_contra hn
    have h := hsep w l hw hl hn
    have htri := dist_triangle w (W t) l
    rw [dist_comm w (W t)] at htri
    have h₁ := htw.trans_le (min_le_right ε ρ)
    have h₂ := hstay t ht
    unfold ρ at h₁ h₂
    linarith
  rw [hwl] at htw
  exact htw.trans_le (min_le_left ε ρ)

/-- The inverse integral lifts a regular path on the cubic. -/
private theorem weierstrass_path_lift_eq (L : PeriodPair) {W γ s : ℝ → ℂ}
    (hW : Continuous W) (hγ : Differentiable ℝ γ) (hs : ContinuousOn s (Ici 0))
    (hsq : ∀ u ≥ 0, s u ^ 2 = 4 * γ u ^ 3 - L.g₂ * γ u - L.g₃)
    (hD : ∀ u > 0, HasDerivAt W (deriv γ u / s u) u) (hsne : ∀ u ≥ 0, s u ≠ 0)
    (hw : W 1 ∉ L.lattice) (hP : ℘[L] (W 1) = γ 1) (hPD : ℘'[L] (W 1) = s 1) :
    ∀ t ≥ 0, W t ∉ L.lattice ∧ ℘[L] (W t) = γ t ∧ ℘'[L] (W t) = s t := by
  let S := {t : ℝ | 0 ≤ t ∧ W t ∉ L.lattice ∧ ℘[L] (W t) = γ t ∧ ℘'[L] (W t) = s t}
  have hcl : IsClosed S := isClosed_weierstrass_path_lift L hW hγ.continuous hs
  have hU : IsOpen (Ioi (0 : ℝ) ∩ S) := by
    refine isOpen_iff_mem_nhds.mpr fun t ⟨ht, htS⟩ => ?_
    have he := eventually_weierstrass_path_lift L ht hγ hs hsq hD
      htS.2.1 htS.2.2.1 htS.2.2.2 (hsne _ ht.le)
    filter_upwards [Ioi_mem_nhds ht, he] with u hu heu
    exact ⟨hu, hu.le, heu⟩
  have h₁ : (1 : ℝ) ∈ Ioi (0 : ℝ) ∩ S := ⟨zero_lt_one, zero_le_one, hw, hP, hPD⟩
  have hsub : Ioi (0 : ℝ) ⊆ S := by
    intro t ht
    by_contra hn
    have hcover : Ioi (0 : ℝ) ⊆ (Ioi (0 : ℝ) ∩ S) ∪ Sᶜ := by
      intro u hu
      by_cases h : u ∈ S
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr h
    obtain ⟨u, _, hu, hnu⟩ := isPreconnected_Ioi (a := (0 : ℝ)) _ _ hU hcl.isOpen_compl hcover
      ⟨1, zero_lt_one, h₁⟩ ⟨t, ht, hn⟩
    exact hnu hu.2
  have hsub' : Ici (0 : ℝ) ⊆ S := by
    rw [← closure_Ioi]
    exact closure_minimal hsub hcl
  exact fun t ht => (hsub' ht).2

/-- Away from the three branch values the chosen square root cannot vanish. -/
private theorem regular_square_root_ne_zero (H : HalfPeriods) {u s : ℂ}
    (h₁ : u ≠ H.e 1) (h₂ : u ≠ H.e 2) (h₃ : u ≠ H.e 3)
    (hsq : s ^ 2 = 4 * u ^ 3 - H.g₂ * u - H.g₃) : s ≠ 0 := by
  rw [H.cubic_eq_mul] at hsq
  intro h
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      (sub_ne_zero.mpr h₁)) (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃)
  exact hn (by simpa [h] using hsq.symm)

/-- DLMF 23.6.36 (general lattice): let `z ≠ e₁, e₂, e₃`, let `γ : [0, ∞) → ℂ` be a `C¹` path
from `z` to `∞` avoiding `e₁, e₂, e₃`, and let `s` be a continuous determination along `γ` of
`√(4u³ - g₂u - g₃)`. Then `w = ∫_γ du/s(u)` converges and `℘(w) = z`. The value of `w` depends
on the path and the determination of the square root. -/
@[dlmf 23.6.E36]
theorem weierstrassP_inverse_integral (H : HalfPeriods) (γ : ℝ → ℂ) (s : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hγ0 : ∀ t, 0 ≤ t → ∀ j ∈ ({1, 2, 3} : Finset ℕ), γ t ≠ H.e j)
    (hγinf : Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop)
    (hs : ContinuousOn s (Set.Ici 0))
    (hs2 : ∀ t, 0 ≤ t → s t ^ 2 = 4 * γ t ^ 3 - H.g₂ * γ t - H.g₃) :
    ∃ w : ℂ, Filter.Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, deriv γ t / s t) Filter.atTop
        (nhds w) ∧ H.weierstrassP w = γ 0 := by
  let L := H.periodPair
  have hsne (t : ℝ) (ht : 0 ≤ t) : s t ≠ 0 := regular_square_root_ne_zero H
    (hγ0 t ht 1 (by simp)) (hγ0 t ht 2 (by simp)) (hγ0 t ht 3 (by simp)) (hs2 t ht)
  let A (t : ℝ) := deriv γ t / s (max 0 t)
  have hc : Continuous (fun t : ℝ => s (max 0 t)) :=
    hs.comp_continuous (continuous_const.max continuous_id) (fun u => le_max_left 0 u)
  have hA : Continuous A := hγ.continuous_deriv_one.div hc
    (fun t => hsne _ (le_max_left 0 t))
  obtain ⟨w, hw, hP, hD⟩ := exists_weierstrassP_deriv_eq L (hs2 1 zero_le_one)
  let W (t : ℝ) := w + (∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..1, A u
  have hDA (t : ℝ) : HasDerivAt W (A t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).const_add _).sub_const _
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun t => (hDA t).continuousAt
  have hW₁ : W 1 = w := by simp [W]
  have hDA' (t : ℝ) (ht : 0 < t) : HasDerivAt W (deriv γ t / s t) t := by
    simpa only [A, max_eq_right ht.le] using hDA t
  have hL := weierstrass_path_lift_eq L hW (hγ.differentiable (by decide)) hs hs2 hDA' hsne
    (hW₁.symm ▸ hw) (hW₁.symm ▸ hP) (hW₁.symm ▸ hD)
  have hUnbounded : Tendsto (fun t => ‖℘[L] (W t)‖) atTop atTop := by
    refine hγinf.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hL t ht).2.1]
  obtain ⟨l, hl, hlim⟩ := exists_tendsto_lattice_of_eventually_near L hW
    (fun _ hε => eventually_near_lattice_of_tendsto_norm_weierstrassP L hUnbounded hε)
  refine ⟨l - W 0, ?_, ?_⟩
  · refine (hlim.sub_const (W 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he : (∫ u in (0 : ℝ)..t, deriv γ u / s u) = ∫ u in (0 : ℝ)..t, A u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      change deriv γ u / s u = deriv γ u / s (max 0 u)
      rw [max_eq_right hu.1]
    simp only [W, intervalIntegral.integral_same, add_zero, he]
    ring
  · change ℘[L] (l - W 0) = γ 0
    rw [show l - W 0 = -W 0 + ((⟨l, hl⟩ : L.lattice) : ℂ) by
      change l - W 0 = -W 0 + l
      ring]
    rw [L.weierstrassP_add_coe, weierstrassP_neg, (hL 0 le_rfl).2.1]

end DLMF.Weierstrass
