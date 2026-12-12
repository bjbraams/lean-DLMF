/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.Pochhammer
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Boundary values of the principal generalized hypergeometric function

The two conventions agree off the cut. For `p = q + 1`, the ordinary function selects the upper
limit on `(1, ∞)` and conjugation gives the lower limit.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology Real ComplexConjugate

namespace DLMF.Hypergeometric

/-- Conjugation preserves regularity of the lower parameter multiset. -/
private theorem LowerParametersRegular.map_conj {b : Multiset ℂ} (hb : LowerParametersRegular b) :
    LowerParametersRegular (b.map (starRingEnd ℂ)) := by
  intro x hx n he
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  exact hb y hy n (by
    have H := congrArg (starRingEnd ℂ) he
    simpa using H)

/-- Conjugating parameters conjugates each generalized hypergeometric coefficient. -/
private theorem conj_generalizedHypergeometricCoeff (a b : Multiset ℂ) (n : ℕ) :
    conj (generalizedHypergeometricCoeff (a.map conj) (b.map conj) n) =
      generalizedHypergeometricCoeff a b n := by
  have H (s : Multiset ℂ) : conj (pochhammerProduct (s.map conj) n) = pochhammerProduct s n := by
    simp only [pochhammerProduct, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp [Function.comp_def, conj_pochhammer]
  simp only [generalizedHypergeometricCoeff, map_div₀, map_mul, H, map_natCast]

/-- The lower-side convention equals the principal function away from the cut when `p ≤ q + 1`. -/
theorem generalizedHypergeometricLower_eq_of_mem_cutPlane
    {a b : Multiset ℂ} (h : a.card ≤ b.card + 1) (hb : LowerParametersRegular b)
    {z : ℂ} (hz : z ∈ cutPlane) :
    generalizedHypergeometricLower a b z = generalizedHypergeometric a b z := by
  let G := generalizedHypergeometricLower a b
  let F := generalizedHypergeometric a b
  have hcount : (a.map conj).card ≤ (b.map conj).card + 1 := by simpa using h
  have hF : AnalyticOnNhd ℂ F cutPlane := analyticOnNhd_generalizedHypergeometric_cutPlane h
  have hG : AnalyticOnNhd ℂ G cutPlane := by
    intro w hw
    have hW : conj w ∈ cutPlane := by
      have hh := mem_cutPlane.mp hw
      rcases mem_slitPlane_iff.mp hh with hp | hi
      · apply mem_cutPlane.mpr
        exact mem_slitPlane_iff.mpr (Or.inl (by simpa [sub_re] using hp))
      · apply mem_cutPlane.mpr
        exact mem_slitPlane_iff.mpr (Or.inr (by simpa [sub_im] using hi))
    have hg := analyticOnNhd_generalizedHypergeometric_cutPlane hcount _ hW
    change AnalyticAt ℂ (conj ∘ generalizedHypergeometric (a.map conj) (b.map conj) ∘ conj) w
    simpa only [conj_conj] using hg.conj_conj
  have hNear : G =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1 := hasSum_generalizedHypergeometric_of_norm_lt_one h hb hnorm
    have h2 := Complex.hasSum_conj'.mpr (hasSum_generalizedHypergeometric_of_norm_lt_one hcount
      hb.map_conj (show ‖conj w‖ < 1 by simpa only [norm_conj] using hnorm))
    have H : HasSum (fun k : ℕ => generalizedHypergeometricCoeff a b k * w ^ k) (G w) :=
      h2.congr_fun (fun k => by simp only [map_mul, map_pow, conj_conj,
        conj_generalizedHypergeometricCoeff])
    exact H.unique h1
  exact hG.eqOn_of_preconnected_of_eventuallyEq hF isPreconnected_cutPlane
    zero_mem_cutPlane hNear hz

/-- For `p = q + 1`, the principal value on `(1, ∞)` is the upper boundary limit. -/
theorem tendsto_generalizedHypergeometric_upper_cut {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {x : ℝ} (hx : 1 < x) :
    Tendsto (generalizedHypergeometric a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (generalizedHypergeometric a b (x : ℂ))) := by
  classical
  have hF : Nonempty (PrincipalContinuation a b) := nonempty_principalContinuation a b h
  have hEq : generalizedHypergeometric a b =
      fun z => gammaProduct b * (Classical.choice hF).value z := by
    funext z
    simp only [generalizedHypergeometric, regularizedGeneralizedHypergeometric_def,
      h, dite_eq_left hF, ite_true]
  rw [hEq]
  exact ((Classical.choice hF).upper_boundary x hx).const_mul _

/-- For `p = q + 1`, the lower-side value on `(1, ∞)` is the lower boundary limit. -/
theorem tendsto_generalizedHypergeometricLower_lower_cut {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {x : ℝ} (hx : 1 < x) :
    Tendsto (generalizedHypergeometricLower a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (generalizedHypergeometricLower a b (x : ℂ))) := by
  have hConj : Tendsto (starRingEnd ℂ) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [conj_ofReal] using continuous_conj.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[{z : ℂ | z.im < 0}] (x : ℂ) ≤ 𝓝 (x : ℂ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_pos.mpr hz
  have hSpec := tendsto_generalizedHypergeometric_upper_cut
    (a := a.map conj) (b := b.map conj) (by simpa using h) hx
  have hEq : generalizedHypergeometricLower a b = (starRingEnd ℂ) ∘
      generalizedHypergeometric (a.map conj) (b.map conj) ∘ (starRingEnd ℂ) := by
    funext z
    rfl
  rw [hEq]
  simp only [Function.comp_apply, conj_ofReal]
  exact continuous_conj.continuousAt.tendsto.comp (hSpec.comp hConj)

end DLMF.Hypergeometric
