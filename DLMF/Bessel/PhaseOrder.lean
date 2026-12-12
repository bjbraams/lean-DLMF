/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.RealPhase
import DLMF.Bessel.OriginAsymptotics
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Order comparison of the continuous Hankel phase

For positive order the second-kind singularity fixes the limiting phase at
the origin. The Wronskian derivative then orders the phases by Nicholson's
integral. Continuity supplies the comparison at order zero.
-/

public noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology

namespace DLMF.Bessel

/-- Small-argument limit of J divided by negative Y at positive order. -/
private theorem tendsto_re_besselJ_div_neg_besselY {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ => (besselJ ν x).re / (-(besselY ν x).re))
      (𝓝[>] 0) (𝓝 0) := by
  let S (x : ℝ) := (x / 2) ^ ν
  let F (x : ℝ) := regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (-((x : ℂ) ^ 2 / 4))
  have hdiv : Tendsto (fun x : ℝ => x / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => x / 2) := by fun_prop
    simpa only [zero_div] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).tendsto.comp hdiv
    simpa only [Function.comp_def, S, Real.zero_rpow hν.ne'] using h
  have hF : Continuous F := by
    simpa only [F, Function.comp_def] using
      continuous_regularized0F1.comp
        (show Continuous (fun x : ℝ => ((ν : ℂ) + 1, -((x : ℂ) ^ 2 / 4))) by fun_prop)
  have hc : Tendsto (fun x : ℝ => (S x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hs
  have hJ : Tendsto (fun x : ℝ => besselJ ν x) (𝓝[>] 0) (𝓝 0) := by
    refine ((hc.mul ((hF.tendsto 0).mono_left nhdsWithin_le_nhds)).congr' ?_).trans
      (by rw [zero_mul])
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    dsimp only [F, S]
    rw [besselJ_eq_regularized, Complex.ofReal_cpow (by positivity), ofReal_div, ofReal_ofNat]
  have hJ0 := (continuous_re.tendsto (0 : ℂ)).comp hJ
  have hJ' : Tendsto (fun x : ℝ => S x * (besselJ ν x).re) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_re, mul_zero] using hs.mul hJ0
  have hY : Tendsto (fun x : ℝ => S x * (-(besselY ν x).re)) (𝓝[>] 0)
      (𝓝 (Real.Gamma ν / π)) := by
    have h := (continuous_re.tendsto _).comp (tendsto_cpow_mul_besselY hν)
    have hG : (-Gamma (ν : ℂ) / (π : ℂ)).re = -(Real.Gamma ν / π) := by
      rw [Gamma_ofReal, ← ofReal_neg, ← ofReal_div, ofReal_re, neg_div]
    rw [hG] at h
    have hh := h.neg
    rw [neg_neg] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    dsimp only [Function.comp_def, S]
    rw [← ofReal_ofNat, ← ofReal_div,
      ← Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity), re_ofReal_mul]
    ring
  have hG : Real.Gamma ν / π ≠ 0 := (div_pos (Real.Gamma_pos_of_pos hν) Real.pi_pos).ne'
  have h := hJ'.div hY hG
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hS : S x ≠ 0 := (Real.rpow_pos_of_pos (show 0 < x / 2 by positivity) _).ne'
  exact mul_div_mul_left _ _ hS

/-- Initial Hankel phase determined by the local branch bound. -/
private theorem tendsto_realHankelPhase_at_zero_of_pos {ν : ℝ} (hν : 0 < ν)
    (hNear : ∀ᶠ x in 𝓝[>] (0 : ℝ), realHankelPhase ν x ∈ Ioo (-(π / 2)) 0) :
    Tendsto (realHankelPhase ν) (𝓝[>] 0) (𝓝 (-(π / 2))) := by
  have hRatio := tendsto_re_besselJ_div_neg_besselY hν
  have hA := (Real.continuous_arctan.tendsto 0).comp hRatio
  have h := hA.sub_const (π / 2)
  rw [Real.arctan_zero, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [hNear, self_mem_nhdsWithin] with x hx hx0
  have hx' : 0 < x := hx0
  let θ := realHankelPhase ν x
  have hθ : Real.arctan (Real.tan (θ + π / 2)) = θ + π / 2 :=
    Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
  have hT : Real.tan (θ + π / 2) = (besselJ ν x).re / (-(besselY ν x).re) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    change Real.cos (realHankelPhase ν x) / -Real.sin (realHankelPhase ν x) = _
    rw [cos_realHankelPhase ν hx', sin_realHankelPhase ν hx', ← neg_div,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (hankelH1_ne_zero_ofReal ν hx'))]
  change Real.arctan ((besselJ ν x).re / -(besselY ν x).re) - π / 2 = θ
  rw [← hT, hθ]
  ring

/-- Strict order comparison of Hankel phases from the initial branch condition. -/
private theorem realHankelPhase_lt_of_pos_lt {ν μ x : ℝ} (hν : 0 < ν) (hνμ : ν < μ)
    (hx : 0 < x)
    (hNear : ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), realHankelPhase ρ t ∈ Ioo (-(π / 2)) 0) :
    realHankelPhase μ x < realHankelPhase ν x := by
  let D (t : ℝ) := realHankelPhase ν t - realHankelPhase μ t
  have hμ : 0 < μ := hν.trans hνμ
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt D (realHankelPhaseDeriv ν t - realHankelPhaseDeriv μ t) t :=
    (hasDerivAt_realHankelPhase ν ht).sub (hasDerivAt_realHankelPhase μ ht)
  have hM : StrictMonoOn D (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [isOpen_Ioi.interior_eq] at ht
      rw [(hd t ht).deriv]
      have ha : |ν| < |μ| := by rwa [abs_of_pos hν, abs_of_pos hμ]
      have h := realHankelPhaseDeriv_lt_of_abs_lt ha ht
      exact sub_pos.mpr h
  have hlim : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    simpa only [D, sub_self] using
      (tendsto_realHankelPhase_at_zero_of_pos hν (hNear ν hν)).sub
        (tendsto_realHankelPhase_at_zero_of_pos hμ (hNear μ hμ))
  have hhalf : 0 < x / 2 := half_pos hx
  have hpos : 0 ≤ D (x / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hhalf)] with t ht ht'
    exact hM.monotoneOn ht hhalf ht'.le
  exact sub_pos.mp (hpos.trans_lt (hM hhalf hx (half_lt_self hx)))

/-- The unwrapped phase is strictly decreasing with real order. The hypothesis gives
the principal branch at positive orders near the origin. -/
theorem realHankelPhase_lt_of_lt {ν μ x : ℝ} (hνμ : ν < μ) (hx : 0 < x)
    (hNear : ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), realHankelPhase ρ t ∈ Ioo (-(π / 2)) 0) :
    realHankelPhase μ x < realHankelPhase ν x := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exact realHankelPhase_lt_of_lt_nonpos hνμ hμ hx
  have hZero : realHankelPhase μ x < realHankelPhase 0 x := by
    have hhalf := half_pos hμ
    refine (realHankelPhase_lt_of_pos_lt hhalf (half_lt_self hμ) hx hNear).trans_le ?_
    have hC := (continuous_realHankelPhase_in_order hx).continuousAt (x := (0 : ℝ))
    apply ge_of_tendsto (hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hhalf)] with ρ hρ hρ'
    exact (realHankelPhase_lt_of_pos_lt hρ hρ' hx hNear).le
  rcases lt_trichotomy ν 0 with hν | hν | hν
  · exact hZero.trans (realHankelPhase_lt_of_lt_nonpos hν le_rfl hx)
  · simpa only [hν] using hZero
  · exact realHankelPhase_lt_of_pos_lt hν hνμ hx hNear

end DLMF.Bessel
