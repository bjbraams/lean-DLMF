/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
import DLMF.Hypergeometric.ParameterHolomorphy
public import DLMF.Core.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Legendre.Associated.ConjugationAndValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import DLMF.Core.SectorLimits
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Degree dependence and the principal large-argument normalization

The Hobson normalization retains its degree poles. The full expansion allows
vanishing initial reciprocal-Gamma coefficients; the leading-term equivalent
requires the displayed coefficient to be nonzero. Degree analyticity uses the entire Olver
normalization and Tau Ceti’s Gamma analyticity API. Mathlib supplies Gamma meromorphy and
the simple residue at zero. The exterior Gauss series and Mathlib’s analytic Taylor remainder
give every term of the uniform infinity expansion. Source: Kristensson,
*Second Order Differential Equations*, Chapter 6, (6.1)–(6.4), pp. 107–108.
-/

public noncomputable section

open Complex Filter Asymptotics DLMF.Core DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Legendre

/-- For each principal-cut argument, the first-kind Legendre function is entire
in its degree. Kristensson, Chapter 6, (6.1)–(6.3), pp. 107–108. -/
theorem differentiable_legendreP_degree {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    Differentiable ℂ (fun ν : ℂ => legendreP ν z) := by
  exact differentiable_regularizedGaussHypergeometric_comp
    (by fun_prop) (by fun_prop) (by fun_prop) (mem_cutPlane_of_one_add hz)

/-- Hobson's large-argument expansion `Q_ν(z) ∼ √π Γ(ν+1)/2^{ν+1} ∑ₙ ((ν+2)/2)ₙ ((ν+1)/2)ₙ /
(n! Γ(ν+3/2+n)) z^{-ν-1-2n}` as `z → ∞` in the sector `|ph z| ≤ π - δ`, for every complex `ν`
and every real `δ`. At a degree pole `ν ∈ {-1, -2, …}` the coefficients use Lean's value
`Γ(ν+1) = 0`, and a vanishing reciprocal Gamma factor gives a zero coefficient. Stronger than
the source form `hasAsymptoticExpansion_associatedQ_zero_order`, which assumes
`ν ∉ {-1, -2, …}` and `0 < δ < π` (Kristensson, Chapter 6, (6.4), p. 108). -/
theorem hasAsymptoticExpansion_associatedQ_zero_order' (ν : ℂ) {δ : ℝ} :
    HasAsymptoticExpansion (sector (Real.pi - δ))
      (fun n z => z ^ (-ν - 1 - 2 * n))
      (fun n => (Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) /
        (2 : ℂ) ^ (ν + 1) * pochhammer ((ν + 2) / 2) n * pochhammer ((ν + 1) / 2) n /
          (n.factorial * Gamma (ν + 3 / 2 + n)))
      (associatedQ ν 0) := by
  let A := (ν + 2) / 2
  let B := (ν + 1) / 2
  let C := ν + 3 / 2
  let K := (Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) / (2 : ℂ) ^ (ν + 1)
  have hp := (regularizedGaussHGFunSeries A B C).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num : (0 : ENNReal) < 1)
      (radius_regularizedGaussHGFunSeries_ge_one A B C))
  have ht := hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hp.hasFPowerSeriesAt
  have hw : Tendsto (fun z : ℂ => 1 / z ^ 2) (sector (Real.pi - δ)) (𝓝 0) := by
    simpa using (tendsto_inv_sector (Real.pi - δ)).pow 2
  have ha := ht.comp_tendsto hw
  have hbase : HasAsymptoticExpansion (sector (Real.pi - δ))
      (fun n z => (1 / z ^ 2) ^ n)
      (fun n => pochhammer A n * pochhammer B n / (n.factorial * Gamma (C + n)))
      (fun z => regularizedGaussHGFun A B C (1 / z ^ 2)) := by
    convert ha using 1
    simp [HasAsymptoticPowerSeries, sub_zero, PowerSeries.coeff_mk,
        coeff_regularizedGaussHGFunSeries, pochhammer, regularizedGaussHGFun]
  have hmul := (hbase.const_smul K).smul_left (fun z : ℂ => z ^ (-ν - 1))
  have hz : ∀ᶠ z in sector (Real.pi - δ), z ≠ 0 := by
    simp only [sector, eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h.1
  have hscale (n : ℕ) : (fun z : ℂ => z ^ (-ν - 1) * (1 / z ^ 2) ^ n) =ᶠ[
      sector (Real.pi - δ)] fun z => z ^ (-ν - 1 - 2 * n) := by
    filter_upwards [hz] with z hz
    rw [show -ν - 1 - 2 * (n : ℂ) = (-ν - 1) + -(2 * n) by ring,
      Complex.cpow_add _ _ hz, Complex.cpow_neg,
      show (2 : ℂ) * n = ((2 * n : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast, pow_mul, one_div, inv_pow]
  have heq : (fun z : ℂ => z ^ (-ν - 1) •
      (K • regularizedGaussHGFun A B C (1 / z ^ 2))) =ᶠ[sector (Real.pi - δ)]
      associatedQ ν 0 := by
    have hsmall := hw.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hsmall] with z hs
    have hs' : ‖1 / z ^ 2‖ < 1 := by simpa using hs
    rw [associatedQ, olverQ, legendreBranchPower,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hs']
    dsimp only [A, B, C, K]
    simp only [zero_mul, zero_div, Complex.exp_zero, mul_one, one_mul, add_zero, smul_eq_mul]
    rw [show -ν - 1 = -(ν + 1) by ring, Complex.cpow_neg]
    ring
  convert (hmul.congr_scale hscale).congr' heq using 1
  funext n
  simp only [Pi.smul_apply, smul_eq_mul]
  dsimp only [A, B, C, K]
  ring

/-- Hobson's large-argument expansion of `Q_ν(z)` in the sector `|ph z| ≤ π - δ`, for
`ν ∉ {-1, -2, …}` and `0 < δ < π` (Kristensson, Chapter 6, (6.4), p. 108). A coefficient may
vanish through a zero of the reciprocal Gamma factor. -/
theorem hasAsymptoticExpansion_associatedQ_zero_order (ν : ℂ)
    (_hν : LegendreQRegular ν 0) {δ : ℝ} (_hδ : 0 < δ) (_hδπ : δ < Real.pi) :
    HasAsymptoticExpansion (sector (Real.pi - δ))
      (fun n z => z ^ (-ν - 1 - 2 * n))
      (fun n => (Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) /
        (2 : ℂ) ^ (ν + 1) * pochhammer ((ν + 2) / 2) n * pochhammer ((ν + 1) / 2) n /
          (n.factorial * Gamma (ν + 3 / 2 + n)))
      (associatedQ ν 0) :=
  hasAsymptoticExpansion_associatedQ_zero_order' ν

/-- `Q_ν(z) ∼ √π Γ(ν+1)/(2^{ν+1} Γ(ν+3/2)) z^{-ν-1}` as `z → ∞` in the sector
`|ph z| ≤ π - δ`, for `ν ∉ {-1, -2, …}`, `ν + 3/2 ∉ {0, -1, …}` and every real `δ`. Stronger
than `associatedQ_zero_order_isEquivalent`, which assumes `0 < δ < π`. -/
theorem associatedQ_zero_order_isEquivalent' (ν : ℂ) (hν : LegendreQRegular ν 0)
    (hlower : ∀ n : ℕ, ν + 3 / 2 ≠ -(n : ℂ))
    {δ : ℝ} :
    associatedQ ν 0 ~[sector (Real.pi - δ)] fun z : ℂ =>
      (Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) /
        ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2)) * z ^ (-ν - 1) := by
  have hG : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero fun n he => hν n (by
    simp only [add_zero]
    linear_combination he)
  have hC : Gamma (ν + 3 / 2) ≠ 0 := Gamma_ne_zero hlower
  have htwo : (2 : ℂ) ^ (ν + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hw : Tendsto (fun z : ℂ => 1 / z ^ 2) (sector (Real.pi - δ)) (𝓝 0) := by
    simpa using (tendsto_inv_sector (Real.pi - δ)).pow 2
  have hF := ((analyticAt_regularizedGaussHypergeometric ((ν + 2) / 2) ((ν + 1) / 2)
    (ν + 3 / 2) zero_mem_cutPlane).continuousAt.tendsto.comp hw).const_mul
      (Gamma (ν + 3 / 2))
  rw [regularizedGaussHypergeometric_zero, mul_inv_cancel₀ hC] at hF
  apply isEquivalent_of_tendsto_one
  apply hF.congr'
  have hz : ∀ᶠ z in sector (Real.pi - δ), z ≠ 0 := by
    simp only [sector, eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h.1
  filter_upwards [hz] with z hz
  have hpow : z ^ (ν + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  simp only [Pi.div_apply, associatedQ, olverQ, legendreBranchPower, zero_mul, zero_div,
    Complex.exp_zero, mul_one, one_mul, add_zero, Function.comp_apply]
  rw [show -ν - 1 = -(ν + 1) by ring, Complex.cpow_neg]
  field_simp [hG, hC, htwo, hsqrt, hpow]

/-- `Q_ν(z) ∼ √π Γ(ν+1)/(2^{ν+1} Γ(ν+3/2)) z^{-ν-1}` as `z → ∞` in the sector
`|ph z| ≤ π - δ`, for `ν ∉ {-1, -2, …}`, `ν + 3/2 ∉ {0, -1, …}` and `0 < δ < π` (Kristensson,
Chapter 6, (6.4), p. 108). Where the leading coefficient vanishes, use the full expansion. -/
theorem associatedQ_zero_order_isEquivalent (ν : ℂ) (hν : LegendreQRegular ν 0)
    (hlower : ∀ n : ℕ, ν + 3 / 2 ≠ -(n : ℂ))
    {δ : ℝ} (_hδ : 0 < δ) (_hδπ : δ < Real.pi) :
    associatedQ ν 0 ~[sector (Real.pi - δ)] fun z : ℂ =>
      (Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) /
        ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2)) * z ^ (-ν - 1) :=
  associatedQ_zero_order_isEquivalent' ν hν hlower

/-- The Hobson function is analytic in degree away from its classical degree
poles. Kristensson, Chapter 6, (6.4), p. 108. -/
theorem analyticAt_associatedQ_degree {ν z : ℂ} (hν : LegendreQRegular ν 0)
    (hz : z - 1 ∈ slitPlane) : AnalyticAt ℂ (fun v : ℂ => associatedQ v 0 z) ν := by
  have hG : AnalyticAt ℂ (fun v : ℂ => Gamma (v + 1)) ν :=
    (Complex.analyticAt_Gamma (s := ν + 1) fun n he => hν n (by
      simp only [add_zero]
      linear_combination he)).comp (f := fun v : ℂ => v + 1) (by fun_prop)
  simpa only [associatedQ, zero_mul, Complex.exp_zero, one_mul, add_zero, Pi.mul_apply] using
    hG.fun_mul ((differentiable_olverQ_degree 0 z hz).analyticAt ν)

/-- The regular degree limits, including every nonnegative integer degree.
Kristensson, Chapter 6, Theorem 6.2, pp. 112–115. -/
theorem tendsto_associatedQ_degree {ν z : ℂ} (hν : LegendreQRegular ν 0)
    (hz : z - 1 ∈ slitPlane) :
    Tendsto (fun v : ℂ => associatedQ v 0 z) (𝓝 ν) (𝓝 (associatedQ ν 0 z)) :=
  (analyticAt_associatedQ_degree hν hz).continuousAt.tendsto

/-- The degree dependence is meromorphic even at the excluded classical poles.
Kristensson, Chapter 6, (6.4), p. 108, and Appendix A, (A.1)–(A.3). -/
theorem meromorphicAt_associatedQ_degree (ν : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    MeromorphicAt (fun v : ℂ => associatedQ v 0 z) ν := by
  have hG : MeromorphicAt (fun v : ℂ => Gamma (v + 1)) ν :=
    (Meromorphic.Gamma (ν + 1)).comp_analyticAt (g := fun v : ℂ => v + 1) (by fun_prop)
  simpa only [associatedQ, zero_mul, Complex.exp_zero, one_mul, add_zero, Pi.mul_apply] using
    hG.fun_mul ((differentiable_olverQ_degree 0 z hz).analyticAt ν).meromorphicAt

/-- At degree `-1` the Hobson function has a genuine simple pole with residue one.
This is not a removable integer-degree contour quotient. Kristensson,
Chapter 6, (6.4), p. 108, with the Gamma residue of Appendix A, (A.1)–(A.3). -/
theorem tendsto_add_one_mul_associatedQ_degree_neg_one {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    Tendsto (fun v : ℂ => (v + 1) * associatedQ v 0 z) (𝓝[≠] (-1)) (𝓝 1) := by
  have hhalf : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k he => by
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hF : ∀ w ∈ cutPlane, regularizedGaussHypergeometric (1 / 2) 0 (1 / 2) w =
      1 / Gamma (1 / 2) := by
    refine eqOn_cutPlane_of_eqOn_disk (analyticOnNhd_regularizedGaussHypergeometric _ _ _)
      (analyticOnNhd_const) ?_
    intro w hw
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
      regularizedGaussHypergeometricFun_eq_div_Gamma hhalf,
      ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_left]
  have hQ : olverQ (-1) 0 z = 1 := by
    norm_num [olverQ, legendreBranchPower]
    rw [hF _ (by simpa only [one_div] using recip_sq_mem_cutPlane hz),
      Complex.Gamma_one_half_eq_sqrt]
    simp [ne_of_gt (show (0 : ℝ) < Real.sqrt π from Real.sqrt_pos.mpr Real.pi_pos)]
  have hshift : Tendsto (fun v : ℂ => v + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun v : ℂ => v + 1) (𝓝 (-1 : ℂ)) (𝓝 0) := by
        convert (tendsto_id : Tendsto (fun v : ℂ => v) (𝓝 (-1)) (𝓝 (-1))).add_const
          (1 : ℂ) using 1 <;>
      simp
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_zero_iff_eq_neg,
        neg_one_mul] using hv
  have hlim := (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hshift).mul
    (((differentiable_olverQ_degree 0 z hz).continuous.continuousAt (x := (-1))).tendsto.mono_left
      nhdsWithin_le_nhds)
  simpa only [associatedQ, zero_mul, Complex.exp_zero, one_mul, add_zero, hQ,
    mul_one, mul_assoc, Function.comp_def] using hlim

end DLMF.Legendre
