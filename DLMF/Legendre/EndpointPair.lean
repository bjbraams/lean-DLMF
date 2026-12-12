/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.EndpointBasis
public import DLMF.Legendre.Basic.Associated
import DLMF.Hypergeometric.Basic.SpecialValues
import DLMF.Hypergeometric.LogarithmicEndpoint
import DLMFMathlib.Analysis.Complex.LogLimits
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.Integer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMFMathlib.Analysis.ODE.FundamentalPair
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.RCLike

/-!
# The satisfactory principal Legendre pair and full complex endpoint limits

The complex logarithmic normalization uses the zero-balanced Gauss series and the Olver
degree recurrence. Backward recurrence propagates the positive-real-part limit through
every complex degree and retains the zeros of reciprocal Gamma.

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorem 12.1,
pp. 171–174. Scaled limits retain reciprocal-Gamma zeros
at exceptional leading coefficients; an equivalent with a zero leading term
is not asserted. The approach at infinity retains the principal cut.
-/

public noncomputable section

open Complex Filter Asymptotics Bornology Set DLMF.Hypergeometric
open scoped Real Topology ContDiff

namespace DLMF.Legendre

/-- The principal P endpoint normalization as a full complex cut-plane limit, including
zero reciprocal-Gamma coefficients (Olver, Chapter 5, Theorem 12.1). -/
theorem tendsto_associatedP_neg_order_scaled_one (ν μ : ℂ) :
    Tendsto (fun z : ℂ => associatedP ν (-μ) z /
      exp (μ / 2 * log ((z - 1) / 2)))
      (𝓝[{z : ℂ | z - 1 ∈ slitPlane}] 1) (𝓝 ((Gamma (μ + 1))⁻¹)) := by
  let L := 𝓝[{z : ℂ | z - 1 ∈ slitPlane}] (1 : ℂ)
  have hF : Tendsto (fun z : ℂ => regularizedGaussHypergeometric (ν + 1) (-ν)
      (1 + μ) ((1 - z) / 2)) L (𝓝 ((Gamma (μ + 1))⁻¹)) := by
    have ht : Tendsto (fun z : ℂ => (1 - z) / 2) L (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => (1 - z) / 2) 1 := by fun_prop
      convert hc.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds) using 1
      norm_num
    have hf := ((analyticAt_regularizedGaussHypergeometric (ν + 1) (-ν) (1 + μ)
      zero_mem_cutPlane).continuousAt.tendsto.comp ht)
    simpa only [regularizedGaussHypergeometric_zero, add_comm 1 μ, Function.comp_def] using hf
  have hE : Tendsto (fun z : ℂ => exp (-(μ / 2) * (log (z + 1) + (Real.log (1 / 2) : ℂ))))
      L (𝓝 1) := by
    have hlog : ContinuousAt (fun z : ℂ => log (z + 1)) 1 := by
      simpa only [Function.comp_def] using
        (continuousAt_clog (by norm_num : (2 : ℂ) ∈ slitPlane)).comp_of_eq
          (by fun_prop : ContinuousAt (fun z : ℂ => z + 1) 1) (by norm_num)
    have hc : ContinuousAt (fun z : ℂ => exp (-(μ / 2) *
        (log (z + 1) + (Real.log (1 / 2) : ℂ)))) 1 := by fun_prop
    have hh := hc.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds)
    convert hh using 1
    norm_num [Real.log_div]
  apply (show Tendsto (fun z : ℂ => exp (-(μ / 2) *
      (log (z + 1) + (Real.log (1 / 2) : ℂ))) * regularizedGaussHypergeometric
        (ν + 1) (-ν) (1 + μ) ((1 - z) / 2)) L (𝓝 ((Gamma (μ + 1))⁻¹)) from
      by simpa only [one_mul] using hE.mul hF).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 := slitPlane_ne_zero hz
  have hl := Complex.log_mul_ofReal (1 / 2) (by norm_num) (z - 1) hz0
  have he : (z - 1) * ((1 / 2 : ℝ) : ℂ) = (z - 1) / 2 := by push_cast; ring
  rw [he] at hl
  simp only [associatedP, sub_neg_eq_add]
  rw [hl, mul_div_right_comm, ← Complex.exp_sub]
  congr 1
  congr 1
  ring

/-- The normalized Q coefficient at infinity on the full principal cut, with its possible
reciprocal-Gamma zero (Olver, Chapter 5, Theorem 12.1). -/
theorem tendsto_olverQ_scaled_cobounded (ν μ : ℂ) :
    Tendsto (fun z : ℂ => olverQ ν μ z / z ^ (-ν - 1))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z - 1 ∈ slitPlane})
      (𝓝 ((Real.sqrt π : ℂ) / ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2)))) := by
  have hbranch :
      Tendsto (fun z : ℂ => legendreBranchPower μ z / z ^ μ)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | z - 1 ∈ slitPlane}) (𝓝 1) := by
    let L := cobounded ℂ ⊓ 𝓟 {z : ℂ | z - 1 ∈ slitPlane}
    have hz (z : ℂ) (h : z - 1 ∈ slitPlane) : z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h ⊢
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h
      rcases h with h | h
      · left; linarith
      · exact Or.inr h
    have hplus (z : ℂ) (h : z - 1 ∈ slitPlane) :
        log (z + 1) - log z = log (1 + z⁻¹) := by
      have hzplus : z + (1 : ℝ) ∈ slitPlane := by
        rw [mem_slitPlane_iff] at h ⊢
        simp only [sub_re, one_re, sub_im, one_im, sub_zero, ofReal_one, add_re,
          add_im, add_zero] at h ⊢
        rcases h with h | h
        · left; linarith
        · exact Or.inr h
      simpa using Complex.log_add_ofReal_sub_log (r := 1) (hz z h) hzplus
    have hminus (z : ℂ) (h : z - 1 ∈ slitPlane) :
        log (z - 1) - log z = log (1 - z⁻¹) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, add_neg_cancel_right,
        neg_div, one_div, ← sub_eq_add_neg] using
        Complex.log_add_ofReal_sub_log (r := -1) (hz z h) (by
          simpa only [Complex.ofReal_neg, Complex.ofReal_one, ← sub_eq_add_neg] using h)
    have hinv : Tendsto (fun z : ℂ => z⁻¹) L (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have hlogplus : Tendsto (fun z : ℂ => log (1 + z⁻¹)) L (𝓝 0) := by
      have hp := (continuousAt_clog one_mem_slitPlane).tendsto.comp
        (by simpa only [add_zero] using hinv.const_add 1)
      simpa only [add_zero, log_one, Function.comp_def] using hp
    have hlogminus : Tendsto (fun z : ℂ => log (1 - z⁻¹)) L (𝓝 0) := by
      have hp := (continuousAt_clog one_mem_slitPlane).tendsto.comp
        (by simpa only [sub_zero] using hinv.const_sub 1)
      simpa only [sub_zero, log_one, Function.comp_def] using hp
    have hlimit := (((hlogminus.add hlogplus).const_mul (μ / 2)).cexp)
    simp only [zero_add, mul_zero, Complex.exp_zero] at hlimit
    apply hlimit.congr'
    have hcut : ∀ᶠ z : ℂ in L, z - 1 ∈ slitPlane := by
      exact (show ∀ᶠ z : ℂ in 𝓟 {z : ℂ | z - 1 ∈ slitPlane}, z - 1 ∈ slitPlane
        from by simp).filter_mono inf_le_right
    filter_upwards [hcut] with z hcut
    rw [legendreBranchPower, Complex.cpow_def_of_ne_zero (slitPlane_ne_zero (hz z hcut)),
      ← Complex.exp_sub]
    congr 1
    rw [← hplus z hcut, ← hminus z hcut]
    ring
  let L := cobounded ℂ ⊓ 𝓟 {z : ℂ | z - 1 ∈ slitPlane}
  have hinv : Tendsto (fun z : ℂ => z⁻¹) L (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hw : Tendsto (fun z : ℂ => 1 / z ^ 2) L (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hinv.pow 2
  have hF := ((analyticAt_regularizedGaussHypergeometric ((ν + μ + 2) / 2)
    ((ν + μ + 1) / 2) (ν + 3 / 2) zero_mem_cutPlane).continuousAt.tendsto.comp hw)
  rw [regularizedGaussHypergeometric_zero] at hF
  have hlim := (hbranch.const_mul
    ((Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (ν + 1))).mul hF
  have hc : (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (ν + 1) * 1 *
      (Gamma (ν + 3 / 2))⁻¹ = (Real.sqrt Real.pi : ℂ) /
        ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2)) := by
    simp only [div_eq_mul_inv, mul_inv, mul_one, mul_assoc]
  rw [hc] at hlim
  apply hlim.congr'
  have hz : ∀ᶠ z : ℂ in L, z ≠ 0 := by
    have hb : ∀ᶠ z : ℂ in L, 0 < ‖z‖ := ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually
      (eventually_gt_atTop (0 : ℝ))).filter_mono inf_le_left
    exact hb.mono fun z hz => norm_pos_iff.mp hz
  filter_upwards [hz] with z hz
  dsimp only [Function.comp_def]
  rw [olverQ, show ν + μ + 1 = μ + (ν + 1) by ring,
    Complex.cpow_add _ _ hz, show -ν - 1 = -(ν + 1) by ring, Complex.cpow_neg]
  have hp : z ^ (ν + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have hm : z ^ μ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  field_simp

/-- The repeated-order endpoint logarithm, including vanishing leading coefficients
(Olver, Chapter 5, Theorem 12.1, pp. 171–174). -/
theorem tendsto_olverQ_zero_order_div_log_one (ν : ℂ) :
    Tendsto (fun z : ℂ => olverQ ν 0 z / log (z - 1))
      (𝓝[{z : ℂ | z - 1 ∈ slitPlane}] 1) (𝓝 (-(2 * Gamma (ν + 1))⁻¹)) := by
  have hbase (v : ℂ) (hv : 0 < v.re) :
      Tendsto (fun z : ℂ => olverQ v 0 z / log (z - 1))
        (𝓝[{z : ℂ | z - 1 ∈ slitPlane}] 1) (𝓝 (-(2 * Gamma (v + 1))⁻¹)) := by
    let L := 𝓝[{z : ℂ | z - 1 ∈ slitPlane}] (1 : ℂ)
    let A := (v + 2) / 2
    let B := (v + 1) / 2
    let w (z : ℂ) := 1 - 1 / z ^ 2
    have hnot (s : ℂ) (hs : 0 < s.re) : ∀ n : ℕ, s ≠ -(n : ℂ) := by
      intro n he
      have hh := congrArg Complex.re he
      simp only [neg_re, natCast_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha : ∀ n : ℕ, A ≠ -(n : ℂ) := hnot A (by dsimp only [A]; norm_num; linarith)
    have hb : ∀ n : ℕ, B ≠ -(n : ℂ) := hnot B (by dsimp only [B]; norm_num; linarith)
    have hw : Tendsto w L (𝓝 0) := by
      have hc : ContinuousAt w 1 := by dsimp only [w]; fun_prop (disch := norm_num)
      convert hc.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds) using 1
      norm_num [w]
    have hws : Tendsto w L (𝓝[slitPlane] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hw, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact recip_sq_mem_cutPlane hz
    have hg : Tendsto (fun z : ℂ => z - 1) L (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => z - 1) 1 := by fun_prop
      convert hc.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds) using 1
      norm_num
    have hrat : Tendsto (fun z : ℂ => w z / (z - 1)) L (𝓝 (2 : ℂ)) := by
      have hc : ContinuousAt (fun z : ℂ => (z + 1) / z ^ 2) 1 := by
        fun_prop (disch := norm_num)
      have ht : Tendsto (fun z : ℂ => (z + 1) / z ^ 2) L (𝓝 (2 : ℂ)) := by
        convert hc.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds) using 1
        norm_num
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 := slitPlane_ne_zero (Complex.mem_slitPlane_of_sub_one_mem_slitPlane hz)
      have hz1 := slitPlane_ne_zero hz
      dsimp only [w]
      field_simp [hz0, hz1]
      ring
    have hlog := Complex.tendsto_log_div_log_of_tendsto_div hg hrat (by norm_num : (2 : ℂ) ≠ 0)
    have hG := (tendsto_regularizedGaussHypergeometric_div_log_one_sub ha hb).comp hws
    have htwo : (2 : ℂ) ^ (v + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hpref : ContinuousAt (fun z : ℂ => (Real.sqrt Real.pi : ℂ) /
        ((2 : ℂ) ^ (v + 1) * z ^ (v + 1))) 1 := by
      fun_prop (disch := simp [htwo])
    have hpreflim := hpref.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have hlim := (hpreflim.mul hG).mul hlog
    have hdup := Complex.Gamma_mul_Gamma_add_half B
    rw [show B + 1 / 2 = A by dsimp only [A, B]; ring,
      show 2 * B = v + 1 by dsimp only [B]; ring,
      show 1 - (v + 1) = -v by ring] at hdup
    have htwoprod : (2 : ℂ) ^ (v + 1) * (2 : ℂ) ^ (-v) = 2 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, show v + 1 + -v = 1 by ring, cpow_one]
    have hcoef : (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (v + 1) * (Gamma A * Gamma B)⁻¹ =
        (2 * Gamma (v + 1))⁻¹ := by
      have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [mul_comm (Gamma A) (Gamma B), hdup]
      field_simp [Gamma_ne_zero (hnot (v + 1) (by simpa using add_pos hv (by norm_num : (0 : ℝ) <
        1))),
        htwo, hsqrt, cpow_ne_zero_iff.mpr (Or.inl (two_ne_zero : (2 : ℂ) ≠ 0))]
      linear_combination -htwoprod
    simp only [one_cpow, mul_one, mul_neg, hcoef] at hlim
    apply hlim.congr'
    have hne := hlog.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)
    filter_upwards [hne] with z hz
    have hlogw : log (w z) ≠ 0 := (div_ne_zero_iff.mp hz).1
    have hlogz : log (z - 1) ≠ 0 := (div_ne_zero_iff.mp hz).2
    dsimp only [Function.comp_apply]
    rw [show A + B = v + 3 / 2 by dsimp only [A, B]; ring]
    simp only [olverQ, legendreBranchPower, zero_mul, zero_div, Complex.exp_zero,
      mul_one, add_zero, w, sub_sub_cancel]
    dsimp only [A, B] at *
    dsimp only [w] at hlogw
    field_simp [hlogw, hlogz]
  let L := 𝓝[{z : ℂ | z - 1 ∈ slitPlane}] (1 : ℂ)
  let P (v : ℂ) := Tendsto (fun z : ℂ => olverQ v 0 z / log (z - 1))
    L (𝓝 (-(2 * Gamma (v + 1))⁻¹))
  have hstep (v : ℂ) (h1 : P (v + 1)) (h2 : P (v + 2)) : P v := by
    have hz : Tendsto (fun z : ℂ => z) L (𝓝 1) := nhdsWithin_le_nhds
    have hh := ((hz.mul h1).const_mul (2 * v + 3)).sub
      (h2.const_mul ((v + 2) ^ 2))
    have hc : (2 * v + 3) * (-(2 * Gamma (v + 1 + 1))⁻¹) -
        (v + 2) ^ 2 * (-(2 * Gamma (v + 2 + 1))⁻¹) = -(2 * Gamma (v + 1))⁻¹ := by
      have g1 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (v + 1)
      have g2 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (v + 2)
      rw [show v + 1 + 1 = v + 2 by ring] at g1
      rw [show v + 1 + 1 = v + 2 by ring]
      simp only [mul_inv] at g1 g2 ⊢
      linear_combination (1 / 2 : ℂ) * g1 - ((v + 2) / 2) * g2
    simp only [one_mul] at hh
    rw [hc] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hr := olverQ_degree_recurrence v 0 hz
    simp only [add_zero, sub_zero] at hr
    calc
      _ = ((2 * v + 3) * z * olverQ (v + 1) 0 z -
          (v + 2) ^ 2 * olverQ (v + 2) 0 z) / log (z - 1) := by ring
      _ = olverQ v 0 z / log (z - 1) := by congr 1; linear_combination -hr
  have hdown (N : ℕ) : ∀ v : ℂ, 0 < (v + N).re → P v := by
    induction N with
    | zero =>
      intro v hv
      exact hbase v (by simpa using hv)
    | succ N ih =>
      intro v hv
      apply hstep
      · apply ih
        norm_num at hv ⊢
        linarith
      · apply ih
        norm_num at hv ⊢
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  apply hdown N ν
  simp only [add_re, natCast_re]
  linarith

namespace EndpointBasis

/-- Right half-plane intersected with the principal exterior slit domain. -/
private def domain : Set ℂ := {z : ℂ | z - 1 ∈ slitPlane ∧ 0 < z.re}

/-- The common exterior domain is open. -/
private theorem isOpen_domain : IsOpen domain :=
  Complex.isOpen_setOf_sub_one_mem_slitPlane.inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re)

/-- The real point two lies in the common domain. -/
private theorem two_mem_domain : (2 : ℂ) ∈ domain := by
  refine ⟨Or.inl ?_, ?_⟩ <;> norm_num

/-- The common exterior domain is preconnected. -/
private theorem isPreconnected_domain : IsPreconnected domain := by
  suffices hs : StarConvex ℝ (2 : ℂ) domain by
    exact (hs.isPathConnected two_mem_domain).isConnected.isPreconnected
  intro z hz a b ha hb hab
  change z - 1 ∈ slitPlane ∧ 0 < z.re at hz
  change (a • (2 : ℂ) + b • z) - 1 ∈ slitPlane ∧ _
  have hx : (a • (2 : ℂ) + b • z).re = (a * 2 + b * z.re) := by
    simp
  have hy : (a • (2 : ℂ) + b • z).im = b * z.im := by simp
  have hpos : 0 < a * 2 + b * z.re := by
    have ha2 := mul_nonneg ha (by norm_num : (0 : ℝ) ≤ 2)
    by_cases h : b = 0
    · simp [h] at hab ⊢
      linarith
    · linarith [mul_pos (lt_of_le_of_ne hb (Ne.symm h)) hz.2]
  refine ⟨?_, by rwa [hx]⟩
  rw [mem_slitPlane_iff, sub_re, sub_im, one_re, one_im, sub_zero, hx, hy]
  by_cases hb0 : b = 0
  · left; simp [hb0] at hab ⊢; linarith
  · rcases mem_slitPlane_iff.mp hz.1 with h | h
    · left
      simp only [sub_re, one_re] at h
      nlinarith [mul_nonneg ha (by norm_num : (0 : ℝ) ≤ 1),
        mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) h]
    · right
      exact mul_ne_zero hb0 (by simpa only [sub_im, one_im, sub_zero] using h)

/-- Complex span of solutions of the associated Legendre equation on the common domain. -/
private def solutionSpace (ν μ : ℂ) : Submodule ℂ (domain → ℂ) :=
  Submodule.span ℂ {w : domain → ℂ | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧
    (∀ z ∈ domain, (1 - z ^ 2) * iteratedDeriv 2 F z - 2 * z * deriv F z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * F z = 0) ∧ ∀ z : domain, w z = F z}

/-- The translated slit plane excludes both singularities of the equation. -/
private theorem one_sub_sq_ne_zero {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    1 - z ^ 2 ≠ 0 := by
  have ha := slitPlane_ne_zero hz
  have hb := slitPlane_ne_zero (one_add_mem_slitPlane_of_sub_one hz)
  intro h
  exact mul_ne_zero ha hb (by have := h; linear_combination -h)

/-- The Gamma factor for the degree and order sum does not vanish. -/
private theorem Gamma_sum_ne {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    Gamma (ν + μ + 1) ≠ 0 := by
  apply Gamma_ne_zero
  intro n h
  have hn := congrArg Complex.re h
  simp at hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Nonvanishing of the Wronskian of associated P and Olver Q on the exterior. -/
private theorem wronskian_ne_zero {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re)
    {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    ODE.wronskian (associatedP ν (-μ)) (olverQ ν μ) z ≠ 0 := by
  rw [wronskian_associatedP_neg_order_olverQ ν μ hz]
  exact div_ne_zero (by norm_num) (mul_ne_zero (Gamma_sum_ne hν hμ) (sub_ne_zero.mpr
    (fun h => one_sub_sq_ne_zero hz (sub_eq_zero.mpr h.symm))))

/-- Divide the Legendre equation by its leading coefficient on the exterior. -/
private theorem normalized_equation {ν μ : ℂ} {F : ℂ → ℂ} {z : ℂ} (hz : z - 1 ∈ slitPlane)
    (hF : (1 - z ^ 2) * iteratedDeriv 2 F z - 2 * z * deriv F z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * F z = 0) :
    deriv (deriv F) z = (2 * z / (1 - z ^ 2)) * deriv F z -
      ((ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) / (1 - z ^ 2)) * F z := by
  rw [iteratedDeriv_succ', iteratedDeriv_one] at hF
  have hn := one_sub_sq_ne_zero hz
  apply mul_left_cancel₀ hn
  calc
    _ = 2 * z * deriv F z - (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * F z := by
      linear_combination hF
    _ = _ := by field_simp [hn]

/-- The chosen pair spans the exterior solution space. -/
private theorem spans_solutionSpace {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    Submodule.span ℂ ({(fun z : domain => associatedP ν (-μ) z),
      (fun z : domain => olverQ ν μ z)} : Set (domain → ℂ)) = solutionSpace ν μ := by
  let f := associatedP ν (-μ)
  let g := olverQ ν μ
  have hf : AnalyticOnNhd ℂ f domain := fun z hz => associatedP_analytic ν (-μ) z hz.1
  have hg : AnalyticOnNhd ℂ g domain := fun z hz => olverQ_analytic ν μ z hz.1
  have hfEq (z : ℂ) (hz : z ∈ domain) := associatedP_ode ν (-μ) hz.1
  have hgEq (z : ℂ) (hz : z ∈ domain) := olverQ_ode ν μ hz.1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    rw [solutionSpace]
    apply Submodule.subset_span
    rcases (by simpa [mem_insert_iff, mem_singleton_iff] using hw :
      w = (fun z : domain => f z) ∨ w = (fun z : domain => g z)) with rfl | rfl
    · exact ⟨f, hf.differentiableOn, fun z hz => by simpa only [neg_sq] using hfEq z hz,
        fun _ => rfl⟩
    · exact ⟨g, hg.differentiableOn, hgEq, fun _ => rfl⟩
  · apply Submodule.span_le.mpr
    rintro w ⟨F, hF, hFE, hw⟩
    apply Submodule.mem_span_pair.mpr
    let p (z : ℂ) := 2 * z / (1 - z ^ 2)
    let q (z : ℂ) := -(ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) / (1 - z ^ 2)
    have hp : ContDiffAt ℂ ∞ p 2 := by unfold p; fun_prop (disch := norm_num)
    have hq : ContDiffAt ℂ ∞ q 2 := by unfold q; fun_prop (disch := norm_num)
    have hN (u : ℂ → ℂ) (hu : ∀ z ∈ domain, (1 - z ^ 2) * iteratedDeriv 2 u z
        - 2 * z * deriv u z + (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * u z = 0) :
        ∀ z ∈ domain, deriv (deriv u) z = p z * deriv u z + q z * u z := by
      intro z hz
      simpa only [p, q, neg_div, neg_mul, sub_eq_add_neg] using normalized_equation hz.1 (hu z hz)
    obtain ⟨⟨a, b⟩, hab, -⟩ :=
      ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero isOpen_domain
        isPreconnected_domain hf hg (hF.analyticOnNhd isOpen_domain) two_mem_domain hp hq
        (hN f (fun z hz => by simpa only [neg_sq] using hfEq z hz)) (hN g hgEq) (hN F hFE)
        (wronskian_ne_zero hν hμ two_mem_domain.1)
    exact ⟨a, b, funext fun z => ((hw z).trans (hab z z.property)).symm⟩

/-- The restrictions of associated P and Olver Q are linearly independent. -/
private theorem linearIndependent_functions {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    LinearIndependent ℂ ![(fun z : domain => associatedP ν (-μ) z),
      (fun z : domain => olverQ ν μ z)] := by
  let f := associatedP ν (-μ)
  let g := olverQ ν μ
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have he (z : ℂ) (hz : z ∈ domain) : a * f z + b * g z = 0 :=
    congrFun hab ⟨z, hz⟩
  have hd : (fun z : ℂ => a * f z + b * g z) =ᶠ[𝓝 (2 : ℂ)] fun _ => 0 :=
    (show ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), z ∈ domain from
      isOpen_domain.mem_nhds two_mem_domain).mono he
  have h1 := he 2 two_mem_domain
  have h2 := hd.deriv_eq
  rw [deriv_const, deriv_fun_add, deriv_const_mul, deriv_const_mul] at h2
  · have hW := wronskian_ne_zero hν hμ two_mem_domain.1
    have ha : a * ODE.wronskian f g 2 = 0 := by
      unfold ODE.wronskian
      linear_combination deriv g 2 * h1 - g 2 * h2
    have hb : b * ODE.wronskian f g 2 = 0 := by
      unfold ODE.wronskian
      linear_combination f 2 * h2 - deriv f 2 * h1
    exact ⟨(mul_eq_zero.mp ha).resolve_right hW, (mul_eq_zero.mp hb).resolve_right hW⟩
  · exact (olverQ_analytic ν μ 2 two_mem_domain.1).differentiableAt
  · exact (associatedP_analytic ν (-μ) 2 two_mem_domain.1).differentiableAt
  · exact (associatedP_analytic ν (-μ) 2 two_mem_domain.1).differentiableAt.const_mul _
  · exact (olverQ_analytic ν μ 2 two_mem_domain.1).differentiableAt.const_mul _


/-- Factor of associated P remaining after removal of its power at one. -/
private def principalFactor (ν μ z : ℂ) : ℂ :=
  exp (-μ / 2 * log (z + 2)) *
    DLMF.Hypergeometric.regularizedGaussHypergeometric (ν + 1) (-ν) (1 + μ) (-z / 2)

/-- Analyticity of the principal factor at the translated endpoint. -/
private theorem analyticAt_principalFactor (ν μ : ℂ) :
    AnalyticAt ℂ (principalFactor ν μ) 0 := by
  apply AnalyticAt.mul
  · fun_prop (disch := norm_num)
  · apply (DLMF.Hypergeometric.analyticAt_regularizedGaussHypergeometric (ν + 1) (-ν) (1 + μ)
      DLMF.Hypergeometric.zero_mem_cutPlane).comp_of_eq
    · fun_prop
    · norm_num

/-- The principal factor is nonzero at the origin. -/
private theorem principalFactor_zero_ne (ν : ℂ) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    principalFactor ν μ 0 ≠ 0 := by
  have hΓ : Gamma (1 + μ) ≠ 0 := Gamma_ne_zero fun n h => by
    have H := congrArg Complex.re h
    simp at H
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold principalFactor
  simp only [zero_add, neg_zero, zero_div,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_zero]
  exact mul_ne_zero (exp_ne_zero _) (inv_ne_zero hΓ)

/-- Power factorization of associated P near one. -/
private theorem associatedP_one_add_eq (ν μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    associatedP ν (-μ) (1 + z) = z ^ (μ / 2) * principalFactor ν μ z := by
  rw [associatedP, principalFactor, cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
  rw [show (1 : ℂ) + z + 1 = z + 2 by ring, show (1 : ℂ) + z - 1 = z by ring,
    show (1 - (1 + z)) / 2 = -z / 2 by ring, sub_neg_eq_add, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- Ratio of Olver Q to associated P in coordinates centered at one. -/
private def principalRatio (ν μ z : ℂ) : ℂ :=
  olverQ ν μ (1 + z) / associatedP ν (-μ) (1 + z)

/-- Regular factor of the derivative of the ratio near one. -/
private def principalDensity (ν μ z : ℂ) : ℂ :=
  -1 / (Gamma (ν + μ + 1) * (z + 2) * principalFactor ν μ z ^ 2)

set_option maxHeartbeats 800000 in
/-- Analyticity of the ratio density near the translated endpoint. -/
private theorem analyticAt_principalDensity {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    AnalyticAt ℂ (principalDensity ν μ) 0 := by
  unfold principalDensity
  refine analyticAt_const.div ?_ ?_
  · exact ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).mul
      ((analyticAt_principalFactor ν μ).pow 2))
  · exact mul_ne_zero (mul_ne_zero (Gamma_sum_ne hν hμ) (by norm_num))
      (pow_ne_zero _ (principalFactor_zero_ne ν hμ))

/-- Nonvanishing of the ratio density at the translated endpoint. -/
private theorem principalDensity_zero_ne {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    principalDensity ν μ 0 ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (Gamma_sum_ne hν hμ) (by norm_num))
    (pow_ne_zero _ (principalFactor_zero_ne ν hμ)))

/-- Local derivative formula for the ratio near one. -/
private theorem eventually_hasDerivAt_principalRatio {ν μ : ℂ} (hμ : 0 ≤ μ.re) :
    ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ),
      HasDerivAt (principalRatio ν μ) (principalDensity ν μ z * z ^ (-μ - 1)) z := by
  have hFact := (analyticAt_principalFactor ν μ).continuousAt.tendsto.eventually_ne
    (principalFactor_zero_ne ν hμ)
  filter_upwards [self_mem_nhdsWithin, hFact.filter_mono nhdsWithin_le_nhds] with z hz hF
  have hDom : 1 + z - 1 ∈ slitPlane := by rwa [add_sub_cancel_left]
  have hP : associatedP ν (-μ) (1 + z) ≠ 0 := by
    rw [associatedP_one_add_eq ν μ hz]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz))) hF
  have hd := ((olverQ_analytic ν μ (1 + z) hDom).differentiableAt.hasDerivAt.div
    (associatedP_analytic ν (-μ) (1 + z) hDom).differentiableAt.hasDerivAt hP).comp z
      ((hasDerivAt_id z).const_add 1)
  apply hd.congr_deriv
  simp only [mul_one]
  rw [show deriv (olverQ ν μ) (1 + z) * associatedP ν (-μ) (1 + z) -
      olverQ ν μ (1 + z) * deriv (associatedP ν (-μ)) (1 + z) =
      ODE.wronskian (associatedP ν (-μ)) (olverQ ν μ) (1 + z) by unfold ODE.wronskian; ring,
    wronskian_associatedP_neg_order_olverQ ν μ hDom, associatedP_one_add_eq ν μ hz,
        principalDensity,
    show (1 + z) ^ 2 - 1 = z * (z + 2) by ring, mul_pow, sq,
    ← cpow_add _ _ (slitPlane_ne_zero hz), add_halves, div_div]
  have hpow : z * z ^ μ = z ^ (μ + 1) := by
    rw [show z * z ^ μ = z ^ μ * z ^ (1 : ℂ) by rw [cpow_one, mul_comm],
      ← cpow_add _ _ (slitPlane_ne_zero hz)]
  rw [show -μ - 1 = -(μ + 1) by ring, cpow_neg, ← hpow,
    ← div_eq_mul_inv (-1 / _) (z * z ^ μ), div_div]
  congr 1
  ring

/-- Factor of Olver Q in reciprocal coordinates after removing the leading power. -/
private def infinityFactor (ν μ z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℂ) / 2 ^ (ν + 1)) *
    exp (μ / 2 * (log (1 - z) + log (1 + z))) *
    DLMF.Hypergeometric.regularizedGaussHypergeometric ((ν + μ + 2) / 2)
      ((ν + μ + 1) / 2) (ν + 3 / 2) (z ^ 2)

/-- Analyticity of the reciprocal-coordinate factor at zero. -/
private theorem analyticAt_infinityFactor (ν μ : ℂ) :
    AnalyticAt ℂ (infinityFactor ν μ) 0 := by
  apply AnalyticAt.mul
  · fun_prop (disch := norm_num)
  · apply (DLMF.Hypergeometric.analyticAt_regularizedGaussHypergeometric _ _ _
      DLMF.Hypergeometric.zero_mem_cutPlane).comp_of_eq
    · fun_prop
    · norm_num

/-- The reciprocal-coordinate factor does not vanish at zero. -/
private theorem infinityFactor_zero_ne {ν : ℂ} (hν : -1 / 2 ≤ ν.re) (μ : ℂ) :
    infinityFactor ν μ 0 ≠ 0 := by
  have hΓ : Gamma (ν + 3 / 2) ≠ 0 := Gamma_ne_zero fun n h => by
    have H := congrArg Complex.re h
    simp at H
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold infinityFactor
  simp only [sub_zero, add_zero, log_one, mul_zero, exp_zero, mul_one, zero_pow two_ne_zero,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_zero]
  exact mul_ne_zero (div_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
    (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))) (inv_ne_zero hΓ)

/-- Admissibility of the translated reciprocal on the principal branch. -/
private theorem inv_sub_one_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (hn : ‖z‖ < 1) :
    z⁻¹ - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff, sub_re, sub_im, one_re, one_im, sub_zero]
  by_cases h : z.im = 0
  · have hre := (mem_slitPlane_iff.mp hz).resolve_right (not_not_intro h)
    have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    have hn' : z.re < 1 := (abs_lt.mp ((abs_re_le_norm z).trans_lt hn)).2
    rw [he, ← Complex.ofReal_inv, Complex.ofReal_re, sub_pos]
    exact Or.inl ((one_lt_inv₀ hre).mpr hn')
  · right
    rw [inv_im]
    exact div_ne_zero (neg_ne_zero.mpr h) (mt normSq_eq_zero.mp (slitPlane_ne_zero hz))

/-- Power factorization of Olver Q in reciprocal coordinates. -/
private theorem olverQ_inv_eq (ν μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (hn : ‖z‖ < 1) :
    olverQ ν μ z⁻¹ = z ^ (ν + 1) * infinityFactor ν μ z := by
  have hx := inv_sub_one_mem_slitPlane hz hn
  have hx0 : z⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hx ⊢
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hx
    exact hx.imp (fun h => by linarith) id
  have hlogPlus := Complex.log_add_ofReal_sub_log (r := 1) hx0
    (by simpa only [Complex.ofReal_one, add_comm] using one_add_mem_slitPlane_of_sub_one hx)
  have hlogMinus := Complex.log_add_ofReal_sub_log (r := -1) hx0
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, ← sub_eq_add_neg] using hx)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, div_inv_eq_mul, one_mul, neg_mul,
    ← sub_eq_add_neg, ← sub_eq_add_neg (a := (1 : ℂ))] at hlogPlus hlogMinus
  have hp : legendreBranchPower μ z⁻¹ = z ^ (-μ) *
      exp (μ / 2 * (log (1 - z) + log (1 + z))) := by
    rw [legendreBranchPower, cpow_def_of_ne_zero (slitPlane_ne_zero hz), ← exp_add]
    rw [show log (z⁻¹ - 1) = log (1 - z) + log z⁻¹ by linear_combination hlogMinus,
      show log (z⁻¹ + 1) = log (1 + z) + log z⁻¹ by linear_combination hlogPlus,
      Complex.log_inv z (slitPlane_arg_ne_pi hz)]
    congr 1
    ring
  have hbase := slitPlane_ne_zero hz
  have hcp : (z⁻¹) ^ (ν + μ + 1) = (z ^ (ν + μ + 1))⁻¹ := by
    rw [cpow_def_of_ne_zero (inv_ne_zero hbase), cpow_def_of_ne_zero hbase,
      Complex.log_inv z (slitPlane_arg_ne_pi hz), neg_mul, exp_neg]
  rw [olverQ, infinityFactor, hp, hcp, inv_pow, div_inv_eq_mul, one_mul, div_mul_eq_mul_div]
  have hsum : z ^ (-μ) * z ^ (ν + μ + 1) = z ^ (ν + 1) := by
    rw [← cpow_add _ _ hbase, show -μ + (ν + μ + 1) = ν + 1 by ring]
  calc
    _ = (z ^ (-μ) * z ^ (ν + μ + 1)) *
        (((Real.sqrt Real.pi : ℂ) / 2 ^ (ν + 1)) *
          exp (μ / 2 * (log (1 - z) + log (1 + z))) *
          DLMF.Hypergeometric.regularizedGaussHypergeometric ((ν + μ + 2) / 2)
            ((ν + μ + 1) / 2) (ν + 3 / 2) (z ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ = _ := by rw [hsum]

/-- Ratio of associated P to Olver Q in reciprocal coordinates. -/
private def infinityRatio (ν μ z : ℂ) : ℂ :=
  associatedP ν (-μ) z⁻¹ / olverQ ν μ z⁻¹

/-- Regular factor of the ratio derivative at infinity. -/
private def infinityDensity (ν μ z : ℂ) : ℂ :=
  -1 / (Gamma (ν + μ + 1) * (1 - z ^ 2) * infinityFactor ν μ z ^ 2)

/-- Analyticity of the reciprocal ratio density near zero. -/
private theorem analyticAt_infinityDensity {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    AnalyticAt ℂ (infinityDensity ν μ) 0 := by
  let D (z : ℂ) := Gamma (ν + μ + 1) * (1 - z ^ 2) * infinityFactor ν μ z ^ 2
  have hp : AnalyticAt ℂ (fun z : ℂ => 1 - z ^ 2) 0 := by fun_prop
  have hD : AnalyticAt ℂ D 0 :=
    (analyticAt_const.fun_mul hp).fun_mul ((analyticAt_infinityFactor ν μ).pow 2)
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (Gamma_sum_ne hν hμ) (by norm_num))
    (pow_ne_zero _ (infinityFactor_zero_ne hν μ))
  exact (analyticAt_const (v := (-1 : ℂ))).div hD hD0

/-- Nonvanishing of the reciprocal ratio density at zero. -/
private theorem infinityDensity_zero_ne {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    infinityDensity ν μ 0 ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (Gamma_sum_ne hν hμ) (by norm_num))
    (pow_ne_zero _ (infinityFactor_zero_ne hν μ)))

/-- Local derivative formula for the ratio at infinity. -/
private theorem eventually_hasDerivAt_infinityRatio {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ),
      HasDerivAt (infinityRatio ν μ) (infinityDensity ν μ z * z ^ (-(2 * ν + 1) - 1)) z := by
  have hFact := (analyticAt_infinityFactor ν μ).continuousAt.tendsto.eventually_ne
    (infinityFactor_zero_ne hν μ)
  have hn : ∀ᶠ z : ℂ in 𝓝[slitPlane] (0 : ℂ), ‖z‖ < 1 :=
    (show ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < 1 from
      (show ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 1 from
        Metric.ball_mem_nhds (0 : ℂ) (zero_lt_one : (0 : ℝ) < 1)).mono fun _ hz =>
          by simpa only [Metric.mem_ball, dist_zero_right] using hz).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hFact.filter_mono nhdsWithin_le_nhds, hn] with z hz hF hn
  have hDom := inv_sub_one_mem_slitPlane hz hn
  have hz0 := slitPlane_ne_zero hz
  have hQ : olverQ ν μ z⁻¹ ≠ 0 := by
    rw [olverQ_inv_eq ν μ hz hn]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hz0)) hF
  have hd := ((associatedP_analytic ν (-μ) z⁻¹ hDom).differentiableAt.hasDerivAt.div
      (olverQ_analytic ν μ z⁻¹ hDom).differentiableAt.hasDerivAt hQ).comp z
      (hasDerivAt_inv hz0)
  apply hd.congr_deriv
  rw [show deriv (associatedP ν (-μ)) z⁻¹ * olverQ ν μ z⁻¹ -
      associatedP ν (-μ) z⁻¹ * deriv (olverQ ν μ) z⁻¹ =
      -ODE.wronskian (associatedP ν (-μ)) (olverQ ν μ) z⁻¹ by unfold ODE.wronskian; ring,
    wronskian_associatedP_neg_order_olverQ ν μ hDom, olverQ_inv_eq ν μ hz hn, infinityDensity,
    mul_pow, sq (z ^ (ν + 1)), ← cpow_add _ _ hz0,
    show -(2 * ν + 1) - 1 = -((ν + 1) + (ν + 1)) by ring, cpow_neg]
  have hh : (z⁻¹) ^ 2 - 1 = (1 - z ^ 2) / z ^ 2 := by field_simp [hz0]
  have hD : 1 - z ^ 2 ≠ 0 := by
    intro hh
    have hh := congrArg norm (sub_eq_zero.mp hh)
    rw [norm_pow, norm_one] at hh
    nlinarith [norm_nonneg z]
  rw [hh]
  field_simp [hz0, hD]

/-- Filter for approaching one within the common domain. -/
private def approachOne : Filter domain := comap (fun z : domain => (z : ℂ)) (𝓝 (1 : ℂ))

/-- Filter for escape to infinity in the common domain. -/
private def approachInfinity : Filter domain :=
  comap (fun z : domain => (z : ℂ)) (Bornology.cobounded ℂ)

/-- Translation takes the approach to one to the slit neighborhood of zero. -/
private theorem tendsto_sub_one_slitPlane :
    Tendsto (fun z : domain => (z : ℂ) - 1) approachOne (𝓝[slitPlane] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun z => z.property.1⟩
  have h : Tendsto (fun z : ℂ => z - 1) (𝓝 (1 : ℂ)) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z - 1) := by fun_prop
    simpa only [sub_self] using hc.tendsto 1
  exact h.comp
    (show Tendsto (fun z : domain => (z : ℂ)) approachOne (𝓝 (1 : ℂ)) from tendsto_comap)

/-- Inversion takes the approach to infinity to the slit neighborhood of zero. -/
private theorem tendsto_inv_slitPlane :
    Tendsto (fun z : domain => (z : ℂ)⁻¹) approachInfinity (𝓝[slitPlane] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv₀_cobounded.comp (show Tendsto (fun z : domain => (z : ℂ))
    approachInfinity (Bornology.cobounded ℂ) from tendsto_comap), ?_⟩
  exact Eventually.of_forall fun z => Or.inl (by
    rw [inv_re]
    exact div_pos z.property.2 (normSq_pos.mpr fun h => by
      have hh := z.property.2
      rw [h, zero_re] at hh
      exact (lt_irrefl _ hh)))

/-- Embed real exterior points in the domain, using two outside the real exterior. -/
private def exteriorPoint (x : ℝ) : domain :=
  if h : 1 < x then ⟨x, ⟨Or.inl (by simp; linarith), by simp; linarith⟩⟩
  else ⟨2, two_mem_domain⟩

/-- The embedding agrees with the real inclusion above one. -/
private theorem coe_exteriorPoint {x : ℝ} (hx : 1 < x) : (exteriorPoint x : ℂ) = x := by
  simp [exteriorPoint, hx]

/-- Approach one along real points from the right. -/
private theorem tendsto_exteriorPoint_add_one :
    Tendsto (fun x : ℝ => exteriorPoint (1 + x)) (𝓝[>] (0 : ℝ)) approachOne := by
  apply tendsto_comap_iff.mpr
  have hc : Continuous (fun x : ℝ => ((1 + x : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_const.add continuous_id)
  have ht := (hc.tendsto 0).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hT : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [add_zero, ofReal_one] using ht
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  exact (coe_exteriorPoint (by linarith [show 0 < x from hx])).symm

/-- Approach infinity along positive reciprocal arguments. -/
private theorem tendsto_exteriorPoint_inv :
    Tendsto (fun x : ℝ => exteriorPoint x⁻¹) (𝓝[>] (0 : ℝ)) approachInfinity := by
  apply tendsto_comap_iff.mpr
  have ht : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (Bornology.cobounded ℂ) :=
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ).comp tendsto_inv_nhdsGT_zero
  apply ht.congr'
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
  exact (coe_exteriorPoint hx).symm

/-- Translation identity along the real approach to one. -/
private theorem eventually_sub_one_of_exteriorPoint :
    (fun x : ℝ => (exteriorPoint (1 + x) : ℂ) - 1) =ᶠ[𝓝[>] (0 : ℝ)] fun x => (x : ℂ) := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  rw [coe_exteriorPoint (by linarith [show 0 < x from hx]), ofReal_add, ofReal_one,
    add_sub_cancel_left]

/-- Reciprocal identity along the real approach to infinity. -/
private theorem eventually_inv_of_exteriorPoint :
    (fun x : ℝ => (exteriorPoint x⁻¹ : ℂ)⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] fun x => (x : ℂ) := by
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
  rw [coe_exteriorPoint hx, ofReal_inv, inv_inv]

/-- Associated P is eventually nonzero near one. -/
private theorem eventual_nonzero_associatedP {ν μ : ℂ} (hμ : 0 ≤ μ.re) :
    ∀ᶠ z : domain in approachOne, associatedP ν (-μ) z ≠ 0 := by
  have hf := (analyticAt_principalFactor ν μ).continuousAt.tendsto.eventually_ne
    (principalFactor_zero_ne ν hμ)
  filter_upwards [tendsto_sub_one_slitPlane.eventually (hf.filter_mono nhdsWithin_le_nhds)]
    with z hz
  have hS := z.property.1
  have hF := associatedP_one_add_eq ν μ hS
  rw [show 1 + ((z : ℂ) - 1) = (z : ℂ) by ring] at hF
  rw [hF]
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hS))) hz

/-- Olver Q is eventually nonzero at infinity. -/
private theorem eventual_nonzero_olverQ {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∀ᶠ z : domain in approachInfinity, olverQ ν μ z ≠ 0 := by
  have hf := (analyticAt_infinityFactor ν μ).continuousAt.tendsto.eventually_ne
    (infinityFactor_zero_ne hν μ)
  have hn : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < 1 :=
    (show ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 1 from
      Metric.ball_mem_nhds (0 : ℂ) (zero_lt_one : (0 : ℝ) < 1)).mono fun _ hz =>
        by simpa only [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [tendsto_inv_slitPlane.eventually (hf.filter_mono nhdsWithin_le_nhds),
    tendsto_inv_slitPlane.eventually (hn.filter_mono nhdsWithin_le_nhds),
    tendsto_inv_slitPlane.eventually (self_mem_nhdsWithin (s := slitPlane))]
    with z hz hzn hzS
  have h := olverQ_inv_eq ν μ hzS hzn
  rw [inv_inv] at h
  rw [h]
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hzS))) hz

/-- Endpoint criterion for a recessive solution or its absence. -/
private theorem endpoint_recessive_or_none {f g : domain → ℂ} {l : Filter domain}
    {coord : domain → ℂ} {F k : ℂ → ℂ} {τ : ℂ}
    (hi : LinearIndependent ℂ ![f, g]) (hf : ∀ᶠ z in l, f z ≠ 0)
    (hcoord : Tendsto coord l (𝓝[slitPlane] (0 : ℂ)))
    (ray : ℝ → domain) (hray : Tendsto ray (𝓝[>] (0 : ℝ)) l)
    (hreal : coord ∘ ray =ᶠ[𝓝[>] (0 : ℝ)] fun x => (x : ℂ))
    (hF : ∀ z, F (coord z) = g z / f z)
    (hτ : 0 ≤ τ.re) (hk : AnalyticAt ℂ k 0) (hk0 : k 0 ≠ 0)
    (hD : ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt F (k z * z ^ (-τ - 1)) z) :
    ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) l f ∨
      ¬ ∃ y, ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) l y := by
  by_cases h : 0 < τ.re ∨ τ = 0
  · left
    apply ODE.isRecessiveAt_span_pair_of_tendsto_norm_div_atTop hi
    have hh := (Complex.tendsto_norm_atTop_of_eventually_hasDerivAt_cpow hk hk0 h hD).comp hcoord
    simpa only [Function.comp_def, hF] using hh
  · right
    have hRe : τ.re = 0 := le_antisymm (not_lt.mp fun ht => h (Or.inl ht)) hτ
    have hIm : τ.im ≠ 0 := fun hI => h (Or.inr (Complex.ext (by simpa using hRe)
      (by simpa using hI)))
    obtain ⟨⟨B, hB⟩, hno⟩ := Complex.bounded_and_no_real_limit_of_eventually_hasDerivAt_cpow
      hk hk0 hRe hIm hD
    have : l.NeBot := hray.neBot
    apply ODE.not_exists_isRecessiveAt_span_pair_of_bounded_div_of_no_limit hi hf
    · exact ⟨B, by simpa only [hF] using hcoord.eventually hB⟩
    · intro A hlim
      have hh := hlim.comp hray
      apply hno A (hh.congr' ?_)
      filter_upwards [hreal] with x hx
      dsimp only [Function.comp_def] at hx ⊢
      rw [← hF, hx]

/-- Verify the endpoint criterion at one. -/
private theorem endpoint_one {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    let f := fun z : domain => associatedP ν (-μ) z
    let g := fun z : domain => olverQ ν μ z
    ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) approachOne f ∨
      ¬ ∃ y, ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) approachOne y := by
  apply endpoint_recessive_or_none (linearIndependent_functions hν hμ)
    (eventual_nonzero_associatedP hμ) tendsto_sub_one_slitPlane
    (fun x => exteriorPoint (1 + x)) tendsto_exteriorPoint_add_one
    eventually_sub_one_of_exteriorPoint
    (F := principalRatio ν μ) ?_ hμ (analyticAt_principalDensity hν hμ)
    (principalDensity_zero_ne hν hμ) (eventually_hasDerivAt_principalRatio hμ)
  intro z
  rw [principalRatio, show 1 + ((z : ℂ) - 1) = (z : ℂ) by ring]

/-- Verify the endpoint criterion at infinity. -/
private theorem endpoint_infinity {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    let f := fun z : domain => associatedP ν (-μ) z
    let g := fun z : domain => olverQ ν μ z
    ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) approachInfinity g ∨
      ¬ ∃ y, ODE.IsRecessiveAt (Submodule.span ℂ {f, g}) approachInfinity y := by
  have hi := LinearIndependent.pair_symm_iff.mp (linearIndependent_functions hν hμ)
  have hRe : 0 ≤ (2 * ν + 1).re := by
    rw [add_re, mul_re]
    norm_num
    linarith
  dsimp only
  rw [Set.pair_comm]
  apply endpoint_recessive_or_none hi (eventual_nonzero_olverQ hν)
    tendsto_inv_slitPlane (fun x => exteriorPoint x⁻¹) tendsto_exteriorPoint_inv
    eventually_inv_of_exteriorPoint (F := infinityRatio ν μ) ?_ hRe
    (analyticAt_infinityDensity hν hμ) (infinityDensity_zero_ne hν hμ)
    (eventually_hasDerivAt_infinityRatio hν)
  intro z
  simp only [infinityRatio, inv_inv]

/-- Associated P and Olver Q form a numerically satisfactory pair at the two endpoints. -/
private theorem satisfactory_pair {ν μ : ℂ} (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    ODE.IsNumericallySatisfactoryPair (solutionSpace ν μ) ![approachOne, approachInfinity]
      (fun z : domain => associatedP ν (-μ) z) (fun z : domain => olverQ ν μ z) := by
  have hspan := spans_solutionSpace hν hμ
  refine ⟨linearIndependent_functions hν hμ, hspan, ?_⟩
  intro i h
  rw [← hspan] at h ⊢
  fin_cases i
  · rcases endpoint_one hν hμ with hr | hn
    · exact Or.inl hr
    · exact (hn h).elim
  · rcases endpoint_infinity hν hμ with hr | hn
    · exact Or.inr hr
    · exact (hn h).elim

end EndpointBasis

/-- The principal pair `P^{-μ}_ν`, `𝑸^μ_ν` is numerically satisfactory at both endpoints `1` and
`∞` of `U = {z ∈ ℂ ∖ (-∞, 1] : 0 < re z}` for `re ν ≥ -1/2` and `re μ ≥ 0` (Olver, *Asymptotics
and Special Functions*, Chapter 5, Theorem 12.1, pp. 171–174). Here `V` is the solution space on
`U` of the associated Legendre equation (DLMF 14.2.2)
`(1 - z²) w'' - 2z w' + (ν(ν + 1) - μ²/(1 - z²)) w = 0`, written as the span of the restrictions
to `U` of the functions that are complex differentiable on `U` and solve the equation there. The
statement says that `P^{-μ}_ν` and `𝑸^μ_ν` are linearly independent, span `V`, and that one of
them is recessive at each endpoint at which `V` has a recessive solution. -/
theorem isNumericallySatisfactoryPair_associatedP_olverQ {ν μ : ℂ}
    (hν : -1 / 2 ≤ ν.re) (hμ : 0 ≤ μ.re) :
    let U := {z : ℂ | z - 1 ∈ slitPlane ∧ 0 < z.re}
    let f : U → ℂ := fun z => associatedP ν (-μ) z
    let g : U → ℂ := fun z => olverQ ν μ z
    let V := Submodule.span ℂ {w : U → ℂ | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      (∀ z ∈ U, (1 - z ^ 2) * iteratedDeriv 2 F z - 2 * z * deriv F z +
        (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * F z = 0) ∧ ∀ z : U, w z = F z}
    let approach : Fin 2 → Filter U :=
      ![comap (fun z : U => (z : ℂ)) (𝓝 (1 : ℂ)),
        comap (fun z : U => (z : ℂ)) (cobounded ℂ)]
    ODE.IsNumericallySatisfactoryPair V approach f g := by
  exact EndpointBasis.satisfactory_pair hν hμ

end DLMF.Legendre
