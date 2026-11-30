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
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane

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

open Complex Filter Asymptotics Bornology DLMF.Hypergeometric
open scoped Real Topology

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
      have hz0 := slitPlane_ne_zero (mem_slitPlane_of_sub_one hz)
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
    have hr := olverQ_recurrence_3 v 0 hz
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
  sorry

end DLMF.Legendre
