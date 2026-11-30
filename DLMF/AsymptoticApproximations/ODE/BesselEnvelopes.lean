/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic

import DLMFMathlib.Topology.Order.PositiveZero
import DLMF.Bessel.OrderAndZeroProperties
import DLMF.Bessel.OriginAsymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.Bessel.Zeros
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Weighted real Bessel envelopes

The first crossing of `J_nu+Y_nu` is the existing canonical `besselEnvCrit`.
The weight, modulus and unwrapped phase retain the near-origin normalization
needed for simple-pole error bounds. Source: Olver, *Asymptotics and Special
Functions*, Chapter 12, §1, pp. 435–438, and Lemma 4.1, pp. 443–444.
The real origin limits and the first positive `J` zero locate the transition. The
Wronskian makes `-Y/J` decrease to one there, giving the weight, positivity and exact
envelope identities. The defining phase integral is continuous and has its prescribed
derivative beyond the transition. Rotating the normalized complex cylinder vector by
that phase gives a constant equal to one, fixing the exact sine/cosine representation.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology Asymptotics

namespace DLMF.AsymptoticApproximations.Real.BesselEnvelope

open DLMF.Bessel

/-- Olver's Bessel weight `E_nu`, balancing `J_nu` and `Y_nu` before their
first crossing and equal to one afterward. Olver, Chapter 12, §1, pp. 435–436. -/
@[expose]
def weight (ν x : ℝ) : ℝ :=
  if x ≤ besselEnvCrit ν then
    Real.sqrt (-(DLMF.Bessel.besselY ν x).re / (Complex.besselJ ν x).re)
  else 1

/-- The defining two branches of the Bessel weight. -/
theorem weight_def (ν x : ℝ) : weight ν x =
    if x ≤ besselEnvCrit ν then
      Real.sqrt (-(DLMF.Bessel.besselY ν x).re / (Complex.besselJ ν x).re) else 1 := rfl

/-- The Bessel weight is one after its first crossing. -/
theorem weight_of_gt (ν : ℝ) {x : ℝ} (hx : besselEnvCrit ν < x) : weight ν x = 1 := by
  simp [weight, hx.not_ge]

/-- The weighted Bessel modulus `M_nu`. Olver, Chapter 12, §1, p. 436. -/
@[expose]
def modulus (ν x : ℝ) : ℝ :=
  Real.sqrt ((weight ν x * (Complex.besselJ ν x).re) ^ 2 +
    ((DLMF.Bessel.besselY ν x).re / weight ν x) ^ 2)

/-- The defining sum of weighted Bessel squares. -/
theorem modulus_def (ν x : ℝ) : modulus ν x =
    Real.sqrt ((weight ν x * (Complex.besselJ ν x).re) ^ 2 +
      ((DLMF.Bessel.besselY ν x).re / weight ν x) ^ 2) := rfl

/-- The unwrapped weighted Bessel phase, constant `-pi/4` before the crossing.
The positive integral gives the normalized increasing phase after the crossing.
Olver, Chapter 12, §1, pp. 436–437. -/
@[expose]
def phase (ν x : ℝ) : ℝ :=
  if x ≤ besselEnvCrit ν then -Real.pi / 4 else
    -Real.pi / 4 + ∫ t in besselEnvCrit ν..x, 2 / (Real.pi * t * modulus ν t ^ 2)

/-- The defining normalized phase branches. -/
theorem phase_def (ν x : ℝ) : phase ν x =
    if x ≤ besselEnvCrit ν then -Real.pi / 4 else
      -Real.pi / 4 + ∫ t in besselEnvCrit ν..x, 2 / (Real.pi * t * modulus ν t ^ 2) := rfl

/-- The phase is constant up to the first crossing. -/
theorem phase_of_le (ν : ℝ) {x : ℝ} (hx : x ≤ besselEnvCrit ν) :
    phase ν x = -Real.pi / 4 := by
  simp [phase, hx]

/-- The mixed cylinder `J_nu+Y_nu` has negative real part near the positive origin,
including the logarithmic order-zero case. -/
theorem eventually_re_besselJ_add_besselY_neg {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (Complex.besselJ ν x + besselY ν x).re < 0 := by
  rcases hν.eq_or_lt with rfl | hν
  · have hsq : Tendsto (fun x : ℝ => x ^ 2 * |Real.log x|) (𝓝[>] 0) (𝓝 0) := by
      have ht := (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num)).abs
      simpa only [abs_zero, abs_mul, Real.rpow_two, abs_pow, sq_abs, mul_comm] using ht
    have hR := ((continuous_re.tendsto 0).comp
      (besselY_zero_sub_log_isBigO.trans_tendsto hsq)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hlog : Tendsto (fun x : ℝ => Real.log (x / 2)) (𝓝[>] 0) atBot := by
      apply Real.tendsto_log_nhdsGT_zero.comp
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (by fun_prop : Continuous (fun x : ℝ => x / 2)).tendsto 0
          |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact div_pos (show 0 < x from hx) (by norm_num : (0 : ℝ) < 2)
    have hj : Tendsto (fun x : ℝ => (Complex.besselJ 0 x).re) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (Complex.besselJ 0) (0 : ℂ) := by
        simpa only [Int.cast_zero] using (Complex.analyticAt_besselJ_int 0 0).continuousAt
      have ht := hc.tendsto.comp (Complex.continuous_ofReal.tendsto 0 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      simpa only [Complex.besselJ_zero, ite_true, Function.comp_def, one_re]
        using (continuous_re.tendsto _).comp ht
    filter_upwards [hR, hlog.eventually
      (eventually_lt_atBot (-Real.eulerMascheroniConstant - 3 * Real.pi)),
      hj.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin]
      with x hR hL hJ hx
    have hxp : 0 < x := hx
    dsimp only [Function.comp_def] at hR
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log (div_nonneg hxp.le (by norm_num)), ← ofReal_add,
      show (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_mul, sub_re, ofReal_re] at hR
    have hmain : 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) < -6 := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ Real.pi_pos).mpr
      linarith [hL]
    rw [add_re]
    simp only [ofReal_zero]
    linarith
  · have hre : 0 < (ν : ℂ).re := hν
    have hz : (ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr hν.ne'
    have hp : Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (ν : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have ht := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hre).tendsto
      have hx : Tendsto (fun x : ℝ => (x / 2 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous (fun x : ℝ => (x / 2 : ℂ))).tendsto 0
          |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [zero_cpow hz, Function.comp_def] using ht.comp hx
    have hJ := (continuousAt_besselJ_zero hre).tendsto.comp
      (Complex.continuous_ofReal.tendsto 0 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have ht := (hp.mul hJ).add (tendsto_cpow_mul_besselY hν)
    simp only [zero_mul, zero_add] at ht
    have hc : (-Gamma (ν : ℂ) / (Real.pi : ℂ)).re < 0 := by
      rw [Gamma_ofReal, ← ofReal_neg, ← ofReal_div, ofReal_re]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.Gamma_pos_of_pos hν)) Real.pi_pos
    have he := ((continuous_re.tendsto _).comp ht).eventually (gt_mem_nhds hc)
    filter_upwards [he, self_mem_nhdsWithin] with x hx hx0
    have hxp : 0 < x := hx0
    dsimp only [Function.comp_def] at hx
    rw [← mul_add, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (div_nonneg hxp.le (by norm_num)), re_ofReal_mul] at hx
    exact (mul_neg_iff.mp hx).resolve_right
      (fun hbad => (not_lt_of_ge (Real.rpow_nonneg (by positivity) _)) hbad.1) |>.2

/-- The transition is the smallest positive crossing, occurs before every positive
zero of either cylinder function, and has positive `J` and negative `Y` there.
Olver, Chapter 12, §1, pp. 435–436. -/
theorem transition_properties {ν : ℝ} (hν : 0 ≤ ν) :
    0 < besselEnvCrit ν ∧
    Complex.besselJ ν (besselEnvCrit ν) + DLMF.Bessel.besselY ν (besselEnvCrit ν) = 0 ∧
    0 < (Complex.besselJ ν (besselEnvCrit ν)).re ∧
    (DLMF.Bessel.besselY ν (besselEnvCrit ν)).re < 0 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ ν x + DLMF.Bessel.besselY ν x = 0 →
      besselEnvCrit ν ≤ x) ∧
    (∀ x : ℝ, 0 < x → DLMF.Bessel.besselY ν x = 0 → besselEnvCrit ν < x) ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ ν x = 0 → besselEnvCrit ν < x) := by
  let J := fun x : ℝ => (Complex.besselJ ν x).re
  let Y := fun x : ℝ => (besselY ν x).re
  let U := fun x : ℝ => Complex.besselJ ν x + besselY ν x
  let S := {x : ℝ | 0 < x ∧ U x = 0}
  let j := sInf {x : ℝ | 0 < x ∧ Complex.besselJ ν x = 0}
  obtain ⟨hj, hJpos⟩ := sInf_besselJ_zeros_spec (ν := ν) (by linarith)
  have hUreal (x : ℝ) (hx : 0 < x) : U x = ((U x).re : ℂ) := by
    dsimp only [U]
    rw [besselJ_ofReal_eq_re ν x hx, besselY_ofReal_eq_re ν x hx]
    simp only [add_re, ofReal_re, ofReal_add]
  have hUc : ContinuousOn U (Ioi 0) := by
    intro x hx
    exact (((hasDerivAt_besselJ (ν := (ν : ℂ)) (z := (x : ℂ)) (Or.inl hx)).continuousAt.comp
      continuous_ofReal.continuousAt).add
      ((hasDerivAt_besselY (ν : ℂ) (z := (x : ℂ)) (Or.inl hx)).continuousAt.comp
        continuous_ofReal.continuousAt)).continuousWithinAt
  have hUr : ContinuousOn (fun x => (U x).re) (Ioi 0) := continuous_re.comp_continuousOn hUc
  obtain ⟨v, hv, hYv⟩ := exists_besselY_zero_Ioo_of_re_besselJ_pos hj.1 hj.2 hJpos
    (eventually_re_besselY_neg (by linarith : -(1 / 2) < ν))
  have hUv : 0 < (U v).re := by
    dsimp only [U]
    rw [hYv, add_zero]
    exact hJpos v hv
  have hSreal : {x : ℝ | 0 < x ∧ (U x).re = 0} = S := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, by rw [hUreal x hx.1, hx.2, ofReal_zero]⟩
    · intro hx
      exact ⟨hx.1, by rw [hx.2, zero_re]⟩
  have hUcv : ContinuousOn (fun x => (U x).re) (Ioc 0 v) :=
    hUr.mono Ioc_subset_Ioi_self
  have hfirst := hUcv.isLeast_positive_zero_of_eventually_neg hv.1 hUv
    (eventually_re_besselJ_add_besselY_neg hν)
  dsimp only at hfirst
  rw [hSreal] at hfirst
  obtain ⟨_, hXv, hleast, hbefore⟩ := hfirst
  have hXmem : besselEnvCrit ν ∈ S := hleast.1
  have hXj : besselEnvCrit ν < j := hXv.trans hv.2
  have hXJ : 0 < J (besselEnvCrit ν) := hJpos _ ⟨hXmem.1, hXj⟩
  have hXY : Y (besselEnvCrit ν) < 0 := by
    have hh := congrArg Complex.re hXmem.2
    simp only [U, add_re, zero_re] at hh
    dsimp only [J] at hXJ
    dsimp only [Y]
    linarith
  refine ⟨hXmem.1, hXmem.2, hXJ, hXY, ?_, ?_, ?_⟩
  · intro x hx hroot
    exact hleast.2 ⟨hx, hroot⟩
  · intro x hx hroot
    by_contra hn
    have hxX : x ≤ besselEnvCrit ν := not_lt.mp hn
    rcases hxX.eq_or_lt with he | hl
    · rw [he] at hroot
      have hzero : Y (besselEnvCrit ν) = 0 := by dsimp only [Y]; rw [hroot, zero_re]
      exact hXY.ne hzero
    · have hJx := hJpos x ⟨hx, hl.trans hXj⟩
      have hUx := hbefore x ⟨hx, hl⟩
      dsimp only [U] at hUx
      rw [hroot, add_zero] at hUx
      exact (not_lt_of_gt hJx) hUx
  · intro x hx hroot
    by_contra hn
    have hJx := hJpos x ⟨hx, (not_lt.mp hn).trans_lt hXj⟩
    rw [hroot, zero_re] at hJx
    exact (lt_irrefl 0) hJx

/-- The point `X_ν`, the least positive root of `J_ν(x) + Y_ν(x) = 0` used to define the Bessel
envelopes, is strictly increasing in the order `ν ≥ 0`. Olver, Chapter 12, §1, p. 436. -/
theorem strictMonoOn_transition : StrictMonoOn besselEnvCrit (Ici 0) := by
  sorry

/-- Joint continuity in nonnegative order and positive argument.
Olver, Chapter 12, §1, pp. 436–437. -/
theorem continuousOn_weight_modulus :
    ContinuousOn (fun p : ℝ × ℝ => weight p.1 p.2) {p | 0 ≤ p.1 ∧ 0 < p.2} ∧
      ContinuousOn (fun p : ℝ × ℝ => modulus p.1 p.2) {p | 0 ≤ p.1 ∧ 0 < p.2} := by
  sorry

/-- Before the first positive crossing, `J_nu` is positive and `Y_nu` is negative;
the endpoint is included and its two magnitudes agree. -/
theorem transition_signs {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x)
    (hxX : x ≤ besselEnvCrit ν) :
    0 < (Complex.besselJ ν x).re ∧ (besselY ν x).re < 0 := by
  obtain ⟨_, -, -, hYX, -, hYroots, hJroots⟩ := transition_properties hν
  let j := sInf {x : ℝ | 0 < x ∧ Complex.besselJ ν x = 0}
  obtain ⟨hj, hJpos⟩ := sInf_besselJ_zeros_spec (ν := ν) (by linarith)
  have hXj : besselEnvCrit ν < j := hJroots j hj.1 hj.2
  refine ⟨hJpos x ⟨hx, hxX.trans_lt hXj⟩, ?_⟩
  by_contra hn
  have hYx : 0 ≤ (besselY ν x).re := not_lt.mp hn
  have hc : ContinuousOn (fun t : ℝ => (besselY ν t).re) (Icc x (besselEnvCrit ν)) := by
    intro t ht
    exact ((hasDerivAt_besselY (ν : ℂ) (z := (t : ℂ))
      (Or.inl (hx.trans_le ht.1))).real_of_complex).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc' hxX hc ⟨hYX.le, hYx⟩
  have ht0 := hx.trans_le ht.1
  have hzero : besselY ν t = 0 := by
    dsimp only at hyt
    rw [besselY_ofReal_eq_re ν t ht0, hyt, ofReal_zero]
  exact (not_lt_of_ge ht.2) (hYroots t ht0 hzero)

/-- The weight decreases with its positive argument and remains at least one.
Olver, Chapter 12, §1, pp. 436–437. -/
theorem weight_properties {ν : ℝ} (hν : 0 ≤ ν) :
    AntitoneOn (weight ν) (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 1 ≤ weight ν x := by
  let J := fun x : ℝ => (Complex.besselJ ν x).re
  let Y := fun x : ℝ => (besselY ν x).re
  let q := fun x : ℝ => -Y x / J x
  have hX := (transition_properties hν).1
  have hsign (x : ℝ) (hx : x ∈ Ioc 0 (besselEnvCrit ν)) : 0 < J x ∧ Y x < 0 :=
    transition_signs hν hx.1 hx.2
  have hqd (x : ℝ) (hx : x ∈ Ioc 0 (besselEnvCrit ν)) :
      HasDerivAt q (-2 / (Real.pi * x * J x ^ 2)) x := by
    have hJ := (hasDerivAt_besselJ (ν := (ν : ℂ)) (z := (x : ℂ))
      (Or.inl hx.1)).differentiableAt.hasDerivAt.real_of_complex
    have hY := (hasDerivAt_besselY (ν : ℂ) (z := (x : ℂ))
      (Or.inl hx.1)).differentiableAt.hasDerivAt.real_of_complex
    have hW := DLMF.Bessel.Real.wronskian_cylinder_combination ν 1 0 0 1 hx.1
    simp only [one_mul, zero_mul, zero_add, add_zero, mul_one, sub_zero] at hW
    rw [ODE.wronskian, hJ.deriv, hY.deriv] at hW
    apply (hY.neg.div hJ (hsign x hx).1.ne').congr_deriv
    have hJne : (Complex.besselJ ν x).re ≠ 0 := (hsign x hx).1.ne'
    dsimp only [J, Y]
    simp only [Pi.neg_apply]
    field_simp [Real.pi_ne_zero, hx.1.ne', hJne] at hW ⊢
    linear_combination -hW
  have hqmono : AntitoneOn q (Ioc 0 (besselEnvCrit ν)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) ?_ ?_ ?_
    · exact fun x hx => (hqd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hqd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioc 0 (besselEnvCrit ν) := interior_subset hx
      rw [(hqd x hx').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg Real.pi_pos.le hx'.1.le) (sq_nonneg _))
  have hqX : q (besselEnvCrit ν) = 1 := by
    have hc := congrArg Complex.re (transition_properties hν).2.1
    simp only [add_re, zero_re] at hc
    have hden := (hsign _ ⟨hX, le_rfl⟩).1.ne'
    apply (div_eq_one_iff_eq hden).2
    dsimp only [J, Y]
    linear_combination -hc
  have hqone (x : ℝ) (hx : x ∈ Ioc 0 (besselEnvCrit ν)) : 1 ≤ q x := by
    rw [← hqX]
    exact hqmono hx ⟨hX, le_rfl⟩ hx.2
  have hweight (x : ℝ) (hx : x ∈ Ioc 0 (besselEnvCrit ν)) : 1 ≤ weight ν x := by
    rw [weight, ite_eq_left hx.2]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hqone x hx)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hyX : y ≤ besselEnvCrit ν
    · have hxX := hxy.trans hyX
      simp only [weight, ite_eq_left hxX, ite_eq_left hyX]
      exact Real.sqrt_le_sqrt (hqmono ⟨hx, hxX⟩ ⟨hy, hyX⟩ hxy)
    · rw [weight_of_gt ν (lt_of_not_ge hyX)]
      by_cases hxX : x ≤ besselEnvCrit ν
      · exact hweight x ⟨hx, hxX⟩
      · rw [weight_of_gt ν (lt_of_not_ge hxX)]
  · intro x hx
    by_cases hxX : x ≤ besselEnvCrit ν
    · exact hweight x ⟨hx, hxX⟩
    · rw [weight_of_gt ν (lt_of_not_ge hxX)]

/-- For each nonnegative order, the Bessel weight is continuous on the positive axis. -/
theorem continuousOn_weight {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (weight ν) (Ioi 0) := by
  have hX := (transition_properties hν).1
  have hq : ContinuousOn
      (fun x : ℝ => -(besselY ν x).re / (Complex.besselJ ν x).re)
      (Ioc 0 (besselEnvCrit ν)) := by
    intro x hx
    have hJ := (hasDerivAt_besselJ (ν := (ν : ℂ)) (z := (x : ℂ))
      (Or.inl hx.1)).differentiableAt.hasDerivAt.real_of_complex
    have hY := (hasDerivAt_besselY (ν : ℂ) (z := (x : ℂ))
      (Or.inl hx.1)).differentiableAt.hasDerivAt.real_of_complex
    exact (hY.continuousAt.neg.div hJ.continuousAt
      (transition_signs hν hx.1 hx.2).1.ne').continuousWithinAt
  have hqX : -(besselY ν (besselEnvCrit ν)).re /
      (Complex.besselJ ν (besselEnvCrit ν)).re = 1 := by
    apply (div_eq_one_iff_eq (transition_signs hν hX le_rfl).1.ne').2
    have hc := congrArg Complex.re (transition_properties hν).2.1
    simp only [add_re, zero_re] at hc
    linarith
  have hdef : weight ν = (fun x => if x ≤ besselEnvCrit ν then
      Real.sqrt (-(besselY ν x).re / (Complex.besselJ ν x).re) else 1) := rfl
  rw [hdef]
  apply ContinuousOn.if
  · intro x hx
    have he : x = besselEnvCrit ν := by
      have hs : {a : ℝ | a ≤ besselEnvCrit ν} = Iic (besselEnvCrit ν) := rfl
      simpa only [hs, frontier_Iic, mem_singleton_iff] using hx.2
    subst x
    rw [hqX, Real.sqrt_one]
  · have hs : Ioi (0 : ℝ) ∩ closure {x : ℝ | x ≤ besselEnvCrit ν} =
        Ioc 0 (besselEnvCrit ν) := by
      have hs : {a : ℝ | a ≤ besselEnvCrit ν} = Iic (besselEnvCrit ν) := rfl
      rw [hs, closure_Iic]
      rfl
    rw [hs]
    exact Real.continuous_sqrt.comp_continuousOn hq
  · exact continuousOn_const

/-- For each nonnegative order, the weighted Bessel modulus is continuous on the
positive axis. -/
theorem continuousOn_modulus {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (modulus ν) (Ioi 0) := by
  have hJ : ContinuousOn (fun x : ℝ => (Complex.besselJ ν x).re) (Ioi 0) := by
    intro x hx
    exact ((hasDerivAt_besselJ (ν := (ν : ℂ)) (z := (x : ℂ))
      (Or.inl hx)).differentiableAt.hasDerivAt.real_of_complex).continuousAt.continuousWithinAt
  have hY : ContinuousOn (fun x : ℝ => (besselY ν x).re) (Ioi 0) := by
    intro x hx
    exact ((hasDerivAt_besselY (ν : ℂ) (z := (x : ℂ))
      (Or.inl hx)).differentiableAt.hasDerivAt.real_of_complex).continuousAt.continuousWithinAt
  have hw := continuousOn_weight hν
  have hwne (x : ℝ) (hx : x ∈ Ioi 0) : weight ν x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((weight_properties hν).2 x hx))
  exact Real.continuous_sqrt.comp_continuousOn
    (((hw.mul hJ).pow 2).add ((hY.div hw hwne).pow 2))

/-- Raising the nonnegative order by one increases the weight.
Olver, Chapter 12, Lemma 4.1, pp. 443–444. -/
theorem weight_le_succ {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    weight ν x ≤ weight (ν + 1) x := by
  sorry

/-- The weighted modulus is strictly positive throughout its real domain.
Olver, Chapter 12, §1, p. 436. -/
theorem modulus_pos {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) : 0 < modulus ν x := by
  have hw : 0 < weight ν x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((weight_properties hν).2 x hx)
  have hne : (Complex.besselJ ν x).re ≠ 0 ∨ (besselY ν x).re ≠ 0 := by
    by_contra hn
    push Not at hn
    have hW := DLMF.Bessel.Real.wronskian_cylinder_combination ν 1 0 0 1 hx
    simp only [one_mul, zero_mul, zero_add, add_zero, mul_one, sub_zero] at hW
    rw [ODE.wronskian, hn.1, hn.2, zero_mul, zero_mul, sub_self] at hW
    exact (ne_of_gt (by positivity : 0 < 2 / (Real.pi * x))) hW.symm
  apply Real.sqrt_pos.2
  rcases hne with hJ | hY
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hw.ne' hJ))
      (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (div_ne_zero hY hw.ne'))

/-- The weighted modulus agrees with the existing Chapter 2 envelope convention.
Olver, Chapter 12, §1, pp. 436–437; DLMF 2.8.33–2.8.34. -/
theorem modulus_envelope {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    modulus ν x / weight ν x = envelopeJ ν x ∧
      modulus ν x * weight ν x = envelopeY ν x := by
  by_cases hxX : x ≤ besselEnvCrit ν
  · have hJ := (transition_signs hν hx hxX).1
    have hY := (transition_signs hν hx hxX).2
    have hw : 0 < weight ν x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((weight_properties hν).2 x hx)
    have hqpos : 0 ≤ -(besselY ν x).re / (Complex.besselJ ν x).re :=
      (div_pos (neg_pos.2 hY) hJ).le
    have hbal : weight ν x ^ 2 * (Complex.besselJ ν x).re = -(besselY ν x).re := by
      rw [weight, ite_eq_left hxX, Real.sq_sqrt hqpos]
      exact div_mul_cancel₀ _ hJ.ne'
    have hyeq : (besselY ν x).re = -weight ν x ^ 2 * (Complex.besselJ ν x).re := by
      linear_combination hbal
    have hinner : (weight ν x * (Complex.besselJ ν x).re) ^ 2 +
        ((besselY ν x).re / weight ν x) ^ 2 =
        2 * (weight ν x * (Complex.besselJ ν x).re) ^ 2 := by
      rw [hyeq]
      field_simp [hw.ne']
      ring
    have hM : modulus ν x = Real.sqrt 2 * (weight ν x * (Complex.besselJ ν x).re) := by
      rw [modulus, hinner, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos hw hJ)]
    rw [envelopeJ, ite_eq_left hxX, envelopeY, ite_eq_left hxX, hM]
    constructor
    · field_simp [hw.ne']
    · rw [abs_of_neg hY]
      calc
        _ = Real.sqrt 2 * (weight ν x ^ 2 * (Complex.besselJ ν x).re) := by ring
        _ = _ := by rw [hbal]
  · simp [weight, hxX, modulus, envelopeJ, envelopeY]

/-- The integral of the Wronskian phase density from the first crossing is differentiable on
the positive axis, with the density as derivative. -/
private lemma hasDerivAt_phaseIntegral {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    HasDerivAt (fun x => ∫ t in besselEnvCrit ν..x, 2 / (Real.pi * t * modulus ν t ^ 2))
      (2 / (Real.pi * x * modulus ν x ^ 2)) x := by
  let k : ℝ → ℝ := fun x => 2 / (Real.pi * x * modulus ν x ^ 2)
  have hX := (transition_properties hν).1
  have hk : ContinuousOn k (Ioi 0) := by
    exact continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul ((continuousOn_modulus hν).pow 2))
      (fun x hx => mul_ne_zero (mul_ne_zero Real.pi_ne_zero (ne_of_gt hx))
        (pow_ne_zero 2 (modulus_pos hν hx).ne'))
  have hi : IntervalIntegrable k MeasureTheory.volume (besselEnvCrit ν) x := by
    apply ContinuousOn.intervalIntegrable
    apply hk.mono
    intro t ht
    exact (lt_min hX hx).trans_le ht.1
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hk.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hk.continuousAt (Ioi_mem_nhds hx))

/-- The phase is continuous on the positive axis, and has the Wronskian derivative
after the crossing. Olver, Chapter 12, §1, pp. 436–437. -/
theorem phase_properties {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (phase ν) (Ioi 0) ∧ ∀ x : ℝ, besselEnvCrit ν < x →
      deriv (phase ν) x = 2 / (Real.pi * x * modulus ν x ^ 2) := by
  let k : ℝ → ℝ := fun x => 2 / (Real.pi * x * modulus ν x ^ 2)
  let P : ℝ → ℝ := fun x => ∫ t in besselEnvCrit ν..x, k t
  have hX := (transition_properties hν).1
  have hPd (x : ℝ) (hx : 0 < x) : HasDerivAt P (k x) x := hasDerivAt_phaseIntegral hν hx
  have hPc : ContinuousOn P (Ioi 0) :=
    fun x hx => (hPd x hx).continuousAt.continuousWithinAt
  have hdef : phase ν = (fun x => if x ≤ besselEnvCrit ν then -Real.pi / 4
      else -Real.pi / 4 + P x) := rfl
  constructor
  · rw [hdef]
    refine ContinuousOn.if ?_ continuousOn_const ?_
    · intro x hx
      have he : x = besselEnvCrit ν := by
        have hs : {a : ℝ | a ≤ besselEnvCrit ν} = Iic (besselEnvCrit ν) := rfl
        simpa only [hs, frontier_Iic, mem_singleton_iff] using hx.2
      subst x
      simp only [P, intervalIntegral.integral_same, add_zero]
    · exact (continuousOn_const.add hPc).mono inter_subset_left
  · intro x hx
    have he : phase ν =ᶠ[𝓝 x] (fun x => -Real.pi / 4 + P x) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [hdef]
      dsimp only
      exact ite_eq_right (not_le.mpr (show besselEnvCrit ν < t from ht))
    rw [he.deriv_eq]
    exact ((hPd x (hX.trans hx)).const_add (-Real.pi / 4)).deriv

/-- Beyond the first crossing, the unwrapped Bessel phase has the Wronskian derivative. -/
theorem hasDerivAt_phase_of_gt {ν x : ℝ} (hν : 0 ≤ ν)
    (hx : besselEnvCrit ν < x) :
    HasDerivAt (phase ν) (2 / (Real.pi * x * modulus ν x ^ 2)) x := by
  let k : ℝ → ℝ := fun x => 2 / (Real.pi * x * modulus ν x ^ 2)
  let P : ℝ → ℝ := fun x => ∫ t in besselEnvCrit ν..x, k t
  have hX := (transition_properties hν).1
  have hdef : phase ν = (fun x => if x ≤ besselEnvCrit ν then -Real.pi / 4
      else -Real.pi / 4 + P x) := rfl
  have he : phase ν =ᶠ[𝓝 x] (fun x => -Real.pi / 4 + P x) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [hdef]
    dsimp only
    exact ite_eq_right (not_le.mpr (show besselEnvCrit ν < t from ht))
  exact ((hasDerivAt_phaseIntegral hν (hX.trans hx)).const_add
    (-Real.pi / 4)).congr_of_eventuallyEq he

/-- The rotated normalized Bessel pair `e^{-iθ} (J + iY) / M`; it is identically `1` after
the first crossing. -/
private def phaseRotation (ν t : ℝ) : ℂ :=
  Complex.exp (-I * (phase ν t : ℂ)) *
    (((Complex.besselJ ν t).re : ℂ) + I * ((besselY ν t).re : ℂ)) / (modulus ν t : ℂ)

/-- The real parts of `J_ν` and `Y_ν` have the real parts of the complex derivatives as
derivatives on the positive axis. -/
private lemma hasDerivAt_re_besselJ_re_besselY {ν t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (Complex.besselJ ν t).re) (deriv (Complex.besselJ ν) t).re t ∧
      HasDerivAt (fun t : ℝ => (besselY ν t).re) (deriv (besselY ν) t).re t :=
  ⟨(hasDerivAt_besselJ (ν := (ν : ℂ)) (z := (t : ℂ))
      (Or.inl ht)).differentiableAt.hasDerivAt.real_of_complex,
    (hasDerivAt_besselY (ν : ℂ) (z := (t : ℂ))
      (Or.inl ht)).differentiableAt.hasDerivAt.real_of_complex⟩

/-- After the first crossing the modulus is `√(J² + Y²)` and has the corresponding
derivative. -/
private lemma hasDerivAt_modulus_of_gt {ν t : ℝ} (hν : 0 ≤ ν) (ht : besselEnvCrit ν < t) :
    HasDerivAt (modulus ν)
      (((Complex.besselJ ν t).re * (deriv (Complex.besselJ ν) t).re +
        (besselY ν t).re * (deriv (besselY ν) t).re) / modulus ν t) t := by
  let J := fun t : ℝ => (Complex.besselJ ν t).re
  let Y := fun t : ℝ => (besselY ν t).re
  have hX := (transition_properties hν).1
  have hJd := (hasDerivAt_re_besselJ_re_besselY (ν := ν) (hX.trans ht)).1
  have hYd := (hasDerivAt_re_besselJ_re_besselY (ν := ν) (hX.trans ht)).2
  have hMt : modulus ν t = Real.sqrt (J t ^ 2 + Y t ^ 2) := by
    simp only [modulus, weight_of_gt ν ht, one_mul, div_one, J, Y]
  have hsum : 0 < J t ^ 2 + Y t ^ 2 := by
    exact Real.sqrt_pos.mp (hMt ▸ modulus_pos hν (hX.trans ht))
  have hd := ((hJd.fun_pow 2).add (hYd.fun_pow 2)).sqrt hsum.ne'
  have he : modulus ν =ᶠ[𝓝 t] (fun t => Real.sqrt (J t ^ 2 + Y t ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [modulus, weight_of_gt ν hs, one_mul, div_one, J, Y]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  simp only [Pi.add_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  rw [← hMt]
  ring

/-- The phase rotation is continuous from the first crossing on. -/
private lemma continuousOn_phaseRotation {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (phaseRotation ν) (Ici (besselEnvCrit ν)) := by
  have hX := (transition_properties hν).1
  have hsub : Ici (besselEnvCrit ν) ⊆ Ioi 0 := fun t ht => hX.trans_le ht
  have hcJ : ContinuousOn (fun t : ℝ => (Complex.besselJ ν t).re) (Ioi 0) :=
    fun t ht => (hasDerivAt_re_besselJ_re_besselY ht).1.continuousAt.continuousWithinAt
  have hcY : ContinuousOn (fun t : ℝ => (besselY ν t).re) (Ioi 0) :=
    fun t ht => (hasDerivAt_re_besselJ_re_besselY ht).2.continuousAt.continuousWithinAt
  have hI : ContinuousOn (fun _ : ℝ => (I : ℂ)) (Ioi 0) := continuousOn_const
  have hE := (hI.neg.mul
    (continuous_ofReal.comp_continuousOn (phase_properties hν).1)).cexp
  have hZ := (continuous_ofReal.comp_continuousOn hcJ).add
    (hI.mul (continuous_ofReal.comp_continuousOn hcY))
  exact ((hE.mul hZ).div
    (continuous_ofReal.comp_continuousOn (continuousOn_modulus hν))
    (fun t ht => ofReal_ne_zero.mpr (modulus_pos hν ht).ne')).mono hsub

/-- The phase rotation has zero derivative after the first crossing: this is the Wronskian
relation `J Y' - Y J' = 2 / (π t)`. -/
private lemma hasDerivAt_phaseRotation {ν t : ℝ} (hν : 0 ≤ ν) (ht : besselEnvCrit ν < t) :
    HasDerivAt (phaseRotation ν) 0 t := by
  have hX := (transition_properties hν).1
  have hJd := (hasDerivAt_re_besselJ_re_besselY (ν := ν) (hX.trans ht)).1
  have hYd := (hasDerivAt_re_besselJ_re_besselY (ν := ν) (hX.trans ht)).2
  let a := (Complex.besselJ ν t).re
  let b := (besselY ν t).re
  let da := (deriv (Complex.besselJ ν) t).re
  let db := (deriv (besselY ν) t).re
  let m := modulus ν t
  let p := 2 / (Real.pi * t)
  have hm : 0 < m := modulus_pos hν (hX.trans ht)
  have hmsq : m ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp only [m, a, b]
    rw [modulus, weight_of_gt ν ht]
    simp only [one_mul, div_one]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hW : a * db - b * da = p := by
    have hw := DLMF.Bessel.Real.wronskian_cylinder_combination ν 1 0 0 1 (hX.trans ht)
    simp only [one_mul, zero_mul, zero_add, add_zero, mul_one, sub_zero] at hw
    rw [ODE.wronskian, hJd.deriv, hYd.deriv] at hw
    exact hw
  have hphi := (hasDerivAt_phase_of_gt hν ht).ofReal_comp
  have hE := (hphi.const_mul (-I)).cexp
  have hZ := (hJd.ofReal_comp).fun_add ((hYd.ofReal_comp).const_mul I)
  have hd := (hE.fun_mul hZ).div (hasDerivAt_modulus_of_gt hν ht).ofReal_comp
    (ofReal_ne_zero.mpr hm.ne')
  have hin : ((da : ℂ) + I * db) * (m : ℂ) -
      ((a : ℂ) + I * b) * (((a * da + b * db) / m : ℝ) : ℂ) -
      I * (p / m ^ 2 : ℝ) * ((a : ℂ) + I * b) * (m : ℂ) = 0 := by
    rw [← hW]
    apply Complex.ext
    · simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im,
        I_re, I_im, zero_re]
      field_simp [hm.ne']
      linear_combination (m * da) * hmsq
    · simp only [sub_im, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im,
        I_re, I_im, zero_im]
      field_simp [hm.ne']
      linear_combination (m * db) * hmsq
  apply hd.congr_deriv
  have hp : 2 / (Real.pi * t * modulus ν t ^ 2) = p / m ^ 2 := by
    dsimp only [p, m]
    ring
  rw [hp]
  calc
    _ = Complex.exp (-I * (phase ν t : ℂ)) *
        (((da : ℂ) + I * db) * (m : ℂ) -
          ((a : ℂ) + I * b) * (((a * da + b * db) / m : ℝ) : ℂ) -
          I * (p / m ^ 2 : ℝ) * ((a : ℂ) + I * b) * (m : ℂ)) / (m : ℂ) ^ 2 := by
      dsimp only [a, b, da, db, m]
      ring
    _ = 0 := by rw [hin, mul_zero, zero_div]

/-- At the first crossing the phase rotation equals `1`. -/
private lemma phaseRotation_besselEnvCrit {ν : ℝ} (hν : 0 ≤ ν) :
    phaseRotation ν (besselEnvCrit ν) = 1 := by
  let J := fun t : ℝ => (Complex.besselJ ν t).re
  let Y := fun t : ℝ => (besselY ν t).re
  have hX := (transition_properties hν).1
  have hJpos : 0 < J (besselEnvCrit ν) := (transition_properties hν).2.2.1
  have hYeq : Y (besselEnvCrit ν) = -J (besselEnvCrit ν) := by
    have hc := congrArg Complex.re (transition_properties hν).2.1
    simp only [add_re, zero_re] at hc
    dsimp only [J, Y]
    linarith
  have hwX : weight ν (besselEnvCrit ν) = 1 := by
    have hq : -(besselY ν (besselEnvCrit ν)).re /
        (Complex.besselJ ν (besselEnvCrit ν)).re = 1 := by
      apply (div_eq_one_iff_eq hJpos.ne').2
      exact neg_eq_iff_eq_neg.mpr hYeq
    rw [weight, ite_eq_left le_rfl, hq, Real.sqrt_one]
  have hMbase : modulus ν (besselEnvCrit ν) = Real.sqrt 2 * J (besselEnvCrit ν) := by
    have he := (modulus_envelope hν hX).1
    simpa only [hwX, div_one, envelopeJ, ite_eq_left le_rfl, J] using he
  have hE : Complex.exp (-I * ((-Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    rw [show -I * ((-Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hYeq' : (besselY ν (besselEnvCrit ν)).re = -J (besselEnvCrit ν) := hYeq
  rw [phaseRotation, phase_of_le ν le_rfl, hE, hYeq', hMbase]
  push_cast
  field_simp [ofReal_ne_zero.mpr hJpos.ne',
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
  ring_nf
  rw [I_sq]
  ring

/-- The phase rotation is identically `1` from the first crossing on. -/
private lemma phaseRotation_eq_one {ν t : ℝ} (hν : 0 ≤ ν) (ht : besselEnvCrit ν ≤ t) :
    phaseRotation ν t = 1 := by
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (besselEnvCrit ν)).isPreconnected
    (fun t ht => (hasDerivAt_phaseRotation hν ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hasDerivAt_phaseRotation hν ht).deriv)
  have hcl : EqOn (phaseRotation ν) (fun _ => C) (Ici (besselEnvCrit ν)) :=
    Set.EqOn.of_subset_closure hC (continuousOn_phaseRotation hν) continuousOn_const
      Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact ((hcl ht).trans (hcl le_rfl).symm).trans (phaseRotation_besselEnvCrit hν)

/-- The sine/cosine representation fixes the phase without a hidden integer
multiple of `2pi`. Olver, Chapter 12, §1, pp. 436–437. -/
theorem phase_representations {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    (Complex.besselJ ν x).re = modulus ν x / weight ν x * Real.cos (phase ν x) ∧
      (DLMF.Bessel.besselY ν x).re = modulus ν x * weight ν x * Real.sin (phase ν x) := by
  let J := fun t : ℝ => (Complex.besselJ ν t).re
  let Y := fun t : ℝ => (besselY ν t).re
  by_cases hxX : x ≤ besselEnvCrit ν
  · rw [(modulus_envelope hν hx).1, (modulus_envelope hν hx).2,
      envelopeJ, envelopeY, ite_eq_left hxX, ite_eq_left hxX,
      phase_of_le ν hxX, show -Real.pi / 4 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      abs_of_neg (transition_signs hν hx hxX).2]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    constructor
    · linear_combination -((Complex.besselJ ν x).re / 2) * hsq
    · linear_combination -((besselY ν x).re / 2) * hsq
  · have hxX' := lt_of_not_ge hxX
    have hRval : Complex.exp (-I * (phase ν x : ℂ)) * ((J x : ℂ) + I * Y x) =
        (modulus ν x : ℂ) := by
      have he := phaseRotation_eq_one hν hxX'.le
      exact (div_eq_one_iff_eq (ofReal_ne_zero.mpr (modulus_pos hν hx).ne')).mp he
    have hE : Complex.exp ((phase ν x : ℂ) * I) *
        Complex.exp (-I * (phase ν x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show (phase ν x : ℂ) * I + -I * (phase ν x : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hz : (J x : ℂ) + I * Y x =
        (modulus ν x : ℂ) * Complex.exp ((phase ν x : ℂ) * I) := by
      calc
        _ = 1 * ((J x : ℂ) + I * Y x) := by rw [one_mul]
        _ = (Complex.exp ((phase ν x : ℂ) * I) *
            Complex.exp (-I * (phase ν x : ℂ))) * ((J x : ℂ) + I * Y x) := by rw [hE]
        _ = Complex.exp ((phase ν x : ℂ) * I) *
            (Complex.exp (-I * (phase ν x : ℂ)) * ((J x : ℂ) + I * Y x)) := by ring
        _ = _ := by rw [hRval]; ring
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hz
    rw [weight_of_gt ν hxX', div_one, mul_one]
    have hj := congrArg Complex.re hz
    have hy := congrArg Complex.im hz
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      zero_mul, mul_zero, sub_zero, zero_add, add_zero, one_mul, mul_one] at hj hy
    exact ⟨hj, hy⟩

/-- The phase has the standard large-argument normalization with an `O(1/x)` error.
Olver, Chapter 12, §1, p. 437. -/
theorem isBigO_phase_sub_linear {ν : ℝ} (hν : 0 ≤ ν) :
    (fun x : ℝ => phase ν x - (x - Real.pi * ν / 2 - Real.pi / 4)) =O[atTop]
      (fun x : ℝ => x⁻¹) := by
  sorry


end DLMF.AsymptoticApproximations.Real.BesselEnvelope
