/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
public import DLMF.Bessel.RealPhase

import DLMFMathlib.Topology.Order.PositiveZero
import DLMF.Bessel.OrderAndZeroProperties
import DLMF.Bessel.PhaseOrder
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

/-- Near the origin the infinity-normalized Hankel phase of an order `ν > -1/2` lies in
`(-π/2, 0)`. -/
theorem eventually_realHankelPhase_mem_Ioo_neg {ν : ℝ} (hν : -(1 / 2) < ν) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), realHankelPhase ν x ∈ Ioo (-(Real.pi / 2)) 0 := by
  filter_upwards [eventually_realHankelPhase_mem_Ioo (by linarith : -1 < ν),
    eventually_re_besselY_neg hν, self_mem_nhdsWithin] with x hθ hY hx
  refine ⟨hθ.1, ?_⟩
  by_contra h
  have hs : Real.sin (realHankelPhase ν x) < 0 := by
    rw [sin_realHankelPhase ν hx]
    exact div_neg_of_neg_of_pos hY (norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx))
  exact hs.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp h)
    (hθ.2.le.trans (by linarith [Real.pi_pos])))

/-- At the first crossing the infinity-normalized Hankel phase equals `-π/4`. -/
theorem realHankelPhase_besselEnvCrit {ν : ℝ} (hν : 0 ≤ ν) :
    realHankelPhase ν (besselEnvCrit ν) = -(Real.pi / 4) := by
  obtain ⟨hX, hJY, -, -, -, hYroots, -⟩ := transition_properties hν
  set X := besselEnvCrit ν
  have hH (x : ℝ) (hx : 0 < x) : 0 < ‖hankelH1 ν x‖ :=
    norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx)
  obtain ⟨x₀, ⟨hθ₀, hθ₀'⟩, hx₀⟩ := ((eventually_realHankelPhase_mem_Ioo_neg
    (by linarith : -(1 / 2) < ν)).and (Ioo_mem_nhdsGT hX)).exists
  have hmono := strictMonoOn_realHankelPhase ν
  have hlow : -(Real.pi / 2) < realHankelPhase ν X :=
    hθ₀.trans (hmono hx₀.1 hX hx₀.2)
  have hhigh : realHankelPhase ν X < 0 := by
    by_contra h
    have hc : ContinuousOn (realHankelPhase ν) (Icc x₀ X) := fun t ht =>
      (hasDerivAt_realHankelPhase ν (hx₀.1.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hx₀.2.le hc ⟨hθ₀'.le, not_lt.mp h⟩
    have ht0 : 0 < t := hx₀.1.trans_le ht.1
    have hs := sin_realHankelPhase ν ht0
    rw [hzero, Real.sin_zero, eq_comm, div_eq_zero_iff, or_iff_left (hH t ht0).ne'] at hs
    exact (hYroots t ht0 (by rw [besselY_ofReal_eq_re ν t ht0, hs, ofReal_zero])).not_ge ht.2
  have hsum : Real.cos (realHankelPhase ν X) + Real.sin (realHankelPhase ν X) = 0 := by
    rw [cos_realHankelPhase ν hX, sin_realHankelPhase ν hX, ← add_div]
    have h := congrArg Complex.re hJY
    rw [add_re, zero_re] at h
    rw [h, zero_div]
  have hs : Real.sin (realHankelPhase ν X + Real.pi / 4) = 0 := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (Real.sqrt 2 / 2) * hsum
  have hz := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  linarith

/-- The point `X_ν`, the least positive root of `J_ν(x) + Y_ν(x) = 0` used to define the Bessel
envelopes, is strictly increasing in the order `ν ≥ 0`. Olver, Chapter 12, §1, p. 436. -/
theorem strictMonoOn_transition : StrictMonoOn besselEnvCrit (Ici 0) := by
  intro ν hν μ hμ hνμ
  have hXν := (transition_properties hν).1
  have hXμ := (transition_properties hμ).1
  have h := realHankelPhase_lt_of_lt hνμ hXν
    (fun ρ hρ => eventually_realHankelPhase_mem_Ioo_neg (by linarith))
  rw [realHankelPhase_besselEnvCrit hν, ← realHankelPhase_besselEnvCrit hμ] at h
  exact ((strictMonoOn_realHankelPhase μ).lt_iff_lt hXν hXμ).mp h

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

/-- The first crossing depends continuously on the nonnegative order. -/
theorem continuousWithinAt_besselEnvCrit {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ContinuousWithinAt besselEnvCrit (Ici 0) ν₀ := by
  have hX₀ := (transition_properties hν₀).1
  have hθ := realHankelPhase_besselEnvCrit hν₀
  have hmono₀ := strictMonoOn_realHankelPhase ν₀
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      exact ha0.trans_lt (transition_properties hν).1
    have hlt : realHankelPhase ν₀ a < -(π / 4) := hθ ▸ hmono₀ ha0 hX₀ ha
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_realHankelPhase_in_order ha0).continuousAt.eventually (gt_mem_nhds hlt))]
      with ν hν hlt'
    have hXν := (transition_properties hν).1
    rw [← realHankelPhase_besselEnvCrit hν] at hlt'
    exact ((strictMonoOn_realHankelPhase ν).lt_iff_lt ha0 hXν).mp hlt'
  · have hb0 : 0 < b := hX₀.trans hb
    have hlt : -(π / 4) < realHankelPhase ν₀ b := hθ ▸ hmono₀ hX₀ hb0 hb
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_realHankelPhase_in_order hb0).continuousAt.eventually (lt_mem_nhds hlt))]
      with ν hν hlt'
    have hXν := (transition_properties hν).1
    rw [← realHankelPhase_besselEnvCrit hν] at hlt'
    exact ((strictMonoOn_realHankelPhase ν).lt_iff_lt hXν hb0).mp hlt'

/-- `Re J_ν(x)` is jointly continuous at every point with positive argument. -/
theorem continuousAt_re_besselJ_pair {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => (Complex.besselJ q.1 q.2).re) p := by
  have hc : ContinuousAt (fun q : ℂ × ℂ => Complex.besselJ q.1 q.2) ((p.1 : ℂ), (p.2 : ℂ)) :=
    continuousOn_besselJ.continuousAt (prod_mem_nhds univ_mem
      (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr hp)))
  exact continuous_re.continuousAt.comp
    (hc.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ))) (by fun_prop))

/-- `Re Y_ν(x)` is jointly continuous at every point with positive argument. -/
theorem continuousAt_re_besselY_pair {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => (besselY q.1 q.2).re) p := by
  have hc := continuousAt_besselY (p.1 : ℂ) (ofReal_mem_slitPlane.mpr hp)
  exact continuous_re.continuousAt.comp
    (hc.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ))) (by fun_prop))

/-- Joint continuity in nonnegative order and positive argument.
Olver, Chapter 12, §1, pp. 436–437. -/
theorem continuousOn_weight_modulus :
    ContinuousOn (fun p : ℝ × ℝ => weight p.1 p.2) {p | 0 ≤ p.1 ∧ 0 < p.2} ∧
      ContinuousOn (fun p : ℝ × ℝ => modulus p.1 p.2) {p | 0 ≤ p.1 ∧ 0 < p.2} := by
  set S := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2}
  have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1 p.2) S := by
    rintro ⟨ν₀, x₀⟩ ⟨hν₀, hx₀⟩
    have hJ := continuousAt_re_besselJ_pair (p := (ν₀, x₀)) hx₀
    have hY := continuousAt_re_besselY_pair (p := (ν₀, x₀)) hx₀
    have hfst : Tendsto Prod.fst (𝓝[S] (ν₀, x₀)) (𝓝[Ici 0] ν₀) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousWithinAt.tendsto,
        eventually_nhdsWithin_of_forall fun p hp => hp.1⟩
    have hXt : Tendsto (fun p : ℝ × ℝ => p.2 - besselEnvCrit p.1) (𝓝[S] (ν₀, x₀))
        (𝓝 (x₀ - besselEnvCrit ν₀)) :=
      continuous_snd.continuousWithinAt.tendsto.sub
        ((continuousWithinAt_besselEnvCrit hν₀).tendsto.comp hfst)
    rcases lt_trichotomy x₀ (besselEnvCrit ν₀) with hlt | heq | hgt
    · have hev : ∀ᶠ p in 𝓝[S] (ν₀, x₀), p.2 ≤ besselEnvCrit p.1 :=
        (hXt.eventually (gt_mem_nhds (sub_neg.mpr hlt))).mono fun p hp => by
          linarith
      have hJ0 := (transition_signs hν₀ hx₀ hlt.le).1
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun p : ℝ × ℝ => Real.sqrt (-(besselY p.1 p.2).re / (Complex.besselJ p.1 p.2).re))
        ?_ (hev.mono fun p hp => ite_eq_left hp) (ite_eq_left hlt.le)
      exact (Real.continuous_sqrt.continuousAt.comp
        (hY.neg.div hJ hJ0.ne')).continuousWithinAt
    · have hJ0 := (transition_signs hν₀ hx₀ heq.le).1
      have hq1 : -(besselY ν₀ x₀).re / (Complex.besselJ ν₀ x₀).re = 1 := by
        apply (div_eq_one_iff_eq hJ0.ne').2
        have hc := congrArg Complex.re (transition_properties hν₀).2.1
        rw [← heq] at hc
        simp only [add_re, zero_re] at hc
        linarith
      have hg : Tendsto (fun p : ℝ × ℝ =>
          Real.sqrt (-(besselY p.1 p.2).re / (Complex.besselJ p.1 p.2).re))
          (𝓝[S] (ν₀, x₀)) (𝓝 1) := by
        simpa only [Function.comp_def, Pi.div_apply, Pi.neg_apply, hq1, Real.sqrt_one] using
          (Real.continuous_sqrt.continuousAt.comp (hY.neg.div hJ hJ0.ne')).continuousWithinAt
            (s := S) |>.tendsto
      show Tendsto (fun p : ℝ × ℝ => weight p.1 p.2) _ (𝓝 (weight ν₀ x₀))
      rw [weight_def, ite_eq_left heq.le, hq1, Real.sqrt_one]
      exact (hg.mono_left inf_le_left).if (tendsto_const_nhds.mono_left inf_le_left)
    · have hev : ∀ᶠ p in 𝓝[S] (ν₀, x₀), besselEnvCrit p.1 < p.2 :=
        (hXt.eventually (lt_mem_nhds (sub_pos.mpr hgt))).mono fun p hp => by
          linarith
      refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => (1 : ℝ))
        continuousWithinAt_const (hev.mono fun p hp => weight_of_gt _ hp) (weight_of_gt _ hgt)
  refine ⟨hw, fun p hp => ?_⟩
  have hwp := hw p hp
  have hne : weight p.1 p.2 ≠ 0 := by linarith [(weight_properties hp.1).2 p.2 hp.2]
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    (((hwp.mul (continuousAt_re_besselJ_pair hp.2).continuousWithinAt).pow 2).add
      (((continuousAt_re_besselY_pair hp.2).continuousWithinAt.div hwp hne).pow 2))

/-- Raising the nonnegative order by one increases the weight.
Olver, Chapter 12, Lemma 4.1, pp. 443–444. -/
theorem weight_le_succ {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    weight ν x ≤ weight (ν + 1) x := by
  have hν1 : 0 ≤ ν + 1 := by linarith
  by_cases hxX : x ≤ besselEnvCrit ν
  · have hX1 : x ≤ besselEnvCrit (ν + 1) :=
      hxX.trans (strictMonoOn_transition hν hν1 (by linarith)).le
    rw [weight, ite_eq_left hxX, weight, ite_eq_left hX1]
    have hJ := (transition_signs hν hx hxX).1
    have hJ1 := (transition_signs hν1 hx hX1).1
    have hW := congrArg Complex.re
      (besselJ_succ_mul_besselY_sub (ν : ℂ) (ofReal_mem_slitPlane.mpr hx))
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
      besselJ_ofReal_eq_re (ν + 1) x hx, besselY_ofReal_eq_re ν x hx,
      besselJ_ofReal_eq_re ν x hx, besselY_ofReal_eq_re (ν + 1) x hx,
      show (2 : ℂ) / (Real.pi * x) = ((2 / (Real.pi * x) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ofReal_re, ofReal_re] at hW
    have hpos : 0 < 2 / (Real.pi * x) := by positivity
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hJ hJ1]
    linarith
  · rw [weight_of_gt ν (lt_of_not_ge hxX)]
    exact (weight_properties hν1).2 x hx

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

open MeasureTheory in
/-- The infinity-normalized real Hankel phase differs from its leading affine term by
`O(1/x)`. -/
theorem isBigO_realHankelPhase_sub_leading (ν : ℝ) :
    (fun x : ℝ => realHankelPhase ν x - realHankelLeadingPhase ν x) =O[atTop]
      (fun x : ℝ => x⁻¹) := by
  obtain ⟨C, hb⟩ := (isBigO_one_sub_realHankelPhaseDeriv ν).bound
  obtain ⟨a, ha⟩ := eventually_atTop.mp hb
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max a 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_right a 1).trans hx)
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(2 : ℝ))) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul C
  have hle : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖1 - realHankelPhaseDeriv ν t‖ ≤ C * t ^ (-(2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hx0.trans ht
    have h := ha t (((le_max_left a 1).trans hx).trans ht.le)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h
  have hI := norm_integral_le_of_norm_le hint hle
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx0] at hI
  simp only [realHankelPhase, add_sub_cancel_left]
  refine hI.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), show (-(2 : ℝ) + 1) = -1 by norm_num,
    Real.rpow_neg_one]
  ring

/-- Beyond the first crossing the weighted phase is the infinity-normalized Hankel phase. -/
theorem phase_eq_realHankelPhase {ν x : ℝ} (hν : 0 ≤ ν) (hx : besselEnvCrit ν < x) :
    phase ν x = realHankelPhase ν x := by
  have hX := (transition_properties hν).1
  set X := besselEnvCrit ν
  have hM (t : ℝ) (ht : X < t) : modulus ν t ^ 2 = ‖hankelH1 ν t‖ ^ 2 := by
    have ht0 : 0 < t := hX.trans ht
    rw [modulus, weight_of_gt ν ht, one_mul, div_one, Real.sq_sqrt (by positivity),
      Complex.sq_norm, Complex.normSq_apply, re_hankelH1_ofReal ν ht0, im_hankelH1_ofReal ν ht0]
    ring
  have hd (t : ℝ) (ht : t ∈ Ioi X) :
      HasDerivAt (fun s => phase ν s - realHankelPhase ν s) 0 t := by
    have h := (hasDerivAt_phase_of_gt hν ht).sub (hasDerivAt_realHankelPhase ν (hX.trans ht))
    refine h.congr_deriv ?_
    rw [realHankelPhaseDeriv, hM t ht, sub_self]
  have hc : ∀ t ∈ Ioi X, phase ν t - realHankelPhase ν t = phase ν x - realHankelPhase ν x :=
    fun t ht => isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi X).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht hx
  have hcont : ContinuousAt (fun s => phase ν s - realHankelPhase ν s) X :=
    ((phase_properties hν).1.continuousAt (Ioi_mem_nhds hX)).sub
      (hasDerivAt_realHankelPhase ν hX).continuousAt
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi X))
  have hlim' : Tendsto (fun s => phase ν s - realHankelPhase ν s) (𝓝[>] X)
      (𝓝 (phase ν x - realHankelPhase ν x)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hc t ht).symm)
  have he := tendsto_nhds_unique hlim hlim'
  rw [phase_of_le ν le_rfl, realHankelPhase_besselEnvCrit hν] at he
  linarith

/-- The phase has the standard large-argument normalization with an `O(1/x)` error.
Olver, Chapter 12, §1, p. 437. -/
theorem isBigO_phase_sub_linear {ν : ℝ} (hν : 0 ≤ ν) :
    (fun x : ℝ => phase ν x - (x - Real.pi * ν / 2 - Real.pi / 4)) =O[atTop]
      (fun x : ℝ => x⁻¹) := by
  refine (isBigO_realHankelPhase_sub_leading ν).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (besselEnvCrit ν)] with x hx
  rw [phase_eq_realHankelPhase hν hx, realHankelLeadingPhase]
  ring_nf


end DLMF.AsymptoticApproximations.Real.BesselEnvelope
