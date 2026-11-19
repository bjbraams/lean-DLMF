/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Generalized.Properties
public import DLMF.Bessel.Basic.LogarithmicCalculus

import TauCeti.Analysis.Complex.RealIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted Bessel normalizations for generalized Airy functions

The logarithmic generalized Airy phase retains its unwrapped argument. The modified-Bessel
representation of the recessive solution and the ordinary-Bessel representation of the
negative-argument pair continue throughout the principal slit plane. Exact prefactor and
error-scale identities preserve the normalizations in DLMF 9.13.9–9.13.12.

The positive-axis identities are continued with TauCeti's
`AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq` from
`TauCeti.Analysis.Complex.RealIdentity`.
-/

public noncomputable section
open Complex Filter Set Asymptotics
open scoped Real Topology
namespace DLMF.Airy

/-- The logarithmic lift of the generalized Airy phase argument, obtained by continuing
the positive real logarithm of its positive scale factor and using the principal `log z`.
At zero its value is the real logarithm of that scale factor. -/
@[expose]
def generalizedAiryLogZeta (n : ℕ) (z : ℂ) : ℂ :=
  (Real.log (2 * generalizedAiryOrder n) : ℂ) +
    ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) * log z

/-- The explicit logarithmic phase normalization. -/
theorem generalizedAiryLogZeta_def (n : ℕ) (z : ℂ) :
    generalizedAiryLogZeta n z = (Real.log (2 * generalizedAiryOrder n) : ℂ) +
      ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) * log z := rfl

/-- Exponentiating the logarithmic phase recovers the original generalized Airy argument. -/
theorem exp_generalizedAiryLogZeta (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    exp (generalizedAiryLogZeta n z) = generalizedAiryZeta n z := by
  have hp : 0 < 2 * generalizedAiryOrder n := mul_pos two_pos (generalizedAiryOrder_pos n)
  have hc : ((2 * generalizedAiryOrder n : ℝ) : ℂ) = 2 / ((n : ℂ) + 2) := by
    simp only [generalizedAiryOrder]
    push_cast
    ring
  rw [generalizedAiryLogZeta_def, exp_add, ← ofReal_exp, Real.exp_log hp, hc,
    generalizedAiryZeta, cpow_def_of_ne_zero hz]
  congr 2
  push_cast
  ring

/-- The lifted phase angle is the unwrapped positive multiple of the original argument. -/
theorem im_generalizedAiryLogZeta (n : ℕ) (z : ℂ) :
    (generalizedAiryLogZeta n z).im = ((n : ℝ) + 2) / 2 * arg z := by
  simp only [generalizedAiryLogZeta_def, add_im, ofReal_im, mul_im, ofReal_re,
    log_im, zero_mul, add_zero, zero_add]

/-- On the positive real axis the logarithmic lift is the principal phase logarithm. -/
theorem generalizedAiryLogZeta_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryLogZeta n x = log (generalizedAiryZeta n x) := by
  rw [← exp_generalizedAiryLogZeta n (ofReal_ne_zero.mpr hx.ne')]
  have hi : (generalizedAiryLogZeta n x).im = 0 := by
    rw [im_generalizedAiryLogZeta, arg_ofReal_of_nonneg hx.le, mul_zero]
  rw [log_exp (by rw [hi]; linarith [Real.pi_pos]) (by rw [hi]; exact Real.pi_pos.le)]

/-- The logarithmic phase is analytic on the original principal slit plane. -/
theorem analyticOnNhd_generalizedAiryLogZeta (n : ℕ) :
    AnalyticOnNhd ℂ (generalizedAiryLogZeta n) slitPlane := by
  intro z hz
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_clog hz))

/-- The positive-real modified-Bessel representation continues to the slit plane when
its argument is retained on the logarithmic lift of the generalized Airy phase. -/
theorem generalizedAiryA_eq_besselKOnLog (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    generalizedAiryA n z = 2 * (generalizedAiryOrder n : ℂ) / π *
      sin ((generalizedAiryOrder n : ℂ) * π) * z ^ (1 / 2 : ℂ) *
        DLMF.Bessel.besselKOnLog (generalizedAiryOrder n : ℂ) (generalizedAiryLogZeta n z) := by
  let F := fun z => 2 * (generalizedAiryOrder n : ℂ) / π *
    sin ((generalizedAiryOrder n : ℂ) * π) * z ^ (1 / 2 : ℂ) *
      DLMF.Bessel.besselKOnLog (generalizedAiryOrder n : ℂ) (generalizedAiryLogZeta n z)
  have hA : AnalyticOnNhd ℂ (generalizedAiryA n) slitPlane :=
    fun z _ => (generalizedAiryA_entire n).analyticAt z
  have hF : AnalyticOnNhd ℂ F slitPlane := by
    intro z hz
    have hK := (DLMF.Bessel.analyticOnNhd_cylinderOnLog.2.2.2
      (generalizedAiryOrder n, generalizedAiryLogZeta n z) (mem_univ _)).comp_of_eq
        (analyticAt_const.prod (analyticOnNhd_generalizedAiryLogZeta n z hz)) rfl
    exact (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)).mul hK
  -- TauCeti's slit-plane identity principle continues the positive-axis formula.
  apply AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq hA hF ?_ hz
  intro x hx
  have hζ : generalizedAiryZeta n x ∈ slitPlane := by
    rw [generalizedAiryZeta_ofReal n hx]
    exact ofReal_mem_slitPlane.mpr (by
      have hp := generalizedAiryOrder_pos n
      positivity)
  dsimp only [F]
  rw [generalizedAiryLogZeta_ofReal n hx, DLMF.Bessel.besselKOnLog_log _ hζ]
  exact generalizedAiryA_bessel hx

/-- The lifted modified-Bessel normalization gives the exact generalized Airy recessive
power and exponential factor without replacing the lifted half-power by a principal one. -/
theorem generalizedAiry_recessive_factor (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (((generalizedAiryOrder n : ℂ) / π) ^ (1 / 2 : ℂ) *
      z ^ (-(n : ℂ) / 4) * exp (-generalizedAiryZeta n z)) *
        ((Real.sqrt (2 / π) : ℂ) *
          exp (generalizedAiryLogZeta n z / 2 + generalizedAiryZeta n z)) =
      2 * (generalizedAiryOrder n : ℂ) / π * z ^ (1 / 2 : ℂ) := by
  let p := generalizedAiryOrder n
  have hp : 0 < p := generalizedAiryOrder_pos n
  have hπ : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 2 * p := mul_pos two_pos hp
  have hhalf : exp (generalizedAiryLogZeta n z / 2) =
      (Real.sqrt (2 * p) : ℂ) * z ^ (((n : ℂ) + 2) / 4) := by
    have heq : generalizedAiryLogZeta n z / 2 =
        ((Real.log (2 * p) / 2 : ℝ) : ℂ) + (((n : ℂ) + 2) / 4) * log z := by
      rw [generalizedAiryLogZeta_def]
      dsimp only [p]
      push_cast
      ring
    rw [heq, exp_add]
    have he : exp ((Real.log (2 * p) / 2 : ℝ) : ℂ) = (Real.sqrt (2 * p) : ℂ) := by
      rw [← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc]
      congr 2
      ring
    rw [he, cpow_def_of_ne_zero hz]
    congr 2
    ring
  have hcoef : ((p : ℂ) / π) ^ (1 / 2 : ℂ) *
      (Real.sqrt (2 / π) : ℂ) * (Real.sqrt (2 * p) : ℂ) = 2 * p / π := by
    have hroot : ((p : ℂ) / π) ^ (1 / 2 : ℂ) = (Real.sqrt (p / π) : ℂ) := by
      rw [show (p : ℂ) / π = ((p / Real.pi : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← ofReal_cpow (div_nonneg hp.le hπ.le), ← Real.sqrt_eq_rpow]
    rw [hroot]
    have hr : Real.sqrt (p / π) * Real.sqrt (2 / π) * Real.sqrt (2 * p) = 2 * p / π := by
      calc
        _ = (Real.sqrt 2) ^ 2 * (Real.sqrt p) ^ 2 / (Real.sqrt π) ^ 2 := by
          rw [Real.sqrt_div hp.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [(Real.sqrt_pos.mpr hπ).ne']
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt hp.le, Real.sq_sqrt hπ.le]
    exact_mod_cast hr
  have hzpow : z ^ (-(n : ℂ) / 4) * z ^ (((n : ℂ) + 2) / 4) = z ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hz]
    congr 1
    ring
  have hE : exp (-generalizedAiryZeta n z) * exp (generalizedAiryZeta n z) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  change ((p : ℂ) / π) ^ (1 / 2 : ℂ) * z ^ (-(n : ℂ) / 4) *
    exp (-generalizedAiryZeta n z) * ((Real.sqrt (2 / π) : ℂ) *
      exp (generalizedAiryLogZeta n z / 2 + generalizedAiryZeta n z)) = _
  rw [exp_add, hhalf]
  calc
    _ = (((p : ℂ) / π) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / π) : ℂ) *
        (Real.sqrt (2 * p) : ℂ)) *
      (z ^ (-(n : ℂ) / 4) * z ^ (((n : ℂ) + 2) / 4)) *
        (exp (-generalizedAiryZeta n z) * exp (generalizedAiryZeta n z)) := by ring
    _ = _ := by rw [hcoef, hzpow, hE, mul_one]

/-- For odd degree, the negative-argument generalized Airy pair is the sum and difference
of lifted first-kind Bessel functions throughout the principal slit plane. -/
theorem generalizedAiry_negative_eq_besselJOnLog {n : ℕ} (hn : Odd n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    generalizedAiryA n (-z) = (generalizedAiryOrder n : ℂ) * z ^ (1 / 2 : ℂ) *
      (DLMF.Bessel.besselJOnLog (-(generalizedAiryOrder n : ℂ)) (generalizedAiryLogZeta n z) +
        DLMF.Bessel.besselJOnLog (generalizedAiryOrder n : ℂ) (generalizedAiryLogZeta n z)) ∧
    generalizedAiryB n (-z) = (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) *
      z ^ (1 / 2 : ℂ) *
        (DLMF.Bessel.besselJOnLog (-(generalizedAiryOrder n : ℂ)) (generalizedAiryLogZeta n z) -
          DLMF.Bessel.besselJOnLog (generalizedAiryOrder n : ℂ) (generalizedAiryLogZeta n z)) := by
  let p : ℂ := generalizedAiryOrder n
  let F := fun z => p * z ^ (1 / 2 : ℂ) *
    (DLMF.Bessel.besselJOnLog (-p) (generalizedAiryLogZeta n z) +
      DLMF.Bessel.besselJOnLog p (generalizedAiryLogZeta n z))
  let G := fun z => p ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) *
    (DLMF.Bessel.besselJOnLog (-p) (generalizedAiryLogZeta n z) -
      DLMF.Bessel.besselJOnLog p (generalizedAiryLogZeta n z))
  have hJ (ν : ℂ) : AnalyticOnNhd ℂ
      (fun z => DLMF.Bessel.besselJOnLog ν (generalizedAiryLogZeta n z)) slitPlane := by
    intro z hz
    have hj : AnalyticAt ℂ (fun p : ℂ × ℂ => DLMF.Bessel.besselJOnLog p.1 p.2)
        (ν, generalizedAiryLogZeta n z) :=
      DLMF.Bessel.analyticOnNhd_besselJOnLog _ (mem_univ _)
    have hp : AnalyticAt ℂ (fun w : ℂ => (ν, generalizedAiryLogZeta n w)) z :=
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ν) z).prod
        (analyticOnNhd_generalizedAiryLogZeta n z hz)
    have hcomp := AnalyticAt.comp (f := fun w : ℂ => (ν, generalizedAiryLogZeta n w))
      (x := z) hj hp
    simpa only [Function.comp_def] using hcomp
  have hsqrt : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) slitPlane :=
    fun z hz => analyticAt_id.cpow analyticAt_const hz
  have hF : AnalyticOnNhd ℂ F slitPlane :=
    (analyticOnNhd_const.mul hsqrt).mul ((hJ (-p)).add (hJ p))
  have hG : AnalyticOnNhd ℂ G slitPlane :=
    (analyticOnNhd_const.mul hsqrt).mul ((hJ (-p)).sub (hJ p))
  have hA : AnalyticOnNhd ℂ (fun z => generalizedAiryA n (-z)) slitPlane :=
    fun z _ => ((generalizedAiryA_entire n).comp differentiable_neg).analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => generalizedAiryB n (-z)) slitPlane :=
    fun z _ => ((generalizedAiryB_entire n).comp differentiable_neg).analyticAt z
  have hζ {x : ℝ} (hx : 0 < x) : generalizedAiryZeta n x ∈ slitPlane := by
    rw [generalizedAiryZeta_ofReal n hx]
    exact ofReal_mem_slitPlane.mpr (by
      have hp := generalizedAiryOrder_pos n
      positivity)
  constructor
  · apply AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq hA hF ?_ hz
    intro x hx
    dsimp only [F]
    rw [generalizedAiryLogZeta_ofReal n hx, DLMF.Bessel.besselJOnLog_log _ (hζ hx),
      DLMF.Bessel.besselJOnLog_log _ (hζ hx)]
    simpa only [ite_eq_left hn] using (generalizedAiryA_negative (n := n) hx)
  · apply AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq hB hG ?_ hz
    intro x hx
    dsimp only [G]
    rw [generalizedAiryLogZeta_ofReal n hx, DLMF.Bessel.besselJOnLog_log _ (hζ hx),
      DLMF.Bessel.besselJOnLog_log _ (hζ hx)]
    have h := generalizedAiryB_negative (n := n) hx
    rw [ite_eq_left hn, mul_cpow_ofReal_nonneg (generalizedAiryOrder_pos n).le hx.le] at h
    exact h

/-- The two lifted first-kind Bessel normalizations give the generalized Airy oscillatory
power factors, retaining the same logarithmic branch throughout the slit plane. -/
theorem generalizedAiry_oscillatory_factors (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (generalizedAiryOrder n : ℂ) * z ^ (1 / 2 : ℂ) *
      ((Real.sqrt (2 / π) : ℂ) * exp (-generalizedAiryLogZeta n z / 2)) =
        (((generalizedAiryOrder n : ℂ) / π) ^ (1 / 2 : ℂ)) * z ^ (-(n : ℂ) / 4) ∧
    (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) *
      ((Real.sqrt (2 / π) : ℂ) * exp (-generalizedAiryLogZeta n z / 2)) =
        1 / (π : ℂ) ^ (1 / 2 : ℂ) * z ^ (-(n : ℂ) / 4) := by
  let p : ℂ := generalizedAiryOrder n
  let L := generalizedAiryLogZeta n z
  let ζ := generalizedAiryZeta n z
  let a : ℂ := Real.sqrt (2 / π)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha2 : a ^ 2 = 2 / π := by
    dsimp only [a]
    rw [← ofReal_pow, Real.sq_sqrt (div_nonneg (by norm_num) Real.pi_pos.le)]
    push_cast
    rfl
  have hE : exp (-ζ) * exp (L / 2 + ζ) * exp (-L / 2) = 1 := by
    rw [← exp_add, ← exp_add, show -ζ + (L / 2 + ζ) + -L / 2 = 0 by ring, exp_zero]
  have hfirst : p * z ^ (1 / 2 : ℂ) * (a * exp (-L / 2)) =
      (p / π) ^ (1 / 2 : ℂ) * z ^ (-(n : ℂ) / 4) := by
    have h := generalizedAiry_recessive_factor n hz
    calc
      _ = (π / 2 * a * exp (-L / 2)) *
          (((p / π) ^ (1 / 2 : ℂ) * z ^ (-(n : ℂ) / 4) * exp (-ζ)) *
            (a * exp (L / 2 + ζ))) := by
        rw [h]
        field_simp [hπ]
        dsimp only [p]
        ring
      _ = (π / 2 * a ^ 2) * ((p / π) ^ (1 / 2 : ℂ) * z ^ (-(n : ℂ) / 4)) *
          (exp (-ζ) * exp (L / 2 + ζ) * exp (-L / 2)) := by ring
      _ = _ := by rw [ha2, hE]; field_simp [hπ]
  refine ⟨hfirst, ?_⟩
  have hp : p ≠ 0 := generalizedAiryOrder_ne_zero n
  have hpp : p ^ (-1 / 2 : ℂ) * p = p ^ (1 / 2 : ℂ) := by
    conv_lhs => rhs; rw [← cpow_one p]
    rw [← cpow_add _ _ hp]
    congr 1
    ring
  have hc : p ^ (-1 / 2 : ℂ) * (p / π) ^ (1 / 2 : ℂ) = 1 / (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [div_cpow_ofReal_nonneg (generalizedAiryOrder_pos n).le Real.pi_pos.le]
    calc
      _ = (p ^ (-1 / 2 : ℂ) * p ^ (1 / 2 : ℂ)) / (π : ℂ) ^ (1 / 2 : ℂ) := by ring
      _ = _ := by rw [← cpow_add _ _ hp]; norm_num
  calc
    _ = p ^ (-1 / 2 : ℂ) * (p * z ^ (1 / 2 : ℂ) * (a * exp (-L / 2))) := by
      rw [← hpp]
      ring
    _ = _ := by rw [hfirst, ← mul_assoc, hc]

/-- The absolute logarithmic Bessel remainder scale becomes the original generalized
Airy power envelope for both comparison amplitudes. -/
theorem generalizedAiry_oscillatory_error_scales (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖(generalizedAiryOrder n : ℂ) * z ^ (1 / 2 : ℂ)‖ *
      Real.exp (|(generalizedAiryZeta n z).im| - 3 / 2 * (generalizedAiryLogZeta n z).re) =
      (‖((generalizedAiryOrder n : ℂ) / π) ^ (1 / 2 : ℂ)‖ / Real.sqrt (2 / π)) *
        ‖z ^ (-(n : ℂ) / 4) / generalizedAiryZeta n z‖ *
          Real.exp |(generalizedAiryZeta n z).im| ∧
    ‖(generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ)‖ *
      Real.exp (|(generalizedAiryZeta n z).im| - 3 / 2 * (generalizedAiryLogZeta n z).re) =
      (‖1 / (π : ℂ) ^ (1 / 2 : ℂ)‖ / Real.sqrt (2 / π)) *
        ‖z ^ (-(n : ℂ) / 4) / generalizedAiryZeta n z‖ *
          Real.exp |(generalizedAiryZeta n z).im| := by
  let L := generalizedAiryLogZeta n z
  let ζ := generalizedAiryZeta n z
  let Z := z ^ (-(n : ℂ) / 4)
  let a := Real.sqrt (2 / π)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hscale : ‖((a : ℂ) * exp (-L / 2)) / ζ‖ =
      a * Real.exp (-(3 / 2) * L.re) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      norm_exp, show ζ = exp L from (exp_generalizedAiryLogZeta n hz).symm, norm_exp]
    have hRe : (-L / 2).re = -L.re / 2 := by norm_num [Complex.div_re]
    rw [hRe]
    calc
      _ = a * Real.exp (-L.re / 2 - L.re) := by rw [Real.exp_sub]; ring
      _ = _ := by congr 2; ring
  have h (P C : ℂ)
      (hP : P * ((a : ℂ) * exp (-L / 2)) = C * Z) :
      ‖P‖ * Real.exp (|ζ.im| - 3 / 2 * L.re) =
        (‖C‖ / a) * ‖Z / ζ‖ * Real.exp |ζ.im| := by
    have hn : ‖P‖ * ‖((a : ℂ) * exp (-L / 2)) / ζ‖ = ‖C‖ * ‖Z / ζ‖ := by
      calc
        _ = ‖(P * ((a : ℂ) * exp (-L / 2))) / ζ‖ := by
          simp only [norm_div, norm_mul]
          ring
        _ = ‖(C * Z) / ζ‖ := congrArg (fun w : ℂ => ‖w / ζ‖) hP
        _ = _ := by simp only [norm_div, norm_mul]; ring
    rw [hscale] at hn
    have he : Real.exp (|ζ.im| - 3 / 2 * L.re) =
        Real.exp |ζ.im| * Real.exp (-(3 / 2) * L.re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ((‖P‖ * (a * Real.exp (-(3 / 2) * L.re))) / a) * Real.exp |ζ.im| := by
        rw [he]
        field_simp [ha.ne']
      _ = _ := by rw [hn]; ring
  exact ⟨h _ _ (generalizedAiry_oscillatory_factors n hz).1,
    h _ _ (generalizedAiry_oscillatory_factors n hz).2⟩

end DLMF.Airy
