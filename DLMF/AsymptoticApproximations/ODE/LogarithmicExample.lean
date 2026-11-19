/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenReal

import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized phase for the logarithmic Liouville–Green example

The square-root expansion in DLMF 2.7.32 has an integrable remainder. Subtracting its tail
from the explicit primitive fixes the phase normalization in DLMF 2.7.33–2.7.34 without an
undetermined integration constant. Its derivative is exactly `sqrt (x+log x)` on `(1,∞)`.
The error-control density is integrable at infinity, and the resulting amplitude and phase
have the prescribed power-exponential asymptotic scale for every real phase multiplier.
-/

public noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology Real
namespace DLMF.AsymptoticApproximations

/-- DLMF 2.7.32: `(x + ln x)^{1/2} = x^{1/2} + ½ x^{-1/2} ln x + O(x^{-3/2} (ln x)²)` as
`x → +∞`. -/
@[dlmf 2.7.E32]
theorem sqrt_add_log_expansion :
    (fun x : ℝ => √(x + Real.log x) - (√x + Real.log x / (2 * √x)))
      =O[atTop] (fun x : ℝ => x ^ (-(3 / 2) : ℝ) * Real.log x ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  let a := Real.sqrt (x + Real.log x)
  let b := Real.sqrt x
  have hb : 0 < b := Real.sqrt_pos.mpr hx0
  have ha : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hb2 : b ^ 2 = x := Real.sq_sqrt hx0.le
  have ha2 : a ^ 2 = x + Real.log x := Real.sq_sqrt (by linarith)
  have hsum : a + b ≠ 0 := by linarith
  have hlog : Real.log x = a ^ 2 - b ^ 2 := by linarith
  have herr : a - (b + Real.log x / (2 * b)) =
      -(Real.log x ^ 2 / (2 * b * (a + b) ^ 2)) := by
    rw [hlog]
    field_simp
    ring
  have hd : 0 < 2 * b * (a + b) ^ 2 := by positivity
  have hden : x * b ≤ 2 * b * (a + b) ^ 2 := by
    have hs : x ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith
  have hp : x ^ (-(3 / 2) : ℝ) = 1 / (x * b) := by
    rw [Real.rpow_neg hx0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow]
    simp only [one_div, b]
  change ‖a - (b + Real.log x / (2 * b))‖ ≤ _
  rw [herr, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), hp]
  calc Real.log x ^ 2 / (2 * b * (a + b) ^ 2) ≤ Real.log x ^ 2 / (x * b) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = 1 / (x * b) * Real.log x ^ 2 := by ring

namespace LogarithmicLiouvilleGreen

/-- The error in the two-term square-root expansion is integrable on every positive
half-line starting at or beyond one. -/
theorem integrableOn_sqrt_sub {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => √(x + Real.log x) -
      (√x + Real.log x / (2 * √x))) (Ioi a) := by
  have hlog : (fun x : ℝ => Real.log x ^ 2) =O[atTop] (fun x => x ^ (1 / 4 : ℝ)) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).isBigO.pow 2
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hO : (fun x : ℝ => √(x + Real.log x) -
      (√x + Real.log x / (2 * √x))) =O[atTop] (fun x => x ^ (-(5 / 4) : ℝ)) := by
    have h := sqrt_add_log_expansion.trans
      ((isBigO_refl (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) atTop).mul hlog)
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  have hc : ContinuousOn (fun x : ℝ => √(x + Real.log x) -
      (√x + Real.log x / (2 * √x))) (Ici a) := by
    have hl : ContinuousOn Real.log (Ici a) := continuousOn_id.log fun x hx => by
      dsimp only [id_eq]
      linarith [mem_Ici.mp hx]
    exact ((continuousOn_id.add hl).sqrt).sub
      (continuousOn_id.sqrt.add (hl.div (continuousOn_const.mul continuousOn_id.sqrt)
        fun x hx => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (by
          linarith [mem_Ici.mp hx])).ne'))
  exact IsBigO.integrableOn_Ioi_of_rpow (by linarith)
    (fun b hb => (hc.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hb) hO
      (by norm_num)

/-- The phase for `w''=(x+log x)w` normalized by its explicit asymptotic primitive.
Its tail integral converges for `x≥1`; no behavior at the totalized values outside that
half-line is asserted. -/
@[expose]
def phase (x : ℝ) : ℝ :=
  2 / 3 * x ^ (3 / 2 : ℝ) + Real.sqrt x * Real.log x - 2 * Real.sqrt x -
    ∫ t in Ioi x, Real.sqrt (t + Real.log t) -
      (Real.sqrt t + Real.log t / (2 * Real.sqrt t))

/-- The defining asymptotically normalized logarithmic phase. -/
theorem phase_def (x : ℝ) : phase x =
    2 / 3 * x ^ (3 / 2 : ℝ) + Real.sqrt x * Real.log x - 2 * Real.sqrt x -
      ∫ t in Ioi x, Real.sqrt (t + Real.log t) -
        (Real.sqrt t + Real.log t / (2 * Real.sqrt t)) := rfl

/-- The phase differs from its displayed two-term primitive by a quantity tending to zero. -/
theorem tendsto_phase_sub :
    Tendsto (fun x => phase x - (2 / 3 * x ^ (3 / 2 : ℝ) +
      Real.sqrt x * Real.log x - 2 * Real.sqrt x)) atTop (𝓝 0) := by
  simpa only [phase, sub_sub_cancel_left, neg_zero, id_eq] using
    (tendsto_integral_Ioi_zero (μ := volume) (f := fun t : ℝ => Real.sqrt (t + Real.log t) -
      (Real.sqrt t + Real.log t / (2 * Real.sqrt t))) tendsto_id).neg

/-- The normalized phase has exactly the positive square-root derivative on `(1,∞)`. -/
theorem hasDerivAt_phase {x : ℝ} (hx : 1 < x) :
    HasDerivAt phase (Real.sqrt (x + Real.log x)) x := by
  have hx0 : 0 < x := by linarith
  have hs := Real.hasDerivAt_sqrt hx0.ne'
  have hp := (hasDerivAt_id x).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx0.ne')
  have hd := ((hp.const_mul (2 / 3)).add (hs.mul (Real.hasDerivAt_log hx0.ne'))).sub
    (hs.const_mul 2)
  have hR : ContinuousAt (fun t : ℝ => Real.sqrt (t + Real.log t) -
      (Real.sqrt t + Real.log t / (2 * Real.sqrt t))) x := by
    exact ((continuousAt_id.add (Real.continuousAt_log hx0.ne')).sqrt).sub
      (Real.continuous_sqrt.continuousAt.add
        ((Real.continuousAt_log hx0.ne').div
          (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
          (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hx0).ne')))
  have hi := LiouvilleGreen.hasDerivAt_integral_Ioi
    (fun c hc => integrableOn_sqrt_sub hc.le) hx hR
  apply (hd.sub hi).congr_deriv
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp only [id_eq]
  field_simp
  nlinarith [Real.sq_sqrt hx0.le]

/-- The normalized logarithmic phase increases without bound at positive infinity. -/
theorem tendsto_phase_atTop : Tendsto phase atTop atTop := by
  have hmain : Tendsto (fun x : ℝ => 2 / 3 * x ^ (3 / 2 : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2 / 3))
  refine tendsto_atTop_mono' atTop ?_ hmain
  have htail := tendsto_phase_sub.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, htail] with x hx ht
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hx)]

/-- The logarithmic coefficient, its elementary derivatives, and the normalized phase give
Liouville–Green data on the positive tail. -/
theorem isLiouvilleGreenData :
    IsLiouvilleGreenData (fun x => x + Real.log x) (fun x => 1 + x⁻¹)
      (fun x => -(x⁻¹ ^ 2)) (fun _ => 0) phase (Ioi 1) := by
  refine ⟨?_, ?_, ?_, ?_, continuousOn_const, fun x hx => hasDerivAt_phase hx⟩
  · intro x hx
    exact add_pos (by linarith [mem_Ioi.mp hx]) (Real.log_pos hx)
  · intro x hx
    convert (hasDerivAt_id x).add (Real.hasDerivAt_log (by
      linarith [mem_Ioi.mp hx])) using 1
    ext y
    rfl
  · intro x hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    simpa only [inv_pow] using (hasDerivAt_inv hx0).const_add 1
  · exact ((continuousOn_id.inv₀ fun x hx => by
      dsimp only [id_eq]
      linarith [mem_Ioi.mp hx]).pow 2).neg

/-- The logarithmic example's error-control density has an integrable negative-power
majorant at positive infinity. -/
theorem isBigO_errorDensity :
    LiouvilleGreen.errorDensity (fun x => x + Real.log x) (fun x => 1 + x⁻¹)
      (fun x => -(x⁻¹ ^ 2)) (fun _ => 0) =O[atTop]
        (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hq : x ≤ x + Real.log x := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hq0 : 0 < x + Real.log x := hx0.trans_le hq
  have hi0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hi1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hi2 : x⁻¹ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x⁻¹ - 1)]
  have h1 : (1 + x⁻¹) ^ 2 ≤ 4 := by nlinarith
  have hp : (x + Real.log x) ^ (-(5 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hx0 hq (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hp' : (x + Real.log x) ^ (-(3 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hq (by norm_num)
  have h0 : 0 ≤ LiouvilleGreen.errorDensity (fun x => x + Real.log x)
      (fun x => 1 + x⁻¹) (fun x => -(x⁻¹ ^ 2)) (fun _ => 0) x := by
    dsimp only [LiouvilleGreen.errorDensity]
    simp only [zero_mul, sub_zero]
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 by positivity) (sq_nonneg x⁻¹)
    nlinarith [Real.rpow_nonneg hq0.le (-(5 / 2) : ℝ),
      Real.rpow_nonneg hq0.le (-(3 / 2) : ℝ),
      mul_nonneg (sq_nonneg (1 + x⁻¹)) (Real.rpow_nonneg hq0.le (-(5 / 2) : ℝ)),
      mul_nonneg h (Real.rpow_nonneg hq0.le (-(3 / 2) : ℝ))]
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  dsimp only [LiouvilleGreen.errorDensity]
  have hpos := Real.rpow_nonneg hq0.le (-(5 / 2) : ℝ)
  have hpos' := Real.rpow_nonneg hq0.le (-(3 / 2) : ℝ)
  have hb := Real.rpow_nonneg hx0.le (-(3 / 2) : ℝ)
  have hfirst := mul_le_mul h1 hp hpos (by norm_num : (0 : ℝ) ≤ 4)
  have hsecond := mul_le_mul hi2 hp' hpos' (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith

/-- Every finite positive-tail reference gives a finite total error-control variation. -/
theorem integrableOn_errorDensity {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun x => |LiouvilleGreen.errorDensity (fun x => x + Real.log x)
      (fun x => 1 + x⁻¹) (fun x => -(x⁻¹ ^ 2)) (fun _ => 0) x|) (Ioi c) := by
  have hcont : ContinuousOn (LiouvilleGreen.errorDensity (fun x => x + Real.log x)
      (fun x => 1 + x⁻¹) (fun x => -(x⁻¹ ^ 2)) (fun _ => 0)) (Ici c) := by
    have hqc : ContinuousOn (fun x : ℝ => x + Real.log x) (Ici c) :=
      continuousOn_id.add (continuousOn_id.log fun x hx => by
        dsimp only [id_eq]
        linarith [mem_Ici.mp hx])
    have hqn : ∀ x ∈ Ici c, x + Real.log x ≠ 0 := fun x hx =>
      (add_pos (by linarith [mem_Ici.mp hx])
        (Real.log_pos (by linarith [mem_Ici.mp hx]))).ne'
    have hq := hqc.rpow_const (p := -(5 / 2 : ℝ)) fun x hx => Or.inl (hqn x hx)
    have hq' := hqc.rpow_const (p := -(3 / 2 : ℝ)) fun x hx => Or.inl (hqn x hx)
    have hi := continuousOn_id.inv₀ fun x (hx : x ∈ Ici c) => by
      dsimp only [id_eq]
      linarith [mem_Ici.mp hx]
    have h : ContinuousOn (fun x : ℝ =>
        5 / 16 * (1 + x⁻¹) ^ 2 * (x + Real.log x) ^ (-(5 / 2) : ℝ) -
          1 / 4 * -(x⁻¹ ^ 2) * (x + Real.log x) ^ (-(3 / 2) : ℝ)) (Ici c) :=
      (((continuousOn_const.mul ((continuousOn_const.add hi).pow 2)).mul hq).sub
      ((continuousOn_const.mul (hi.pow 2).neg).mul hq'))
    refine h.congr fun x hx => ?_
    dsimp only [LiouvilleGreen.errorDensity]
    ring
  have hi := IsBigO.integrableOn_Ioi_of_rpow (by linarith : 0 < c)
    (fun b hb => (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb)
    isBigO_errorDensity (by norm_num : -(3 / 2 : ℝ) < -1)
  exact hi.abs

/-- The Liouville–Green amplitude and the convergent phase correction give the explicit
power-exponential scale, for either sign of the phase and every real fixed multiplier. -/
theorem approximant_isEquivalent (σ : ℝ) :
    liouvilleGreenApproximant (fun x => x + Real.log x) phase σ ~[atTop]
      (fun x : ℝ => x ^ (-(1 / 4) + σ * Real.sqrt x) *
        Real.exp (σ * (2 / 3 * x ^ (3 / 2 : ℝ) - 2 * Real.sqrt x))) := by
  have hf : Tendsto (fun x : ℝ => (x + Real.log x) / x) atTop (𝓝 1) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_add 1
    norm_num only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply, id_eq]
    field_simp
  have hp : Tendsto (fun x : ℝ => ((x + Real.log x) / x) ^ (-(1 / 4) : ℝ))
      atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hf.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl one_ne_zero)
  have he : Tendsto (fun x => Real.exp (σ * (phase x -
      (2 / 3 * x ^ (3 / 2 : ℝ) + Real.sqrt x * Real.log x - 2 * Real.sqrt x))))
      atTop (𝓝 1) := by
    have ht := (Real.continuous_exp.tendsto (σ * 0)).comp
      (tendsto_phase_sub.const_mul σ)
    simpa only [mul_zero, Real.exp_zero, Function.comp_def] using ht
  have hlim : Tendsto (fun x => ((x + Real.log x) / x) ^ (-(1 / 4) : ℝ) *
      Real.exp (σ * (phase x - (2 / 3 * x ^ (3 / 2 : ℝ) +
        Real.sqrt x * Real.log x - 2 * Real.sqrt x)))) atTop (𝓝 1) := by
    simpa only [mul_one] using hp.mul he
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hq : 0 < x + Real.log x := add_pos hx0 (Real.log_pos hx)
  have htarget : x ^ (-(1 / 4 : ℝ) + σ * Real.sqrt x) *
      Real.exp (σ * (2 / 3 * x ^ (3 / 2 : ℝ) - 2 * Real.sqrt x)) =
        x ^ (-(1 / 4 : ℝ)) * Real.exp (σ *
          (2 / 3 * x ^ (3 / 2 : ℝ) + Real.sqrt x * Real.log x - 2 * Real.sqrt x)) := by
    rw [Real.rpow_add hx0, Real.rpow_def_of_pos hx0 (σ * Real.sqrt x), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  dsimp only [liouvilleGreenApproximant, Pi.div_apply]
  rw [htarget, Real.div_rpow hq.le hx0.le]
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 1
  congr 1
  ring

end LogarithmicLiouvilleGreen

end DLMF.AsymptoticApproximations
