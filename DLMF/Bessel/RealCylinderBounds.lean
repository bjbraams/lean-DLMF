/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.OriginAsymptotics
import DLMF.Bessel.Asymptotics
import DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Global bounds for order-zero cylinder functions

The functions `√x J₀(x)` and `√x Y₀(x)` tend to zero at the origin and are bounded
on the nonnegative real axis. The logarithmic origin expansion and the large-argument
Hankel expansion control the two endpoints; continuity controls the intervening compact set.
Multiplication by the argument cancels the order-zero logarithmic and order-one singularities,
including arbitrary positive real rescalings.
-/

public noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace DLMF.Bessel

/-- The weighted function `√x Y₀(x)` tends to zero at the positive endpoint. -/
theorem tendsto_sqrt_mul_besselY_zero_nhds_zero :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * besselY 0 x) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun x : ℝ => x ^ 2 * |Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num)).abs
    simpa only [abs_zero, abs_mul, Real.rpow_two, abs_pow, sq_abs, mul_comm]
      using h
  have hrem := besselY_zero_sub_log_isBigO.trans_tendsto hsq
  have hlog : Tendsto (fun x : ℝ => Real.sqrt x * Real.log (x / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
    have h' : Tendsto (fun x : ℝ => Real.sqrt x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow, mul_comm] using h
    have ht := h'.sub (hs.mul_const (Real.log 2))
    simp only [zero_mul, sub_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxp : 0 < x := hx
    rw [Real.log_div hxp.ne' (by norm_num), mul_sub]
  have hc : Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
      (log (x / 2 : ℂ) + Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) := by
    have ht := hlog.add (hs.mul_const Real.eulerMascheroniConstant)
    simp only [zero_mul, zero_add] at ht
    have h := (Complex.continuous_ofReal.tendsto 0).comp ht
    simp only [ofReal_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxp : 0 < x := hx
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log (div_nonneg hxp.le (by norm_num))]
    simp only [Function.comp_def, ofReal_add, ofReal_mul]
    ring
  have hsC := (Complex.continuous_ofReal.tendsto 0).comp hs
  have h := (hsC.mul hrem).add (hc.const_mul (2 / (Real.pi : ℂ)))
  simp only [ofReal_zero, mul_zero, add_zero] at h
  apply h.congr
  intro x
  simp only [Function.comp_def]
  ring


/-- The weighted function `√x J₀(x)` tends to zero at the positive endpoint. -/
theorem tendsto_sqrt_mul_besselJ_zero_nhds_zero :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * besselJ 0 x) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ofReal_zero] using
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hJ : Continuous (fun x : ℝ => besselJ 0 x) := by
    simp only [besselJ_eq_regularized, cpow_zero, zero_add, one_mul]
    exact (continuous_iff_continuousAt.mpr
      (fun z => (analyticAt_regularized0F1 1 z).continuousAt)).comp (by fun_prop)
  simpa only [zero_mul] using hs.mul
    ((hJ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))

/-- A positive constant bounds both `√x ‖J₀(x)‖` and `√x ‖Y₀(x)‖` for all
nonnegative real arguments, including the totalized value at zero. -/
theorem exists_pos_sqrt_mul_norm_besselJ_besselY_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      Real.sqrt x * ‖besselJ 0 x‖ ≤ C ∧ Real.sqrt x * ‖besselY 0 x‖ ≤ C := by
  have hbounded {f : ℝ → ℂ}
      (hf : (fun x : ℝ => f x) =O[atTop] (fun x : ℝ => x ^ (-(1 / 2) : ℝ))) :
      IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖(Real.sqrt x : ℂ) * f x‖) := by
    have hs : (fun x : ℝ => (Real.sqrt x : ℂ)) =O[atTop]
        (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [norm_real, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.sqrt_eq_rpow]
      exact le_rfl
    have h := hs.mul hf
    have h' : (fun x : ℝ => (Real.sqrt x : ℂ) * f x) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      apply h.congr' (EventuallyEq.refl _ _) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx]
      norm_num
    exact (isBigO_one_iff (F := ℝ)).mp h'
  have hJ : ContinuousOn (fun x : ℝ => (Real.sqrt x : ℂ) * besselJ 0 x) (Ioi 0) := by
    intro x hx
    exact ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.mul
      ((hasDerivAt_besselJ (ν := 0) (z := (x : ℂ)) (Or.inl hx)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hY : ContinuousOn (fun x : ℝ => (Real.sqrt x : ℂ) * besselY 0 x) (Ioi 0) := by
    intro x hx
    exact ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.mul
      ((hasDerivAt_besselY 0 (z := (x : ℂ)) (Or.inl hx)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨Cj, hCj, hj⟩ := hJ.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
    tendsto_sqrt_mul_besselJ_zero_nhds_zero
    (hbounded (besselJ_isBigO_rpow_atTop 0))
  obtain ⟨Cy, hCy, hy⟩ := hY.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
    tendsto_sqrt_mul_besselY_zero_nhds_zero
    (hbounded (besselY_isBigO_rpow_atTop 0))
  refine ⟨Cj + Cy, add_pos hCj hCy, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp only [Real.sqrt_zero, zero_mul]
    exact ⟨(add_pos hCj hCy).le, (add_pos hCj hCy).le⟩
  · have hjx := hj x hx
    have hyx := hy x hx
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hjx hyx
    exact ⟨hjx.trans (le_add_of_nonneg_right hCy.le),
      hyx.trans (le_add_of_nonneg_left hCj.le)⟩


/-- A constant independent of positive scale `w` bounds both scaled order-zero cylinder
solutions by `C / √w` after multiplication by `√x`, uniformly for `x ≥ 0`. -/
theorem exists_pos_sqrt_mul_norm_besselJ_besselY_zero_mul_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ x : ℝ, 0 ≤ x →
      Real.sqrt x * ‖besselJ 0 (w * x)‖ ≤ C / Real.sqrt w ∧
      Real.sqrt x * ‖besselY 0 (w * x)‖ ≤ C / Real.sqrt w := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_sqrt_mul_norm_besselJ_besselY_zero_le
  refine ⟨C, hC, fun w hw x hx => ?_⟩
  obtain ⟨hJ, hY⟩ := hbound (w * x) (mul_nonneg hw.le hx)
  rw [Real.sqrt_mul hw.le] at hJ hY
  push_cast at hJ hY
  constructor
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hw)).mpr
    nlinarith [hJ]
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hw)).mpr
    nlinarith [hY]

/-- The Wronskian-normalized order-zero cylinder Green determinant is bounded by `C / w`
for every positive scale `w` and nonnegative pair of arguments. -/
theorem exists_pos_norm_bessel_zero_green_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ x : ℝ, 0 ≤ x →
      ∀ t : ℝ, 0 ≤ t →
      ‖(Real.pi / 2 : ℂ) * (Real.sqrt x : ℂ) * (Real.sqrt t : ℂ) *
        (besselJ 0 (w * x) * besselY 0 (w * t) -
          besselY 0 (w * x) * besselJ 0 (w * t))‖ ≤ C / w := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_sqrt_mul_norm_besselJ_besselY_zero_mul_le
  refine ⟨Real.pi * C ^ 2, mul_pos Real.pi_pos (sq_pos_of_pos hC), fun w hw x hx t ht => ?_⟩
  obtain ⟨hjx, hyx⟩ := hbound w hw x hx
  obtain ⟨hjt, hyt⟩ := hbound w hw t ht
  have hJY := mul_le_mul hjx hyt
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (div_nonneg hC.le (Real.sqrt_nonneg _))
  have hYJ := mul_le_mul hyx hjt
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (div_nonneg hC.le (Real.sqrt_nonneg _))
  have he : C / Real.sqrt w * (C / Real.sqrt w) = C ^ 2 / w := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hw.le]
    rw [← sq]
  rw [he] at hJY hYJ
  have hnorm := norm_sub_le (besselJ 0 (w * x) * besselY 0 (w * t))
    (besselY 0 (w * x) * besselJ 0 (w * t))
  simp only [norm_mul] at hnorm
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_ofNat,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.pi / 2 * Real.sqrt x * Real.sqrt t *
        ‖besselJ 0 (w * x) * besselY 0 (w * t) -
          besselY 0 (w * x) * besselJ 0 (w * t)‖ ≤
      Real.pi / 2 * Real.sqrt x * Real.sqrt t *
        (‖besselJ 0 (w * x)‖ * ‖besselY 0 (w * t)‖ +
          ‖besselY 0 (w * x)‖ * ‖besselJ 0 (w * t)‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = Real.pi / 2 *
      ((Real.sqrt x * ‖besselJ 0 (w * x)‖) *
          (Real.sqrt t * ‖besselY 0 (w * t)‖) +
        (Real.sqrt x * ‖besselY 0 (w * x)‖) *
          (Real.sqrt t * ‖besselJ 0 (w * t)‖)) := by ring
    _ ≤ Real.pi / 2 * (C ^ 2 / w + C ^ 2 / w) :=
      mul_le_mul_of_nonneg_left (add_le_add hJY hYJ) (by positivity)
    _ = Real.pi * C ^ 2 / w := by ring


/-- Multiplication by the argument removes the order-zero logarithmic singularity. -/
theorem tendsto_mul_besselY_zero_nhds_zero :
    Tendsto (fun t : ℝ => (t : ℂ) * besselY 0 t) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (Real.sqrt t : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sqrt
    simpa only [Real.sqrt_zero, ofReal_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hs.mul tendsto_sqrt_mul_besselY_zero_nhds_zero
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← mul_assoc, ← ofReal_mul, Real.mul_self_sqrt ht.le]
/-- For a positive real frequency, multiplication by the argument removes the scaled
order-zero logarithmic singularity at the positive endpoint. -/
theorem tendsto_mul_besselY_zero_scaled_nhds_zero {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ => (t : ℂ) * besselY 0 ((w : ℂ) * t)) (𝓝[>] 0) (𝓝 0) := by
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hscale : Tendsto (fun t : ℝ => w * t) (𝓝[>] 0) (𝓝[>] 0) := by
    nth_rw 1 [← comap_mulLeft_nhdsGT_zero hw]
    exact tendsto_comap
  have h := (tendsto_mul_besselY_zero_nhds_zero.comp hscale).const_mul (w : ℂ)⁻¹
  simp only [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    dsimp only [Function.comp_def]
    push_cast
    field_simp [hw0]
/-- For a positive real frequency, the order-one singularity has limit `-2/(πw)`
after multiplication by the argument at the positive endpoint. -/
theorem tendsto_mul_besselY_one_scaled_nhds_zero {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ => (t : ℂ) * besselY 1 ((w : ℂ) * t))
      (𝓝[>] 0) (𝓝 (-2 / ((Real.pi : ℂ) * w))) := by
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hscale : Tendsto (fun t : ℝ => w * t) (𝓝[>] 0) (𝓝[>] 0) := by
    nth_rw 1 [← comap_mulLeft_nhdsGT_zero hw]
    exact tendsto_comap
  have h := ((tendsto_cpow_mul_besselY (ν := 1) (by norm_num)).comp
    hscale).const_mul (2 / (w : ℂ))
  simp only [ofReal_one, cpow_one, Gamma_one] at h
  convert h using 1
  · funext t
    dsimp only [Function.comp_def]
    push_cast
    field_simp [hw0]
  · field_simp [hw0]

end DLMF.Bessel
