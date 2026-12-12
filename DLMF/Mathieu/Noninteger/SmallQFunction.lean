/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.SmallQ
import all DLMF.Mathieu.Noninteger.SmallQCoefficients
import all DLMF.Mathieu.Noninteger.SmallQEigenvalue
import DLMF.Mathieu.Noninteger.CoefficientPaths
import DLMF.Mathieu.Noninteger.ExpSeries
import DLMF.Mathieu.Noninteger.Fourier

/-!
# Small-coupling expansion of the noninteger Mathieu function

A geometric bound on the Fourier ratios controls the tail and the bilinear normalization.
The first five modes then give the function through quadratic order in the coupling.
-/

noncomputable section

open Complex Filter Set Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-- Absorb the geometric part of a tail into the fixed summable weights. -/
private theorem pow_le_scale_pow_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    {d n : ℕ} (h : d ≤ n) : r ^ n ≤ (2 * r) ^ d * (1 / 2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add r, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow,
    show (2 * r) * (1 / 2) = r by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' k) (pow_nonneg hr d)

/-- The integer-indexed tail outside a neighborhood of the central mode. -/
private def mathieuModeTail {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (d : ℕ) (f : ℤ → E) : E :=
  ∑' m : ℤ, if d ≤ m.natAbs then f m else 0

/-- A geometric majorant bounds the sum of the tail by the first omitted power. -/
private theorem norm_mathieuModeTail_le {f : ℤ → ℂ} {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hf : ∀ m : ℤ, ‖f m‖ ≤ M * r ^ m.natAbs) (d : ℕ) :
    ‖mathieuModeTail d f‖ ≤ M * (2 * r) ^ d * ∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs := by
  let C := M * (2 * r) ^ d
  let g (m : ℤ) := if d ≤ m.natAbs then f m else 0
  let w (m : ℤ) := (1 / 2 : ℝ) ^ m.natAbs
  have hc : 0 ≤ C := mul_nonneg hM (pow_nonneg (mul_nonneg zero_le_two hr) d)
  have he (m : ℤ) : ‖g m‖ ≤ C * w m := by
    by_cases hm : d ≤ m.natAbs
    · simpa only [g, ite_eq_left hm, C, w, mul_assoc] using
        (hf m).trans (mul_le_mul_of_nonneg_left (pow_le_scale_pow_half hr hr' hm) hM)
    · simpa only [g, ite_eq_right hm, norm_zero] using mul_nonneg hc (show 0 ≤ w m by
        dsimp only [w]
        positivity)
  have hw : Summable w := CoefficientPath.summable_half_pow_natAbs
  have hC := hw.mul_left C
  have hg := hC.of_nonneg_of_le (fun m => norm_nonneg (g m)) he
  change ‖∑' m, g m‖ ≤ C * ∑' m, w m
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum he hC)

/-- If each successive mode costs a positive power, the tail has the corresponding order. -/
private theorem mathieuModeTail_isBigO_zero {F : ℂ → ℤ → ℂ} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) {p : ℕ} (hp : 0 < p) (d : ℕ)
    (hF : ∀ᶠ q in 𝓝 (0 : ℂ), ∀ m : ℤ, ‖F q m‖ ≤ M * (A * ‖q‖ ^ p) ^ m.natAbs) :
    (fun q => mathieuModeTail d (F q)) =O[𝓝 0] (fun q : ℂ => q ^ (p * d)) := by
  let r (q : ℂ) := A * ‖q‖ ^ p
  let s := ∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs
  have hc : ContinuousAt r 0 := by dsimp only [r]; fun_prop
  have hr : r 0 = 0 := by simp [r, zero_pow hp.ne']
  have hsmall : ∀ᶠ q in 𝓝 (0 : ℂ), r q ≤ 1 / 2 := by
    rw [ContinuousAt, hr] at hc
    exact (hc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  refine IsBigO.of_bound (M * (2 * A) ^ d * s) ?_
  filter_upwards [hF, hsmall] with q hq hq'
  calc
    _ ≤ M * (2 * r q) ^ d * s :=
      norm_mathieuModeTail_le hM (mul_nonneg hA (pow_nonneg (norm_nonneg q) p)) hq' hq d
    _ = _ := by
      rw [show 2 * r q = (2 * A) * ‖q‖ ^ p by dsimp only [r]; ring,
        mul_pow, ← pow_mul, norm_pow]
      ring

/-- The window of modes of distance strictly less than the cutoff. -/
private def mathieuModeWindow (d : ℕ) : Finset ℤ := Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1)

/-- An index belongs to the mode window exactly when its absolute value is below d. -/
private theorem mem_mathieuModeWindow {m : ℤ} {d : ℕ} :
    m ∈ mathieuModeWindow d ↔ m.natAbs < d := by
  rw [mathieuModeWindow, Finset.mem_Icc, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
  omega

/-- Splitting a summable mode series into its finite window and its tail. -/
private theorem tsum_eq_sum_window_add_mathieuModeTail {f : ℤ → ℂ}
    (hf : Summable f) (d : ℕ) :
    ∑' m, f m = (∑ m ∈ mathieuModeWindow d, f m) + mathieuModeTail d f := by
  classical
  let s := mathieuModeWindow d
  let g (m : ℤ) := if m ∈ s then f m else 0
  let h (m : ℤ) := if d ≤ m.natAbs then f m else 0
  have hg₀ (m : ℤ) (hm : m ∉ s) : g m = 0 := by simp [g, hm]
  have hg : Summable g := summable_of_ne_finset_zero hg₀
  have he (m : ℤ) : f m - g m = h m := by
    by_cases hm : m ∈ s
    · have hlt : m.natAbs < d := mem_mathieuModeWindow.mp hm
      simp only [g, h, ite_eq_left hm, ite_eq_right (not_le_of_gt hlt), sub_self]
    · have hge : d ≤ m.natAbs := le_of_not_gt (fun h => hm (mem_mathieuModeWindow.mpr h))
      simp only [g, h, ite_eq_right hm, ite_eq_left hge, sub_zero]
  have hh : Summable h := (hf.sub hg).congr he
  change ∑' m, f m = (∑ m ∈ s, f m) + ∑' m, h m
  calc
    _ = ∑' m, (g m + h m) := tsum_congr fun m => by rw [← he]; ring
    _ = _ := by
      rw [hg.tsum_add hh, tsum_eq_sum hg₀]
      congr 1
      exact Finset.sum_congr rfl fun m hm => by simp [g, hm]

/-- Reflection of the index transfers the leading expansion to negative modes. -/
private theorem mathieuModeRatio_neg_nat_sub_leading_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) :
    (fun q : ℂ => mathieuModeRatio ν (-(m : ℤ)) q - leadingMathieuModeRatio (-ν) m * q ^ m)
      =O[𝓝 0] (fun q : ℂ => q ^ (m + 2)) := by
  simpa only [mathieuModeRatio_neg_order hν] using
    mathieuModeRatio_sub_leading_isBigO_zero (nonintegerOrder_neg hν) m

/-- The sum of squares of the Fourier ratios is the reciprocal of the central square. -/
private theorem hasSum_mathieuModeRatio_sq {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : MathieuNormalSegment ν q) :
    HasSum (fun m => mathieuModeRatio ν m q ^ 2) ((mathieuMeCoeff ν q 0) ^ 2)⁻¹ := by
  have hh := (isMeCoeffSeq_mathieuLambdaData hq).2.2.div_const
    ((mathieuMeCoeff ν q 0) ^ 2)
  rw [one_div] at hh
  exact hh.congr_fun fun m => by
    rw [mathieuModeRatio, div_pow, mathieuMeCoeff_of_not_int hν]

/-- The modes outside the central three contribute only quartic terms to the norm. -/
private theorem mathieuModeRatio_sq_tail_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q => mathieuModeTail 2 (fun m => mathieuModeRatio ν m q ^ 2))
      =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  obtain ⟨C, -, h⟩ := eventually_norm_mathieuModeRatio_le hν
  refine mathieuModeTail_isBigO_zero (M := 1) (A := C ^ 2) zero_le_one (sq_nonneg _)
    (by norm_num : 0 < (2 : ℕ)) 2 ?_
  filter_upwards [h] with q hq m
  rw [norm_pow, one_mul, ← mul_pow, ← pow_mul, mul_comm 2, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hq m) 2

/-- Squaring a linear leading approximation gives a quartic remainder. -/
private theorem sq_sub_linear_sq_isBigO_zero {F : ℂ → ℂ} {a : ℂ}
    (hF : F =O[𝓝 0] (fun q : ℂ => q ^ (1 : ℕ)))
    (ha : (fun q => F q - a * q) =O[𝓝 0] (fun q : ℂ => q ^ 3)) :
    (fun q => (F q) ^ 2 - a ^ 2 * q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  have hh : (fun q => F q + a * q) =O[𝓝 0] (fun q : ℂ => q ^ (1 : ℕ)) :=
    hF.add (by simpa only [pow_one] using isBigO_const_mul_self a (fun q : ℂ => q) (𝓝 0))
  exact (isBigO_mul_pow_at_zero ha hh).congr_left fun q => by ring

/-- Only the two adjacent modes contribute to the sum of squares at second order. -/
private theorem mathieuModeRatio_sq_sum_sub_quadratic_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q : ℂ => (∑' m : ℤ, mathieuModeRatio ν m q ^ 2) -
      (1 + mathieuResolventPowerSum ν 2 * q ^ 2)) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  have hp := sq_sub_linear_sq_isBigO_zero (F := mathieuModeRatio ν 1)
    (a := (mathieuModeGap ν 1)⁻¹)
    (by simpa using mathieuModeRatio_isBigO_zero hν 1)
    (by simpa [leadingMathieuModeRatio] using
      mathieuModeRatio_sub_leading_isBigO_zero hν 1)
  have hm := sq_sub_linear_sq_isBigO_zero (F := mathieuModeRatio ν (-1))
    (a := (mathieuModeGap (-ν) 1)⁻¹)
    (by simpa using mathieuModeRatio_isBigO_zero hν (-1))
    (by simpa [leadingMathieuModeRatio] using
      mathieuModeRatio_neg_nat_sub_leading_isBigO_zero hν 1)
  refine ((hp.add hm).add (mathieuModeRatio_sq_tail_isBigO_zero hν)).congr'
    ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuNormalSegment_zero hν, eventually_mathieuModeRatio_center hν]
    with q hq h0
  have he := tsum_eq_sum_window_add_mathieuModeTail (hasSum_mathieuModeRatio_sq hν hq).summable 2
  rw [show mathieuModeWindow 2 = ({-1, 0, 1} : Finset ℤ) by decide] at he
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), h0, one_pow] at he
  rw [he, mathieuResolventPowerSum]
  ring

/-- The factor relating the central displacement to the sum of ratio squares. -/
private def mathieuNormalizationFactor (ν q : ℂ) : ℂ :=
  -(mathieuMeCoeff ν q 0) ^ 2 / (mathieuMeCoeff ν q 0 + 1)

/-- The central coefficient plus one stays nonzero near zero coupling. -/
private theorem eventually_mathieuMeCoeff_center_add_one_ne_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ᶠ q in 𝓝 (0 : ℂ), mathieuMeCoeff ν q 0 + 1 ≠ 0 :=
  ((continuousAt_mathieuMeCoeff_zero hν 0).add continuousAt_const).eventually_ne
    (by change mathieuMeCoeff ν 0 0 + 1 ≠ 0; rw [(mathieuMeCoeff_zero hν).1]; norm_num)

/-- The bilinear normalization solves the central displacement in terms of the other modes. -/
private theorem eventually_mathieuMeCoeff_center_sub_one_eq {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ᶠ q in 𝓝 (0 : ℂ), mathieuMeCoeff ν q 0 - 1 = mathieuNormalizationFactor ν q *
      ((∑' m : ℤ, mathieuModeRatio ν m q ^ 2) - 1) := by
  filter_upwards [eventually_mathieuNormalSegment_zero hν,
    eventually_mathieuMeCoeff_center_ne_zero hν,
    eventually_mathieuMeCoeff_center_add_one_ne_zero hν]
    with q hq h₀ h₁
  rw [(hasSum_mathieuModeRatio_sq hν hq).tsum_eq, mathieuNormalizationFactor]
  field_simp [h₀, h₁]
  ring

/-- The normalization factor is bounded near zero coupling. -/
private theorem mathieuNormalizationFactor_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuNormalizationFactor ν =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) := by
  have hC := continuousAt_mathieuMeCoeff_zero hν 0
  have h : ContinuousAt (mathieuNormalizationFactor ν) 0 :=
    (hC.pow 2).neg.div (hC.add continuousAt_const) (by rw [(mathieuMeCoeff_zero hν).1]; norm_num)
  simpa only [pow_zero] using h.tendsto.isBigO_one ℂ

/-- The central coefficient differs from one by a quadratic term. -/
private theorem mathieuMeCoeff_center_sub_one_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q : ℂ => mathieuMeCoeff ν q 0 - 1) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
  have h := (mathieuModeRatio_sq_sum_sub_quadratic_isBigO_zero hν).trans
    (isBigO_pow_at_zero_of_le (by norm_num : 2 ≤ 4))
  have hs : (fun q : ℂ => (∑' m : ℤ, mathieuModeRatio ν m q ^ 2) - 1)
      =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    (h.add (isBigO_const_mul_self (mathieuResolventPowerSum ν 2) _ _)).congr_left fun q => by ring
  simpa only [zero_add] using
    (isBigO_mul_pow_at_zero (mathieuNormalizationFactor_isBigO_zero hν) hs).congr'
      (by filter_upwards [eventually_mathieuMeCoeff_center_sub_one_eq hν] with q hq; exact hq.symm)
      (EventuallyEq.refl _ _)

/-- The normalization factor differs from −1/2 by a quadratic error. -/
private theorem mathieuNormalizationFactor_add_half_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q => mathieuNormalizationFactor ν q + 1 / 2) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
  let C (q : ℂ) := mathieuMeCoeff ν q 0
  let W (q : ℂ) := -(2 * C q + 1) / (2 * (C q + 1))
  have hC : ContinuousAt C 0 := continuousAt_mathieuMeCoeff_zero hν 0
  have hW : ContinuousAt W 0 :=
    (((continuousAt_const.mul hC).add continuousAt_const).neg).div
      (continuousAt_const.mul (hC.add continuousAt_const)) (by
        dsimp only [C]
        rw [(mathieuMeCoeff_zero hν).1]
        norm_num)
  have hh := (hW.tendsto.isBigO_one ℂ).mul (mathieuMeCoeff_center_sub_one_isBigO_zero hν)
  simp only [one_mul] at hh
  refine hh.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuMeCoeff_center_add_one_ne_zero hν] with q hq
  dsimp only [C, W, mathieuNormalizationFactor]
  field_simp [hq]
  ring

/-- The normalized central coefficient through quadratic order. -/
private theorem mathieuMeCoeff_center_sub_quadratic_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q => mathieuMeCoeff ν q 0 - (1 - mathieuResolventPowerSum ν 2 / 2 * q ^ 2))
      =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  let B := mathieuResolventPowerSum ν 2
  have h₁ := isBigO_mul_pow_at_zero (mathieuNormalizationFactor_isBigO_zero hν)
    (mathieuModeRatio_sq_sum_sub_quadratic_isBigO_zero hν)
  have h₂ := isBigO_mul_pow_at_zero (mathieuNormalizationFactor_add_half_isBigO_zero hν)
    (isBigO_const_mul_self B (fun q : ℂ => q ^ 2) (𝓝 0))
  refine ((by simpa only [zero_add] using h₁ :
    (fun q => mathieuNormalizationFactor ν q *
      ((∑' m : ℤ, mathieuModeRatio ν m q ^ 2) - (1 + B * q ^ 2))) =O[𝓝 0]
        (fun q : ℂ => q ^ 4)).add h₂).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuMeCoeff_center_sub_one_eq hν] with q hq
  dsimp only [B]
  rw [show mathieuMeCoeff ν q 0 - (1 - mathieuResolventPowerSum ν 2 / 2 * q ^ 2) =
    (mathieuMeCoeff ν q 0 - 1) + mathieuResolventPowerSum ν 2 / 2 * q ^ 2 by ring, hq]
  ring

/-- The exponential associated with the Fourier index. -/
private def mathieuFourierMode (ν z : ℂ) (m : ℤ) : ℂ :=
  Complex.exp (I * (ν + 2 * m) * z)

/-- Exponential growth estimate for a Mathieu Fourier mode. -/
private theorem norm_mathieuFourierMode_le (ν z : ℂ) (m : ℤ) :
    ‖mathieuFourierMode ν z m‖ ≤
      Real.exp (‖ν‖ * ‖z‖) * Real.exp (2 * ‖z‖) ^ m.natAbs := by
  have h := norm_pow_mul_exp_le ν z m (le_rfl (a := ‖z‖)) 0
  have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Nat.cast_natAbs]
  simpa only [mathieuFourierMode, pow_zero, one_mul, Nat.cast_zero, add_zero, habs,
    ← Real.exp_nat_mul, mul_comm (2 * ‖z‖)] using h

/-- The ratio Fourier series sums to the Mathieu function divided by its central coefficient. -/
private theorem hasSum_mathieuModeRatio_fourier {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : MathieuNormalSegment ν q) (z : ℂ) :
    HasSum (fun m => mathieuModeRatio ν m q * mathieuFourierMode ν z m)
      (mathieuMe ν z q / mathieuMeCoeff ν q 0) := by
  refine (((hasSum_mathieuMe hν hq).1 z).2.div_const (mathieuMeCoeff ν q 0)).congr_fun fun m => ?_
  dsimp only [mathieuModeRatio, mathieuFourierMode]
  ring

/-- All modes outside the first five are cubic or smaller, for any fixed argument. -/
private theorem mathieuModeRatio_fourier_tail_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    (fun q => mathieuModeTail 3 (fun m => mathieuModeRatio ν m q * mathieuFourierMode ν z m))
      =O[𝓝 0] (fun q : ℂ => q ^ 3) := by
  let M := Real.exp (‖ν‖ * ‖z‖)
  let A := Real.exp (2 * ‖z‖)
  obtain ⟨C, hC, h⟩ := eventually_norm_mathieuModeRatio_le hν
  refine mathieuModeTail_isBigO_zero (M := M) (A := C * A) (by dsimp only [M]; positivity)
    (mul_nonneg hC.le (by dsimp only [A]; positivity)) (p := 1) zero_lt_one 3 ?_
  filter_upwards [h] with q hq m
  rw [norm_mul, pow_one]
  calc
    _ ≤ (C * ‖q‖) ^ m.natAbs * (M * A ^ m.natAbs) :=
      mul_le_mul (hq m) (norm_mathieuFourierMode_le ν z m) (norm_nonneg _)
        (pow_nonneg (mul_nonneg hC.le (norm_nonneg q)) _)
    _ = _ := by simp only [mul_pow]; ring

/-- The coefficient of the linear term in the Fourier series with central coefficient one. -/
private def mathieuFourierLinearCoeff (ν z : ℂ) : ℂ :=
  leadingMathieuModeRatio ν 1 * mathieuFourierMode ν z 1 +
    leadingMathieuModeRatio (-ν) 1 * mathieuFourierMode ν z (-1)

/-- The quadratic contribution from the modes at distance two. -/
private def mathieuFourierQuadraticCoeff (ν z : ℂ) : ℂ :=
  leadingMathieuModeRatio ν 2 * mathieuFourierMode ν z 2 +
    leadingMathieuModeRatio (-ν) 2 * mathieuFourierMode ν z (-2)

/-- The first five Fourier ratios give a quadratic approximation to the unnormalized function. -/
private theorem mathieuModeRatio_fourier_sub_quadratic_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    (fun q => (∑' m : ℤ, mathieuModeRatio ν m q * mathieuFourierMode ν z m) -
      (mathieuFourierMode ν z 0 + mathieuFourierLinearCoeff ν z * q +
        mathieuFourierQuadraticCoeff ν z * q ^ 2)) =O[𝓝 0] (fun q : ℂ => q ^ 3) := by
  let e := mathieuFourierMode ν z
  have hp := (mathieuModeRatio_sub_leading_isBigO_zero hν 1).const_mul_left (e 1)
  have hm := (mathieuModeRatio_neg_nat_sub_leading_isBigO_zero hν 1).const_mul_left (e (-1))
  have h₂ := isBigO_pow_at_zero_of_le (by norm_num : 3 ≤ 4)
  have hp₂ := ((mathieuModeRatio_sub_leading_isBigO_zero hν 2).const_mul_left (e 2)).trans h₂
  have hm₂ := ((mathieuModeRatio_neg_nat_sub_leading_isBigO_zero hν 2).const_mul_left
    (e (-2))).trans h₂
  refine (((hp.add hm).add (hp₂.add hm₂)).add
    (mathieuModeRatio_fourier_tail_isBigO_zero hν z)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuNormalSegment_zero hν, eventually_mathieuModeRatio_center hν]
    with q hq h0
  have he := tsum_eq_sum_window_add_mathieuModeTail
    (hasSum_mathieuModeRatio_fourier hν hq z).summable 3
  rw [show mathieuModeWindow 3 = ({-2, -1, 0, 1, 2} : Finset ℤ) by decide] at he
  simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), h0, one_mul] at he
  rw [he, mathieuFourierLinearCoeff, mathieuFourierQuadraticCoeff]
  simp only [e, Nat.cast_one, Nat.cast_ofNat, pow_one]
  ring

/-- Multiplying back by the central coefficient gives the normalized function expansion. -/
private theorem mathieuMe_sub_fourier_quadratic_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    (fun q => mathieuMe ν z q - (mathieuFourierMode ν z 0 + mathieuFourierLinearCoeff ν z * q +
      (mathieuFourierQuadraticCoeff ν z -
        mathieuResolventPowerSum ν 2 / 2 * mathieuFourierMode ν z 0) * q ^ 2))
      =O[𝓝 0] (fun q : ℂ => q ^ 3) := by
  let C (q : ℂ) := mathieuMeCoeff ν q 0
  let e := mathieuFourierMode ν z 0
  let L := mathieuFourierLinearCoeff ν z
  let M := mathieuFourierQuadraticCoeff ν z
  let B := mathieuResolventPowerSum ν 2
  have hC : C =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) := by
    simpa only [pow_zero] using (continuousAt_mathieuMeCoeff_zero hν 0).tendsto.isBigO_one ℂ
  have h₁ := isBigO_mul_pow_at_zero (m := 0) (n := 3) hC
    (mathieuModeRatio_fourier_sub_quadratic_isBigO_zero hν z)
  have h₂ := ((mathieuMeCoeff_center_sub_quadratic_isBigO_zero hν).const_mul_left e).trans
    (isBigO_pow_at_zero_of_le (by norm_num : 3 ≤ 4))
  have hLM : (fun q => L * q + M * q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ (1 : ℕ)) := by
    have hL : (fun q => L * q) =O[𝓝 0] (fun q : ℂ => q ^ (1 : ℕ)) := by
      simpa only [pow_one] using isBigO_const_mul_self L (fun q : ℂ => q) (𝓝 0)
    exact hL.add ((isBigO_const_mul_self M (fun q : ℂ => q ^ 2) (𝓝 0)).trans
      (isBigO_pow_at_zero_of_le (by norm_num : 1 ≤ 2)))
  have h₃ := isBigO_mul_pow_at_zero (mathieuMeCoeff_center_sub_one_isBigO_zero hν) hLM
  refine ((h₁.add h₂).add h₃).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuNormalSegment_zero hν,
    eventually_mathieuMeCoeff_center_ne_zero hν] with q hq hc
  have hsum := (hasSum_mathieuModeRatio_fourier hν hq z).tsum_eq
  have he : C q * (∑' m : ℤ, mathieuModeRatio ν m q * mathieuFourierMode ν z m) =
      mathieuMe ν z q := by
    rw [hsum]
    dsimp only [C]
    field_simp [hc]
  rw [← he]
  dsimp only [C, e, L, M, B]
  ring

/-- Evaluate the second resolvent power sum. -/
private theorem mathieuResolventPowerSum_two_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuResolventPowerSum ν 2 = (ν ^ 2 + 1) / (8 * (ν ^ 2 - 1) ^ 2) := by
  have hp : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have hm : -ν + 1 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 1
  have hs : ν ^ 2 - 1 ≠ 0 := by simpa using mathieuOrder_sq_sub_nat_sq_ne_zero hν 1
  norm_num [mathieuResolventPowerSum, mathieuModeGap_eq]
  field_simp [hp, hm, hs]
  ring

/-- Explicit linear coupling coefficient in terms of neighboring Fourier modes. -/
private theorem mathieuFourierLinearCoeff_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    mathieuFourierLinearCoeff ν z =
      -(1 / 4) * (mathieuFourierMode ν z 1 / (ν + 1) - mathieuFourierMode ν z (-1) / (ν - 1)) := by
  have hp : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have hm : ν - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using (hν 1).symm)
  have he : -ν + 1 = -(ν - 1) := by ring
  norm_num [mathieuFourierLinearCoeff, leadingMathieuModeRatio, mathieuModeGap_eq]
  rw [he]
  field_simp [hp, hm]
  ring

/-- Explicit quadratic coupling coefficient in terms of the central and second neighboring modes.
-/
private theorem mathieuFourierQuadraticCoeff_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    mathieuFourierQuadraticCoeff ν z =
      (mathieuFourierMode ν z 2 / ((ν + 1) * (ν + 2)) +
        mathieuFourierMode ν z (-2) / ((ν - 1) * (ν - 2))) / 32 := by
  have hp₁ : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have hp₂ : ν + 2 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 2
  have hm₁ : ν - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using (hν 1).symm)
  have hm₂ : ν - 2 ≠ 0 := sub_ne_zero.mpr (by simpa using (hν 2).symm)
  have he₁ : -ν + 1 = -(ν - 1) := by ring
  have he₂ : -ν + 2 = -(ν - 2) := by ring
  norm_num [mathieuFourierQuadraticCoeff, leadingMathieuModeRatio, mathieuModeGap_eq]
  rw [he₁, he₂]
  field_simp [hp₁, hp₂, hm₁, hm₂]
  ring

end DLMF.Mathieu
