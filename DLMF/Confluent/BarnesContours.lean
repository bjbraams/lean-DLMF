/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContour
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import DLMFMathlib.Analysis.Complex.BarnesRightClosure
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.VerticalStrips
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import DLMF.Gamma.VerticalBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# Kummer Barnes integrals with finite pole-separating deformations

Kristensson, *Second Order Differential Equations*, Chapter 7, Theorem 7.2,
p. 127. The full admissible upper-parameter range is retained through a contour
with finite deformations; a straight separating line need not exist. The
regularized normalization permits every lower parameter, including reciprocal
Gamma zeros. The vertical estimates use TauCeti's Stirling formula on fixed
vertical strips. Piecewise-`C¹` integrability on the central path and the
exponential decay of the two tails give locally uniform truncation.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

namespace DLMF.Confluent

/-- The Kummer Barnes kernel. The contour avoids the two numerator pole families;
`(-z)^s` uses the principal logarithm on the left-half-plane argument domain.
Kristensson, Chapter 7, Theorem 7.2, p. 127. -/
@[expose]
def kummerBarnesIntegrand (a c z s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (-s) / Gamma (c + s) * (-z) ^ s

/-- The defining Gamma quotient for the Kummer Barnes kernel. -/
theorem kummerBarnesIntegrand_def (a c z s : ℂ) :
    kummerBarnesIntegrand a c z s =
      Gamma (a + s) * Gamma (-s) / Gamma (c + s) * (-z) ^ s := rfl

/-- Vertical Stirling's formula with the imaginary shift absorbed in the constant. -/
private theorem exists_abs_log_norm_Gamma_shifted_vertical_sub_le (q : ℂ) (σ : ℝ) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ |y| →
      Gamma (q + ((σ : ℂ) + I * y)) ≠ 0 ∧
      |Real.log ‖Gamma (q + ((σ : ℂ) + I * y))‖ -
        ((q.re + σ - 1 / 2) * Real.log |y| - Real.pi * |y| / 2 +
          Real.log (2 * Real.pi) / 2)| ≤ C := by
  -- Use TauCeti's vertical Stirling estimate and absorb the fixed imaginary shift.
  obtain ⟨A, T, hStirling⟩ :=
    TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le (q.re + σ) (q.re + σ)
  let Y := 2 * (|q.im| + |T| + 1)
  refine ⟨|A| + |q.re + σ - 1 / 2| * Real.log 2 + Real.pi / 2 * |q.im|,
    Y, by positivity, by dsimp only [Y]; linarith [abs_nonneg q.im, abs_nonneg T], ?_⟩
  intro y hy
  let s := q + ((σ : ℂ) + I * y)
  have hy₀ : 0 < |y| := by
    dsimp only [Y] at hy
    linarith [abs_nonneg q.im, abs_nonneg T]
  have hsr : s.re = q.re + σ := by simp [s]
  have hsi : s.im = q.im + y := by simp [s]
  have hdiff : abs (|s.im| - |y|) ≤ |q.im| := by
    rw [hsi]
    simpa only [add_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (q.im + y) y
  have him₁ : 1 ≤ |s.im| := by
    dsimp only [Y] at hy
    linarith [(abs_le.1 hdiff).1, abs_nonneg q.im, abs_nonneg T]
  have himT : T ≤ |s.im| := by
    dsimp only [Y] at hy
    linarith [(abs_le.1 hdiff).1, abs_nonneg q.im, le_abs_self T]
  have hs₀ : s.im ≠ 0 := abs_pos.1 (zero_lt_one.trans_le him₁)
  have hΓ₀ : Gamma s ≠ 0 := Gamma_ne_zero fun _ h => hs₀ (by simpa using congrArg im h)
  refine ⟨hΓ₀, ?_⟩
  have hS := hStirling s (by rw [hsr]; exact Set.left_mem_Icc.2 le_rfl) himT
  have hS' : |Real.log ‖Gamma s‖ -
      ((q.re + σ - 1 / 2) * Real.log |s.im| - Real.pi * |s.im| / 2 +
        Real.log (2 * Real.pi) / 2)| ≤ |A| := by
    rw [hsr] at hS
    refine hS.trans ((div_le_div_of_nonneg_right (le_abs_self A)
      (abs_nonneg _)).trans ?_)
    exact div_le_self (abs_nonneg _) him₁
  have hlog : abs (Real.log |s.im| - Real.log |y|) ≤ Real.log 2 := by
    have hlo : 2⁻¹ * |y| ≤ |s.im| := by
      dsimp only [Y] at hy
      linarith [(abs_le.1 hdiff).1, abs_nonneg T]
    have hhi : |s.im| ≤ 2 * |y| := by
      dsimp only [Y] at hy
      linarith [(abs_le.1 hdiff).2, abs_nonneg T]
    have h₁ := Real.log_le_log (by positivity : 0 < 2⁻¹ * |y|) hlo
    have h₂ := Real.log_le_log (zero_lt_one.trans_le him₁) hhi
    rw [Real.log_mul (by norm_num) hy₀.ne', Real.log_inv] at h₁
    rw [Real.log_mul (by norm_num) hy₀.ne'] at h₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let P : ℝ := q.re + σ - 1 / 2
  let S : ℝ → ℝ := fun t => P * Real.log |t| - Real.pi * |t| / 2 +
    Real.log (2 * Real.pi) / 2
  have hK : |S s.im - S y| ≤ |P| * Real.log 2 + Real.pi / 2 * |q.im| := by
    have he : S s.im - S y = P * (Real.log |s.im| - Real.log |y|) -
        Real.pi / 2 * (|s.im| - |y|) := by dsimp only [S]; ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    exact add_le_add (mul_le_mul_of_nonneg_left hlog (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hdiff (half_pos Real.pi_pos).le)
  calc
    _ = |(Real.log ‖Gamma s‖ - S s.im) + (S s.im - S y)| := by
      rw [sub_add_sub_cancel]
    _ ≤ |Real.log ‖Gamma s‖ - S s.im| + |S s.im - S y| := abs_add_le _ _
    _ ≤ |A| + (|P| * Real.log 2 + Real.pi / 2 * |q.im|) := add_le_add hS' hK
    _ = _ := by rw [add_assoc]

-- The sector-width constraints ensure decay in applications of the bound.
-- `_hδ`, `_hδπ` are hypotheses of the source statement; the proof does not use them.
/-- The exact polynomial and exponential factors controlling the Kummer vertical
tails, uniformly on proper closed subsectors. Kristensson, Chapter 7,
Theorem 7.2, p. 127, using the Barnes convergence estimates of Chapter 5. -/
theorem exists_norm_kummerBarnesIntegrand_vertical_le (a c : ℂ) (σ : ℝ)
    {δ : ℝ} (_hδ : 0 < δ) (_hδπ : δ < Real.pi / 2) :
    ∃ M Y : ℝ, 0 < M ∧ 1 ≤ Y ∧ ∀ z : ℂ, z.re < 0 →
      |arg (-z)| ≤ Real.pi / 2 - δ → ∀ y : ℝ, Y ≤ |y| →
        ‖kummerBarnesIntegrand a c z ((σ : ℂ) + I * y)‖ ≤
          M * ‖z‖ ^ σ * |y| ^ ((a - c).re - σ - 1 / 2) *
            Real.exp (-δ * |y|) := by
  obtain ⟨A, YA, -, hYA, hAΓ⟩ := exists_abs_log_norm_Gamma_shifted_vertical_sub_le a σ
  obtain ⟨B, YB, -, hYB, hBΓ⟩ := exists_abs_log_norm_Gamma_shifted_vertical_sub_le 0 (-σ)
  obtain ⟨C, YC, -, hYC, hCΓ⟩ := exists_abs_log_norm_Gamma_shifted_vertical_sub_le c σ
  let Y := YA + YB + YC
  let M := Real.exp (A + B + C + Real.log (2 * Real.pi) / 2)
  refine ⟨M, Y, Real.exp_pos _, by dsimp only [Y]; linarith, ?_⟩
  intro z hz harg y hy
  let s : ℂ := (σ : ℂ) + I * y
  have hz₀ : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have hy₀ : 0 < |y| := by dsimp only [Y] at hy; linarith
  have hsB : (0 : ℂ) + (((-σ : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ)) = -s := by
    dsimp only [s]
    push_cast
    ring
  obtain ⟨ha₀, ha⟩ := hAΓ y (by dsimp only [Y] at hy; linarith)
  obtain ⟨hb₀, hb⟩ := hBΓ (-y) (by rw [abs_neg]; dsimp only [Y] at hy; linarith)
  obtain ⟨hc₀, hc⟩ := hCΓ y (by dsimp only [Y] at hy; linarith)
  simp only [hsB, zero_re, zero_add, abs_neg] at hb₀ hb
  have hΓ : ‖Gamma (a + s) * Gamma (-s) / Gamma (c + s)‖ ≤
      M * |y| ^ ((a - c).re - σ - 1 / 2) * Real.exp (-(Real.pi / 2 * |y|)) := by
    have hlog : Real.log ‖Gamma (a + s) * Gamma (-s) / Gamma (c + s)‖ ≤
        A + B + C + Real.log (2 * Real.pi) / 2 +
          ((a - c).re - σ - 1 / 2) * Real.log |y| - Real.pi / 2 * |y| := by
      rw [norm_div, norm_mul, Real.log_div (by positivity) (norm_ne_zero_iff.2 hc₀),
        Real.log_mul (norm_ne_zero_iff.2 ha₀) (norm_ne_zero_iff.2 hb₀), sub_re]
      linarith [(abs_le.1 ha).2, (abs_le.1 hb).2, (abs_le.1 hc).1]
    have hge := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (norm_pos_iff.2 (div_ne_zero (mul_ne_zero ha₀ hb₀) hc₀)),
      Real.exp_sub, Real.exp_add,
      mul_comm ((a - c).re - σ - 1 / 2) (Real.log |y|), ← Real.rpow_def_of_pos hy₀] at hge
    simpa only [M, div_eq_mul_inv, Real.exp_neg] using hge
  have hpow : ‖(-z) ^ s‖ ≤ ‖z‖ ^ σ * Real.exp ((Real.pi / 2 - δ) * |y|) := by
    rw [norm_cpow_of_ne_zero (neg_ne_zero.2 hz₀), norm_neg, div_eq_mul_inv, ← Real.exp_neg]
    have hsr : s.re = σ := by simp [s]
    have hsi : s.im = y := by simp [s]
    rw [hsr, hsi]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      _ ≤ |arg (-z) * y| := neg_le_abs _
      _ = |arg (-z)| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
  rw [kummerBarnesIntegrand_def, norm_mul]
  calc
    _ ≤ (M * |y| ^ ((a - c).re - σ - 1 / 2) * Real.exp (-(Real.pi / 2 * |y|))) *
        (‖z‖ ^ σ * Real.exp ((Real.pi / 2 - δ) * |y|)) :=
      mul_le_mul hΓ hpow (norm_nonneg _) (by positivity)
    _ = _ := by
      have hphase : Real.exp (-(Real.pi / 2 * |y|)) * Real.exp ((Real.pi / 2 - δ) * |y|) =
          Real.exp (-δ * |y|) := by rw [← Real.exp_add]; congr 1; ring
      rw [← hphase]
      ring

/-- The Barnes kernel is continuous away from its two numerator pole families. -/
private theorem continuousAt_kummerBarnesIntegrand {a c z s : ℂ} (hz : z.re < 0)
    (ha : ∀ n : ℕ, s ≠ -a - n) (hs : ∀ n : ℕ, s ≠ n) :
    ContinuousAt (kummerBarnesIntegrand a c z) s := by
  have hA : ∀ n : ℕ, a + s ≠ -n := fun n h => ha n (by linear_combination h)
  have hB : ∀ n : ℕ, -s ≠ -n := fun n h => hs n (by linear_combination -h)
  have h₁ := (Complex.differentiableAt_Gamma _ hA).continuousAt.comp
    (f := fun p : ℂ => a + p) (continuous_const.add continuous_id).continuousAt
  have h₂ := (Complex.differentiableAt_Gamma _ hB).continuousAt.comp continuous_neg.continuousAt
  have h₃ : ContinuousAt (fun p : ℂ => (Gamma (c + p))⁻¹) s :=
    Complex.differentiable_one_div_Gamma.continuous.continuousAt.comp
      (f := fun p : ℂ => c + p) (continuous_const.add continuous_id).continuousAt
  have h₄ : ContinuousAt (fun p : ℂ => (-z) ^ p) s :=
    continuousAt_const.cpow continuousAt_id
      (Or.inl (by simpa only [neg_re] using neg_pos.mpr hz))
  have he : kummerBarnesIntegrand a c z =
      fun p => Gamma (a + p) * Gamma (-p) * (Gamma (c + p))⁻¹ * (-z) ^ p := by
    funext p
    rw [kummerBarnesIntegrand_def, div_eq_mul_inv]
  rw [he]
  exact ((h₁.mul h₂).mul h₃).mul h₄

/-- A polynomial times an exponential gives an integrable majorant on the far tails. -/
private theorem exists_kummerBarnesIntegrand_tailMajorant (a c : ℂ) (σ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ∃ M Y : ℝ, 0 < M ∧ 1 ≤ Y ∧ ∃ N : ℕ,
      ∀ z : ℂ, z.re < 0 → |arg (-z)| ≤ Real.pi / 2 - δ → ∀ y : ℝ, Y ≤ |y| →
        ‖I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * y)‖ ≤
          (M * ‖z‖ ^ σ) * ((1 + |y|) ^ N * Real.exp (-δ * |y|)) := by
  obtain ⟨M, Y, hM, hY, h⟩ := exists_norm_kummerBarnesIntegrand_vertical_le a c σ hδ hδπ
  let p : ℝ := (a - c).re - σ - 1 / 2
  refine ⟨M, Y, hM, hY, ⌈p⌉₊, fun z hz ha y hy => ?_⟩
  have h₁ : 1 ≤ |y| := hY.trans hy
  rw [norm_mul, norm_I, one_mul]
  refine (h z hz ha y hy).trans ?_
  have hp : |y| ^ p ≤ (1 + |y|) ^ ⌈p⌉₊ := by
    calc
      _ ≤ |y| ^ (⌈p⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil p)
      _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  calc
    _ ≤ M * ‖z‖ ^ σ * (1 + |y|) ^ ⌈p⌉₊ * Real.exp (-δ * |y|) := by gcongr
    _ = _ := by ring

/-- The two vertical tails avoid the poles of the Kummer kernel. -/
private theorem continuousAt_kummerBarnesIntegrand_vertical {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : z.re < 0) (y : ℝ) (hy : C.height ≤ |y|) :
    ContinuousAt (fun t : ℝ => I * kummerBarnesIntegrand a c z ((C.baseline : ℂ) + I * t)) y := by
  have h₁ : |a.im| < C.height := by simpa using C.left_height (0 : Fin 1)
  have h₂ : 0 < |y| := C.height_pos.trans_le hy
  have hs : ((C.baseline : ℂ) + I * y).im = y := by simp
  refine continuousAt_const.mul ((continuousAt_kummerBarnesIntegrand hz ?_ ?_).comp
    (by fun_prop : ContinuousAt (fun t : ℝ => (C.baseline : ℂ) + I * t) y))
  · intro n hn
    have hyA : y = -a.im := by
      simpa only [hs, sub_im, neg_im, natCast_im, sub_zero] using congrArg im hn
    rw [hyA, abs_neg] at hy
    exact (not_le_of_gt h₁) hy
  · intro n hn
    have hyB : y = 0 := by simpa only [hs, natCast_im] using congrArg im hn
    exact (abs_pos.1 h₂) hyB

/-- Absolute convergence of the complete deformed Kummer Barnes integral.
Kristensson, Chapter 7, Theorem 7.2, p. 127. -/
theorem isIntegrable_kummerBarnesIntegrand {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : z.re < 0) :
    C.IsIntegrable (kummerBarnesIntegrand a c z) := by
  have hzarg : |arg (-z)| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa only [neg_re] using neg_pos.mpr hz))
  let δ := (Real.pi / 2 - |arg (-z)|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδπ : δ < Real.pi / 2 := by dsimp only [δ]; linarith [Real.pi_pos, abs_nonneg (arg (-z))]
  have harg : |arg (-z)| ≤ Real.pi / 2 - δ := by dsimp only [δ]; linarith
  obtain ⟨M, Y, -, -, N, hMajorant⟩ :=
    exists_kummerBarnesIntegrand_tailMajorant a c C.baseline hδ hδπ
  let F : ℝ → ℂ := fun y => I * kummerBarnesIntegrand a c z ((C.baseline : ℂ) + I * y)
  let T := max C.height Y
  have hHeight : C.height ≤ T := le_max_left _ _
  have hT : Y ≤ T := le_max_right _ _
  have hFar {S : Set ℝ} (hSm : MeasurableSet S) (hS : ∀ y ∈ S, T ≤ |y|) :
      IntegrableOn F S := by
    have hcont : ContinuousOn F S := fun y hy =>
      (continuousAt_kummerBarnesIntegrand_vertical C hz y
        (hHeight.trans (hS y hy))).continuousWithinAt
    refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ N).const_mul
      (M * ‖z‖ ^ C.baseline)).integrableOn.mono' (hcont.aestronglyMeasurable hSm) ?_
    exact (ae_restrict_iff' hSm).mpr (Eventually.of_forall fun y hy => by
      simpa only [F, neg_mul] using hMajorant z hz harg y (hT.trans (hS y hy)))
  have hTop : ContinuousOn F (Ici C.height) :=
    fun y hy => (continuousAt_kummerBarnesIntegrand_vertical C hz y
      (hy.trans (le_abs_self y))).continuousWithinAt
  have hBot : ContinuousOn F (Iic (-C.height)) := by
    intro y hy
    have hy' : C.height ≤ -y := by simpa only [neg_neg] using neg_le_neg hy
    exact (continuousAt_kummerBarnesIntegrand_vertical C hz y
      (hy'.trans (neg_le_abs y))).continuousWithinAt
  rw [C.isIntegrable_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply (integrableOn_Iic_iff_integrableOn_Iio (b := -C.height)).mp
    rw [← Iio_union_Icc_eq_Iic (neg_le_neg hHeight)]
    have hFarBot : IntegrableOn F (Iio (-T)) := hFar measurableSet_Iio (fun y hy => by
      have hy' : T ≤ -y := by
        rw [mem_Iio] at hy
        simpa only [neg_neg] using neg_le_neg hy.le
      exact hy'.trans (neg_le_abs y))
    exact hFarBot.union (hBot.mono fun y (hy : y ∈ Icc (-T) (-C.height)) => hy.2).integrableOn_Icc
  · have hcont : ContinuousOn (fun t => kummerBarnesIntegrand a c z (C.curve t)) (Icc 0 1) := by
      have hc := C.piecewiseC1.continuousOn
      rw [uIcc_of_le zero_le_one] at hc
      exact fun t ht => ((continuousAt_kummerBarnesIntegrand hz
        (fun k => by simpa using C.avoids_left (0 : Fin 1) k t ht)
        (fun k => by simpa using C.avoids_right (0 : Fin 1) k t ht)).comp_continuousWithinAt
        (hc t ht))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      C.piecewiseC1.intervalIntegrable_deriv).bdd_mul
        (hcont.aestronglyMeasurable measurableSet_Icc)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hK))
  · apply (integrableOn_Ici_iff_integrableOn_Ioi (b := C.height)).mp
    rw [← Icc_union_Ioi_eq_Ici hHeight]
    exact (hTop.mono fun y (hy : y ∈ Icc C.height T) => hy.1).integrableOn_Icc.union
      (hFar measurableSet_Ioi fun y hy => (le_of_lt hy).trans (le_abs_self y))

/-- The deformed Kummer Barnes integrals converge locally uniformly in the
argument on the left half-plane. Kristensson, Chapter 7, Theorem 7.2, p. 127. -/
theorem tendstoLocallyUniformlyOn_kummerBarnesContour {a c : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) :
    TendstoLocallyUniformlyOn
      (fun T : ℝ => fun z : ℂ => C.partialIntegral (kummerBarnesIntegrand a c z) T)
      (fun z : ℂ => C.integral (kummerBarnesIntegrand a c z)) atTop
      {z : ℂ | z.re < 0} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have hz' : z.re < 0 := hz
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz'; exact lt_irrefl 0 hz'
  have hneg : 0 < (-z).re := by simpa only [neg_re] using neg_pos.mpr hz'
  have hslit : -z ∈ slitPlane := Or.inl hneg
  have ha := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hneg)
  let δ := (Real.pi / 2 - |arg (-z)|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδπ : δ < Real.pi / 2 := by dsimp only [δ]; linarith [Real.pi_pos, abs_nonneg (arg (-z))]
  have hArg : |arg (-z)| < Real.pi / 2 - δ := by dsimp only [δ]; linarith
  let R := ‖z‖ ^ C.baseline + 1
  let V : Set ℂ := {w | w.re < 0 ∧ |arg (-w)| < Real.pi / 2 - δ ∧ ‖w‖ ^ C.baseline < R}
  refine ⟨V, nhdsWithin_le_nhds ?_, ?_⟩
  · have hArgCont : ContinuousAt (fun w : ℂ => |arg (-w)|) z :=
      ((continuousAt_arg hslit).comp continuous_neg.continuousAt).abs
    have hNormCont : ContinuousAt (fun w : ℂ => ‖w‖ ^ C.baseline) z :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hz0))
    filter_upwards [continuous_re.continuousAt.eventually_lt_const hz',
      hArgCont.eventually_lt_const hArg,
      hNormCont.eventually_lt_const (lt_add_one (‖z‖ ^ C.baseline))] with w hw₁ hw₂ hw₃
    exact ⟨hw₁, hw₂, hw₃⟩
  obtain ⟨M, Y, hM, -, N, hMajorant⟩ :=
    exists_kummerBarnesIntegrand_tailMajorant a c C.baseline hδ hδπ
  let g : ℝ → ℝ := fun y => (M * R) * ((1 + |y|) ^ N * Real.exp (-(δ * |y|)))
  have hg : Integrable g := (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ N).const_mul _
  have hupperLimit : Tendsto (fun T : ℝ => ∫ y in Ioi T, g y) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hlowerLimit : Tendsto (fun T : ℝ => ∫ y in Iio (-T), g y) atTop (𝓝 0) :=
    tendsto_integral_Iio_zero tendsto_neg_atTop_atBot
  have hlim : Tendsto
      (fun T : ℝ => (∫ y in Iio (-T), g y) + ∫ y in Ioi T, g y) atTop (𝓝 0) := by
    simpa only [add_zero] using hlowerLimit.add hupperLimit
  filter_upwards [eventually_ge_atTop C.height, eventually_ge_atTop Y,
    hlim.eventually_lt_const hε] with T hT hTY ht w hw
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw
  let F : ℝ → ℂ := fun y => I * kummerBarnesIntegrand a c w ((C.baseline : ℂ) + I * y)
  have hF := isIntegrable_kummerBarnesIntegrand (c := c) C hw₁
  have hbound (y : ℝ) (hy : Y ≤ |y|) : ‖F y‖ ≤ g y := by
    calc
      _ ≤ (M * ‖w‖ ^ C.baseline) * ((1 + |y|) ^ N * Real.exp (-δ * |y|)) :=
        hMajorant w hw₁ hw₂.le y hy
      _ ≤ _ := by dsimp only [g]; rw [neg_mul]; gcongr
  have hlo : ‖∫ y in Iio (-T), F y‖ ≤ ∫ y in Iio (-T), g y := by
    refine norm_integral_le_of_norm_le hg.integrableOn ?_
    refine (ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall fun y hy => ?_)
    have hin : y < -T := hy
    exact hbound y (hTY.trans ((by linarith : T ≤ -y).trans (neg_le_abs y)))
  have hup : ‖∫ y in Ioi T, F y‖ ≤ ∫ y in Ioi T, g y := by
    refine norm_integral_le_of_norm_le hg.integrableOn ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy =>
      hbound y (hTY.trans ((le_of_lt hy).trans (le_abs_self y))))
  have hLeftInt : IntegrableOn F (Iio (-C.height)) := hF.lower
  have hRightInt : IntegrableOn F (Ioi C.height) := hF.upper
  have hsplitL := intervalIntegral.integral_Iio_sub_Iio' hLeftInt
    (hLeftInt.mono_set (Iio_subset_Iio (neg_le_neg hT)))
  have hsplitR := intervalIntegral.integral_Ioi_sub_Ioi hRightInt hT
  have hdiff : C.integral (kummerBarnesIntegrand a c w) -
      C.partialIntegral (kummerBarnesIntegrand a c w) T =
        (∫ y in Iio (-T), F y) + ∫ y in Ioi T, F y := by
    rw [C.integral_def, C.partialIntegral_def, ← hsplitL, ← hsplitR]
    ring
  rw [dist_eq_norm, hdiff]
  exact ((norm_add_le _ _).trans (add_le_add hlo hup)).trans_lt ht

open TauCeti.Contour

/-- Away from the left poles the remaining Kummer factors are analytic for admissible power base.
-/
private theorem analyticAt_kummerBarnesRegularFactors {a c z p : ℂ}
    (hz : -z ∈ slitPlane) (hp : ∀ k : ℕ, p ≠ -a - k) :
    AnalyticAt ℂ (fun s : ℂ => Gamma (a + s) * (Gamma (c + s))⁻¹ * (-z) ^ s) p := by
  have ha (k : ℕ) : a + p ≠ -(k : ℂ) := by
    intro h
    apply hp k
    linear_combination h
  have hA := (Complex.analyticAt_Gamma ha).comp (analyticAt_const.add analyticAt_id)
  have hC : AnalyticAt ℂ (fun s : ℂ => (Gamma (c + s))⁻¹) p := by
    simpa only [Function.comp_def, one_div] using
      (differentiable_one_div_Gamma.analyticAt (c + p)).comp (analyticAt_const.add analyticAt_id)
  exact (hA.mul hC).mul (analyticAt_const.cpow analyticAt_id hz)

/-- The Kummer Barnes integrand is analytic off its pole families for `-z` in the slit plane. -/
private theorem analyticAt_kummerBarnesIntegrand {a c z p : ℂ} (hz : -z ∈ slitPlane)
    (hp : p ∈ BarnesContour.poleAvoidanceDomain ![a]) :
    AnalyticAt ℂ (kummerBarnesIntegrand a c z) p := by
  have hg (k : ℕ) : -p ≠ -(k : ℂ) := fun h => hp.2 k (neg_injective h)
  have ha (k : ℕ) : p ≠ -a - k := by simpa only [Matrix.cons_val_zero] using hp.1 0 k
  have hG := (Complex.analyticAt_Gamma hg).comp analyticAt_id.neg
  have H := hG.mul (analyticAt_kummerBarnesRegularFactors (c := c) hz ha)
  apply H.congr
  filter_upwards with s
  simp only [kummerBarnesIntegrand, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
  ring

/-- The negative of the right residue at the nonnegative integer `n` in the Kummer integral. -/
private def kummerRightResidueCoefficient (a c z : ℂ) (n : ℕ) : ℂ :=
  Gamma (a + n) / Gamma (c + n) * z ^ n / n.factorial

/-- A small circle isolates one right pole and integrates to minus its coefficient times `2πi`. -/
private theorem exists_kummerRightBarnesCircle {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) (n : ℕ) :
    ∃ K : Cycle, K.IsIn (BarnesContour.poleAvoidanceDomain ![a]) ∧
      (∀ q ∉ BarnesContour.poleAvoidanceDomain ![a], Cycle.windingNumber q K = if q = (n
        : ℂ) then 1 else 0) ∧
      Cycle.integral (kummerBarnesIntegrand a c z) K =
        -(2 * (π : ℂ) * I) * kummerRightResidueCoefficient a c z n := by
  classical
  let p := (n : ℂ)
  have hp (k : ℕ) : p ≠ -a - k := by
    intro h
    exact (C.leftPole_ne_natCast 0 k n) (by simpa only [Matrix.cons_val_zero] using h.symm)
  obtain ⟨G, hG, hGp, hGoff⟩ := DLMF.Gamma.exists_Gamma_neg_regular_factor_nat n
  let f (s : ℂ) := Gamma (a + s) * (Gamma (c + s))⁻¹ * (-z) ^ s
  have hF : AnalyticAt ℂ (fun s => G s * f s) p :=
    hG.mul (analyticAt_kummerBarnesRegularFactors hz hp)
  have hNh : ∀ᶠ s in 𝓝 p,
      s ∈ {s : ℂ | ∀ k : ℕ, s ≠ -a - k} ∧ AnalyticAt ℂ (fun t => G t * f t) s := by
    filter_upwards [(BarnesResidue.isOpen_ne_sub_nat (-a)).mem_nhds hp, hF.eventually_analyticAt]
      with s hs hAs
    exact ⟨hs, hAs⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hNh
  let r := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsubset {s : ℂ} (hs : s ∈ Metric.closedBall p r) :
      s ∈ {s : ℂ | ∀ k : ℕ, s ≠ -a - k} ∧ AnalyticAt ℂ (fun t => G t * f t) s :=
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt hrε))
  have hD {s : ℂ} (hs : s ∈ Metric.closedBall p r) (hne : s ≠ p) :
      s ∈ BarnesContour.poleAvoidanceDomain ![a] := by
    refine ⟨fun i k => ?_, fun k e' => ?_⟩
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hsubset hs).1 k
    · have hk : k ≠ n := by
        intro hk
        subst k
        exact hne e'
      have hsep := DLMF.Gamma.one_le_dist_natCast_of_ne hk
      rw [← e'] at hsep
      exact (not_le_of_gt hr1) (hsep.trans (Metric.mem_closedBall.mp hs))
  refine ⟨circleCycle p r, ?_, ?_, ?_⟩
  · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    exact fun s hs => hD (Metric.sphere_subset_closedBall hs) (fun he =>
      hr.ne' (by simpa only [he, dist_self] using (Metric.mem_sphere.mp hs).symm))
  · intro s hs
    by_cases h : s = (n : ℂ)
    · rw [ite_eq_left h, h]
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa only [p, dist_self] using hr)
    · rw [ite_eq_right h]
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
        (lt_of_not_ge fun H => hs (hD (Metric.mem_closedBall.mpr H) h))
  · have hd : DifferentiableOn ℂ (fun s => G s * f s) (Metric.closedBall p r) :=
      fun s hs => (hsubset hs).2.differentiableAt.differentiableWithinAt
    have heq : EqOn (kummerBarnesIntegrand a c z)
        (fun s => (1 / (s - p) ^ (0 + 1 : ℕ)) • (G s * f s)) (Metric.sphere p r) := by
      intro s hs
      have hne : s ≠ p := fun h =>
        hr.ne' (by simpa only [h, dist_self] using (Metric.mem_sphere.mp hs).symm)
      simp only [kummerBarnesIntegrand, f, zero_add, pow_one, smul_eq_mul, div_eq_mul_inv, one_mul]
      rw [hGoff s hne]
      ring
    rw [Cycle.integral_circleCycle, circleIntegral.integral_congr hr.le heq,
      hd.circleIntegral_one_div_sub_center_pow_smul hr 0, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, smul_eq_mul, hGp]
    have hs : (-z) ^ p = (-1 : ℂ) ^ n * z ^ n := by
      dsimp only [p]
      rw [cpow_natCast, ← neg_one_mul z, mul_pow]
    rw [kummerRightResidueCoefficient, show f p = Gamma (a + p) *
      (Gamma (c + p))⁻¹ * (-z) ^ p from rfl, hs]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = -(2 * (π : ℂ) * I) * (Gamma (a + p) * (Gamma (c + p))⁻¹ *
          z ^ n / n.factorial) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hsign, mul_one]; rfl

/-- The principal argument controls the growth of a complex power along a vertical line. -/
private theorem norm_cpow_kummer_vertical_le {w : ℂ} (hw : w ≠ 0) (x y : ℝ) :
    ‖w ^ ((x : ℂ) + I * (y : ℂ))‖ ≤ ‖w‖ ^ x * Real.exp (|w.arg| * |y|) := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg]
  simp only [add_re, add_im, I_re, I_im, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  simpa only [abs_mul] using neg_le_abs (w.arg * y)

/-- In a fixed strip the Kummer kernel admits a polynomial times exponential bound at large
heights. -/
private theorem exists_norm_kummerBarnesIntegrand_horizontal_le {a c z : ℂ}
    (hz : z.re < 0) {l r : ℝ} (hlr : l ≤ r) :
    ∃ M > 0, ∃ K : ℕ, ∃ T : ℝ, ∀ x ∈ Icc l r, ∀ y : ℝ, T ≤ |y| →
      ‖kummerBarnesIntegrand a c z ((x : ℂ) + I * (y : ℂ))‖ ≤
        M * (1 + |y|) ^ K * Real.exp (-((π / 2 - |(-z).arg|) * |y|)) := by
  have hzPos : 0 < (-z).re := by simpa only [neg_re] using neg_pos.mpr hz
  have hzS : -z ∈ slitPlane := Or.inl hzPos
  let B := max |a.im| |c.im|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  let X := |c.re| + max |l| |r|
  obtain ⟨A, hA, KA, hΓA⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (a.re + l)
    (a.re + r) B hB
  obtain ⟨E, hE, KE, hΓN⟩ := DLMF.Gamma.exists_norm_Gamma_le_strip_of_one_le_abs_im
    (u := -r) (v := -l)
  obtain ⟨F, hF, KF, hΓC⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le_shifted_strip X B hB
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (neg_ne_zero.mp (slitPlane_ne_zero hzS))
  have hZcont : Continuous (fun x : ℝ => ‖z‖ ^ x) := by
    simp only [Real.rpow_def_of_pos hz0]
    exact (continuous_const.mul continuous_id).rexp
  obtain ⟨p, _, hpow⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hZcont.continuousOn
  refine ⟨A * E * F * ‖z‖ ^ p, by positivity, KA + KE + KF, 1 + B,
    fun x hx y hy => ?_⟩
  let s := (x : ℂ) + I * (y : ℂ)
  have he (w : ℂ) : w + s = ((w.re + x : ℝ) : ℂ) + I * (w.im + y : ℝ) := by
    apply Complex.ext <;> simp [s, add_assoc]
  have ha := hΓA (a.re + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ a.im
    (le_max_left _ _) y hy
  have hcR : c.re + x ∈ Icc (-X) X := by
    have hL : |l| ≤ max |l| |r| := le_max_left _ _
    have hR : |r| ≤ max |l| |r| := le_max_right _ _
    constructor <;> dsimp only [X] <;>
      linarith [hx.1, hx.2, neg_le_abs l, le_abs_self r, neg_le_abs c.re, le_abs_self c.re]
  have hc := hΓC (c.re + x) hcR c.im (le_max_right _ _) y
  have hn := hΓN (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (-y)
    (by rw [abs_neg]; linarith)
  simp only [← he] at ha hc
  have hneg : -s = ((-x : ℝ) : ℂ) + I * (-y : ℝ) := by simp [s, add_comm]
  rw [← hneg, abs_neg, ← neg_mul] at hn
  have hw := norm_cpow_kummer_vertical_le (slitPlane_ne_zero hzS) x y
  rw [norm_neg] at hw
  let G := Real.exp (-π * |y| / 2)
  let H := Real.exp (π * |y| / 2)
  let W := Real.exp (|(-z).arg| * |y|)
  have hexp : G * G * H * W = Real.exp (-((π / 2 - |(-z).arg|) * |y|)) := by
    dsimp only [G, H, W]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change ‖kummerBarnesIntegrand a c z s‖ ≤ _
  have hw' : ‖(-z) ^ s‖ ≤ ‖z‖ ^ p * W :=
    hw.trans (mul_le_mul_of_nonneg_right (hpow hx) (Real.exp_pos _).le)
  calc
    _ ≤ (A * (1 + |y|) ^ KA * G) *
         (E * (1 + |y|) ^ KE * G) * (F * (1 + |y|) ^ KF * H) * (‖z‖ ^ p * W) := by
      simp only [kummerBarnesIntegrand, div_eq_mul_inv, norm_mul]
      gcongr
    _ = _ := by
      rw [pow_add, pow_add, ← hexp]
      ring

/-- The Kummer integrals along bounded horizontal segments tend to zero at large absolute heights.
-/
private theorem tendsto_integral_kummerBarnesIntegrand_horizontal {a c z : ℂ}
    (hz : z.re < 0) {l r : ℝ} (hlr : l ≤ r) {d : ℝ} (hd : |d| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r,
      kummerBarnesIntegrand a c z ((x : ℂ) + I * (d * T : ℝ))) atTop (𝓝 0) := by
  obtain ⟨M, _, K, T₀, hbound⟩ := exists_norm_kummerBarnesIntegrand_horizontal_le hz hlr
  let δ := π / 2 - |(-z).arg|
  have hδ : 0 < δ := by
    exact sub_pos.mpr (abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (by simpa only [neg_re] using neg_pos.mpr hz)))
  have h := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg hδ K).const_mul (M * |r - l|)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT₀ hT
  have hDT : |d * T| = T := by rw [abs_mul, hd, one_mul, abs_of_nonneg hT₀]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := M * (1 + T) ^ K * Real.exp (-(δ * T)))
    (f := fun x : ℝ => kummerBarnesIntegrand a c z ((x : ℂ) + I * (d * T : ℝ)))
    (fun x hx => by
      have hx' : x ∈ Icc l r := by
        rw [← uIcc_of_le hlr]
        exact uIoc_subset_uIcc hx
      simpa only [hDT, δ] using hbound x hx' (d * T) (by rwa [hDT]))
  exact H.trans_eq (by ring)

/-- A vertical line avoiding the pole families gives an integrable Kummer kernel for negative real
part of `z`. -/
private theorem integrable_kummerBarnesVertical {a c z : ℂ} (hz : z.re < 0) {σ : ℝ}
    (hline : ∀ y : ℝ, ((σ : ℂ) + I * (y : ℂ)) ∈ BarnesContour.poleAvoidanceDomain ![a]) :
    Integrable (fun y : ℝ => I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ))) := by
  have hzPos : 0 < (-z).re := by simpa only [neg_re] using neg_pos.mpr hz
  have hzS : -z ∈ slitPlane := Or.inl hzPos
  let δ := π / 2 - |arg (-z)|
  have hδ : 0 < δ := sub_pos.mpr (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzPos))
  obtain ⟨M, _, K, Y, hmajor⟩ :=
    exists_norm_kummerBarnesIntegrand_horizontal_le (a := a) (c := c) hz (le_refl σ)
  have hg := (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ K).const_mul M
  have hc : Continuous (fun y : ℝ => I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun y => continuousAt_const.mul ?_
    have H := (analyticAt_kummerBarnesIntegrand (c := c) hzS (hline y)).continuousAt
    have hC : ContinuousAt (fun t : ℝ => (σ : ℂ) + I * (t : ℂ)) y := by fun_prop
    exact H.comp (f := fun t : ℝ => (σ : ℂ) + I * (t : ℂ)) hC
  have hI (S : Set ℝ) (hS : MeasurableSet S) (hSY : ∀ t ∈ S, Y ≤ |t|) :
      IntegrableOn (fun y : ℝ =>
        I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ))) S := by
    refine hg.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
    exact (ae_restrict_iff' hS).mpr (Eventually.of_forall fun t ht => by
      simpa only [norm_mul, norm_I, one_mul, neg_mul, δ, mul_assoc] using
        hmajor σ ⟨le_rfl, le_rfl⟩ t (hSY t ht))
  refine integrable_iff_integrableAtFilter_atBot_atTop.mpr ⟨⟨?_, ?_⟩, hc.locallyIntegrable⟩
  · exact integrableAtFilter_atBot_iff.mpr ⟨-Y, hI (Iic (-Y)) measurableSet_Iic
      (fun t ht => (by
        have h : t ≤ -Y := ht
        linarith [neg_le_abs t]))⟩
  · exact integrableAtFilter_atTop_iff.mpr ⟨Y, hI (Ici Y) measurableSet_Ici
      (fun t ht => ht.trans (le_abs_self t))⟩

/-- A unit shift of the Barnes variable multiplies the integrand by the Gamma recurrence factors.
-/
private theorem kummerBarnesIntegrand_add_one {a c z s : ℂ} (ha : a + s ≠ 0)
    (hc : c + s ≠ 0) (hs : s + 1 ≠ 0) (hz : z ≠ 0) :
    kummerBarnesIntegrand a c z (s + 1) =
      ((a + s) / (c + s) * (-z) / (-(s + 1))) * kummerBarnesIntegrand a c z s := by
  have hn := Gamma_add_one (-(s + 1)) (neg_ne_zero.mpr hs)
  rw [show -(s + 1) + 1 = -s by ring] at hn
  have hn' : Gamma (-(s + 1)) = Gamma (-s) / (-(s + 1)) :=
    (eq_div_iff (neg_ne_zero.mpr hs)).mpr (by rw [hn, mul_comm])
  simp only [kummerBarnesIntegrand, ← add_assoc, Gamma_add_one _ ha, Gamma_add_one _ hc,
    hn', cpow_add _ _ (neg_ne_zero.mpr hz), cpow_one, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Successive right shifts of the Kummer kernel have a factorially decaying norm bound. -/
private theorem norm_kummerBarnesIntegrand_shift_nat_le {a c z : ℂ} {σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a.re + σ) (hc : 0 < c.re + σ) (hz : z ≠ 0) (n : ℕ) (y : ℝ) :
    ‖kummerBarnesIntegrand a c z ((σ + (n : ℝ) : ℝ) + I * (y : ℂ))‖ ≤
      ((1 + ‖a - c‖ / (c.re + σ)) * ‖z‖) ^ n / n.factorial *
        ‖kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ))‖ := by
  let s (n : ℕ) : ℂ := (σ + (n : ℝ) : ℝ) + I * (y : ℂ)
  let K := 1 + ‖a - c‖ / (c.re + σ)
  let F := kummerBarnesIntegrand a c z
  change ‖F (s n)‖ ≤ (K * ‖z‖) ^ n / n.factorial * ‖F ((σ : ℂ) + I * (y : ℂ))‖
  have hK : 0 < K := by dsimp only [K]; positivity
  induction n with
  | zero => simp [s]
  | succ n ih =>
    let w := s n
    have hW : w.re = σ + (n : ℝ) := by simp [w, s]
    have hw : w + 1 ≠ 0 := by
      intro h
      have hh := congrArg re h
      simp only [add_re, hW, one_re, zero_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hA : a + w ≠ 0 := by
      intro h
      have H := congrArg re h
      simp only [add_re, hW, zero_re] at H
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcW : c.re + σ ≤ ‖c + w‖ := by
      have hR : c.re + σ ≤ (c + w).re := by
        simp only [add_re, hW]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hR.trans ((le_abs_self _).trans (abs_re_le_norm _))
    have hcW' := hc.trans_le hcW
    have hC : c + w ≠ 0 := norm_pos_iff.mp hcW'
    have hRatio : ‖a + w‖ / ‖c + w‖ ≤ K := by
      apply (div_le_iff₀ hcW').mpr
      calc
        ‖a + w‖ = ‖(c + w) + (a - c)‖ := by congr 1; ring
        _ ≤ ‖c + w‖ + ‖a - c‖ := norm_add_le _ _
        _ ≤ K * ‖c + w‖ := by
          unfold K
          rw [add_mul, one_mul]
          have hg := mul_le_mul_of_nonneg_left hcW (div_nonneg (norm_nonneg (a - c)) hc.le)
          rw [div_mul_cancel₀ _ hc.ne'] at hg
          linarith
    have hCount : (n : ℝ) + 1 ≤ ‖w + 1‖ := by
      have hR : (n : ℝ) + 1 ≤ (w + 1).re := by
        simp only [add_re, hW, one_re]
        linarith
      exact hR.trans ((le_abs_self _).trans (abs_re_le_norm _))
    have he : s (n + 1) = w + 1 := by
      simp only [s, w, Nat.cast_add, Nat.cast_one, ofReal_add, ofReal_one]
      ring
    rw [he, show F (w + 1) = _ from kummerBarnesIntegrand_add_one hA hC hw hz,
      norm_mul, norm_div, norm_mul, norm_div, norm_neg, norm_neg]
    calc
      _ ≤ (K * ‖z‖ / ((n : ℝ) + 1)) * ‖F w‖ := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hStep := div_le_div_of_nonneg_left (mul_nonneg hK.le (norm_nonneg z)) hn hCount
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRatio (norm_nonneg z))
            (norm_nonneg _)).trans hStep) (norm_nonneg _)
      _ ≤ (K * ‖z‖ / ((n : ℝ) + 1)) *
          ((K * ‖z‖) ^ n / n.factorial * ‖F ((σ : ℂ) + I * (y : ℂ))‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp

/-- The contribution from the translated right vertical line tends to zero. -/
private theorem tendsto_integral_kummerBarnesIntegrand_right {a c z : ℂ} {σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a.re + σ) (hc : 0 < c.re + σ) (hz : z ≠ 0)
    (hi : Integrable (fun y : ℝ => I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ)))) :
    Tendsto (fun n : ℕ => ∫ y : ℝ, I * kummerBarnesIntegrand a c z
      ((σ + (n : ℝ) : ℝ) + I * (y : ℂ))) atTop (𝓝 0) := by
  let K := (1 + ‖a - c‖ / (c.re + σ)) * ‖z‖
  let f (y : ℝ) := ‖I * kummerBarnesIntegrand a c z ((σ : ℂ) + I * (y : ℂ))‖
  have hT := (Real.summable_pow_div_factorial K).tendsto_atTop_zero.mul_const (∫ y : ℝ, f y)
  rw [zero_mul] at hT
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
    fun n => ?_) hT
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.norm.const_mul (K ^ n / n.factorial)) (Eventually.of_forall fun y => ?_)
  simpa only [f, K, norm_mul, norm_I, one_mul] using
    norm_kummerBarnesIntegrand_shift_nat_le hσ ha hc hz n y

/-- Separation of the Barnes poles excludes nonpositive integral upper parameters. -/
private theorem kummerBarnes_not_gammaPole {a : ℂ} (C : BarnesContour ![a] ![(0 : ℂ)])
    (k : ℕ) : a ≠ -(k : ℂ) := by
  intro h
  apply C.leftPole_ne_natCast 0 k 0
  simp only [Matrix.cons_val_zero, Nat.cast_zero, h, neg_neg, sub_self]

/-- The right residue coefficients sum to `Γ(a)` times the regularized Kummer function. -/
private theorem hasSum_kummerRightBarnesCoefficient {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) :
    HasSum (kummerRightResidueCoefficient a c z) (Gamma a * regularizedHGFun {a} {c} z) := by
  let p := regularizedHGFunSeries ({a} : Multiset ℂ) ({c} : Multiset ℂ)
  have hr : p.radius = ⊤ := radius_regularizedHGFunSeries_eq_top (by simp)
  have hp : HasFPowerSeriesOnBall (regularizedHGFun {a} {c}) p 0 ⊤ := by
    rw [← hr]
    exact p.hasFPowerSeriesOnBall (by rw [hr]; simp)
  have hS : HasSum (fun n : ℕ => regularizedHGFunCoeff {a} {c} n * z ^ n)
      (regularizedHGFun {a} {c} z) := hp.hasSum_mul_pow (by simp)
  refine (hS.mul_left (Gamma a)).congr_fun fun k => ?_
  have hA := (div_eq_iff (Gamma_ne_zero (kummerBarnes_not_gammaPole C))).mp
    (Gamma_add_nat_div_Gamma_eq (n := k) a (kummerBarnes_not_gammaPole C))
  rw [regularizedHGFunCoeff_singleton, kummerRightResidueCoefficient, hA]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Barnes's representation for the regularized Kummer function on its full
left-half-plane argument domain. Multiplying by `Gamma(c)` gives the ordinary
book normalization at admissible lower parameters. Kristensson, Chapter 7,
Theorem 7.2, p. 127. -/
theorem regularizedHGFun_eq_kummerBarnesContour {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : z.re < 0) :
    regularizedHGFun {a} {c} z =
      C.integral (kummerBarnesIntegrand a c z) / (2 * Real.pi * I * Gamma a) := by
  let H := kummerBarnesIntegrand a c z
  have hzPos : 0 < (-z).re := by simpa only [neg_re] using neg_pos.mpr hz
  have hzS : -z ∈ slitPlane := Or.inl hzPos
  have hz₀ : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hzS)
  have hF : DifferentiableOn ℂ H (BarnesContour.poleAvoidanceDomain ![a]) := fun _ h =>
    (analyticAt_kummerBarnesIntegrand hzS h).differentiableAt.differentiableWithinAt
  have hI : Integrable (fun y : ℝ => I * H ((C.baseline : ℂ) + I * (y : ℂ))) :=
    integrable_kummerBarnesVertical hz (C.baseline_mem_poleAvoidanceDomain)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a.re) (-c.re))
  let σ : ℝ := (N : ℝ) + 1 / 2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hA : 0 < a.re + σ := by
    have h := (le_max_left (-a.re) (-c.re)).trans_lt hN
    dsimp only [σ]
    linarith
  have hC : 0 < c.re + σ := by
    have h := (le_max_right (-a.re) (-c.re)).trans_lt hN
    dsimp only [σ]
    linarith
  have hAr (n : ℕ) (i : Fin 1) : (-(![a] : Fin 1 → ℂ) i).re < (N + n : ℕ) + 1 / 2 := by
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Matrix.cons_val_zero, neg_re, Nat.cast_add]
    dsimp only [σ] at hA
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let R (n : ℕ) : ℝ := (N + n : ℕ) + 1 / 2
  have hR (n : ℕ) : R n = σ + (n : ℝ) := by
    simp only [R, σ, Nat.cast_add]
    ring
  have hLine (n : ℕ) :
      Integrable (fun y : ℝ => I * H ((R n : ℂ) + I * (y : ℂ))) :=
    integrable_kummerBarnesVertical hz (BarnesContour.rightLine_mem_poleAvoidanceDomain
      (N + n) (hAr n))
  have hTails : Tendsto (C.partialIntegral H) atTop (𝓝 (C.integral H)) :=
    (tendstoLocallyUniformlyOn_kummerBarnesContour (a := a) (c := c) (C := C)).tendsto_at hz
  have hFormula (n : ℕ) : C.integral H - (∫ y : ℝ, I * H ((R n : ℂ) + I * (y : ℂ))) =
      (2 * (π : ℂ) * I) * ∑ k ∈ Finset.range ((N + n) + 1), kummerRightResidueCoefficient
        a c z k := by
    have hbr : C.baseline ≤ R n :=
      C.baseline_lt_zero_of_right_zero.le.trans (hR n ▸ by positivity)
    have hTop := tendsto_integral_kummerBarnesIntegrand_horizontal (a := a) (c := c)
      hz hbr (d := 1) (by simp)
    have hBot := tendsto_integral_kummerBarnesIntegrand_horizontal (a := a) (c := c)
      hz hbr (d := -1) (by simp)
    exact C.right_closure hF hI (exists_kummerRightBarnesCircle C hzS) (N + n) (hAr n)
      (hLine n) hTails (by simpa only [H, one_mul] using hTop)
      (by simpa only [H, neg_one_mul] using hBot)
  have hL : Tendsto (fun n : ℕ => ∫ y : ℝ, I * H ((R n : ℂ) + I * (y : ℂ))) atTop (𝓝 0) := by
    have hi : Integrable (fun y : ℝ => I * H ((σ : ℂ) + I * (y : ℂ))) := by
      simpa only [R, Nat.add_zero, σ] using hLine 0
    simpa only [H, hR] using tendsto_integral_kummerBarnesIntegrand_right hσ hA hC hz₀ hi
  have hSum := (hasSum_kummerRightBarnesCoefficient (c := c) (z := z) C).tendsto_sum_nat
  have hNn : Tendsto (fun n : ℕ => (N + n) + 1) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  have hS := (hSum.comp hNn).const_mul (2 * (π : ℂ) * I)
  have hT := (tendsto_const_nhds (x := C.integral H) (f := atTop)).sub hL
  rw [sub_zero] at hT
  have hE := tendsto_nhds_unique (hT.congr (fun n => hFormula n)) hS
  have hG := Gamma_ne_zero (kummerBarnes_not_gammaPole C)
  have hP : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hP) I_ne_zero) hG)).mpr
  rw [hE]
  ring

end DLMF.Confluent
