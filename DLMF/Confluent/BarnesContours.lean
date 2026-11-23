/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.KummerM
public import DLMFMathlib.Analysis.Complex.BarnesContour
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.LinearAlgebra.Matrix.Notation

import DLMF.Gamma.VerticalBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
set_option linter.unusedVariables false in
/-- The exact polynomial and exponential factors controlling the Kummer vertical
tails, uniformly on proper closed subsectors. Kristensson, Chapter 7,
Theorem 7.2, p. 127, using the Barnes convergence estimates of Chapter 5. -/
theorem exists_norm_kummerBarnesIntegrand_vertical_le (a c : ℂ) (σ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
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

/-- Barnes's representation for the regularized Kummer function on its full
left-half-plane argument domain. Multiplying by `Gamma(c)` gives the ordinary
book normalization at admissible lower parameters. Kristensson, Chapter 7,
Theorem 7.2, p. 127. -/
theorem regularizedHGFun_eq_kummerBarnesContour {a c z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : z.re < 0) :
    regularizedHGFun {a} {c} z =
      C.integral (kummerBarnesIntegrand a c z) / (2 * Real.pi * I * Gamma a) := by
  sorry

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

end DLMF.Confluent
