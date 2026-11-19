/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.InhomogeneousExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform bounds for two-ended inhomogeneous errors

The complementary solutions enter through explicit product majorants and their
Wronskian. An `L1` residual gives the general extra inverse-parameter power;
retaining exponential decay gives the sharper additional power for a bounded
residual. These hypotheses are directly checkable from the progressive-path LG
bounds. Source: Olver, *Asymptotics and Special Functions*, Chapter 10,
§10, (10.04)–(10.09), pp. 386–388. Mathlib's integral norm inequality
and exact decaying-exponential integral give the two bounds directly from the supplied
complementary-product and residual estimates.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Real

namespace Complex

/-- The two endpoint variation-of-parameters error, integrating each path
outward from the evaluation point. The residual coefficient is `G_N`.
Olver, Chapter 10, (10.04), p. 387. -/
def inhomogeneousTwoTailError (W₁ W₂ G : ℂ → ℂ)
    (path₁ path₂ : ℝ → ℂ) (u wr z : ℂ) (N : ℕ) : ℂ :=
  (W₂ z * (∫ t in Ioi (0 : ℝ), W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) -
    W₁ z * (∫ t in Ioi (0 : ℝ), W₂ (path₂ t) * G (path₂ t) * deriv path₂ t)) /
      (u ^ (2 * N) * wr)

/-- The defining two-ended integral error. The path tangents are the actual derivatives
of the supplied parametrizations. -/
theorem inhomogeneousTwoTailError_def (W₁ W₂ G : ℂ → ℂ)
    (path₁ path₂ : ℝ → ℂ) (u wr z : ℂ) (N : ℕ) :
    inhomogeneousTwoTailError W₁ W₂ G path₁ path₂ u wr z N =
      (W₂ z * (∫ t in Ioi (0 : ℝ), W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) -
        W₁ z * (∫ t in Ioi (0 : ℝ), W₂ (path₂ t) * G (path₂ t) * deriv path₂ t)) /
          (u ^ (2 * N) * wr) := rfl

/-- Integrable residuals give the general `abs(u)^(-2*N-1)` bound uniformly in
the evaluation point whenever the displayed constants are uniform.
Olver, Chapter 10, §10, pp. 386–388. -/
theorem norm_inhomogeneousTwoTailError_le_of_integrable
    {W₁ W₂ G : ℂ → ℂ} {path₁ path₂ : ℝ → ℂ} {u wr z : ℂ}
    {C M c : ℝ} (N : ℕ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 < c) (hu : u ≠ 0)
    (hwr : c * ‖u‖ ≤ ‖wr‖)
    (hI₁ : IntegrableOn (fun t => W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) (Ioi 0))
    (hI₂ : IntegrableOn (fun t => W₂ (path₂ t) * G (path₂ t) * deriv path₂ t) (Ioi 0))
    (hG₁ : IntegrableOn (fun t => ‖G (path₁ t)‖ * ‖deriv path₁ t‖) (Ioi 0))
    (hG₂ : IntegrableOn (fun t => ‖G (path₂ t)‖ * ‖deriv path₂ t‖) (Ioi 0))
    (hM₁ : (∫ t in Ioi (0 : ℝ), ‖G (path₁ t)‖ * ‖deriv path₁ t‖) ≤ M)
    (hM₂ : (∫ t in Ioi (0 : ℝ), ‖G (path₂ t)‖ * ‖deriv path₂ t‖) ≤ M)
    (hW₁ : ∀ t : ℝ, 0 < t → ‖W₂ z * W₁ (path₁ t)‖ ≤ C)
    (hW₂ : ∀ t : ℝ, 0 < t → ‖W₁ z * W₂ (path₂ t)‖ ≤ C) :
    ‖inhomogeneousTwoTailError W₁ W₂ G path₁ path₂ u wr z N‖ ≤
      2 * C * M / (c * ‖u‖ ^ (2 * N + 1)) := by
  have hB (W V : ℂ → ℂ) (path : ℝ → ℂ)
      (hi : IntegrableOn (fun t => W (path t) * G (path t) * deriv path t) (Ioi 0))
      (hg : IntegrableOn (fun t => ‖G (path t)‖ * ‖deriv path t‖) (Ioi 0))
      (hm : (∫ t in Ioi (0 : ℝ), ‖G (path t)‖ * ‖deriv path t‖) ≤ M)
      (hv : ∀ t : ℝ, 0 < t → ‖V z * W (path t)‖ ≤ C) :
      ‖V z * (∫ t in Ioi (0 : ℝ), W (path t) * G (path t) * deriv path t)‖ ≤ C * M := by
    rw [← integral_const_mul]
    have hi' := hi.const_mul (V z)
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), ‖V z * (W (path t) * G (path t) * deriv path t)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), C * (‖G (path t)‖ * ‖deriv path t‖) := by
        apply integral_mono_ae hi'.norm (hg.const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        calc
          _ = ‖V z * W (path t)‖ * (‖G (path t)‖ * ‖deriv path t‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hv t ht) (by positivity)
      _ = C * (∫ t in Ioi (0 : ℝ), ‖G (path t)‖ * ‖deriv path t‖) := integral_const_mul _ _
      _ ≤ C * M := mul_le_mul_of_nonneg_left hm hC
  have h₁ := hB W₁ W₂ path₁ hI₁ hG₁ hM₁ hW₁
  have h₂ := hB W₂ W₁ path₂ hI₂ hG₂ hM₂ hW₂
  have hn : ‖W₂ z * (∫ t in Ioi (0 : ℝ), W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) -
      W₁ z * (∫ t in Ioi (0 : ℝ), W₂ (path₂ t) * G (path₂ t) * deriv path₂ t)‖ ≤
      2 * C * M := (norm_sub_le _ _).trans (by linarith)
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hden : c * ‖u‖ ^ (2 * N + 1) ≤ ‖u‖ ^ (2 * N) * ‖wr‖ := by
    calc
      _ = ‖u‖ ^ (2 * N) * (c * ‖u‖) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwr (by positivity)
  rw [inhomogeneousTwoTailError_def, norm_div, norm_mul, norm_pow]
  exact (div_le_div_of_nonneg_right hn (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hc (pow_pos hu' _)) hden)

/-- Exponential complementary-product estimates give the sharper
`abs(u)^(-2*N-2)` bound for bounded residuals. The decay rate is retained
explicitly, so no assertion of uniformity over degenerating paths is implicit.
Olver, Chapter 10, (10.08)–(10.09), pp. 387–388. -/
theorem norm_inhomogeneousTwoTailError_le_of_exponential
    {W₁ W₂ G : ℂ → ℂ} {path₁ path₂ : ℝ → ℂ} {u wr z : ℂ}
    {C M c a : ℝ} (N : ℕ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : 0 < c) (ha : 0 < a) (hu : u ≠ 0) (hwr : c * ‖u‖ ≤ ‖wr‖)
    (hI₁ : IntegrableOn (fun t => W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) (Ioi 0))
    (hI₂ : IntegrableOn (fun t => W₂ (path₂ t) * G (path₂ t) * deriv path₂ t) (Ioi 0))
    (hG₁ : ∀ t : ℝ, 0 < t → ‖G (path₁ t)‖ * ‖deriv path₁ t‖ ≤ M)
    (hG₂ : ∀ t : ℝ, 0 < t → ‖G (path₂ t)‖ * ‖deriv path₂ t‖ ≤ M)
    (hW₁ : ∀ t : ℝ, 0 < t →
      ‖W₂ z * W₁ (path₁ t)‖ ≤ C * Real.exp (-a * ‖u‖ * t))
    (hW₂ : ∀ t : ℝ, 0 < t →
      ‖W₁ z * W₂ (path₂ t)‖ ≤ C * Real.exp (-a * ‖u‖ * t)) :
    ‖inhomogeneousTwoTailError W₁ W₂ G path₁ path₂ u wr z N‖ ≤
      2 * C * M / (c * a * ‖u‖ ^ (2 * N + 2)) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hrate : -a * ‖u‖ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hu'
  have hmajorant : IntegrableOn (fun t : ℝ => C * M * Real.exp (-a * ‖u‖ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hrate 0).const_mul (C * M)
  have hmajorantValue : (∫ t in Ioi (0 : ℝ), C * M * Real.exp (-a * ‖u‖ * t)) =
      C * M / (a * ‖u‖) := by
    rw [integral_const_mul, integral_exp_mul_Ioi hrate 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hB (W V : ℂ → ℂ) (path : ℝ → ℂ)
      (hi : IntegrableOn (fun t => W (path t) * G (path t) * deriv path t) (Ioi 0))
      (hg : ∀ t : ℝ, 0 < t → ‖G (path t)‖ * ‖deriv path t‖ ≤ M)
      (hv : ∀ t : ℝ, 0 < t → ‖V z * W (path t)‖ ≤ C * Real.exp (-a * ‖u‖ * t)) :
      ‖V z * (∫ t in Ioi (0 : ℝ), W (path t) * G (path t) * deriv path t)‖ ≤
        C * M / (a * ‖u‖) := by
    rw [← integral_const_mul]
    have hi' := hi.const_mul (V z)
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), ‖V z * (W (path t) * G (path t) * deriv path t)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), C * M * Real.exp (-a * ‖u‖ * t) := by
        apply integral_mono_ae hi'.norm hmajorant
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        calc
          _ = ‖V z * W (path t)‖ * (‖G (path t)‖ * ‖deriv path t‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
            ring
          _ ≤ (C * Real.exp (-a * ‖u‖ * t)) * M :=
            mul_le_mul (hv t ht) (hg t ht) (by positivity) (by positivity)
          _ = _ := by ring
      _ = _ := hmajorantValue
  have h₁ := hB W₁ W₂ path₁ hI₁ hG₁ hW₁
  have h₂ := hB W₂ W₁ path₂ hI₂ hG₂ hW₂
  have hn : ‖W₂ z * (∫ t in Ioi (0 : ℝ), W₁ (path₁ t) * G (path₁ t) * deriv path₁ t) -
      W₁ z * (∫ t in Ioi (0 : ℝ), W₂ (path₂ t) * G (path₂ t) * deriv path₂ t)‖ ≤
      2 * C * M / (a * ‖u‖) := by
    calc
      _ ≤ ‖W₂ z * (∫ t in Ioi (0 : ℝ), W₁ (path₁ t) * G (path₁ t) * deriv path₁ t)‖ +
          ‖W₁ z * (∫ t in Ioi (0 : ℝ), W₂ (path₂ t) * G (path₂ t) * deriv path₂ t)‖ :=
        norm_sub_le _ _
      _ ≤ C * M / (a * ‖u‖) + C * M / (a * ‖u‖) := add_le_add h₁ h₂
      _ = _ := by ring
  have hden : c * ‖u‖ ^ (2 * N + 1) ≤ ‖u‖ ^ (2 * N) * ‖wr‖ := by
    calc
      _ = ‖u‖ ^ (2 * N) * (c * ‖u‖) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwr (by positivity)
  rw [inhomogeneousTwoTailError_def, norm_div, norm_mul, norm_pow]
  calc
    _ ≤ (2 * C * M / (a * ‖u‖)) / (c * ‖u‖ ^ (2 * N + 1)) :=
      (div_le_div_of_nonneg_right hn (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = _ := by rw [div_div]; congr 1; rw [pow_succ]; ring

end Complex
