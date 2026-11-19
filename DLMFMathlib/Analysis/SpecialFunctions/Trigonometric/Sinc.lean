/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
/-!
# Analyticity of the sinc function

Mathlib's identity `sinc = dslope sin 0` and analytic divided-difference API show that the
removable value of sinc at zero preserves real analyticity and smoothness. On any closed
interval strictly before π, sine has a positive linear lower bound and its inverse-square
potential differs from the inverse-square identity potential by a bounded function.
The totalized origin and empty intervals are included.
-/

public noncomputable section
namespace Real
/-- The real sinc function is analytic, including at its removable value at zero. -/
lemma analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  simpa only [sinc_eq_dslope] using (Real.analyticAt_sin (x := x)).dslope 0
/-- The real sinc function is smooth to every order. -/
lemma contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  contDiff_iff_contDiffAt.mpr fun x => (analyticAt_sinc x).contDiffAt
/-- Sine has a positive linear lower bound on any compact interval before its next zero. -/
theorem exists_pos_mul_le_sin {T : ℝ} (hTπ : T < π) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, c * t ≤ sin t := by
  by_cases hT : 0 ≤ T
  · obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
      continuous_sinc.continuousOn
    have hpos : 0 < sinc u := sinc_pos (by rw [abs_of_nonneg hu.1]; exact hu.2.trans_lt hTπ)
    refine ⟨sinc u, hpos, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [sin_zero, mul_zero, le_refl]
    have h : sinc u ≤ sinc t := hmin ht
    rw [sinc_of_ne_zero ht0.ne'] at h
    exact (le_div_iff₀ ht0).mp h
  · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    exact (hT (ht.1.trans ht.2)).elim
/-- The inverse-square sine potential differs from the inverse-square identity potential by
an absolutely bounded function on every closed interval strictly before π. The totalized
value at zero is included. -/
theorem exists_pos_abs_inv_sin_sq_sub_inv_sq_le {T : ℝ} (hTπ : T < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |1 / sin t ^ 2 - 1 / t ^ 2| ≤ C := by
  obtain ⟨c, hc, hsin⟩ := exists_pos_mul_le_sin hTπ
  refine ⟨1 / (3 * c ^ 2), by positivity, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
    positivity
  have hst : 0 < sin t := (mul_pos hc ht0).trans_le (hsin t ht)
  have hsinle : sin t ≤ t := sin_le ht.1
  have hdiff : 0 ≤ t - sin t := sub_nonneg.mpr hsinle
  have hdiffle : t - sin t ≤ t ^ 3 / 6 := by linarith [sin_ge_sub_cube ht.1]
  have hsum : 0 ≤ t + sin t := add_nonneg ht.1 hst.le
  have hsumle : t + sin t ≤ 2 * t := by linarith
  have he : 1 / sin t ^ 2 - 1 / t ^ 2 =
      (t - sin t) * (t + sin t) / (t ^ 2 * sin t ^ 2) := by field_simp; ring
  rw [he, abs_of_nonneg (div_nonneg (mul_nonneg hdiff hsum) (by positivity))]
  calc (t - sin t) * (t + sin t) / (t ^ 2 * sin t ^ 2) ≤
      (t ^ 3 / 6) * (2 * t) / (t ^ 2 * (c * t) ^ 2) := by
        have hsq : (c * t) ^ 2 ≤ sin t ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hsin t ht) 2
        exact div_le_div₀ (by positivity)
          (mul_le_mul hdiffle hsumle hsum (by positivity)) (by positivity)
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg t))
    _ = 1 / (3 * c ^ 2) := by field_simp; ring
end Real
