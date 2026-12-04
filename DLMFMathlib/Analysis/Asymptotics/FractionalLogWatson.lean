/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional logarithmic Watson scales

Olver, *Asymptotics and Special Functions*, Chapter 9, Theorem 1.2,
p. 324. Positive real logarithmic powers define a separate
scale; the inverse-log expansion does not replace its sharper finite remainder.
-/

public noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace Real.FractionalLogWatson

/-- The fractional logarithmic moment of Olver, Chapter 9, Theorem 1.2, p. 324. -/
@[expose] def moment (a β x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β

/-- The defining fractional logarithmic moment integral. -/
theorem moment_def (a β x : ℝ) : moment a β x =
    ∫ v in (0 : ℝ)..1,
      Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β := rfl

/-- A power majorant for the fractional logarithmic moment integrand on `(0, 1]`: with
`ε = a / (2β)`, the bound `log (1 / v) ≤ v ^ (-ε) / ε` absorbs half of the power `v ^ (a - 1)`. -/
theorem norm_moment_integrand_le {a β x : ℝ} (ha : 0 < a) (hβ : 0 < β) {v : ℝ}
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    ‖Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β‖ ≤
      Real.exp |x| * (a / (2 * β)) ^ (-β) * v ^ (a / 2 - 1) := by
  obtain ⟨hv0, hv1⟩ := hv
  set ε := a / (2 * β) with hε
  have hεpos : 0 < ε := by positivity
  have hlog0 : 0 ≤ Real.log (1 / v) := Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith)
  have hlog : Real.log (1 / v) ≤ (1 / v) ^ ε / ε := Real.log_le_rpow_div (by positivity) hεpos
  have hpow : Real.log (1 / v) ^ β ≤ ((1 / v) ^ ε / ε) ^ β :=
    Real.rpow_le_rpow hlog0 hlog hβ.le
  have hεβ : ε * β = a / 2 := by rw [hε]; field_simp
  have hrw : ((1 / v) ^ ε / ε) ^ β = ε ^ (-β) * v ^ (-(a / 2)) := by
    rw [Real.div_rpow (by positivity) hεpos.le, ← Real.rpow_mul (by positivity),
      Real.rpow_neg hεpos.le, one_div, Real.inv_rpow hv0.le, Real.rpow_neg hv0.le, hεβ]
    ring
  have hexp : Real.exp (-x * v) ≤ Real.exp |x| := by
    apply Real.exp_le_exp.mpr
    have := neg_abs_le x
    nlinarith [abs_nonneg x]
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-x * v) * v ^ (a - 1) * Real.log (1 / v) ^ β
      ≤ Real.exp |x| * v ^ (a - 1) * (ε ^ (-β) * v ^ (-(a / 2))) := by
        rw [← hrw]; gcongr
    _ = Real.exp |x| * ε ^ (-β) * v ^ (a / 2 - 1) := by
        rw [show a / 2 - 1 = (a - 1) + -(a / 2) by ring, Real.rpow_add hv0]; ring

/-- Absolute convergence for every real Laplace parameter. Olver Theorem 1.2. -/
theorem intervalIntegrable_moment {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    IntervalIntegrable
      (fun v => Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β)
      volume 0 1 := by
  have hg : IntervalIntegrable (fun v : ℝ => Real.exp |x| * (a / (2 * β)) ^ (-β) *
      v ^ (a / 2 - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  refine hg.mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun v : ℝ =>
      Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact norm_moment_integrand_le ha hβ hv

/-- Every positive fractional logarithmic moment is strictly positive.
Olver, Chapter 9, Theorem 1.2, p. 324. -/
theorem moment_pos {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    0 < moment a β x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_moment ha hβ x) (fun v hv => ?_) zero_lt_one
  have hlog : 0 < Real.log (1 / v) :=
    Real.log_pos (by rw [lt_div_iff₀ hv.1]; linarith [hv.2])
  have := Real.rpow_pos_of_pos hv.1 (a - 1)
  have := Real.rpow_pos_of_pos hlog β
  positivity

/-- A local ramified expansion gives the sharper finite expansion in fractional
logarithmic moments. Olver, Chapter 9, Theorem 1.2, p. 324. -/
theorem isBigO_integral_sub_sum_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a : ℕ → E} {lam μ β : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hβ : 0 < β)
    (hlocal : LocallyIntegrableOn f (Ioc 0 1))
    (hexp : ∀ N : ℕ, (fun v => f v - ∑ s ∈ Finset.range N,
      (v ^ (((s : ℝ) + lam) / μ - 1)) • a s) =O[𝓝[>] 0]
        (fun v : ℝ => v ^ (((N : ℝ) + lam) / μ - 1))) (N : ℕ) :
    (fun x => (∫ v in (0 : ℝ)..1,
      (Real.exp (-x * v) * (Real.log (1 / v)) ^ β) • f v) -
        ∑ s ∈ Finset.range N, moment (((s : ℝ) + lam) / μ) β x • a s) =O[atTop]
          (fun x => moment (((N : ℝ) + lam) / μ) β x) := by
  sorry

/-- The all-orders expansion of a fractional logarithmic moment in inverse
logarithms. Olver, Chapter 9, Theorem 1.2, p. 324. The coefficient uses the
canonical generalized binomial polynomial `Ring.choose`. -/
theorem isBigO_moment_sub_sum {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (N : ℕ) :
    (fun x : ℝ => moment a β x - x ^ (-a) * (Real.log x) ^ β *
      ∑ j ∈ Finset.range N,
        Ring.choose β j * (-1 : ℝ) ^ j * iteratedDeriv j Real.Gamma a /
          (Real.log x) ^ j) =O[atTop]
      (fun x : ℝ => x ^ (-a) * (Real.log x) ^ (β - N)) := by
  sorry

end Real.FractionalLogWatson
