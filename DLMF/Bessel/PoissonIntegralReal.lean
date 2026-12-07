/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.Elementary
import DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Poisson's integral for the modified Bessel function on the positive real axis

For real order `μ > -1/2` and real positive argument, folding the Poisson integral of
DLMF 10.32.2 gives an integral over the unit interval with a positive hyperbolic-cosine kernel.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.Bessel

/-- The positive-axis Poisson formula for `I_μ(z)`, folded to `[0,1]` for real
`μ > -1/2` and positive real `z`. -/
theorem besselI_eq_cosh_poisson_integral {μ z : ℝ} (hμ : -1 / 2 < μ) (hz : 0 < z) :
    besselI (μ : ℂ) (z : ℂ) =
      (2 * ((z / 2) ^ μ : ℝ) : ℂ) / (Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2)) *
        Complex.ofReal (∫ u in (0 : ℝ)..1, Real.cosh (z * u) * (1 - u ^ 2) ^ (μ - 1 / 2)) := by
  let a := μ - 1 / 2
  let f (t : ℝ) := (1 - (t : ℂ) ^ 2) ^ ((μ : ℂ) - 1 / 2) * Complex.exp ((z : ℂ) * t)
  have he (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      f t = ((Real.exp (z * t) * (1 - t ^ 2) ^ a : ℝ) : ℂ) := by
    have hbase : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    unfold f a
    rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (μ : ℂ) - 1 / 2 = ((μ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hbase, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_mul]
    ring
  have ha : -1 < a := by dsimp [a]; linarith
  have hI (w : ℝ) : IntervalIntegrable (fun t => Real.exp (w * t) * (1 - t ^ 2) ^ a) volume 0 1 :=
    Real.intervalIntegrable_mul_one_sub_sq_rpow ha (by fun_prop)
  have hp : IntervalIntegrable f volume 0 1 := by
    refine ((hI z).ofReal (𝕜 := ℂ)).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_lt zero_lt_one] at ht
    exact (he t ⟨by linarith [ht.1], ht.2.le⟩).symm
  have hn : IntervalIntegrable (fun t => f (-t)) volume 0 1 := by
    refine ((hI (-z)).ofReal (𝕜 := ℂ)).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_lt zero_lt_one] at ht
    dsimp only
    rw [he (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_sq, mul_neg, neg_mul]
    rfl
  have hb : IntervalIntegrable f volume (-1) 0 := by
    have hh := (hn.comp_sub_left 0).symm
    rw [sub_zero, zero_sub] at hh
    refine hh.congr_uIoo fun t _ => ?_
    change f (-(0 - t)) = f t
    rw [zero_sub, neg_neg]
  have hint : (∫ t : ℝ in (0 : ℝ)..1, f (-t)) = ∫ t : ℝ in (-1)..0, f t := by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg f (a := 0) (b := 1)
  have hfold : (∫ t : ℝ in (-1)..1, f t) =
      2 * Complex.ofReal (∫ u in (0 : ℝ)..1, Real.cosh (z * u) * (1 - u ^ 2) ^ a) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hb hp,
      ← hint, ← intervalIntegral.integral_add hn hp,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
    rw [he t ⟨by linarith [ht.1], ht.2.le⟩, he (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      ← Complex.ofReal_add, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul]
    congr 1
    rw [Real.cosh_eq (z * t), neg_sq, mul_neg]
    ring
  have hz' : (z : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa only [Complex.ofReal_re] using hz)
  have h := besselI_eq_poisson_integral (ν := (μ : ℂ))
    (by simpa only [Complex.ofReal_re] using hμ) hz'
  change _ = _ * (∫ t : ℝ in (-1)..1, f t) at h
  rw [h, hfold, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ z / 2)]
  ring

end DLMF.Bessel
