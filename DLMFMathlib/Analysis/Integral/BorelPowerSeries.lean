/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Borel–Laplace recovery of a convergent power series

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 3, Exercise 3.17,
equations (3.63)–(3.64): dividing power-series coefficients by factorials gives a
Laplace-integrable entire transform whose Laplace integral recovers the original sum.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology Nat

namespace Complex

/-- Borel–Laplace recovery inside the convergence disk, including absolute integrability.
Duverney Chapter 3, Exercise 3.17, (3.63)–(3.64). -/
theorem integral_exp_neg_mul_factorialSeries {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => a n * z ^ n) (f z))
    {z : ℂ} (hz : ‖z‖ < R) :
    IntegrableOn (fun t : ℝ => exp (-t) *
      ∑' n : ℕ, a n * (z * t) ^ n / n.factorial) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), exp (-t) *
        ∑' n : ℕ, a n * (z * t) ^ n / n.factorial) = f z := by
  have hΓ : ∀ n : ℕ, IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n = n ! := by
    intro n
    have hc : EqOn (fun t : ℝ => Real.exp (-t) * t ^ ((n + 1 : ℝ) - 1))
        (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) := by
      intro t _
      simp only [add_sub_cancel_right, Real.rpow_natCast]
    refine ⟨(Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < n + 1)).congr_fun hc
      measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hc, ← Real.Gamma_eq_integral (by positivity),
      Real.Gamma_nat_eq_factorial]
  -- absolute convergence of the power series at `‖z‖`
  have habs : Summable fun n => ‖a n‖ * ‖z‖ ^ n := by
    set ρ := (‖z‖ + R) / 2
    have hρ : ‖z‖ < ρ := by simp only [ρ]; linarith
    have hρ0 : 0 < ρ := half_pos (add_pos_of_nonneg_of_pos (norm_nonneg z) hR)
    have hρR : ρ < R := by simp only [ρ]; linarith
    clear_value ρ
    have hs := (hf ρ (by rw [norm_real, Real.norm_of_nonneg hρ0.le]; exact hρR)).summable
    obtain ⟨M, hM⟩ := hs.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    have hq : ‖z‖ / ρ < 1 := (div_lt_one hρ0).2 hρ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left M)
    have := hM ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le] at this
    calc ‖a n‖ * ‖z‖ ^ n = ‖a n‖ * ρ ^ n * (‖z‖ / ρ) ^ n := by
          rw [div_pow, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_pos hρ0 n).ne']
      _ ≤ M * (‖z‖ / ρ) ^ n := mul_le_mul_of_nonneg_right this (by positivity)
  set F : ℕ → ℝ → ℂ := fun n t => exp (-t) * (a n * (z * t) ^ n / n.factorial)
  have hFeq : ∀ n t, F n t = (a n * z ^ n / n.factorial) * ((Real.exp (-t) * t ^ n : ℝ) : ℂ) := by
    intro n t
    simp only [F]; push_cast; ring
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rw [show F n = fun t => (a n * z ^ n / n.factorial) * ((Real.exp (-t) * t ^ n : ℝ) : ℂ) from
      funext (hFeq n)]
    exact ((hΓ n).1.ofReal).const_mul _
  have hFnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ‖a n‖ * ‖z‖ ^ n := by
    intro n
    have : EqOn (fun t => ‖F n t‖) (fun t => (‖a n‖ * ‖z‖ ^ n / n.factorial) *
        (Real.exp (-t) * t ^ n)) (Ioi 0) := by
      intro t ht
      simp only [hFeq, norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) n)), Complex.norm_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, (hΓ n).2]
    field_simp
  have hFval : ∀ n, ∫ t in Ioi (0 : ℝ), F n t = a n * z ^ n := by
    intro n
    simp only [hFeq]
    rw [integral_const_mul, integral_complex_ofReal, (hΓ n).2, ofReal_natCast, div_mul_cancel₀]
    exact_mod_cast n.factorial_ne_zero
  have hsum := hasSum_integral_of_summable_integral_norm hFint
    (by simpa only [hFnorm] using habs)
  simp only [hFval] at hsum
  have htsum : ∀ t : ℝ, ∑' n, F n t = exp (-t) * ∑' n : ℕ, a n * (z * t) ^ n / n.factorial :=
    fun t => tsum_mul_left
  simp only [htsum] at hsum
  refine ⟨?_, hsum.unique (hf z hz)⟩
  obtain ⟨K, hK⟩ := habs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hsumt' : ∀ t, Summable fun n => ‖F n t‖ := by
    intro t
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial ‖t‖).mul_left (‖exp (-(t : ℂ))‖ * K))
    have hn := hK ⟨n, rfl⟩
    simp only [F, norm_mul, norm_div, norm_pow, norm_real, Complex.norm_natCast]
    rw [mul_pow, ← mul_assoc ‖a n‖, mul_div_assoc, mul_assoc (‖exp (-(t : ℂ))‖) K]
    gcongr
  have hmeas : AEStronglyMeasurable (fun t => ∑' n, F n t) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t => ∑ n ∈ Finset.range N, F n t)
      (fun N => (continuous_finsetSum _ fun n _ => by simp only [F]; fun_prop)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun t => (hsumt' t).of_norm.hasSum.tendsto_sum_nat)
  have hfin : HasFiniteIntegral (fun t => ∑' n, F n t) (volume.restrict (Ioi 0)) := by
    unfold HasFiniteIntegral
    calc ∫⁻ t, ‖∑' n, F n t‖ₑ ∂(volume.restrict (Ioi 0))
        ≤ ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂(volume.restrict (Ioi 0)) := by
          refine lintegral_mono fun t => ?_
          rw [← ofReal_norm]
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) (hsumt' t)]
          exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hsumt' t))
      _ = ∑' n, ∫⁻ t, ‖F n t‖ₑ ∂(volume.restrict (Ioi 0)) :=
          lintegral_tsum fun n => (hFint n).aestronglyMeasurable.eNorm
      _ = ∑' n, ENNReal.ofReal (‖a n‖ * ‖z‖ ^ n) := by
          congr 1; funext n
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hFint n), hFnorm]
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) habs]
          exact ENNReal.ofReal_lt_top
  exact Integrable.congr ⟨hmeas, hfin⟩ (ae_of_all _ htsum)

end Complex
