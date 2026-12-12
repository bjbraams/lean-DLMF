/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Large integer order of Bessel J on bounded argument sets

Factoring the leading monomial leaves an entire series with constant term one.
The sum of its remaining terms is bounded by the exponential majorant divided
by one plus the order.
-/

public noncomputable section

open Complex
open scoped Real

namespace DLMF.Bessel

/-- The factor left after removing the leading monomial from the order- `m` Bessel series. -/
@[expose]
def normalizedBesselJ (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-(z / 2) ^ 2) ^ k * (m.factorial : ℂ) /
    ((k.factorial : ℂ) * ((m + k).factorial : ℂ))

/-- The normalized factorial series converges absolutely. -/
theorem summable_normalizedBesselJ (m : ℕ) (z : ℂ) :
    Summable fun k : ℕ => (-(z / 2) ^ 2) ^ k * (m.factorial : ℂ) /
      ((k.factorial : ℂ) * ((m + k).factorial : ℂ)) := by
  have H := ((hasSum_regularized0F1 ((m : ℂ) + 1) (-(z / 2) ^ 2)).mul_left
    (m.factorial : ℂ))
  apply (H.congr_fun ?_).summable
  intro k
  have hΓ : Gamma ((m : ℂ) + 1 + k) = ((m + k).factorial : ℂ) := by
    rw [show (m : ℂ) + 1 + k = ((m + k : ℕ) : ℂ) + 1 by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial _
  rw [regularizedHGFunCoeff_empty, hΓ]
  ring

/-- Factor the leading monomial at nonnegative integer order. -/
theorem besselJ_nat_eq_monomial_mul_normalized (m : ℕ) (z : ℂ) :
    besselJ (m : ℂ) z = (z / 2) ^ m / (m.factorial : ℂ) * normalizedBesselJ m z := by
  rw [besselJ_eq_regularized, Complex.cpow_natCast]
  have h := (summable_normalizedBesselJ m z).hasSum.mul_left ((z / 2) ^ m / (m.factorial : ℂ))
  refine ((hasSum_regularized0F1 ((m : ℂ) + 1) (-(z ^ 2 / 4))).mul_left _).unique
    (h.congr_fun ?_)
  intro k
  have hΓ : Gamma ((m : ℂ) + 1 + k) = ((m + k).factorial : ℂ) := by
    rw [show (m : ℂ) + 1 + k = ((m + k : ℕ) : ℂ) + 1 by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial _
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [regularizedHGFunCoeff_empty, hΓ, show -(z ^ 2 / 4) = -(z / 2) ^ 2 by ring]
  field_simp

/-- The positive-index terms gain a reciprocal order. -/
private lemma norm_normalizedBesselJ_term_le {m k l : ℕ} (hkl : l ≤ k) {R : ℝ} {z : ℂ}
    (hR : ‖z‖ ≤ R) :
    ‖(-(z / 2) ^ 2) ^ k * (m.factorial : ℂ) / ((k.factorial : ℂ) *
      ((m + k).factorial : ℂ))‖ ≤ ((R / 2) ^ 2) ^ k / ((k.factorial : ℝ) * ((m : ℝ) + 1) ^ l) := by
  have hm : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ l ≤ ((m + k).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m := m) (n := l)).trans
      (Nat.factorial_le (Nat.add_le_add_left hkl _))
  simp only [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_two, Complex.norm_natCast]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have H := pow_le_pow_left₀ (by positivity : 0 ≤ ‖z‖ / 2)
    (div_le_div_of_nonneg_right hR (by norm_num)) 2
  have H' := pow_le_pow_left₀ (by positivity) H k
  nlinarith only [
    mul_le_mul H' hm (by positivity)
      (by positivity : 0 ≤ ((R / 2) ^ 2) ^ k),
    Nat.cast_nonneg (α := ℝ) k.factorial]

/-- The normalized factorial series has successive inverse-order bounds on its tails. -/
theorem norm_normalizedBesselJ_sub_partialSum_le (m l : ℕ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) :
    ‖normalizedBesselJ m z - ∑ k ∈ Finset.range l, (-(z / 2) ^ 2) ^ k * (m.factorial : ℂ) /
      ((k.factorial : ℂ) * ((m + k).factorial : ℂ))‖ ≤
      Real.exp ((R / 2) ^ 2) / ((m : ℝ) + 1) ^ l := by
  let f (k : ℕ) := (-(z / 2) ^ 2) ^ k * (m.factorial : ℂ) /
    ((k.factorial : ℂ) * ((m + k).factorial : ℂ))
  let a := (R / 2) ^ 2
  have hf := summable_normalizedBesselJ m z
  change Summable f at hf
  have htail : normalizedBesselJ m z - ∑ k ∈ Finset.range l, f k =
      ∑' k : ℕ, f (k + l) := by
    rw [show normalizedBesselJ m z = ∑' k : ℕ, f k from rfl, ← hf.sum_add_tsum_nat_add l,
      add_sub_cancel_left]
  let g (k : ℕ) := a ^ k / (k.factorial : ℝ) / ((m : ℝ) + 1) ^ l
  have hg := (Real.summable_pow_div_factorial a).div_const (((m : ℝ) + 1) ^ l)
  change Summable g at hg
  have hgn (k : ℕ) : 0 ≤ g k := by dsimp only [g, a]; positivity
  have hnorm (k : ℕ) : ‖f (k + l)‖ ≤ g (k + l) := by
    dsimp only [g]
    rw [div_div]
    exact norm_normalizedBesselJ_term_le (Nat.le_add_left _ _) hR
  have hg' := (summable_nat_add_iff l).2 hg
  have hf' := hg'.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  change ‖normalizedBesselJ m z - ∑ k ∈ Finset.range l, f k‖ ≤ _
  rw [htail]
  refine (norm_tsum_le_tsum_norm hf').trans ((hf'.tsum_le_tsum hnorm hg').trans ?_)
  have hg₀ := hg.sum_add_tsum_nat_add l
  have he : (∑' k : ℕ, g k) = Real.exp a / ((m : ℝ) + 1) ^ l := by
    rw [show (∑' k : ℕ, g k) = _ from tsum_div_const]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← he]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hgn k)).trans_eq hg₀

/-- At uniformly bounded argument, the relative error of the leading monomial is bounded
by a constant times the reciprocal order. -/
theorem norm_normalizedBesselJ_sub_one_le (m : ℕ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) :
    ‖normalizedBesselJ m z - 1‖ ≤ Real.exp ((R / 2) ^ 2) / ((m : ℝ) + 1) := by
  simpa [Nat.factorial_ne_zero] using norm_normalizedBesselJ_sub_partialSum_le m 1 hR

/-- The normalized series has first correction `-z²/(4(m+1))` on bounded argument sets. -/
theorem norm_normalizedBesselJ_sub_firstCorrection_le (m : ℕ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) :
    ‖normalizedBesselJ m z - (1 - (z / 2) ^ 2 / ((m : ℂ) + 1))‖ ≤
      Real.exp ((R / 2) ^ 2) / ((m : ℝ) + 1) ^ 2 := by
  have H := norm_normalizedBesselJ_sub_partialSum_le m 2 hR
  convert H using 2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [Nat.add_comm m 1, Nat.add_comm 1 m, Nat.factorial_succ m]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, add_zero, div_self hfac,
    pow_one, Nat.factorial_one, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring

/-- The normalized series is continuous on the whole complex plane. -/
theorem continuous_normalizedBesselJ (m : ℕ) :
    Continuous (normalizedBesselJ m) := by
  have he (z : ℂ) : normalizedBesselJ m z =
      (m.factorial : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(m : ℂ) + 1} (-(z / 2) ^ 2) := by
    refine (summable_normalizedBesselJ m z).hasSum.unique
      (((hasSum_regularized0F1 _ _).mul_left (m.factorial : ℂ)).congr_fun fun k => ?_)
    have hΓ : Gamma ((m : ℂ) + 1 + k) = ((m + k).factorial : ℂ) := by
      rw [show (m : ℂ) + 1 + k = ((m + k : ℕ) : ℂ) + 1 by push_cast; ring]
      exact Complex.Gamma_nat_eq_factorial _
    rw [regularizedHGFunCoeff_empty, hΓ]
    ring
  rw [funext he]
  exact ((continuous_regularized0F1.comp (by fun_prop :
    Continuous fun z : ℂ => ((m : ℂ) + 1, -(z / 2) ^ 2))).const_mul _)

end DLMF.Bessel
