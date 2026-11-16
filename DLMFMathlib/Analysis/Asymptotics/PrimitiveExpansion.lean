/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import DLMFMathlib.Analysis.Asymptotics.IntegralPowerSeries
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Integrated inverse-power expansions with their integration constant

Olver, *Asymptotics and Special Functions*, Chapter 1, §8.2, pp. 20–21,
synopsis O-1.14. The inverse-linear coefficient contributes a logarithm.
The constant is the convergent tail of the remainder after the first two terms,
minus the two initial primitive values. Mathlib's real-power tail integrals and
finite-sum integration evaluate every later truncation.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory Asymptotics Finset
open scoped Topology

namespace Asymptotics

/-- Termwise indefinite integration preserves a full expansion after adding its uniquely
specified integration constant and logarithmic term. Olver, Chapter 1, §8.2, synopsis O-1.14. -/
theorem HasAsymptoticExpansion.exists_intervalIntegral_inv_pow {f : ℝ → ℂ}
    {a : ℕ → ℂ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hi : ∀ b, x₀ ≤ b → IntervalIntegrable f volume x₀ b)
    (hf : HasAsymptoticExpansion atTop (fun n (x : ℝ) => x⁻¹ ^ n) a f) :
    ∃ C : ℂ, ∀ N : ℕ,
      (fun x : ℝ => (∫ t in x₀..x, f t) -
        (a 0 * x + a 1 * Real.log x + C -
          ∑ k ∈ Icc 2 (N + 1), a k / (k - 1 : ℂ) * (x : ℂ)⁻¹ ^ (k - 1)))
        =O[atTop] (fun x : ℝ => x⁻¹ ^ (N + 1)) := by
  have hIntegralPow (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
      (∫ t in Ioi x, t⁻¹ ^ n) = x⁻¹ ^ (n - 1) / (n - 1 : ℝ) := by
    have hn2 : n - 2 + 2 = n := by omega
    have hn1 : n - 2 + 1 = n - 1 := by omega
    have h := Asymptotics.integral_Ioi_inv_pow hx (n - 2)
    simpa only [← Nat.cast_add_one, hn2, hn1, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] using h
  let R (n : ℕ) (x : ℝ) := f x - ∑ j ∈ range n, x⁻¹ ^ j • a j
  have hiTerm (j : ℕ) (b : ℝ) (hb : x₀ ≤ b) :
      IntervalIntegrable (fun t : ℝ => t⁻¹ ^ j • a j) volume x₀ b := by
    apply ContinuousOn.intervalIntegrable
    have hc : ContinuousOn (fun t : ℝ => t⁻¹ ^ j) (uIcc x₀ b) := by
      apply (continuousOn_id.inv₀ ?_).pow
      intro t ht
      rw [uIcc_of_le hb] at ht
      exact (hx₀.trans_le ht.1).ne'
    exact hc.smul continuousOn_const
  have hiR (n : ℕ) (b : ℝ) (hb : x₀ ≤ b) : IntervalIntegrable (R n) volume x₀ b := by
    dsimp only [R]
    exact (hi b hb).sub (by
      simpa only [Finset.sum_fn] using
        (IntervalIntegrable.sum (range n) (fun j _ => hiTerm j b hb)))
  have hR (n : ℕ) : R n =O[atTop] fun t : ℝ => t ^ (-(n : ℝ)) := by
    simpa only [R, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow] using hf n
  have hnReal (n : ℕ) (hn : 2 ≤ n) : -(n : ℝ) < -1 := by
    have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hiTail (n : ℕ) (hn : 2 ≤ n) : IntegrableOn (R n) (Set.Ioi x₀) :=
    (hR n).integrableOn_Ioi_of_rpow hx₀ (hiR n) (hnReal n hn)
  let C := (∫ t in Set.Ioi x₀, R 2 t) - a 0 * x₀ - a 1 * Real.log x₀
  have hprim (x : ℝ) (hx : x₀ ≤ x) :
      (∫ t in x₀..x, f t) = a 0 * x + a 1 * Real.log x + C - ∫ t in Set.Ioi x, R 2 t := by
    have hs : (∫ t in x₀..x, ∑ j ∈ range 2, t⁻¹ ^ j • a j) =
        (x - x₀) • a 0 + (Real.log x - Real.log x₀) • a 1 := by
      simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, pow_zero, one_smul,
        pow_one]
      rw [intervalIntegral.integral_add (intervalIntegrable_const)
        (by simpa only [pow_one] using hiTerm 1 x hx),
        intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
        integral_inv_of_pos hx₀ (hx₀.trans_le hx),
        Real.log_div (hx₀.trans_le hx).ne' hx₀.ne']
    have hr : (∫ t in x₀..x, R 2 t) =
        (∫ t in x₀..x, f t) - ((x - x₀) • a 0 + (Real.log x - Real.log x₀) • a 1) := by
      dsimp only [R]
      rw [intervalIntegral.integral_sub (hi x hx)
        (by simpa only [Finset.sum_fn] using
          (IntervalIntegrable.sum (range 2) (fun j _ => hiTerm j x hx))), hs]
    have ht := intervalIntegral.integral_Ioi_sub_Ioi (hiTail 2 (by omega)) hx
    rw [hr] at ht
    dsimp only [C]
    simp only [Complex.real_smul, Complex.ofReal_sub] at ht
    linear_combination -ht
  refine ⟨C, fun N => ?_⟩
  have htailBound : (fun x => ∫ t in Set.Ioi x, R (N + 2) t) =O[atTop]
      fun x : ℝ => x⁻¹ ^ (N + 1) := by
    have ht := (hR (N + 2)).integral_Ioi_rpow (hnReal (N + 2) (by omega))
    have he : -((N + 2 : ℕ) : ℝ) + 1 = -((N + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa only [he, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow] using ht
  have hsum (x : ℝ) : ∑ j ∈ range (N + 2), x⁻¹ ^ j • a j =
      (∑ j ∈ range 2, x⁻¹ ^ j • a j) + ∑ j ∈ Icc 2 (N + 1), x⁻¹ ^ j • a j := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact (sum_range_add_sum_Ico _ (by omega : 2 ≤ N + 2)).symm
  have hsplit (x : ℝ) : R 2 x = R (N + 2) x + ∑ j ∈ Icc 2 (N + 1), x⁻¹ ^ j • a j := by
    dsimp only [R]
    rw [hsum]
    abel
  have hiPow (x : ℝ) (hx : 0 < x) (j : ℕ) (hj : 2 ≤ j) :
      IntegrableOn (fun t : ℝ => t⁻¹ ^ j • a j) (Set.Ioi x) := by
    have ht := (integrableOn_Ioi_rpow_of_lt (hnReal j hj) hx).smul_const (a j)
    simpa only [IntegrableOn, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow] using ht
  have htailExact (x : ℝ) (hx : x₀ ≤ x) :
      (∫ t in Set.Ioi x, R 2 t) = (∫ t in Set.Ioi x, R (N + 2) t) +
        ∑ j ∈ Icc 2 (N + 1), a j / (j - 1 : ℂ) * (x : ℂ)⁻¹ ^ (j - 1) := by
    have hxpos := hx₀.trans_le hx
    have hfun : R 2 = fun t => R (N + 2) t + ∑ j ∈ Icc 2 (N + 1), t⁻¹ ^ j • a j :=
      funext hsplit
    rw [hfun, integral_add ((hiTail (N + 2) (by omega)).mono_set (Ioi_subset_Ioi hx))
      (integrable_finsetSum _ (fun j hj => hiPow x hxpos j (mem_Icc.mp hj).1)),
      integral_finsetSum _ (fun j hj => hiPow x hxpos j (mem_Icc.mp hj).1)]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [integral_smul_const, hIntegralPow j (mem_Icc.mp hj).1 hxpos]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  refine htailBound.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop x₀] with x hx
  rw [hprim x hx, htailExact x hx]
  ring

end Asymptotics
