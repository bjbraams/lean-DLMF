/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Series.SigmaCoefficients
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Entire convergence of the Weierstrass sigma series

The factorial-normalized coefficient of weight `k` is bounded in absolute
value by `8^k/k!`. The two parameter-derivative terms in the recurrence use
weight `k - 1` and the remaining term uses weight `k - 2`. This gives a
product of exponential majorants on bounded parameter sets.
-/

public noncomputable section

open Filter Finset Metric Set
open scoped Topology

namespace DLMF.Weierstrass.SigmaPowerSeries

/-- Factorial majorant 8ᵏ/k!. -/
private def coefficientBound (k : ℕ) : ℝ := 8 ^ k / (k.factorial : ℝ)

/-- Nonnegativity of the factorial majorant. -/
private theorem coefficientBound_nonneg (k : ℕ) : 0 ≤ coefficientBound k := by
  unfold coefficientBound
  positivity

/-- One-step recursion for positive weight. -/
private theorem coefficientBound_pred {k : ℕ} (hk : 0 < k) :
    8 * coefficientBound (k - 1) = k * coefficientBound k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [coefficientBound, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have h₁ : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₂ : (j : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Two-step recursion from weight two onward. -/
private theorem coefficientBound_pred_two {k : ℕ} (hk : 2 ≤ k) :
    64 * coefficientBound (k - 2) = k * (k - 1 : ℝ) * coefficientBound k := by
  have h₁ := coefficientBound_pred (show 0 < k by omega)
  have h₂ := coefficientBound_pred (show 0 < k - 1 by omega)
  rw [show k - 1 - 1 = k - 2 by omega, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at h₂
  linear_combination 8 * h₂ + (k - 1 : ℝ) * h₁

/-- Factorial bound for normalized sigma coefficients. -/
private theorem abs_normalizedDoubleCoeff (m n : ℕ) :
    |(normalizedDoubleCoeff m n : ℝ)| ≤ coefficientBound (weight m n) := by
  let a (m n : ℕ) := (normalizedDoubleCoeff m n : ℝ)
  let majorant (k : ℕ) := ∀ m n, weight m n = k → |a m n| ≤ coefficientBound k
  suffices hh : ∀ k, majorant k by exact hh _ m n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j hk
    by_cases h0 : k = 0
    · have h : i = 0 ∧ j = 0 := by unfold weight at hk; omega
      simp [h0, h.1, h.2, a, coefficientBound]
    have hk₁ : 0 < k := by omega
    let B := coefficientBound k
    let C : ℝ := 6 * (2 * k) * (2 * k + 1)
    let T₁ : ℝ := if 1 ≤ j then 18 * (i + 1) * a (i + 1) (j - 1) else 0
    let T₂ : ℝ := if 2 ≤ i then 32 * (j + 1) * a (i - 2) (j + 1) else 0
    let T₃ : ℝ := if 1 ≤ i then a (i - 1) j else 0
    have hC : 0 < C := by dsimp [C]; positivity
    have hB : 0 ≤ B := coefficientBound_nonneg k
    have hrec : C * a i j = T₁ + T₂ - T₃ := by
      have hh := congrArg (fun q : ℚ => (q : ℝ)) (normalizedDoubleCoeff_recursion i j)
      push_cast [apply_ite] at hh
      rw [hk] at hh
      dsimp only [C, a, T₁, T₂, T₃]
      split_ifs at hh ⊢ <;> assumption
    have hb (r : ℝ) (u v : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 64 * k)
        (hw : weight u v = k - 1) : |r * a u v| ≤ 8 * (k : ℝ) ^ 2 * B := by
      have h := ih (k - 1) (by omega) u v hw
      rw [abs_mul, abs_of_nonneg hr]
      calc
        r * |a u v| ≤ (64 * k) * coefficientBound (k - 1) :=
          mul_le_mul hr' h (abs_nonneg _) (by positivity)
        _ = 8 * (k : ℝ) ^ 2 * B := by
          change _ = _ * coefficientBound k
          linear_combination (8 * (k : ℝ)) * coefficientBound_pred hk₁
    have hb₁ : |T₁| ≤ 8 * (k : ℝ) ^ 2 * B := by
      dsimp [T₁]
      split_ifs with hj
      · apply hb
        · positivity
        · have hh : i + 1 ≤ 2 * k := by unfold weight at hk; omega
          have hR : (i : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hh
          linarith
        · unfold weight at hk ⊢
          omega
      · simp
        positivity
    have hb₂ : |T₂| ≤ 8 * (k : ℝ) ^ 2 * B := by
      dsimp [T₂]
      split_ifs with hi
      · apply hb
        · positivity
        · have hh : j + 1 ≤ 2 * k := by unfold weight at hk; omega
          have hR : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hh
          linarith
        · unfold weight at hk ⊢
          omega
      · simp
        positivity
    have hb₃ : |T₃| ≤ (k : ℝ) ^ 2 * B := by
      dsimp [T₃]
      split_ifs with hi
      · have hk₂ : 2 ≤ k := by unfold weight at hk; omega
        have hw : weight (i - 1) j = k - 2 := by unfold weight at hk ⊢; omega
        refine (ih (k - 2) (by omega) (i - 1) j hw).trans ?_
        have hbb := coefficientBound_pred_two hk₂
        have hle : (k : ℝ) * (k - 1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc
          coefficientBound (k - 2) ≤ 64 * coefficientBound (k - 2) := by
            linarith [coefficientBound_nonneg (k - 2)]
          _ = k * (k - 1 : ℝ) * B := hbb
          _ ≤ (k : ℝ) ^ 2 * B := mul_le_mul_of_nonneg_right hle hB
      · simp
        positivity
    refine le_of_mul_le_mul_left ?_ hC
    calc
      C * |a i j| = |C * a i j| := by rw [abs_mul, abs_of_pos hC]
      _ = |T₁ + T₂ - T₃| := by rw [hrec]
      _ ≤ |T₁| + |T₂| + |T₃| := (abs_sub _ _).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ 17 * (k : ℝ) ^ 2 * B := by linarith
      _ ≤ C * B := mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) hB

/-- One term of the sigma series in the argument and the two lattice invariants. -/
@[expose] def sigmaSeriesTerm (p : ℕ × ℕ) (u : ℂ × ℂ × ℂ) : ℂ :=
  (normalizedDoubleCoeff p.1 p.2 : ℂ) * (u.2.1 / 2) ^ p.1 *
    (2 * u.2.2) ^ p.2 * u.1 ^ (2 * weight p.1 p.2 + 1)

/-- The absolutely convergent sigma series in three complex variables. -/
@[expose] def sigmaInvariantsSeries (u : ℂ × ℂ × ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, sigmaSeriesTerm p u

/-- Product exponential majorant on a ball of radius R. -/
private def majorantTerm (R : ℝ) (p : ℕ × ℕ) : ℝ :=
  R * (((8 ^ 2 * R ^ 5) ^ p.1 / (p.1.factorial : ℝ)) *
    ((8 ^ 3 * 2 * R ^ 7) ^ p.2 / (p.2.factorial : ℝ)))

/-- Summability of the product majorant over index pairs. -/
private theorem summable_majorantTerm (R : ℝ) : Summable (majorantTerm R) := by
  have hf := (Real.summable_pow_div_factorial (8 ^ 2 * R ^ 5)).norm
  have hg := (Real.summable_pow_div_factorial (8 ^ 3 * 2 * R ^ 7)).norm
  exact (summable_mul_of_summable_norm hf hg).mul_left R

/-- Uniform term bound throughout a closed ball. -/
private theorem norm_sigmaSeriesTerm_le {R : ℝ} (hR : 0 ≤ R) {u : ℂ × ℂ × ℂ}
    (hu : ‖u‖ ≤ R) (p : ℕ × ℕ) : ‖sigmaSeriesTerm p u‖ ≤ majorantTerm R p := by
  obtain ⟨m, n⟩ := p
  let k := weight m n
  have hz : ‖u.1‖ ≤ R := (le_max_left ..).trans hu
  have hx : ‖u.2.1 / 2‖ ≤ R := by
    rw [norm_div]
    norm_num
    have h : ‖u.2.1‖ ≤ R :=
      (le_max_left _ ‖u.2.2‖).trans ((le_max_right ‖u.1‖ ‖u.2‖).trans hu)
    linarith
  have hy : ‖2 * u.2.2‖ ≤ 2 * R := by
    rw [norm_mul]
    norm_num
    have h : ‖u.2.2‖ ≤ R :=
      (le_max_right ‖u.2.1‖ _).trans ((le_max_right ‖u.1‖ ‖u.2‖).trans hu)
    linarith
  have hF : (m.factorial : ℝ) * n.factorial ≤ k.factorial := by
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add m n)).trans
        (Nat.factorial_le (by unfold k weight; omega))
  have hFc : (0 : ℝ) < (m.factorial : ℝ) * n.factorial := by positivity
  have hFcoeff : coefficientBound k ≤ 8 ^ k / ((m.factorial : ℝ) * n.factorial) :=
    div_le_div_of_nonneg_left (by positivity) hFc hF
  simp only [sigmaSeriesTerm, norm_mul, norm_pow, Complex.norm_ratCast]
  rw [← norm_mul (2 : ℂ) u.2.2]
  change |(normalizedDoubleCoeff m n : ℝ)| * ‖u.2.1 / 2‖ ^ m *
    ‖2 * u.2.2‖ ^ n * ‖u.1‖ ^ (2 * k + 1) ≤ _
  calc
    _ ≤ (8 ^ k / ((m.factorial : ℝ) * n.factorial)) * R ^ m * (2 * R) ^ n *
        R ^ (2 * k + 1) := by
      gcongr
      exact (abs_normalizedDoubleCoeff m n).trans hFcoeff
    _ = _ := by
      simp only [majorantTerm, k, weight, pow_add, pow_mul, mul_pow]
      ring

/-- The terms of the sigma series have a common local summable majorant. -/
theorem sigmaSeriesTerm_localDominance (u : ℂ × ℂ × ℂ) :
    ∃ V ∈ 𝓝 u, ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ p v, v ∈ V → ‖sigmaSeriesTerm p v‖ ≤ M p := by
  let R := ‖u‖ + 1
  refine ⟨ball 0 R, isOpen_ball.mem_nhds ?_, majorantTerm R, summable_majorantTerm _,
    fun p v hv => norm_sigmaSeriesTerm_le (by dsimp [R]; positivity) ?_ p⟩
  · rw [mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  · rw [mem_ball, dist_zero_right] at hv
    exact hv.le

/-- Each sigma series term is a polynomial in the three variables. -/
theorem differentiable_sigmaSeriesTerm (p : ℕ × ℕ) : Differentiable ℂ (sigmaSeriesTerm p) := by
  unfold sigmaSeriesTerm
  fun_prop

/-- The sigma series is holomorphic in all three variables. -/
theorem differentiable_sigmaInvariantsSeries :
    Differentiable ℂ sigmaInvariantsSeries := by
  exact Complex.differentiable_tsum_of_locally_dominated differentiable_sigmaSeriesTerm
    sigmaSeriesTerm_localDominance

/-- The sigma series is jointly entire in the argument and both invariants. -/
theorem analytic_sigmaInvariantsSeries :
    AnalyticOnNhd ℂ sigmaInvariantsSeries univ :=
  differentiable_sigmaInvariantsSeries.differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ

/-- The sigma series converges absolutely at every parameter triple. -/
theorem summable_norm_sigmaSeriesTerm (u : ℂ × ℂ × ℂ) :
    Summable fun p => ‖sigmaSeriesTerm p u‖ := by
  obtain ⟨V, hV, g, hg, hbound⟩ := sigmaSeriesTerm_localDominance u
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => hbound p u (mem_of_mem_nhds hV)) hg


end DLMF.Weierstrass.SigmaPowerSeries
