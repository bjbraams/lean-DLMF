/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic
import DLMF.ExpIntegrals.ZerosIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The exact Gibbs limit for the square-wave Fourier sums

Temme, *Special Functions* (1996), §7.4, pp. 181–183, synopsis TEM-07-10.
The overshoot is described by an exact sine integral and a strict inequality,
without a decimal approximation.
The finite first-peak proof computes the derivative using a telescoping
trigonometric identity and Mathlib's derivative-sign monotonicity theorems.
-/

public noncomputable section
open Filter Finset
open scoped Real Topology Nat
namespace DLMF.Confluent

/-- The odd-frequency square-wave Fourier partial sum,
Temme pp. 181–183, synopsis TEM-07-10. -/
@[expose]
def Real.squareWaveFourierSum (n : ℕ) (x : ℝ) : ℝ :=
  4 / Real.pi * ∑ k ∈ range n, Real.sin ((2 * k + 1) * x) / (2 * k + 1)

/-- The defining trigonometric sum for the Gibbs limit, Temme §7.4. -/
theorem Real.squareWaveFourierSum_def (n : ℕ) (x : ℝ) : Real.squareWaveFourierSum n x =
    4 / Real.pi * ∑ k ∈ range n, Real.sin ((2 * k + 1) * x) / (2 * k + 1) := rfl

/-- Uniform sine-integral approximation away from the second discontinuity,
Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.squareWaveFourierSum_sinIntegral_uniform {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi - δ),
        |Real.squareWaveFourierSum n x -
          2 / Real.pi * Real.sinIntegral (2 * n * x)| ≤ C / n := by
  sorry

/-- The scaled Gibbs profile, Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.tendsto_squareWaveFourierSum_scaled {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => Real.squareWaveFourierSum n (c / (2 * n)))
      atTop (𝓝 (2 / Real.pi * Real.sinIntegral c)) := by
  sorry

/-- The first positive Fourier peak occurs at `π/(2n)`, Temme's Gibbs discussion,
pp. 181–183, synopsis TEM-07-10. -/
theorem Real.squareWaveFourierSum_le_first_peak {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / n)) :
    Real.squareWaveFourierSum n x ≤ Real.squareWaveFourierSum n (Real.pi / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos (t : ℝ) :
      2 * _root_.Real.sin t * (∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) =
        _root_.Real.sin (2 * n * t) := by
    rw [mul_sum]
    have he (k : ℕ) :
        2 * _root_.Real.sin t * _root_.Real.cos ((2 * k + 1) * t) =
          _root_.Real.sin (2 * (k + 1) * t) - _root_.Real.sin (2 * k * t) := by
      rw [show 2 * ((k : ℝ) + 1) * t = (2 * k + 1) * t + t by ring,
        show 2 * (k : ℝ) * t = (2 * k + 1) * t - t by ring,
        _root_.Real.sin_add, _root_.Real.sin_sub]
      ring
    simp_rw [he]
    convert sum_range_sub (fun k : ℕ => _root_.Real.sin (2 * k * t)) n using 1 <;>
      simp [Nat.cast_add, Nat.cast_one]
  have hd (t : ℝ) : HasDerivAt (Real.squareWaveFourierSum n)
      (4 / _root_.Real.pi * ∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) t := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro k _hk
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hk] using
      ((((hasDerivAt_id t).const_mul (2 * (k : ℝ) + 1)).sin).div_const
        (2 * (k : ℝ) + 1))
  have hdiff : Differentiable ℝ (Real.squareWaveFourierSum n) := fun t =>
    (hd t).differentiableAt
  have hc := hdiff.continuous
  have hp0 : 0 ≤ _root_.Real.pi / (2 * n) := by positivity
  have hpp : _root_.Real.pi / (2 * n) ≤ _root_.Real.pi / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith [_root_.Real.pi_pos]
  have hnp : _root_.Real.pi / n ≤ _root_.Real.pi := by
    rw [div_le_iff₀ hn0]
    nlinarith [_root_.Real.pi_pos]
  have hm : MonotoneOn (Real.squareWaveFourierSum n)
      (Set.Icc 0 (_root_.Real.pi / (2 * n))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have htπ : t < _root_.Real.pi := lt_of_lt_of_le ht.2 (hpp.trans hnp)
    have hspos := _root_.Real.sin_pos_of_pos_of_lt_pi ht.1 htπ
    have hst : 0 ≤ _root_.Real.sin (2 * n * t) := by
      apply _root_.Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) ht.1.le)
      nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp ht.2]
    have hsum : 0 ≤ ∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t) := by
      nlinarith [hcos t]
    rw [(hd t).deriv]
    exact mul_nonneg (by positivity) hsum
  have ha : AntitoneOn (Real.squareWaveFourierSum n)
      (Set.Icc (_root_.Real.pi / (2 * n)) (_root_.Real.pi / n)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have htpos : 0 < t := lt_of_le_of_lt hp0 ht.1
    have hspos := _root_.Real.sin_pos_of_pos_of_lt_pi htpos (lt_of_lt_of_le ht.2 hnp)
    have hst : _root_.Real.sin (2 * n * t) ≤ 0 := by
      have hlow := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp ht.1
      have hhigh := (lt_div_iff₀ hn0).mp ht.2
      have h := _root_.Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (x := 2 * n * t - 2 * _root_.Real.pi) (by nlinarith) (by nlinarith)
      simpa only [_root_.Real.sin_sub_two_pi] using h
    have hsum : (∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) ≤ 0 := by
      nlinarith [hcos t]
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  by_cases hxp : x ≤ _root_.Real.pi / (2 * n)
  · exact hm ⟨hx.1, hxp⟩ ⟨hp0, le_rfl⟩ hxp
  · exact ha ⟨le_rfl, hpp⟩ ⟨le_of_not_ge hxp, hx.2⟩ (le_of_not_ge hxp)

/-- The exact first-peak limiting value is larger than the limiting plateau,
Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.one_lt_gibbs_peak : 1 < 2 / Real.pi * Real.sinIntegral Real.pi := by
  have hs := ExpIntegralZeros.si_nat_mul_pi (n := 1) (by omega)
  norm_num only [Nat.cast_one, one_mul, pow_one, neg_mul, one_mul] at hs
  rw [div_mul_eq_mul_div, lt_div_iff₀ _root_.Real.pi_pos]
  linarith

end DLMF.Confluent
