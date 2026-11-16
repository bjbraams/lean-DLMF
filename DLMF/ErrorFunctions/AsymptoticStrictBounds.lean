/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Exp
import DLMF.ErrorFunctions.BoundsAsymptotics.GaussianRemainders
import DLMF.Hypergeometric.Basic.RealPochhammer
import Mathlib.Tactic

/-!
# Strict error bounds and divergence of the real erfc expansion

Andrews, Askey and Roy, *Special Functions*, Appendix C, pp. 613–614.
The normalized expansion is asymptotic, with a strictly enveloping remainder;
it is divergent as an infinite series at every fixed positive argument.
Strictness follows from the positive Gaussian remainder integral. Growth of the
terms uses Mathlib's Pochhammer recurrence and factorial-versus-power limit.
-/

public section

open Filter Finset
open scoped Topology

namespace DLMF.Confluent.Real

/-- The normalized complementary-error expansion is strictly enveloped by its first
omitted term. Andrews–Askey–Roy, *Special Functions*, Appendix C, pp. 613–614
(synopsis AAR-C.1.1–C.2.2). Both remainder inequalities are strict. -/
theorem erfc_asymptotic_remainder_strict {x : ℝ} (hx : 0 < x) (N : ℕ) :
    let R := Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x -
      ∑ k ∈ range N, (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) / x ^ (2 * k)
    0 < (-1 : ℝ) ^ N * R ∧
      (-1 : ℝ) ^ N * R < (ascPochhammer ℝ N).eval (1 / 2) / x ^ (2 * N) := by
  let A := Real.sqrt Real.pi * x * Real.exp (x ^ 2)
  let R (n : ℕ) := A * TauCeti.Real.erfc x -
    ∑ k ∈ range n, (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) / x ^ (2 * k)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hpoch (k : ℕ) : DLMF.Hypergeometric.pochhammer (1 / 2 : ℂ) k =
      (((ascPochhammer ℝ k).eval (1 / 2) : ℝ) : ℂ) := by
    simpa using DLMF.Hypergeometric.pochhammer_ofReal (1 / 2) k
  have herfc : erfc (x : ℂ) = (TauCeti.Real.erfc x : ℂ) := by
    rw [erfc, erf_ofReal, TauCeti.Real.erfc_def]
    push_cast
    ring
  have hcast (n : ℕ) : erfcAsymptoticRemainder n (x : ℂ) =
      ((TauCeti.Real.erfc x - Real.exp (-x ^ 2) / Real.sqrt Real.pi *
        ∑ k ∈ range n, (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) /
          x ^ (2 * k + 1) : ℝ) : ℂ) := by
    rw [erfcAsymptoticRemainder, herfc]
    simp only [hpoch]
    push_cast
    rfl
  have hex : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hfac : A * (Real.exp (-x ^ 2) / Real.sqrt Real.pi) = x := by
    calc
      _ = x * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by
        dsimp only [A]
        field_simp
      _ = _ := by rw [hex, mul_one]
  have hR (n : ℕ) : A * (erfcAsymptoticRemainder n (x : ℂ)).re = R n := by
    rw [hcast, Complex.ofReal_re, mul_sub, ← mul_assoc, hfac, Finset.mul_sum]
    dsimp only [R]
    congr 1
    apply Finset.sum_congr rfl
    intro k _hk
    rw [pow_succ]
    field_simp
  have hpos (n : ℕ) : 0 < (-1 : ℝ) ^ n * R n := by
    rw [← hR n]
    convert mul_pos hA (erfc_remainder_pos hx n) using 1; ring
  have hstep : (-1 : ℝ) ^ N * R N =
      (ascPochhammer ℝ N).eval (1 / 2) / x ^ (2 * N) -
        (-1 : ℝ) ^ (N + 1) * R (N + 1) := by
    have hrel : R N = (-1 : ℝ) ^ N *
        ((ascPochhammer ℝ N).eval (1 / 2) / x ^ (2 * N)) + R (N + 1) := by
      simp only [R, Finset.sum_range_succ]
      ring
    have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hrel, mul_add, ← mul_assoc, hsign, one_mul, pow_succ]
    ring
  exact ⟨hpos N, by linarith [hpos (N + 1), hstep]⟩

/-- At fixed positive argument the erfc asymptotic terms grow without bound in modulus.
Andrews–Askey–Roy, *Special Functions*, Appendix C, pp. 613–614
(synopsis AAR-C.1.1–C.2.2). In particular the infinite series cannot converge. -/
theorem tendsto_erfc_asymptotic_term_norm {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ =>
      |(-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2) / x ^ (2 * n)|)
      atTop atTop := by
  have hbound (n : ℕ) :
      (n.factorial : ℝ) / 2 ^ n ≤ (ascPochhammer ℝ n).eval (1 / 2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
      push_cast
      have hp := ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hh : (n : ℝ) + 1 ≤ 2 * ((1 / 2 : ℝ) + n) := by linarith
      apply (div_le_iff₀ (by positivity)).mpr
      have hi := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp ih
      nlinarith
  have hzero : Tendsto (fun n : ℕ => (2 * x ^ 2) ^ n / (n.factorial : ℝ))
      atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨FloorSemiring.tendsto_pow_div_factorial_atTop (2 * x ^ 2),
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
  have hlim := hzero.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono _ hlim
  intro n
  dsimp only [Pi.inv_apply]
  simp only [inv_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hx, abs_of_nonneg (ascPochhammer_pos n (1 / 2 : ℝ)
      (by norm_num)).le, mul_pow, pow_mul]
  rw [← div_div]
  exact div_le_div_of_nonneg_right (hbound n) (by positivity)

end DLMF.Confluent.Real
