/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.EquationAndSolutions
public import DLMF.Elementary.Basic.InverseTrigonometric
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Complex.Sqrt

import DLMF.Mathieu.Basic.Floquet
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import DLMF.Elementary.Trigonometric.InverseBranches
import SeveralComplexVariables.SeparateAnalytic
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.SmoothSeries
import DLMF.Mathieu.Properties.FloquetExponents

/-!
# Fourier series of Floquet solutions of Mathieu's equation

This file proves the Fourier series of Floquet solutions of Mathieu's equation and its converse
(DLMF §28.2(iv)). Characteristic exponents and Ince's uniqueness theorem live in
`DLMF.Mathieu.Properties.FloquetExponents`; Floquet's theorem, the characteristic equation, the
connection formula and the Floquet dichotomy are in `DLMF.Mathieu.Basic.Floquet`.

## Main results

* `IsFloquetSolution.exists_fourier`, `isFloquetSolution_of_recurrence`: the Fourier series of
  a Floquet solution and its converse (DLMF 28.2.18–28.2.20).

-/

public noncomputable section

open Complex Set Filter ComplexConjugate

open scoped Topology Real

namespace DLMF.Mathieu

/-- Integration by parts behind the Floquet recurrence 28.2.19. -/
private lemma integral_floquet_rec {a q ν : ℂ} {w : ℂ → ℂ} (hf : IsMathieuSolution a q w)
    (hfl : ∀ z, w (z + π) = Complex.exp (π * I * ν) * w z) (n : ℤ) :
    q * (∫ x in (0 : ℝ)..π, w x * Complex.exp (-(I * (ν + 2 * ((n + 1 : ℤ) : ℂ)) * x))) -
      (a - (ν + 2 * n) ^ 2) * (∫ x in (0 : ℝ)..π, w x * Complex.exp (-(I * (ν + 2 * n) * x))) +
      q * (∫ x in (0 : ℝ)..π, w x * Complex.exp (-(I * (ν + 2 * ((n - 1 : ℤ) : ℂ)) * x))) =
      0 := by
  set μ : ℂ := ν + 2 * n with hμ
  let E : ℝ → ℂ := fun x => Complex.exp (-(I * μ * x))
  let g : ℝ → ℂ := fun x => deriv w x * E x + I * μ * w x * E x
  have hE : ∀ x : ℝ, HasDerivAt E (-(I * μ) * E x) x := by
    intro x
    have hl : HasDerivAt (fun x : ℝ => -(I * μ) * (x : ℂ)) (-(I * μ)) x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul (-(I * μ))).comp_ofReal
    have := (Complex.hasDerivAt_exp _).comp x hl
    convert this using 1
    · funext y; simp only [E, Function.comp_apply]; ring_nf
    · simp only [E]; ring_nf
  have hg : ∀ x : ℝ, HasDerivAt g
      ((2 * q * Complex.cos (2 * x) - a + μ ^ 2) * (w x * E x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => deriv w x)
        ((2 * q * Complex.cos (2 * x) - a) * w x) x := (hf.hasDerivAt_deriv x).comp_ofReal
    have h0 : HasDerivAt (fun x : ℝ => w x) (deriv w x) x :=
      (hf.differentiable x).hasDerivAt.comp_ofReal
    convert (h1.mul (hE x)).add (((h0.const_mul (I * μ))).mul (hE x)) using 1
    ring_nf
    rw [I_sq]
    ring
  have hcont : Continuous fun x : ℝ =>
      (2 * q * Complex.cos (2 * x) - a + μ ^ 2) * (w x * E x) := by
    have := hf.differentiable.continuous
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun x _ => hg x) (hcont.intervalIntegrable _ _)
  have hwd : deriv w π = Complex.exp (π * I * ν) * deriv w 0 := by
    have h := congrArg (fun f => deriv f 0) (funext hfl)
    rw [deriv_comp_add_const, zero_add] at h
    rw [h, deriv_const_mul _ (hf.differentiable 0)]
  have hw0 : w π = Complex.exp (π * I * ν) * w 0 := by simpa using hfl 0
  have hEπ : E π * Complex.exp (π * I * ν) = 1 := by
    simp only [E, ← Complex.exp_add]
    rw [show -(I * μ * ((π : ℝ) : ℂ)) + π * I * ν = (-n : ℤ) * (2 * π * I) by
      rw [hμ]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have h0 : ∫ x in (0 : ℝ)..π, (2 * q * Complex.cos (2 * x) - a + μ ^ 2) * (w x * E x) = 0 := by
    rw [hint]
    simp only [g]
    rw [hwd, hw0]
    simp only [E, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    linear_combination (deriv w 0 + I * μ * w 0) * hEπ
  have hpt : ∀ x : ℝ, (2 * q * Complex.cos (2 * x) - a + μ ^ 2) * (w x * E x) =
      q * (w x * Complex.exp (-(I * (ν + 2 * ((n + 1 : ℤ) : ℂ)) * x))) +
        q * (w x * Complex.exp (-(I * (ν + 2 * ((n - 1 : ℤ) : ℂ)) * x))) +
        (μ ^ 2 - a) * (w x * E x) := by
    intro x
    have e1 : Complex.exp (-(I * (ν + 2 * ((n + 1 : ℤ) : ℂ)) * x)) =
        E x * Complex.exp (-(2 * x) * I) := by
      simp only [E, ← Complex.exp_add]; congr 1; rw [hμ]; push_cast; ring
    have e2 : Complex.exp (-(I * (ν + 2 * ((n - 1 : ℤ) : ℂ)) * x)) =
        E x * Complex.exp ((2 * x) * I) := by
      simp only [E, ← Complex.exp_add]; congr 1; rw [hμ]; push_cast; ring
    rw [e1, e2, Complex.cos]
    ring
  have hc : ∀ m : ℂ, Continuous fun x : ℝ => w x * Complex.exp (-(I * m * x)) := by
    intro m
    have := hf.differentiable.continuous
    fun_prop
  have hcE : Continuous fun x : ℝ => w x * E x := hc μ
  simp_rw [hpt] at h0
  rw [intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _ |>.add
      (((hc _).intervalIntegrable _ _).const_mul _)) ((hcE.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _)
      (((hc _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h0
  linear_combination h0

/-- **Fourier series of a Floquet solution** (DLMF 28.2.18–28.2.19): a Floquet solution with
respect to `ν` is `w(z) = ∑_{n ∈ ℤ} c_{2n} e^{i(ν+2n)z}`, absolutely convergent (and locally
uniformly on `ℂ`), and the coefficients satisfy
`q c_{2n+2} - (a - (ν+2n)²) c_{2n} + q c_{2n-2} = 0`. (`c n` stands for DLMF's `c_{2n}`.) -/
@[dlmf 28.2.E18, dlmf 28.2.E19]
theorem IsFloquetSolution.exists_fourier {a q ν : ℂ} {w : ℂ → ℂ}
    (hw : IsFloquetSolution a q ν w) :
    ∃ c : ℤ → ℂ, (∀ z, Summable (fun n => ‖c n * Complex.exp (I * (ν + 2 * n) * z)‖)) ∧
      (∀ z, HasSum (fun n => c n * Complex.exp (I * (ν + 2 * n) * z)) (w z)) ∧
      ∀ n : ℤ, q * c (n + 1) - (a - (ν + 2 * n) ^ 2) * c n + q * c (n - 1) = 0 := by
  obtain ⟨hf, -, hfl⟩ := hw
  set U : ℂ → ℂ := fun z => Complex.exp (-(I * ν * (z / 2))) * w (z / 2) with hUdef
  have hU : Differentiable ℂ U := by
    have := hf.differentiable
    fun_prop
  have hUper : ∀ z, U (z + 2 * π) = U z := by
    intro z
    simp only [U]
    rw [show (z + 2 * π) / 2 = z / 2 + π by ring, hfl, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  set c : ℤ → ℂ := fun k => (1 / (2 * π) : ℂ) *
    ∫ x in (0 : ℝ)..2 * π, U x * Complex.exp (-(k * x * I)) with hc
  have hcJ : ∀ k : ℤ, c k = (1 / π : ℂ) *
      ∫ x in (0 : ℝ)..π, w x * Complex.exp (-(I * (ν + 2 * k) * x)) := by
    intro k
    have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * π)
      (fun s : ℝ => w s * Complex.exp (-(I * (ν + 2 * k) * s))) (two_ne_zero (α := ℝ))
    simp only [zero_div, show 2 * π / 2 = π by ring] at h
    simp only [c]
    rw [show (∫ x in (0 : ℝ)..2 * π, U x * Complex.exp (-(k * x * I))) =
        ∫ x in (0 : ℝ)..2 * π, w ((x / 2 : ℝ) : ℂ) *
          Complex.exp (-(I * (ν + 2 * k) * ((x / 2 : ℝ) : ℂ))) from ?_, h]
    · rw [real_smul]; push_cast; field_simp
    · congr 1; funext x
      simp only [U]; push_cast
      rw [mul_comm (Complex.exp _) (w _), mul_assoc, ← Complex.exp_add]
      congr 2; ring
  refine ⟨c, fun z => ?_, fun z => ?_, fun n => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := fourierIntegral_periodic_decay hU hUper (2 * |z.im| + 1)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_exp_neg_abs_int.mul_left
        (‖(1 / (2 * π) : ℂ)‖ * C * Real.exp (-(ν * z).im)))
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have h1 := hC k
    have hre : (I * (ν + 2 * k) * z).re = -(ν * z).im - 2 * k * z.im := by
      simp [mul_re, mul_im]; ring
    rw [hre]
    have h2 : -(ν * z).im - 2 * k * z.im ≤ -(ν * z).im + 2 * |(k : ℝ)| * |z.im| := by
      have := neg_abs_le ((k : ℝ) * z.im)
      rw [abs_mul] at this
      linarith
    calc ‖(1 / (2 * π) : ℂ)‖ * ‖∫ x in (0 : ℝ)..2 * π, U x * Complex.exp (-(k * x * I))‖ *
          Real.exp (-(ν * z).im - 2 * k * z.im)
        ≤ ‖(1 / (2 * π) : ℂ)‖ * (C * Real.exp (-((2 * |z.im| + 1) * |(k : ℝ)|))) *
          Real.exp (-(ν * z).im + 2 * |(k : ℝ)| * |z.im|) := by
          gcongr
          · push_cast at h1 ⊢; exact h1
      _ = _ := by
          rw [show -(ν * z).im + 2 * |(k : ℝ)| * |z.im| =
            -(ν * z).im + -|(k : ℝ)| + (2 * |z.im| + 1) * |(k : ℝ)| by ring,
            Real.exp_add, Real.exp_add]
          have e : Real.exp (-((2 * |z.im| + 1) * |(k : ℝ)|)) *
              Real.exp ((2 * |z.im| + 1) * |(k : ℝ)|) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination (‖(1 / (2 * π) : ℂ)‖ * C * Real.exp (-(ν * z).im) *
            Real.exp (-|(k : ℝ)|)) * e
  · have h := (hasSum_fourier_of_differentiable_periodic hU hUper (2 * z)).mul_left
        (Complex.exp (I * ν * z))
    have e : Complex.exp (I * ν * z) * U (2 * z) = w z := by
      simp only [U]
      rw [show 2 * z / 2 = z by ring, ← mul_assoc, ← Complex.exp_add]
      rw [show I * ν * z + -(I * ν * z) = 0 by ring, Complex.exp_zero, one_mul]
    rw [e] at h
    convert h using 2 with k
    simp only [c]
    rw [show I * (ν + 2 * k) * z = k * (2 * z) * I + I * ν * z by ring, Complex.exp_add]
    ring
  · rw [hcJ, hcJ, hcJ]
    have := integral_floquet_rec hf hfl n
    push_cast at this ⊢
    linear_combination (1 / π : ℂ) * this

/-- A function on `ℤ` that is eventually (cofinitely) at most `1` is bounded above. -/
private lemma exists_bound_of_eventually_le_one_cofinite {f : ℤ → ℝ}
    (h : ∀ᶠ n in cofinite, f n ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ n, f n ≤ C := by
  have hfin : {n | ¬ f n ≤ 1}.Finite := Filter.eventually_cofinite.1 h
  obtain ⟨M, hM⟩ := (hfin.image f).bddAbove
  refine ⟨max 1 M, by positivity, fun n => ?_⟩
  by_cases hn : f n ≤ 1
  · exact hn.trans (le_max_left _ _)
  · exact (hM ⟨n, hn, rfl⟩).trans (le_max_right _ _)

/-- Exponential decay of a sequence with `|c_n|^{1/|n|} → 0`. -/
private lemma norm_le_exp_of_tendsto_rpow_cofinite {c : ℤ → ℂ}
    (hlim : Tendsto (fun n : ℤ => ‖c n‖ ^ (1 / (|n| : ℝ))) cofinite (𝓝 0)) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ n, ‖c n‖ ≤ C * Real.exp (-(R * |(n : ℝ)|)) := by
  have h1 : ∀ᶠ n : ℤ in cofinite, ‖c n‖ ^ (1 / (|n| : ℝ)) < Real.exp (-R) :=
    hlim.eventually (gt_mem_nhds (Real.exp_pos _))
  have h2 : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := Filter.eventually_cofinite_ne 0
  obtain ⟨C, hC0, hC⟩ :=
      exists_bound_of_eventually_le_one_cofinite (f := fun n => ‖c n‖ * Real.exp (R * |(n : ℝ)|))
    (by
      filter_upwards [h1, h2] with n hn hn0
      have hpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn0)
      have e : ‖c n‖ = (‖c n‖ ^ (1 / (|n| : ℝ))) ^ (|(n : ℝ)|) := by
        rw [← Real.rpow_mul (norm_nonneg _), one_div,
          inv_mul_cancel₀ hpos.ne', Real.rpow_one]
      have hle : ‖c n‖ ≤ Real.exp (-R) ^ (|(n : ℝ)|) := by
        rw [e]
        exact Real.rpow_le_rpow (by positivity) hn.le hpos.le
      rw [← Real.exp_mul] at hle
      calc ‖c n‖ * Real.exp (R * |(n : ℝ)|) ≤ Real.exp (-R * |(n : ℝ)|) *
            Real.exp (R * |(n : ℝ)|) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp)
  refine ⟨C, hC0, fun n => ?_⟩
  have := hC n
  have hp := Real.exp_pos (R * |(n : ℝ)|)
  calc ‖c n‖ = ‖c n‖ * Real.exp (R * |(n : ℝ)|) * Real.exp (-(R * |(n : ℝ)|)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ C * Real.exp (-(R * |(n : ℝ)|)) := by gcongr

/-- `‖x‖^k ≤ e^{2‖x‖}` for `k ≤ 2`. -/
private lemma norm_pow_le_exp_two_mul_norm {x : ℂ} {k : ℕ} (hk : k ≤ 2) : ‖x ^ k‖ ≤
    Real.exp (2 * ‖x‖) := by
  rw [norm_pow]
  have h1 : max 1 ‖x‖ ≤ Real.exp ‖x‖ := max_le (Real.one_le_exp (norm_nonneg _))
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _) |>.trans_eq' rfl)
  calc ‖x‖ ^ k ≤ (max 1 ‖x‖) ^ k := by gcongr; exact le_max_right _ _
    _ ≤ (max 1 ‖x‖) ^ 2 := pow_le_pow_right₀ (le_max_left _ _) hk
    _ ≤ Real.exp ‖x‖ ^ 2 := by gcongr
    _ = Real.exp (2 * ‖x‖) := by rw [← Real.exp_nat_mul]; norm_num

/-- Uniform bound for the terms `c_n (i(ν+2n))^k e^{i(ν+2n)z}`, `k ≤ 2`, `‖z‖ ≤ ρ`. -/
private lemma exists_summable_floquet_term_bound {c : ℤ → ℂ}
    (hlim : Tendsto (fun n : ℤ => ‖c n‖ ^ (1 / (|n| : ℝ))) cofinite (𝓝 0)) (ν : ℂ) (ρ : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ (k : ℕ), k ≤ 2 → ∀ n (z : ℂ), ‖z‖ ≤ ρ →
      ‖c n * (I * (ν + 2 * n)) ^ k * Complex.exp (I * (ν + 2 * n) * z)‖ ≤ u n := by
  obtain ⟨C, hC0, hC⟩ := norm_le_exp_of_tendsto_rpow_cofinite hlim (2 * (2 + ρ) + 1)
  refine ⟨fun n => C * Real.exp ((2 + ρ) * ‖ν‖) * Real.exp (-|(n : ℝ)|),
    summable_exp_neg_abs_int.mul_left _, fun k hk n z hz => ?_⟩
  set X : ℝ := ‖ν‖ + 2 * |(n : ℝ)|
  have hX : ‖I * (ν + 2 * n)‖ ≤ X := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    simp [X]
  have hX0 : 0 ≤ X := by positivity
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have e1 := norm_pow_le_exp_two_mul_norm (x := I * (ν + 2 * n)) hk
  have e2 : (I * (ν + 2 * n) * z).re ≤ X * ρ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hX hz (norm_nonneg _) hX0
  calc ‖c n‖ * ‖(I * (ν + 2 * n)) ^ k‖ * Real.exp (I * (ν + 2 * n) * z).re
      ≤ (C * Real.exp (-((2 * (2 + ρ) + 1) * |(n : ℝ)|))) * Real.exp (2 * X) *
          Real.exp (X * ρ) := by
        gcongr
        · exact hC n
        · exact e1.trans (Real.exp_le_exp.2 (by linarith))
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        simp only
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        simp only [X]; ring

/-- **Converse** (DLMF 28.2.20): a nontrivial solution `c_{2n}` of the recurrence 28.2.19 with
`|c_{2n}|^{1/|n|} → 0` as `n → ±∞` yields a Floquet solution `∑ c_{2n} e^{i(ν+2n)z}`. -/
@[dlmf 28.2.E20]
theorem isFloquetSolution_of_recurrence {a q ν : ℂ} {c : ℤ → ℂ} (hc : c ≠ 0)
    (hrec : ∀ n : ℤ, q * c (n + 1) - (a - (ν + 2 * n) ^ 2) * c n + q * c (n - 1) = 0)
    (hlim : Tendsto (fun n : ℤ => ‖c n‖ ^ (1 / (|n| : ℝ))) (Filter.cofinite) (𝓝 0)) :
    IsFloquetSolution a q ν (fun z => ∑' n : ℤ, c n * Complex.exp (I * (ν + 2 * n) * z)) := by
  set g : ℕ → ℤ → ℂ → ℂ := fun k n z =>
    c n * (I * (ν + 2 * n)) ^ k * Complex.exp (I * (ν + 2 * n) * z) with hgdef
  have hsum : ∀ k, k ≤ 2 → ∀ z, Summable (fun n => g k n z) := by
    intro k hk z
    obtain ⟨u, hu, hb⟩ := exists_summable_floquet_term_bound hlim ν ‖z‖
    exact Summable.of_norm_bounded hu fun n => hb k hk n z le_rfl
  have hder : ∀ k, k ≤ 1 → ∀ y,
      HasDerivAt (fun z => ∑' n, g k n z) (∑' n, g (k + 1) n y) y := by
    intro k hk y
    obtain ⟨u, hu, hb⟩ := exists_summable_floquet_term_bound hlim ν (‖y‖ + 1)
    refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 (‖y‖ + 1)) (y₀ := 0) hu
      Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun n z _ => ?_)
      (fun n z hz => hb (k + 1) (by omega) n z (by simpa using (mem_ball_zero_iff.1 hz).le))
      (by simp; positivity) (hsum k (by omega) 0) (by simp)
    have := ((hasDerivAt_id z).const_mul (I * (ν + 2 * n))).cexp.const_mul
      (c n * (I * (ν + 2 * n)) ^ k)
    simp only [hgdef]
    convert this using 1
    · funext x; simp
    · simp; ring
  set w : ℂ → ℂ := fun z => ∑' n, g 0 n z with hwdef
  have hwe : (fun z => ∑' n : ℤ, c n * Complex.exp (I * (ν + 2 * n) * z)) = w := by
    funext z; simp [w, g]
  rw [hwe]
  have hdw : deriv w = fun z => ∑' n, g 1 n z := funext fun z => (hder 0 (by norm_num) z).deriv
  have hdiff : Differentiable ℂ w := fun z => (hder 0 (by norm_num) z).differentiableAt
  -- the differential equation
  have hode : ∀ z, ∑' n, g 2 n z = (2 * q * Complex.cos (2 * z) - a) * w z := by
    intro z
    set e : ℤ → ℂ := fun n => Complex.exp (I * (ν + 2 * n) * z)
    have S0 : HasSum (fun n => c n * e n) (w z) := by
      have := (hsum 0 (by norm_num) z).hasSum
      simpa [g, e, w] using this
    have Sp : HasSum (fun n => c (n + 1) * e n) (Complex.exp (-(2 * z) * I) * w z) := by
      have h := S0.mul_left (Complex.exp (-(2 * z) * I))
      have h' := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 h
      convert h' using 1
      funext n
      simp only [Function.comp_apply, Equiv.coe_addRight, e]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have Sm : HasSum (fun n => c (n - 1) * e n) (Complex.exp ((2 * z) * I) * w z) := by
      have h := S0.mul_left (Complex.exp ((2 * z) * I))
      have h' := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 h
      convert h' using 1
      funext n
      simp only [Function.comp_apply, Equiv.subRight_apply, e]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have S2 : HasSum (fun n => g 2 n z) (q * (Complex.exp (-(2 * z) * I) * w z) +
        q * (Complex.exp ((2 * z) * I) * w z) - a * w z) := by
      have := ((Sp.mul_left q).add (Sm.mul_left q)).sub (S0.mul_left a)
      convert this using 1
      funext n
      simp only [g, e]
      have hr := hrec n
      have hI : (I * (ν + 2 * n)) ^ 2 = -(ν + 2 * n) ^ 2 := by rw [mul_pow, I_sq]; ring
      rw [hI]
      linear_combination (-Complex.exp (I * (ν + 2 * n) * z)) * hr
    rw [S2.tsum_eq, Complex.cos]
    ring
  refine ⟨⟨hdiff, fun z => ?_⟩, ?_, fun z => ?_⟩
  · rw [hdw, ← hode]
    exact hder 1 le_rfl z
  · -- nontriviality: the coefficients are recovered by integration over `[0, π]`
    intro hw0
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hc
    obtain ⟨C, hC0, hC⟩ := norm_le_exp_of_tendsto_rpow_cofinite hlim 1
    have hcs : Summable fun n => ‖c n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hC
        (summable_exp_neg_abs_int.mul_left C |>.congr fun n => by simp)
    have hlimt : ∀ t : ℝ, HasSum (fun n => c n * Complex.exp (2 * I * (n - m) * t)) 0 := by
      intro t
      have h0 : HasSum (fun n => g 0 n t) 0 := by
        have := (hsum 0 (by norm_num) t).hasSum
        rwa [show (∑' n, g 0 n t) = w t from rfl, hw0] at this
      have := h0.mul_left (Complex.exp (-(I * (ν + 2 * m) * t)))
      rw [mul_zero] at this
      convert this using 1
      funext n
      simp only [g, pow_zero, mul_one]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := π)
      (μ := MeasureTheory.volume) (F := fun n (t : ℝ) => c n * Complex.exp (2 * I * (n - m) * t))
      (f := fun _ => 0) (fun n _ => ‖c n‖)
      (fun n => (by fun_prop : Continuous fun t : ℝ =>
        c n * Complex.exp (2 * I * (n - m) * t)).aestronglyMeasurable)
      (fun n => MeasureTheory.ae_of_all _ fun t _ => by
        rw [norm_mul, Complex.norm_exp]
        simp [mul_re, mul_im])
      (MeasureTheory.ae_of_all _ fun t _ => hcs) intervalIntegrable_const
      (MeasureTheory.ae_of_all _ fun t _ => hlimt t)
    simp only [intervalIntegral.integral_zero] at hint
    have hval : ∀ n : ℤ, (∫ t in (0 : ℝ)..π, c n * Complex.exp (2 * I * (n - m) * t)) =
        if n = m then c m * π else 0 := by
      intro n
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hnm
      · subst hnm; simp [mul_comm]
      · have hne : 2 * I * ((n : ℂ) - m) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.2 ?_)
          exact_mod_cast hnm
        rw [integral_exp_mul_complex hne]
        have : Complex.exp (2 * I * ((n : ℂ) - m) * (π : ℝ)) = 1 := by
          rw [show 2 * I * ((n : ℂ) - m) * ((π : ℝ) : ℂ) = ((n - m : ℤ) : ℂ) * (2 * π * I) by
            push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I _
        simp [this]
    simp only [hval] at hint
    have := hint.unique (hasSum_ite_eq m (c m * π))
    exact hm (by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simpa [hπ] using this.symm)
  · simp only [w, g, pow_zero, mul_one]
    rw [← tsum_mul_left]
    congr 1; funext n
    rw [show I * (ν + 2 * n) * (z + π) = (π * I * ν + I * (ν + 2 * n) * z) +
      (n : ℂ) * (2 * π * I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add]
    ring

end DLMF.Mathieu
end
