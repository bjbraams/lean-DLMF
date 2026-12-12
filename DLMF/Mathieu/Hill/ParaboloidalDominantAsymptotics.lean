/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.InceEquation
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import all DLMF.Mathieu.Hill.InceSpec
import all DLMF.Mathieu.Hill.InceReflection
import DLMF.Mathieu.Hill.InceSpecReduction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import DLMFMathlib.Analysis.Asymptotics.GammaWeightedSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

/-!
# Dominant asymptotics of periodic Whittaker–Hill solutions

For DLMF §28.31(iii), the inverse gauge in 28.31.2 turns a periodic Whittaker–Hill solution
into an Ince solution. Its nonterminating Fourier tail has eventually nonzero coefficients:
diagonal dominance bounds consecutive ratios, and Gamma normalization makes the ratio
increments summable. The product of these ratios has a nonzero limit. The limit of the
Gamma-weighted exponential series then gives the asymptotic on the imaginary axis.

A terminating Fourier tail gives a finite sine or cosine sum supported on the frequencies
of an Ince polynomial. The spectral classification of those polynomials excludes this
case for the dominant solutions.
-/

public noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology Real

namespace DLMF.Mathieu.InceFourier

/-- Lower coefficient in the Ince Fourier recurrence. -/
private def lowerCoefficient (p s : ℕ) (ξ : ℝ) (n : ℕ) : ℂ :=
  (ξ : ℂ) / 2 * (2 * n + s - p)

/-- Diagonal coefficient in the Ince Fourier recurrence. -/
private def diagonalCoefficient (s : ℕ) (η : ℂ) (n : ℕ) : ℂ :=
  (2 * (n + 1) + s) ^ 2 - η

/-- Upper coefficient in the Ince Fourier recurrence. -/
private def upperCoefficient (p s : ℕ) (ξ : ℝ) (n : ℕ) : ℂ :=
  (ξ : ℂ) / 2 * (2 * (n + 2) + s + p)

/-- The Fourier recurrence of Ince's equation, written at the central index `2(n+1)+s`. -/
private def IsFourierRecurrence (p s : ℕ) (ξ : ℝ) (η : ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, diagonalCoefficient s η n * b (n + 1) =
    lowerCoefficient p s ξ n * b n - upperCoefficient p s ξ n * b (n + 2)

/-- Eventual bounds on the three recurrence coefficients. -/
private theorem eventually_coefficient_bounds (p s : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (η : ℂ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      3 * (n : ℝ) ^ 2 ≤ ‖diagonalCoefficient s η n‖ ∧
        ‖lowerCoefficient p s ξ n‖ ≤ 2 * ξ * n ∧ ‖upperCoefficient p s ξ n‖ ≤ 2 * ξ * n ∧
          4 * ξ ≤ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((p : ℝ) + s + ‖η‖ + 4 * ξ + 6)
  refine ⟨N, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ N := by
      linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) s, norm_nonneg η]
    exact_mod_cast h1
  intro n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hη : 0 ≤ ‖η‖ := norm_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hdiag : ‖(2 * ((n : ℂ) + 1) + s) ^ 2‖ = (2 * ((n : ℝ) + 1) + s) ^ 2 := by
    have hcast : 2 * ((n : ℂ) + 1) + s = ((2 * ((n : ℝ) + 1) + s : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_pow, Complex.norm_of_nonneg (by positivity)]
  have hlow : ‖lowerCoefficient p s ξ n‖ = ξ / 2 * |2 * (n : ℝ) + s - p| := by
    have hcast : lowerCoefficient p s ξ n = ((ξ / 2 * (2 * (n : ℝ) + s - p) : ℝ) : ℂ) := by
      simp only [lowerCoefficient]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ξ / 2)]
  have hupp : ‖upperCoefficient p s ξ n‖ = ξ / 2 * (2 * ((n : ℝ) + 2) + s + p) := by
    have hcast : upperCoefficient p s ξ n =
        ((ξ / 2 * (2 * ((n : ℝ) + 2) + s + p) : ℝ) : ℂ) := by
      simp only [upperCoefficient]; push_cast; rfl
    rw [hcast, Complex.norm_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_, by linarith⟩
  · have hl := norm_sub_norm_le ((2 * ((n : ℂ) + 1) + s) ^ 2) η
    rw [hdiag] at hl
    dsimp only [diagonalCoefficient]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg hs (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (s : ℝ)]
  · rw [hlow, show 2 * ξ * n = ξ / 2 * (4 * n) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    constructor <;> linarith
  · rw [hupp, show 2 * ξ * n = ξ / 2 * (4 * n) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Estimate successive Fourier coefficient ratios using the recurrence. -/
private theorem eventually_ratios_le {p s : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {η : ℂ} {b : ℕ → ℂ} (hb : IsFourierRecurrence p s ξ η b)
    (ht : Tendsto b atTop (𝓝 0)) (hnz : ∀ N, ∃ n ≥ N, b n ≠ 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, b n ≠ 0 ∧ ‖b (n + 1) / b n‖ ≤ ξ / n ∧
      2 * (n : ℝ) ^ 2 ≤ ‖diagonalCoefficient s η n +
        upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))‖ := by
  obtain ⟨N, hN, hbd⟩ := eventually_coefficient_bounds p s hξ η
  have hstep (n : ℕ) (hn : N ≤ n) (hpos : 0 < ‖b (n + 1)‖) (hmon : ‖b n‖ ≤ ‖b (n + 1)‖) :
      ‖b (n + 1)‖ < ‖b (n + 2)‖ := by
    by_contra! hno
    obtain ⟨hd, hl, hu, hnξ⟩ := hbd n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsum : ‖lowerCoefficient p s ξ n‖ + ‖upperCoefficient p s ξ n‖ <
        ‖diagonalCoefficient s η n‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hnξ hn0.le, sq_pos_of_pos hn0]
    have hrec : ‖diagonalCoefficient s η n‖ * ‖b (n + 1)‖ ≤
        (‖lowerCoefficient p s ξ n‖ + ‖upperCoefficient p s ξ n‖) * ‖b (n + 1)‖ := by
      rw [← norm_mul, hb n]
      calc
        ‖lowerCoefficient p s ξ n * b n - upperCoefficient p s ξ n * b (n + 2)‖
          ≤ ‖lowerCoefficient p s ξ n * b n‖ + ‖upperCoefficient p s ξ n * b (n + 2)‖ :=
            norm_sub_le _ _
        _ ≤ _ := by
          simp only [norm_mul, add_mul]
          gcongr
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hsum hpos)) hrec
  have hdecay (n : ℕ) (hn : N ≤ n) : ‖b (n + 1)‖ ≤ ‖b n‖ := by
    by_contra! hlt
    have hpos : 0 < ‖b (n + 1)‖ := (norm_nonneg _).trans_lt hlt
    have hgrow (k : ℕ) :
        ‖b (n + 1)‖ ≤ ‖b (n + k + 1)‖ ∧ ‖b (n + k)‖ < ‖b (n + k + 1)‖ := by
      induction k with
      | zero => simpa only [add_zero] using And.intro le_rfl hlt
      | succ k ih =>
        have hs := hstep (n + k) (by omega) (hpos.trans_le ih.1) ih.2.le
        exact ⟨ih.1.trans hs.le, hs⟩
    have hnorm := ht.norm
    have hl : ∀ᶠ k : ℕ in atTop, ‖b (n + k + 1)‖ < ‖b (n + 1)‖ := by
      have hh : Tendsto (fun k : ℕ => n + k + 1) atTop atTop := by
        exact tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
      have hh' := hnorm.comp hh
      exact hh'.eventually_lt_const (by simpa using hpos)
    obtain ⟨k, hk⟩ := hl.exists
    exact not_lt_of_ge (hgrow k).1 hk
  have hne (n : ℕ) (hn : N ≤ n) : b n ≠ 0 := by
    intro hz
    obtain ⟨m, hm, hmnz⟩ := hnz n
    have hz' (k : ℕ) : b (n + k) = 0 := by
      induction k with
      | zero => simpa only [add_zero] using hz
      | succ k ih =>
        have hle := hdecay (n + k) (by omega)
        rw [ih, norm_zero] at hle
        exact norm_le_zero_iff.mp hle
    exact hmnz (by simpa only [Nat.add_sub_of_le hm] using hz' (m - n))
  refine ⟨N, hN, fun n hn => ?_⟩
  obtain ⟨hd, hl, hu, hnξ⟩ := hbd n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnq : ‖b (n + 2) / b (n + 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hne _ (by omega)))]
    exact hdecay (n + 1) (by omega)
  have hD : 2 * (n : ℝ) ^ 2 ≤ ‖diagonalCoefficient s η n +
      upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))‖ := by
    have h := norm_sub_norm_le (diagonalCoefficient s η n)
      (-(upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))))
    rw [sub_neg_eq_add, norm_neg, norm_mul] at h
    have hu' := mul_le_mul hu hnq (norm_nonneg _) (by positivity : 0 ≤ 2 * ξ * n)
    nlinarith [mul_le_mul_of_nonneg_right hnξ hn0.le]
  refine ⟨hne n hn, ?_, hD⟩
  have hid : (diagonalCoefficient s η n +
        upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))) * (b (n + 1) / b n) =
        lowerCoefficient p s ξ n := by
    have hz := hne n hn
    have hs := hne (n + 1) (by omega)
    field_simp
    linear_combination hb n
  have hr := congrArg norm hid
  rw [norm_mul] at hr
  apply (le_div_iff₀ hn0).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * (n : ℝ) by positivity)).mp
  calc
    ‖b (n + 1) / b n‖ * (n : ℝ) * (2 * n) =
        (2 * (n : ℝ) ^ 2) * ‖b (n + 1) / b n‖ := by ring
    _ ≤ 2 * ξ * n :=
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans (hr.trans_le hl)
    _ = ξ * (2 * (n : ℝ)) := by ring

/-- The nonterminating Fourier tail of an Ince solution has a nonzero asymptotic coefficient
after removing the Gamma-weighted exponential-series coefficients. -/
private theorem exists_tendsto_gamma_mul_coeff_div_pow {p s : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {η : ℂ} {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, ((2 : ℂ) * (n + 1) + s) ^ 2 * b (n + 1) - η * b (n + 1) =
      (ξ : ℂ) / 2 * (2 * n + s - p) * b n -
        (ξ : ℂ) / 2 * (2 * (n + 2) + s + p) * b (n + 2))
    (ht : Tendsto b atTop (𝓝 0)) (hnz : ∀ N, ∃ n ≥ N, b n ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto
      (fun n : ℕ => (Real.Gamma (((p : ℝ) + s + 2) / 2 + n + 1) : ℂ) * b n /
        ((ξ : ℂ) / 4) ^ n) atTop (𝓝 C) := by
  have hb' : IsFourierRecurrence p s ξ η b := fun n => by
    simpa only [diagonalCoefficient, lowerCoefficient, upperCoefficient, sub_mul] using hb n
  obtain ⟨N₀, hN₀, hratio⟩ := eventually_ratios_le hξ hb' ht hnz
  obtain ⟨N₁, -, hbd⟩ := eventually_coefficient_bounds p s hξ η
  let N := max N₀ N₁
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hN1 : N₁ ≤ N := le_max_right _ _
  let a := ((p : ℝ) + s + 2) / 2
  let q : ℂ := (ξ : ℂ) / 4
  have hq : q ≠ 0 := by
    exact div_ne_zero (by exact_mod_cast hξ.ne') (by norm_num)
  let v (n : ℕ) : ℂ := (Real.Gamma (a + n + 1) : ℂ) * b n / q ^ n
  let d (n : ℕ) : ℂ := diagonalCoefficient s η n +
    upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))
  let C₀ := (2 : ℂ) * ((s : ℂ) - p) * ((a : ℂ) + 1) - (2 + s) ^ 2 + η
  have hv (n : ℕ) (hn : N ≤ n) : v n ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (hratio n (hN0.trans hn)).1) (pow_ne_zero _ hq)
    exact_mod_cast (Real.Gamma_pos_of_pos (by positivity : 0 < a + n + 1)).ne'
  have hstep (n : ℕ) (hn : N ≤ n) :
      ‖v (n + 1) / v n - 1‖ ≤ (‖C₀‖ + 2 * ξ ^ 2) * (1 / (n : ℝ) ^ 2) := by
    have hz := (hratio n (hN0.trans hn)).1
    have hz' := (hratio (n + 1) (by omega)).1
    have hd := (hratio n (hN0.trans hn)).2.2
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdnorm : 0 < ‖d n‖ := (by positivity : 0 < 2 * (n : ℝ) ^ 2).trans_le hd
    have hdne := norm_pos_iff.mp hdnorm
    have hrec : d n * (b (n + 1) / b n) = lowerCoefficient p s ξ n := by
      dsimp only [d]
      field_simp
      linear_combination hb' n
    have hg : (Real.Gamma (a + (↑(n + 1) : ℝ) + 1) : ℂ) =
        ((a : ℂ) + n + 1) * (Real.Gamma (a + n + 1) : ℂ) := by
      rw [show a + (↑(n + 1) : ℝ) + 1 = (a + n + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity : 0 < a + n + 1).ne']
      push_cast
      rfl
    have hvstep : v (n + 1) / v n = (((a : ℂ) + n + 1) / q) * (b (n + 1) / b n) := by
      dsimp only [v]
      rw [hg, pow_succ]
      have hG : (Real.Gamma (a + n + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.Gamma_pos_of_pos (by positivity : 0 < a + n + 1)).ne'
      field_simp
    have hcoeff : (((a : ℂ) + n + 1) / q) * lowerCoefficient p s ξ n -
        diagonalCoefficient s η n = C₀ := by
      have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
      dsimp only [q, C₀, diagonalCoefficient, lowerCoefficient, a]
      push_cast
      field_simp
      ring
    have he : d n * (v (n + 1) / v n - 1) =
        C₀ - upperCoefficient p s ξ n * (b (n + 2) / b (n + 1)) := by
      rw [hvstep]
      linear_combination (((a : ℂ) + n + 1) / q) * hrec + hcoeff
    have hupper := (hbd n (hN1.trans hn)).2.2.1
    have hnext := (hratio (n + 1) (by omega)).2.1
    have hB : ‖upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))‖ ≤ 2 * ξ ^ 2 := by
      rw [norm_mul]
      refine (mul_le_mul hupper hnext (norm_nonneg _) (by positivity)).trans ?_
      push_cast
      have hn' : 0 < (n : ℝ) + 1 := by positivity
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hn').2 (by nlinarith [sq_nonneg ξ])
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have he' : v (n + 1) / v n - 1 =
        (C₀ - upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))) / d n := by
      rw [eq_div_iff hdne, mul_comm _ (d n)]
      exact he
    rw [he']
    calc
      ‖(C₀ - upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))) / d n‖
          = ‖C₀ - upperCoefficient p s ξ n * (b (n + 2) / b (n + 1))‖ / ‖d n‖ := norm_div _ _
      _ ≤ (‖C₀‖ + 2 * ξ ^ 2) / (n : ℝ) ^ 2 := by
        refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add_right hB _)) hn2 ?_
        exact (by linarith : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2).trans hd
      _ = _ := by ring
  let r (n : ℕ) := v (n + N + 1) / v (n + N) - 1
  have hr : Summable (fun n => ‖r n‖) := by
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    exact (((summable_nat_add_iff N).mpr hs).mul_left (‖C₀‖ + 2 * ξ ^ 2)).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => hstep (n + N) (by omega))
  have hr0 (n : ℕ) : 1 + r n ≠ 0 := by
    have hrq : 1 + r n = v (n + N + 1) / v (n + N) := by dsimp only [r]; ring
    rw [hrq]
    exact div_ne_zero (hv _ (by omega)) (hv _ (by omega))
  have hc : (∏' n, (1 + r n)) ≠ 0 := tprod_one_add_ne_zero_of_summable hr0 hr
  refine ⟨v N * ∏' n, (1 + r n), mul_ne_zero (hv _ le_rfl) hc, ?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  have htel (n : ℕ) : v N * (∏ k ∈ Finset.range n, (1 + r k)) = v (n + N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      have hrq : 1 + r n = v (n + N + 1) / v (n + N) := by dsimp only [r]; ring
      rw [hrq, mul_div_cancel₀ _ (hv _ (by omega))]
      congr 1
      omega
  exact ((multipliable_one_add_of_summable hr).tendsto_prod_tprod_nat.const_mul (v N)).congr htel


/-! ### Fourier coefficients of periodic Ince solutions -/

/-- Complex exponential mode of integer frequency k. -/
private def mode (k : ℤ) (z : ℂ) : ℂ := Complex.exp (k * z * I)

/-- Fourier coefficient over a period of length 2π. -/
private def coeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ x in (0 : ℝ)..2 * π, f x * mode (-k) x

/-- Adding frequencies multiplies exponential modes. -/
private theorem mode_add (k l : ℤ) (z : ℂ) : mode (k + l) z = mode k z * mode l z := by
  simp only [mode, Int.cast_add, add_mul, Complex.exp_add]

/-- Negating both frequency and argument preserves the mode. -/
private theorem mode_neg_neg (k : ℤ) (z : ℂ) : mode (-k) (-z) = mode k z := by
  simp [mode]

/-- The integer modes are periodic with period 2π. -/
private theorem mode_periodic (k : ℤ) : Function.Periodic (mode k) (2 * Real.pi) := by
  intro z
  rw [mode, mode, show (k : ℂ) * (z + 2 * π) * I = k * z * I + k * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every mode equals one at the origin. -/
private theorem mode_at_zero (k : ℤ) : mode k 0 = 1 := by simp [mode]

/-- Translation by π multiplies a mode by its parity sign. -/
private theorem mode_add_pi (k : ℤ) (z : ℂ) :
    mode k (z + π) = (-1 : ℂ) ^ k * mode k z := by
  rw [mode, mode, show (k : ℂ) * (z + π) * I = k * z * I + k * (π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]

/-- Continuity of a complex exponential mode. -/
private theorem continuous_mode (k : ℤ) : Continuous (mode k) := by unfold mode; fun_prop

/-- Complex differentiability of a Fourier mode. -/
private theorem differentiable_mode (k : ℤ) : Differentiable ℂ (mode k) := by unfold mode; fun_prop

/-- Derivative of the mode of frequency k. -/
private theorem hasDerivAt_mode (k : ℤ) (z : ℂ) :
    HasDerivAt (mode k) ((k : ℂ) * I * mode k z) z := by
  have hk : HasDerivAt (fun w : ℂ => k * w * I) (k * I) z := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul (k : ℂ)).mul_const I)
  exact hk.cexp.congr_deriv (by rw [mode, mul_comm])

/-- Reconstruct the function by summing its Fourier modes. -/
private theorem hasSum_mode_mul_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    HasSum (fun k : ℤ => coeff f k * mode k z) (f z) := by
  simpa only [coeff, mode, Int.cast_neg, neg_mul] using
    Complex.hasSum_fourier_of_differentiable_periodic hf hper z

/-- Fourier coefficients distribute over addition. -/
private theorem coeff_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    coeff (fun z => f z + g z) k = coeff f k + coeff g k := by
  have hc := (continuous_mode (-k)).comp Complex.continuous_ofReal
  have hf' : Continuous (fun x : ℝ => f x * mode (-k) x) :=
    (hf.comp Complex.continuous_ofReal).mul hc
  have hg' : Continuous (fun x : ℝ => g x * mode (-k) x) :=
    (hg.comp Complex.continuous_ofReal).mul hc
  simp only [coeff, add_mul]
  rw [intervalIntegral.integral_add
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _), mul_add]

/-- Fourier coefficients distribute over subtraction. -/
private theorem coeff_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    coeff (fun z => f z - g z) k = coeff f k - coeff g k := by
  have hc := (continuous_mode (-k)).comp Complex.continuous_ofReal
  have hf' : Continuous (fun x : ℝ => f x * mode (-k) x) :=
    (hf.comp Complex.continuous_ofReal).mul hc
  have hg' : Continuous (fun x : ℝ => g x * mode (-k) x) :=
    (hg.comp Complex.continuous_ofReal).mul hc
  simp only [coeff, sub_mul]
  rw [intervalIntegral.integral_sub
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _), mul_sub]

/-- Pull a constant multiplier through a Fourier coefficient. -/
private theorem coeff_const_mul (f : ℂ → ℂ) (c : ℂ) (k : ℤ) :
    coeff (fun z => c * f z) k = c * coeff f k := by
  simp_rw [coeff, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Multiplication by a mode shifts the coefficient index. -/
private theorem coeff_mul_mode (f : ℂ → ℂ) (m k : ℤ) :
    coeff (fun z => f z * mode m z) k = coeff f (k - m) := by
  simp_rw [coeff, mul_assoc, ← mode_add, neg_sub, sub_eq_add_neg]

/-- Express a derivative coefficient using the original frequency. -/
private theorem coeff_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    coeff (deriv f) k = (k : ℂ) * I * coeff f k := by
  have hdf : ∀ x : ℝ, HasDerivAt (fun x : ℝ => f x) (deriv f x) x :=
    fun x => (hf _).hasDerivAt.comp_ofReal
  have hmode : ∀ x : ℝ, HasDerivAt (fun x : ℝ => mode (-k) x)
      (-(k : ℂ) * I * mode (-k) x) x := fun x => by
    simpa only [Int.cast_neg] using (hasDerivAt_mode (-k) x).comp_ofReal
  have hc := hf.continuous
  have hdc : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  have hec := continuous_mode (-k)
  have hh (x : ℝ) : HasDerivAt (fun x : ℝ => f x * mode (-k) x)
      (deriv f x * mode (-k) x - ((k : ℂ) * I) * (f x * mode (-k) x)) x := by
    convert (hdf x).mul (hmode x) using 1
    ring
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun x _ => hh x)
    ((by fun_prop : Continuous fun x : ℝ => deriv f x * mode (-k) x -
      ((k : ℂ) * I) * (f x * mode (-k) x)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ =>
      deriv f x * mode (-k) x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => ((k : ℂ) * I) *
      (f x * mode (-k) x)).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hd
  push_cast at hd
  rw [show (2 * π : ℂ) = 0 + 2 * Real.pi by ring, hper, mode_periodic] at hd
  simp only [sub_self] at hd
  unfold coeff
  linear_combination (1 / (2 * (π : ℂ))) * hd

/-- Fourier coefficient after multiplication by the sine of twice the argument. -/
private theorem coeff_mul_sin_two {f : ℂ → ℂ} (hf : Continuous f) (k : ℤ) :
    coeff (fun z => f z * Complex.sin (2 * z)) k =
      (coeff f (k - 2) - coeff f (k + 2)) / (2 * I) := by
  have he : (fun z => f z * Complex.sin (2 * z)) =
      fun z => (2 * I)⁻¹ * (f z * mode 2 z - f z * mode (-2) z) := by
    funext z
    rw [Complex.sin, mode, mode]
    norm_num
    ring
  have h₁ : Continuous (fun z => f z * mode 2 z) := hf.mul (continuous_mode 2)
  have h₂ : Continuous (fun z => f z * mode (-2) z) := hf.mul (continuous_mode (-2))
  rw [he, coeff_const_mul, coeff_sub h₁ h₂,
    coeff_mul_mode, coeff_mul_mode, sub_neg_eq_add, div_eq_mul_inv, mul_comm]

/-- Fourier coefficient after multiplication by the cosine of twice the argument. -/
private theorem coeff_mul_cos_two {f : ℂ → ℂ} (hf : Continuous f) (k : ℤ) :
    coeff (fun z => f z * Complex.cos (2 * z)) k =
      (coeff f (k - 2) + coeff f (k + 2)) / 2 := by
  have he : (fun z => f z * Complex.cos (2 * z)) =
      fun z => (2 : ℂ)⁻¹ * (f z * mode 2 z + f z * mode (-2) z) := by
    funext z
    rw [Complex.cos, mode, mode]
    norm_num
    ring
  have h₁ : Continuous (fun z => f z * mode 2 z) := hf.mul (continuous_mode 2)
  have h₂ : Continuous (fun z => f z * mode (-2) z) := hf.mul (continuous_mode (-2))
  rw [he, coeff_const_mul, coeff_add h₁ h₂,
    coeff_mul_mode, coeff_mul_mode, sub_neg_eq_add, div_eq_mul_inv, mul_comm]

/-- Three term recurrence for the Fourier coefficients of an Ince solution. -/
private theorem coeff_recurrence {f : ℂ → ℂ} {ξ η p : ℂ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    ((k : ℂ) ^ 2 - η) * coeff f k =
      ξ / 2 * ((k : ℂ) - 2 - p) * coeff f (k - 2) -
        ξ / 2 * ((k : ℂ) + 2 + p) * coeff f (k + 2) := by
  have hd := hf.1
  have hd' : Differentiable ℂ (deriv f) := fun z => (hf.2 z).differentiableAt
  have hper' : Function.Periodic (deriv f) (2 * Real.pi) := by
    intro z
    have H := congrFun (congrArg deriv (funext hper)) z
    rw [deriv_comp_add_const] at H
    exact H
  have he : deriv (deriv f) = fun z =>
      ((-ξ) * (deriv f z * Complex.sin (2 * z)) - η * f z) +
        p * ξ * (f z * Complex.cos (2 * z)) := by
    funext z
    rw [(hf.2 z).deriv]
    ring
  have hdc := hd.continuous
  have hdc' := hd'.continuous
  have H := congrArg (fun u => coeff u k) he
  rw [coeff_deriv hd' hper', coeff_deriv hd hper] at H
  rw [coeff_add (by fun_prop) (by fun_prop), coeff_sub (by fun_prop) (by fun_prop),
    coeff_const_mul, coeff_const_mul, coeff_const_mul,
    coeff_mul_sin_two hd'.continuous, coeff_mul_cos_two hd.continuous,
    coeff_deriv hd hper, coeff_deriv hd hper] at H
  push_cast at H
  have hI : I ≠ 0 := Complex.I_ne_zero
  field_simp [hI] at H
  ring_nf at H
  rw [Complex.I_sq, show -2 + k = k - 2 by ring, show 2 + k = k + 2 by ring] at H
  linear_combination -(1 / 2 : ℂ) * H

/-- Coefficients outside the prescribed parity class vanish. -/
private theorem coeff_zero_of_emod_ne {f : ℂ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) {s : ℕ} (hs : s < 2)
    (hhalf : ∀ z, f (z + Real.pi) = ((-1 : ℂ) ^ s) * f z)
    {k : ℤ} (hk : k % 2 ≠ (s : ℤ)) : coeff f k = 0 := by
  let g (x : ℝ) := f x * mode (-k) x
  have hg : Function.Periodic g (2 * π) := fun x => by
    simp only [g]
    push_cast
    rw [hper, mode_periodic]
  have hshift (x : ℝ) : g (x + π) = -g x := by
    have hpow (l : ℤ) : (-1 : ℂ) ^ l = (-1 : ℂ) ^ (l % 2) := by
      nth_rw 1 [← Int.emod_add_mul_ediv l 2]
      rw [zpow_add₀ (by norm_num), zpow_mul]
      simp
    have hl : (-k) % 2 = k % 2 := by omega
    simp only [g]
    push_cast
    rw [hhalf, mode_add_pi, hpow, hl]
    have hs' : s = 0 ∨ s = 1 := by omega
    have hk' : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hs' with rfl | rfl <;> rcases hk' with hk' | hk' <;>
      first | exact (hk (by simpa using hk')).elim | simp [hk']
  have he := hg.intervalIntegral_add_eq 0 π
  rw [zero_add] at he
  have htr := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * π) g π
  rw [zero_add, add_comm (2 * π) π, ← he] at htr
  simp_rw [hshift, intervalIntegral.integral_neg] at htr
  have hz : (∫ x in (0 : ℝ)..2 * π, g x) = 0 := by linear_combination -(1 / 2 : ℂ) * htr
  simp only [coeff]
  change (1 / (2 * π) : ℂ) * (∫ x in (0 : ℝ)..2 * π, g x) = 0
  rw [hz, mul_zero]

/-- Absolute summability of the Fourier coefficients. -/
private theorem summable_norm_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Summable fun k : ℤ => ‖coeff f k‖ := by
  obtain ⟨C, -, hbound⟩ := Complex.fourierIntegral_periodic_decay hf hper 1
  refine (Complex.summable_exp_neg_abs_int.mul_left (‖(1 / (2 * π) : ℂ)‖ * C)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => ?_)
  rw [coeff, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [mode, Int.cast_neg, neg_mul, one_mul, Int.cast_abs] using hbound k

/-- Reflection identity for coefficients of an even function. -/
private theorem coeff_even_eq (f : ℂ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hpar : ∀ z, f (-z) = f z) (n : ℕ) :
    coeff f n = (1 / (2 * π) : ℂ) *
      ∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (n * x) := by
  have hsin := Complex.intervalIntegral_eq_zero_of_periodic_odd
    (Complex.periodic_mul_sin_int_mul hper (n : ℤ)) (fun x => by
      push_cast
      rw [hpar, mul_neg, Complex.sin_neg]
      ring)
  simp only [coeff, mode, Int.cast_neg, neg_mul]
  rw [Complex.fourierIntegral_eq_cos_sub_I_mul_sin hf, hsin, mul_zero, sub_zero, Int.cast_natCast]

/-- Reflection identity for coefficients of an odd function. -/
private theorem coeff_odd_eq (f : ℂ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hpar : ∀ z, f (-z) = -f z) (n : ℕ) :
    coeff f n = (1 / (2 * π) : ℂ) * (-I *
      ∫ x in (0 : ℝ)..2 * π, f x * Complex.sin (n * x)) := by
  have hcos := Complex.intervalIntegral_eq_zero_of_periodic_odd
    (Complex.periodic_mul_cos_int_mul hper (n : ℤ)) (fun x => by
      push_cast
      rw [hpar, mul_neg, Complex.cos_neg, neg_mul])
  simp only [coeff, mode, Int.cast_neg, neg_mul]
  rw [Complex.fourierIntegral_eq_cos_sub_I_mul_sin hf, hcos, zero_sub, Int.cast_natCast]

/-- Represent an even function with the prescribed finite support by a cosine sum. -/
private theorem exists_cos_sum_of_support_subset {p : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (hpar : ∀ z, f (-z) = f z) (hzero : ∀ n : ℕ, n ∉ inceFrequencies p → coeff f n = 0) :
    ∃ c : ℕ → ℂ, ∀ z, f z = ∑ n ∈ inceFrequencies p, c n * Complex.cos (n * z) := by
  let c (n : ℕ) := (if n = 0 then 1 / (2 * π) else 1 / π : ℂ) *
    ∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (n * x)
  refine ⟨c, fun z => ?_⟩
  have hs : HasSum (fun n => c n * Complex.cos (n * z)) (f z) :=
    Complex.hasSum_cos_of_differentiable_periodic_even hf hper hpar z
  rw [← hs.tsum_eq]
  refine tsum_eq_sum (fun n hn => ?_)
  have hz := hzero n hn
  rw [coeff_even_eq f hf.continuous hper hpar] at hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hπ))
  simp only [c, h, mul_zero, zero_mul]

/-- Represent an odd function with the prescribed finite support by a sine sum. -/
private theorem exists_sin_sum_of_support_subset {p : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (hpar : ∀ z, f (-z) = -f z) (hzero : ∀ n : ℕ, n ∉ inceFrequencies p → coeff f n = 0) :
    ∃ c : ℕ → ℂ, ∀ z, f z = ∑ n ∈ inceFrequencies p, c n * Complex.sin (n * z) := by
  let c (n : ℕ) := (1 / π : ℂ) * ∫ x in (0 : ℝ)..2 * π, f x * Complex.sin (n * x)
  refine ⟨c, fun z => ?_⟩
  have hs : HasSum (fun n => c n * Complex.sin (n * z)) (f z) :=
    Complex.hasSum_sin_of_differentiable_periodic_odd hf hper hpar z
  rw [← hs.tsum_eq]
  refine tsum_eq_sum (fun n hn => ?_)
  have hz := hzero n hn
  rw [coeff_odd_eq f hf.continuous hper hpar] at hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hi := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hπ))
  have h := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  simp only [c, h, mul_zero, zero_mul]

/-- Index the Ince recurrence by natural numbers in a single parity class. -/
private theorem coeff_nat_recurrence {f : ℂ → ℂ} {ξ η p : ℂ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi)) (s n : ℕ) :
    let b (m : ℕ) := coeff f (2 * (m : ℤ) + s)
    ((2 : ℂ) * (n + 1) + s) ^ 2 * b (n + 1) - η * b (n + 1) =
      ξ / 2 * (2 * n + s - p) * b n - ξ / 2 * (2 * (n + 2) + s + p) * b (n + 2) := by
  let k := 2 * ((n : ℤ) + 1) + s
  have H := coeff_recurrence hf hper k
  have hp₁ : k - 2 = 2 * (n : ℤ) + s := by dsimp only [k]; ring
  have hp₂ : k + 2 = 2 * ((n : ℤ) + 2) + s := by dsimp only [k]; ring
  rw [hp₁, hp₂] at H
  dsimp only [k] at H
  push_cast at H ⊢
  linear_combination H

/-- A terminating sequence is supported on the Ince frequencies. -/
private theorem coeff_supported_of_terminating {f : ℂ → ℂ} {ξ η : ℂ} {p s : ℕ}
    (hξ : ξ ≠ 0) (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hs : s < 2) (hhalf : ∀ z, f (z + Real.pi) = ((-1 : ℂ) ^ s) * f z)
    (ht : ∃ N : ℕ, ∀ n ≥ N, coeff f (2 * (n : ℤ) + s) = 0) :
    ∀ n : ℕ, n ∉ inceFrequencies p → coeff f n = 0 := by
  classical
  let b (n : ℕ) := coeff f (2 * (n : ℤ) + s)
  let N := Nat.find ht
  have hb : ∀ n ≥ N, b n = 0 := Nat.find_spec ht
  intro n hn
  by_cases hpar : n % 2 = s
  · have hn' : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + s := by omega
    rw [hn']
    change b (n / 2) = 0
    by_contra hbne
    have hlt : n / 2 < N := by
      by_contra! h
      exact hbne (hb _ h)
    have hM : b (N - 1) ≠ 0 := by
      intro hz
      have hN : ∀ m ≥ N - 1, b m = 0 := fun m hm => by
        by_cases h : m = N - 1
        · rwa [h]
        · exact hb m (by omega)
      exact Nat.find_min ht (show N - 1 < N by omega) hN
    have hrec := coeff_nat_recurrence hf hper s (N - 1)
    change ((2 : ℂ) * ((↑(N - 1) : ℂ) + 1) + s) ^ 2 * b (N - 1 + 1) -
      η * b (N - 1 + 1) = ξ / 2 * (2 * (↑(N - 1) : ℂ) + s - p) * b (N - 1) -
        ξ / 2 * (2 * ((↑(N - 1) : ℂ) + 2) + s + p) * b (N - 1 + 2) at hrec
    rw [hb _ (by omega), hb (N - 1 + 2) (by omega), mul_zero, mul_zero, mul_zero, sub_zero,
      sub_zero] at hrec
    have h := (mul_eq_zero.mp hrec.symm).resolve_right hM
    have h := (mul_eq_zero.mp h).resolve_left (div_ne_zero hξ (by norm_num))
    have hdeg : 2 * (N - 1) + s = p := by exact_mod_cast sub_eq_zero.mp h
    exact hn (mem_inceFrequencies.mpr ⟨by omega, by omega⟩)
  · apply coeff_zero_of_emod_ne hper hs hhalf
    exact_mod_cast hpar

/-- The characteristic parameter η is real. -/
private theorem eta_eq_ofReal_re {f : ℂ → ℂ} {ξ : ℝ} {η : ℂ} {p : ℕ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hne : f ≠ 0) : (η.re : ℂ) = η := by
  let F : entireSubmodule := ⟨f, mem_entireSubmodule.mpr hf.1⟩
  have hper' : F ∈ periodicSubmodule := mem_periodicSubmodule.mpr hper
  have hmass : inceInner ξ f f ≠ 0 := by
    intro hz
    rw [inceInner_self, Complex.ofReal_eq_zero] at hz
    apply hne (eq_zero_of_eq_zero_Icc hf.1 fun x hx => ?_)
    by_contra hn
    have hc := (continuous_inceWeight ξ).mul
      ((hf.1.continuous.comp Complex.continuous_ofReal).norm.pow 2)
    have hpos := intervalIntegral.integral_pos (f := fun x : ℝ => inceWeight ξ x * ‖f x‖ ^ 2)
      (a := 0) (b := 2 * Real.pi) (by positivity) hc.continuousOn
      (fun x _ => mul_nonneg (inceWeight_pos _ _).le (sq_nonneg _))
      ⟨x, hx, mul_pos (inceWeight_pos _ _) (by positivity)⟩
    exact hpos.ne' hz
  have he : (inceOp ξ (p : ℂ) F : ℂ → ℂ) = (fun z => η * f z) := by
    funext z
    rw [inceOp_apply]
    change -(deriv (deriv f) z + ξ * Complex.sin (2 * z) * deriv f z -
      p * ξ * Complex.cos (2 * z) * f z) = _
    rw [(hf.2 z).deriv]
    ring
  have h := inceInner_inceOp ξ (p : ℝ) hper' hper'
  rw [Complex.ofReal_natCast, he] at h
  change inceInner ξ (fun z => η * f z) f = inceInner ξ f (fun z => η * f z) at h
  have hleft : inceInner ξ (fun z => η * f z) f = starRingEnd ℂ η * inceInner ξ f f := by
    simp only [inceInner]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [map_mul]
    ring
  have hright : inceInner ξ f (fun z => η * f z) = η * inceInner ξ f f := by
    simp only [inceInner]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hleft, hright] at h
  have hconj := mul_right_cancel₀ hmass h
  exact Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using
    (Complex.conj_eq_iff_im.mp hconj).symm)

/-- A supported even solution is a scalar multiple of an Ince cosine polynomial. -/
private theorem scalar_cos_poly_of_supported {f : ℂ → ℂ} {ξ : ℝ} {η : ℂ} {p : ℕ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hne : f ≠ 0) (hpar : ∀ z, f (-z) = f z)
    (hzero : ∀ n : ℕ, n ∉ inceFrequencies p → coeff f n = 0) :
    ∃ m : ℕ, ∃ d : ℂ, f = fun z => d * inceC p m z ξ := by
  have hnz : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have he := eta_eq_ofReal_re hf hper hne
  have hf' : IsInceSolution ξ (η.re : ℂ) p f := by rwa [he]
  obtain ⟨c, hc⟩ := exists_cos_sum_of_support_subset hf.1 hper hpar hzero
  obtain ⟨g, hg, hgnz, hgs⟩ := exists_real_solution
    (φ := fun k z => Complex.cos (k * z))
    (fun k z => by simp [← Complex.cos_conj, map_mul]) hc hf' hnz
  obtain ⟨m, hm, hpm, hη⟩ := (inceC_characterization (m := p) le_rfl rfl ξ).exists_eq_eigenvalue _
    ⟨g, hg, hgnz, hgs⟩
  have hspec := inceC_characterization hm hpm ξ
  have hgpar : ∀ z : ℂ, inceC p m (-z) ξ = inceC p m z ξ := by
    obtain ⟨A, hA⟩ := hspec.isPoly
    intro z
    dsimp only at hA
    rw [hA, hA]
    simp only [mul_neg, Complex.cos_neg]
  have hgnz' : ∃ z, inceC p m z ξ ≠ 0 :=
    ⟨0, fun h => hspec.pos.ne' (by simp [h])⟩
  rw [hη] at hf'
  exact ⟨m, _, funext (eq_mul_of_even hspec.isInceSolution hgnz' hgpar hf' hpar)⟩

/-- A supported odd solution is a scalar multiple of an Ince sine polynomial. -/
private theorem scalar_sin_poly_of_supported {f : ℂ → ℂ} {ξ : ℝ} {η : ℂ} {p : ℕ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hne : f ≠ 0) (hpar : ∀ z, f (-z) = -f z)
    (hzero : ∀ n : ℕ, n ∉ inceFrequencies p → coeff f n = 0) :
    ∃ m : ℕ, ∃ d : ℂ, f = fun z => d * inceS p m z ξ := by
  have hnz : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have he := eta_eq_ofReal_re hf hper hne
  have hf' : IsInceSolution ξ (η.re : ℂ) p f := by rwa [he]
  obtain ⟨c, hc⟩ := exists_sin_sum_of_support_subset hf.1 hper hpar hzero
  have hp : 1 ≤ p := by
    by_contra! h
    have hp : p = 0 := by omega
    subst p
    have hF : inceFrequencies 0 = {0} := by decide
    refine hne (funext fun z => ?_)
    rw [hc, hF]
    simp
  obtain ⟨g, hg, hgnz, hgs⟩ := exists_real_solution
    (φ := fun k z => Complex.sin (k * z))
    (fun k z => by simp [← Complex.sin_conj, map_mul]) hc hf' hnz
  obtain ⟨m, hm1, hm, hpm, hη⟩ := (inceS_characterization hp le_rfl rfl ξ).exists_eq_eigenvalue _
    ⟨g, hg, hgnz, hgs⟩
  have hspec := inceS_characterization hm1 hm hpm ξ
  have hgpar : ∀ z : ℂ, inceS p m (-z) ξ = -inceS p m z ξ := by
    obtain ⟨A, hA⟩ := hspec.isPoly
    intro z
    dsimp only at hA
    rw [hA, hA]
    simp only [mul_neg, Complex.sin_neg, Finset.sum_neg_distrib]
  have hgnz' : ∃ z, inceS p m z ξ ≠ 0 := by
    by_contra! h
    have hf0 : (fun z => inceS p m z ξ) = (fun _ => 0) := funext h
    have hf1 := hspec.pos
    rw [hf0, deriv_const, Complex.zero_re] at hf1
    exact (lt_irrefl _) hf1
  rw [hη] at hf'
  exact ⟨m, _, funext (eq_mul_of_odd hspec.isInceSolution hgnz' hgpar hf' hpar)⟩

/-- A nonterminating solution has nonzero coefficients arbitrarily far along its parity class. -/
private theorem nonterminating_coefficients {f : ℂ → ℂ} {ξ : ℝ} {η : ℂ} {p s : ℕ}
    (hξ : ξ ≠ 0) (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hs : s < 2) (hhalf : ∀ z, f (z + Real.pi) = ((-1 : ℂ) ^ s) * f z)
    (hne : f ≠ 0) (hpar : (∀ z, f (-z) = f z) ∨ ∀ z, f (-z) = -f z)
    (hcos : ∀ m d, f ≠ fun z => d * inceC p m z ξ)
    (hsin : ∀ m d, f ≠ fun z => d * inceS p m z ξ) :
    ∀ N : ℕ, ∃ n ≥ N, coeff f (2 * (n : ℤ) + s) ≠ 0 := by
  by_contra! ht
  have hzero := coeff_supported_of_terminating (by exact_mod_cast hξ : (ξ : ℂ) ≠ 0)
    hf hper hs hhalf ht
  rcases hpar with he | ho
  · obtain ⟨m, d, h⟩ := scalar_cos_poly_of_supported hf hper hne he hzero
    exact hcos m d h
  · obtain ⟨m, d, h⟩ := scalar_sin_poly_of_supported hf hper hne ho hzero
    exact hsin m d h

/-! ### Limits on the imaginary axis -/

/-- Evaluate a Fourier mode on the negative imaginary axis. -/
private theorem mode_neg_I_mul (k : ℤ) (y : ℝ) :
    mode k (-I * (y : ℂ)) = (Real.exp ((k : ℝ) * y) : ℂ) := by
  rw [mode, Complex.ofReal_exp]
  push_cast
  congr 1
  linear_combination (-(k : ℂ) * y) * Complex.I_sq

/-- Split the Fourier expansion into nonnegative and negative frequencies. -/
private theorem eq_tsum_add_neg_modes {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f (2 * Real.pi)) {s : ℕ} (hs : s < 2)
    (hhalf : ∀ z, f (z + Real.pi) = ((-1 : ℂ) ^ s) * f z) (z : ℂ) :
    f z = (∑' n : ℕ, coeff f (2 * (n : ℤ) + s) * mode (2 * (n : ℤ) + s) z) +
      (∑' n : ℕ, coeff f (-((n : ℤ) + 1)) * mode (-((n : ℤ) + 1)) z) := by
  let g (k : ℤ) := coeff f k * mode k z
  have H := hasSum_mode_mul_coeff hf hper z
  have hpos : Summable (fun n : ℕ => g n) := H.summable.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    H.summable.comp_injective (fun m n h => by omega)
  have he : Summable (fun n : ℕ => g (↑(2 * n : ℕ))) := hpos.comp_injective (fun m n h => by omega)
  have ho : Summable (fun n : ℕ => g (↑(2 * n + 1 : ℕ))) :=
    hpos.comp_injective (fun m n h => by omega)
  have hspl := tsum_of_nat_of_neg_add_one hpos hneg
  have hsum : (∑' n : ℤ, g n) = f z := H.tsum_eq
  rw [hsum, ← tsum_even_add_odd he ho] at hspl
  dsimp only [g] at hspl
  push_cast at hspl
  have hs' : s = 0 ∨ s = 1 := by omega
  rcases hs' with rfl | rfl
  · have hz (n : ℕ) : coeff f (2 * (n : ℤ) + 1) = 0 :=
      coeff_zero_of_emod_ne hper hs hhalf (by omega)
    simp only [hz, zero_mul, tsum_zero, add_zero, Nat.cast_zero] at hspl ⊢
    exact hspl
  · have hz (n : ℕ) : coeff f (2 * (n : ℤ)) = 0 :=
      coeff_zero_of_emod_ne hper hs hhalf (by omega)
    simp only [hz, zero_mul, tsum_zero, zero_add, Nat.cast_one] at hspl ⊢
    exact hspl

/-- The weighted contribution of negative modes tends to zero. -/
private theorem tendsto_weighted_neg_modes_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f (2 * Real.pi)) {q a : ℝ} (hq : 0 < q)
    {s : ℕ} :
    let X (y : ℝ) := q * Real.exp (2 * y)
    Tendsto (fun y : ℝ => ((X y ^ a * Real.exp (-X y - s * y) : ℝ) : ℂ) *
      (∑' n : ℕ, coeff f (-((n : ℤ) + 1)) * mode (-((n : ℤ) + 1)) (-I * y))) atTop (𝓝 0) := by
  let X (y : ℝ) := q * Real.exp (2 * y)
  let m (y : ℝ) := X y ^ a * Real.exp (-X y - s * y)
  have hXt : Tendsto X atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul_atTop hq
  have hδ : Tendsto (fun y => X y ^ a * Real.exp (-X y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one).comp hXt
  have hmt : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun y => by dsimp only [m, X]; positivity) ?_ hδ
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    dsimp only [m]
    gcongr
    nlinarith
  let g (n : ℕ) := coeff f (-((n : ℤ) + 1))
  have hg : Summable (fun n => ‖g n‖) :=
    (summable_norm_coeff hf hper).comp_injective (fun m n h => by omega)
  let C := ∑' n, ‖g n‖
  change Tendsto (fun y : ℝ => (m y : ℂ) * ∑' n : ℕ, g n * mode (-((n : ℤ) + 1)) (-I * y))
      atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmC : Tendsto (fun y => m y * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hmt.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmC
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have hterm (n : ℕ) : ‖g n * mode (-((n : ℤ) + 1)) (-I * y)‖ ≤ ‖g n‖ := by
    have hexp : Real.exp ((↑(-((n : ℤ) + 1)) : ℝ) * y) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      push_cast
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hy
    rw [norm_mul, mode_neg_I_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans (le_of_eq (mul_one _))
  have hsum := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [norm_mul, Complex.norm_of_nonneg (by dsimp only [m, X]; positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hg))
    (by dsimp only [m, X]; positivity)

/-- Existence of a limit for the gamma weighted Fourier expansion. -/
private theorem exists_tendsto_gamma_weighted_fourier {f : ℂ → ℂ}
    {ξ : ℝ} (hξ : 0 < ξ) {η : ℂ} {p s : ℕ}
    (hf : IsInceSolution ξ η p f) (hper : Function.Periodic f (2 * Real.pi))
    (hs : s < 2) (hhalf : ∀ z, f (z + Real.pi) = ((-1 : ℂ) ^ s) * f z)
    (hnz : ∀ N : ℕ, ∃ n ≥ N, coeff f (2 * (n : ℤ) + s) ≠ 0) :
    let a := ((p : ℝ) + s + 2) / 2
    let X (y : ℝ) := ξ / 4 * Real.exp (2 * y)
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto
      (fun y : ℝ => ((X y ^ a * Real.exp (-X y - s * y) : ℝ) : ℂ) * f (-I * y)) atTop (𝓝 C) := by
  let a := ((p : ℝ) + s + 2) / 2
  let X (y : ℝ) := ξ / 4 * Real.exp (2 * y)
  let q : ℝ := ξ / 4
  let b (n : ℕ) := coeff f (2 * (n : ℤ) + s)
  let v (n : ℕ) := (Real.Gamma (a + n + 1) : ℂ) * b n / (((q : ℝ) : ℂ) ^ n)
  have hq : 0 < q := by dsimp only [q]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hXt : Tendsto X atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul_atTop hq
  have hb : Summable (fun n => ‖b n‖) :=
    (summable_norm_coeff hf.1 hper).comp_injective (fun m n h => by omega)
  have hbt : Tendsto b atTop (𝓝 0) := (tendsto_zero_iff_norm_tendsto_zero).mpr hb.tendsto_atTop_zero
  have hrec (n : ℕ) := coeff_nat_recurrence hf hper s n
  obtain ⟨C, hC, hv⟩ := exists_tendsto_gamma_mul_coeff_div_pow hξ hrec hbt hnz
  have hv' : Tendsto v atTop (𝓝 C) := by
    simpa only [v, q, Complex.ofReal_div, Complex.ofReal_ofNat] using hv
  refine ⟨C, hC, ?_⟩
  let m (y : ℝ) := X y ^ a * Real.exp (-X y - s * y)
  have hPos : Tendsto
      (fun y : ℝ => (m y : ℂ) * ∑' n : ℕ, b n * mode (2 * (n : ℤ) + s) (-I * y)) atTop (𝓝 C) := by
    refine ((hv'.gammaWeightedSeries ha).comp hXt).congr fun y => ?_
    simp only [Function.comp_apply]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hxp : X y ^ n = q ^ n * Real.exp (2 * n * y) := by
      dsimp only [X, q]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have hexp : Real.exp (-X y) * Real.exp (2 * n * y) =
        Real.exp (-X y - s * y) * Real.exp ((2 * n + s) * y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hΓ : (Real.Gamma (a + n + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.Gamma_pos_of_pos (by positivity : 0 < a + n + 1)).ne'
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    rw [Complex.real_smul, mode_neg_I_mul, hxp]
    push_cast
    dsimp only [m, v]
    field_simp [hΓ, hq']
    have hexp' := congrArg Complex.ofReal hexp
    push_cast at hexp' ⊢
    rw [mul_comm (y : ℂ) (2 * (n : ℂ) + s)]
    linear_combination ((X y ^ a : ℝ) : ℂ) * b n * hexp'
  have hNeg := tendsto_weighted_neg_modes_zero hf.1 hper (s := s) (a := a) hq
  have hCut (y : ℝ) :
      f (-I * y) = (∑' n : ℕ, b n * mode (2 * (n : ℤ) + s) (-I * y)) +
        (∑' n : ℕ, coeff f (-((n : ℤ) + 1)) * mode (-((n : ℤ) + 1)) (-I * y)) :=
    eq_tsum_add_neg_modes hf.1 hper hs hhalf (-I * y)
  have H := hPos.add hNeg
  rw [add_zero] at H
  refine H.congr fun y => ?_
  rw [hCut, mul_add]

/-- Cosine at a purely imaginary argument equals the real hyperbolic cosine. -/
private theorem cos_I_mul_eq_ofReal_cosh (y : ℝ) :
    Complex.cos (I * (y : ℂ)) = (Real.cosh y : ℂ) := by
  rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- Rewrite the exponential normalization using a power of the hyperbolic cosine. -/
private theorem normalization_factor (p s : ℕ) {q : ℝ} (hq : 0 < q) (y : ℝ) :
    let a := ((p : ℝ) + s + 2) / 2
    let X := q * Real.exp (2 * y)
    let Y := q * Real.exp (-2 * y)
    let d := (1 + Real.exp (-2 * y)) / 2
    (X ^ a * Real.exp (-X - s * y)) * (q ^ (-a) * d ^ (p + 2) * Real.exp (-Y)) =
      Real.exp (-(X + Y)) * Real.cosh y ^ (p + 2) := by
  dsimp only
  let a := ((p : ℝ) + s + 2) / 2
  let X := q * Real.exp (2 * y)
  let Y := q * Real.exp (-2 * y)
  let d := (1 + Real.exp (-2 * y)) / 2
  have hx : X ^ a * q ^ (-a) = Real.exp (2 * y * a) := by
    dsimp only [X]
    rw [Real.mul_rpow hq.le (Real.exp_pos _).le, ← Real.exp_mul, mul_right_comm,
      ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero, one_mul]
  have hc : Real.cosh y = Real.exp y * d := by
    unfold d
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, mul_one, ← Real.exp_add]
    rw [show y + -2 * y = -y by ring]
  rw [hc, mul_pow, ← Real.exp_nat_mul]
  calc
    _ = (X ^ a * q ^ (-a)) * (Real.exp (-X - s * y) * Real.exp (-Y)) * d ^ (p + 2) := by ring
    _ = _ := by
      rw [hx, ← Real.exp_add, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [a]
      push_cast
      ring

/-- On the imaginary axis, an even or odd periodic Whittaker–Hill solution that is not
proportional to a paraboloidal polynomial has a nonzero dominant asymptotic coefficient. -/
theorem exists_tendsto_whittakerHill_div_paraboloidal_dominant {ξ : ℝ} (hξ : 0 < ξ) (p : ℕ)
    (η : ℂ) (W : ℂ → ℂ)
    (hW : IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (-((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 W)
    (hper : Function.Periodic W (2 * Real.pi)) (hne : W ≠ 0)
    (hpar : (∀ z, W (-z) = W z) ∨ ∀ z, W (-z) = -W z)
    (hcos : ∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHc p m' z ξ)
    (hsin : ∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHs p m' z ξ) :
    ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
      Tendsto (fun y : ℝ => W (I * y) /
        (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
        atTop (𝓝 C₁) ∧
      Tendsto (fun y : ℝ => W (I * y) /
        (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
        atBot (𝓝 C₂) := by
  let ψ (z : ℂ) := (ξ : ℂ) * Complex.cos (2 * z) / 4
  let f (z : ℂ) := W z * Complex.exp (ψ z)
  have he (z : ℂ) : W z = f z * Complex.exp (-ψ z) := by
    rw [show f z = W z * Complex.exp (ψ z) from rfl, mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have hf : IsInceSolution ξ η p f := by
    have hξ' : (ξ : ℂ) ^ 2 = -4 * (I * (ξ : ℂ) / 2) ^ 2 * 1 ^ 2 := by
      ring_nf
      rw [Complex.I_sq]
      ring_nf
    apply (isWhittakerHillSolution_iff_isInceSolution hξ').mp
    convert hW using 1
    exact funext fun z => by simpa only [ψ, neg_div] using (he z).symm
  have hψ (z : ℂ) : ψ (-z) = ψ z := by simp [ψ]
  have hψπ (z : ℂ) : ψ (z + Real.pi) = ψ z := by
    simp only [ψ, mul_add, Complex.cos_add_two_pi]
  have hfper : Function.Periodic f (2 * Real.pi) := by
    intro z
    have hz : z + 2 * Real.pi = z + Real.pi + Real.pi := by ring_nf
    rw [show f (z + 2 * Real.pi) = W (z + 2 * Real.pi) * Complex.exp (ψ (z + 2 * Real.pi))
      from rfl, hper, hz, hψπ, hψπ]
  have hfne : f ≠ 0 := by
    intro hz
    exact hne (funext fun z => by rw [he, hz]; simp)
  have hfpar : (∀ z, f (-z) = f z) ∨ ∀ z, f (-z) = -f z := by
    rcases hpar with h | h
    · exact Or.inl fun z => by simp only [f, h, hψ]
    · exact Or.inr fun z => by simp only [f, h, hψ, neg_mul]
  obtain ⟨σ, hσ, hshift⟩ := hW.add_pi_eq hper hne hpar
  obtain ⟨s, hs, hhs⟩ : ∃ s : ℕ, s < 2 ∧ ∀ z, f (z + Real.pi) = (-1 : ℂ) ^ s * f z := by
    rcases hσ with rfl | rfl
    · exact ⟨0, by decide, fun z => by simp only [f, hshift, hψπ, pow_zero, one_mul]⟩
    · exact ⟨1, by decide, fun z => by simp only [f, hshift, hψπ, pow_one, mul_assoc]⟩
  have hcf (m : ℕ) (d : ℂ) : f ≠ fun z => d * inceC p m z ξ := by
    intro hz
    apply hcos m d
    funext z
    rw [he z, congrFun hz z, paraboloidalHc_def]
    simp only [ψ, neg_div]
    ring_nf
  have hsf (m : ℕ) (d : ℂ) : f ≠ fun z => d * inceS p m z ξ := by
    intro hz
    apply hsin m d
    funext z
    rw [he z, congrFun hz z, paraboloidalHs_def]
    simp only [ψ, neg_div]
    ring_nf
  have hnz := nonterminating_coefficients hξ.ne' hf hfper hs hhs hfne hfpar hcf hsf
  obtain ⟨C, hC, hmain⟩ := exists_tendsto_gamma_weighted_fourier hξ hf hfper hs hhs hnz
  let q : ℝ := ξ / 4
  let a := ((p : ℝ) + s + 2) / 2
  let Q (y : ℝ) := q ^ (-a) * ((1 + Real.exp (-2 * y)) / 2) ^ (p + 2) *
    Real.exp (-(q * Real.exp (-2 * y)))
  let d : ℝ := q ^ (-a) * (1 / 2 : ℝ) ^ (p + 2)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hQt : Tendsto Q atTop (𝓝 d) := by
    have hx : Tendsto (fun y : ℝ => Real.exp (-2 * y)) atTop (𝓝 0) := by
      have ht : Tendsto (fun y : ℝ => 2 * y) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num)
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [Q, d, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using
      ((((hx.const_add 1).div_const 2).pow (p + 2)).const_mul (q ^ (-a))).mul
        ((hx.const_mul q).neg.rexp)
  let L (y : ℝ) := W (I * y) /
    (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2))
  have hL (y : ℝ) :
      L (-y) = ((Real.exp (-(ξ * Real.cosh (2 * y) / 2)) * Real.cosh y ^ (p + 2) : ℝ) : ℂ) *
        f (-I * y) := by
    have hcos₁ : Complex.cos (I * (-(y : ℂ))) = (Real.cosh y : ℂ) := by
      rw [mul_neg, Complex.cos_neg, cos_I_mul_eq_ofReal_cosh]
    have hcos₂ : Complex.cos (2 * (I * (-(y : ℂ)))) = (Real.cosh (2 * y) : ℂ) := by
      rw [show 2 * (I * (-(y : ℂ))) = -(I * ↑(2 * y : ℝ)) by push_cast; ring_nf,
        Complex.cos_neg, cos_I_mul_eq_ofReal_cosh]
    have hn : (-(p : ℤ) - 2) = -((p + 2 : ℕ) : ℤ) := by omega
    dsimp only [L]
    push_cast
    rw [he, hcos₁, hcos₂, hn, zpow_neg, zpow_natCast]
    let θ : ℂ := (ξ : ℂ) * (Real.cosh (2 * y) : ℂ) / 4
    have hψ' : ψ (I * (-(y : ℂ))) = θ := by
      dsimp only [ψ, θ]
      rw [hcos₂]
    rw [hψ']
    rw [show I * (-(y : ℂ)) = -I * y by ring_nf]
    have hθ : -θ + -θ = -(ξ * Complex.cosh (2 * y) / 2) := by
      dsimp only [θ]
      rw [Complex.ofReal_cosh]
      push_cast
      ring_nf
    rw [← hθ, Complex.exp_add]
    change f (-I * y) * Complex.exp (-θ) /
      (Complex.exp θ * ((Real.cosh y : ℂ) ^ (p + 2))⁻¹) = _
    rw [Complex.ofReal_cosh (y : ℝ)]
    rw [div_mul_eq_div_div_swap, div_inv_eq_mul,
      div_eq_mul_inv _ (Complex.exp θ), ← Complex.exp_neg]
    ring_nf
  have hMinus : Tendsto (fun y : ℝ => L (-y)) atTop (𝓝 ((d : ℂ) * C)) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hQt).mul hmain
    apply h.congr
    intro y
    rw [hL]
    let X := q * Real.exp (2 * y)
    let Y := q * Real.exp (-2 * y)
    let G := X ^ a * Real.exp (-X - s * y)
    have hQ : Q y * G = Real.exp (-(X + Y)) * Real.cosh y ^ (p + 2) := by
      rw [mul_comm (Q y) G]
      exact normalization_factor p s hq y
    have he : ξ * Real.cosh (2 * y) / 2 = X + Y := by
      dsimp only [X, Y, q]
      rw [Real.cosh_eq]
      ring_nf
    change (Q y : ℂ) * ((G : ℂ) * f (-I * y)) = _
    rw [he, ← mul_assoc, ← Complex.ofReal_mul, hQ]
  have hdC : (d : ℂ) * C ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne') hC
  have hBot : Tendsto L atBot (𝓝 ((d : ℂ) * C)) := by
    simpa only [Function.comp_def, neg_neg] using hMinus.comp
      (tendsto_neg_atBot_atTop : Tendsto (fun y : ℝ => -y) atBot atTop)
  rcases hpar with he' | ho'
  · refine ⟨(d : ℂ) * C, (d : ℂ) * C, hdC, hdC, hMinus.congr (fun y => ?_), hBot⟩
    simp only [L, Complex.ofReal_neg, mul_neg, Complex.cos_neg, he']
  · refine ⟨-((d : ℂ) * C), (d : ℂ) * C, neg_ne_zero.mpr hdC, hdC,
      hMinus.neg.congr (fun y => ?_), hBot⟩
    simp only [L, Complex.ofReal_neg, mul_neg, Complex.cos_neg, ho', neg_div, neg_neg]

end DLMF.Mathieu.InceFourier
