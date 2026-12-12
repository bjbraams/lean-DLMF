/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Gamma.Pochhammer
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.WellPoisedFiniteSummations
import DLMF.GeneralizedHypergeometric.Whipple
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Clausen
import DLMF.Hypergeometric.Derivatives
import DLMF.Hypergeometric.KummerBoundary
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Alternating Ramanujan series with half parameters

Clausen's square identity and a Gauss contiguous relation reduce the Abel
limit to a product of two Kummer values. The alternating series test identifies
this limit with the natural-order series. The fifth-power series follows from
finite Whipple transformations and Dixon's sum. Rao–Lakshminarayanan (9.3), (9.5).
-/

public noncomputable section

open Complex Filter Finset Set
open scoped Nat Topology Real

namespace DLMF.Hypergeometric.RamanujanHalf

/-- Rising factorial of one half divided by the factorial. -/
private def halfRatio (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)

/-- The initial half ratio equals one. -/
private theorem halfRatio_zero : halfRatio 0 = 1 := by simp [halfRatio]

/-- Successive quotient recurrence for the half ratio. -/
private theorem halfRatio_succ (n : ℕ) :
    halfRatio (n + 1) = halfRatio n * ((n : ℝ) + 1 / 2) / (n + 1) := by
  simp only [halfRatio, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_eq_mul_inv, mul_inv]
  ring

/-- Positivity of the half ratio. -/
private theorem halfRatio_pos (n : ℕ) : 0 < halfRatio n := by
  induction n with
  | zero => rw [halfRatio_zero]; positivity
  | succ n ih => rw [halfRatio_succ]; positivity

/-- Nonnegativity of the half ratio. -/
private theorem halfRatio_nonneg (n : ℕ) : 0 ≤ halfRatio n := (halfRatio_pos n).le

/-- Cast the real half ratio to a complex Pochhammer quotient. -/
private theorem ofReal_halfRatio (n : ℕ) :
    (halfRatio n : ℂ) = pochhammer (1 / 2) n / (n.factorial : ℂ) := by
  induction n with
  | zero => simp [halfRatio_zero, pochhammer_zero]
  | succ n ih =>
    rw [halfRatio_succ, ofReal_div, ofReal_mul, ih, pochhammer_succ, Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- Upper bound for the squared half ratio. -/
private theorem halfRatio_sq_le (n : ℕ) : halfRatio n ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [halfRatio_zero]
  | succ n ih =>
    have hp : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h₁ : 0 < (n : ℝ) + 1 := by positivity
    rw [halfRatio_succ, Nat.cast_succ, div_pow, mul_pow]
    calc
      _ ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        field_simp [h₁.ne']
        nlinarith only [hp]

/-- Unsigned amplitude in Ramanujan’s alternating cubic series. -/
private def amplitude (n : ℕ) : ℝ := (4 * (n : ℝ) + 1) * halfRatio n ^ 3

/-- Nonnegativity of the cubic amplitude. -/
private theorem amplitude_nonneg (n : ℕ) : 0 ≤ amplitude n := by
  have h := halfRatio_nonneg n
  unfold amplitude
  positivity

/-- The cubic amplitude decreases with the index. -/
private theorem antitone_amplitude : Antitone amplitude := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 0 ≤ halfRatio n := halfRatio_nonneg n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [amplitude, halfRatio_succ, div_pow, mul_pow, Nat.cast_succ]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hP : (4 * ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1 / 2) ^ 3 ≤
      (4 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn 3]
  linear_combination halfRatio n ^ 3 * hP

/-- Estimate the squared amplitude. -/
private theorem amplitude_sq_le (n : ℕ) : amplitude n ^ 2 ≤ 16 / ((n : ℝ) + 1) := by
  have h₁ : 0 < (n : ℝ) + 1 := by positivity
  have hb := halfRatio_sq_le n
  have hP : (4 * (n : ℝ) + 1) ^ 2 ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
    have h := Nat.cast_nonneg (α := ℝ) n
    nlinarith only [h, sq_nonneg (n : ℝ)]
  calc
    _ = (4 * (n : ℝ) + 1) ^ 2 * (halfRatio n ^ 2) ^ 3 := by unfold amplitude; ring
    _ ≤ (16 * ((n : ℝ) + 1) ^ 2) * (1 / ((n : ℝ) + 1)) ^ 3 := by
      gcongr
    _ = _ := by field_simp [h₁.ne']

/-- The cubic amplitude tends to zero. -/
private theorem tendsto_amplitude : Tendsto amplitude atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 16
  simp only [mul_zero, mul_one_div] at h
  have hS := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hS
  exact squeeze_zero amplitude_nonneg (fun n => Real.le_sqrt_of_sq_le (amplitude_sq_le n)) hS

/-- Unsigned complex summand of the cubic series. -/
private def unsignedTerm (n : ℕ) : ℂ :=
  (4 * n + 1 : ℂ) * pochhammer (1 / 2) n ^ 3 / (n.factorial : ℂ) ^ 3

/-- Alternating summand of the cubic series. -/
private def signedTerm (n : ℕ) : ℂ := (-1 : ℂ) ^ n * unsignedTerm n

/-- Existence of the limit of alternating partial sums. -/
private theorem exists_tendsto_signedTerm :
    ∃ V : ℂ, Tendsto (fun N => ∑ n ∈ range N, signedTerm n) atTop (𝓝 V) := by
  obtain ⟨L, hL⟩ := antitone_amplitude.tendsto_alternating_series_of_tendsto_zero tendsto_amplitude
  refine ⟨L, ((continuous_ofReal.tendsto L).comp hL).congr fun N => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [amplitude, signedTerm, unsignedTerm, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_one, ofReal_natCast, ofReal_ofNat, ofReal_add, ofReal_halfRatio, div_pow]
  ring

/-- Three upper parameters equal to one half. -/
private abbrev upper : Multiset ℂ := {1 / 2, 1 / 2, 1 / 2}

/-- Two lower parameters equal to one. -/
private abbrev lower : Multiset ℂ := {1, 1}

/-- Coefficient formula for the three half parameters. -/
private theorem halfCoeff (n : ℕ) : regularizedHGFunCoeff upper lower n =
    pochhammer (1 / 2) n ^ 3 / (n.factorial : ℂ) ^ 3 := by
  simp only [regularizedHGFunCoeff, upper, lower, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, ← pochhammer_def,
    add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  ring

/-- Series summation inside the unit disk. -/
private theorem disk_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => unsignedTerm n * z ^ n)
      (regularizedHGFun upper lower z + 4 * (z * deriv (regularizedHGFun upper lower) z)) := by
  have hr := radius_regularizedHGFunSeries_ge_one (a := upper) (b := lower) (by simp)
  have hw := Metric.eball_subset_eball hr (mem_eball_one_of_norm_lt_one hz)
  have hp := (regularizedHGFunSeries upper lower).hasFPowerSeriesOnBall
    (one_pos.trans_le hr)
  have hd := (hp.deriv_ofScalars.hasSum_mul_pow hw).mul_left z
  have hd' : HasSum (fun n : ℕ => (n : ℂ) * regularizedHGFunCoeff upper lower n * z ^ n)
      (z * deriv (regularizedHGFun upper lower) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine hd.congr_fun fun n => ?_
    push_cast
    ring
  refine ((hp.hasSum_mul_pow hw).add (hd'.mul_left 4)).congr_fun fun n => ?_
  rw [halfCoeff]
  unfold unsignedTerm
  ring

/-- Gauss function with two quarter parameters and lower parameter one. -/
private abbrev F : ℂ → ℂ := ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) (1 : ℂ)

/-- Contiguous Gauss function with one raised quarter parameter. -/
private abbrev G : ℂ → ℂ := ordinaryHypergeometric (5 / 4 : ℂ) (1 / 4) (2 : ℂ)

/-- Contiguous Gauss function with both quarter parameters raised. -/
private abbrev J : ℂ → ℂ := ordinaryHypergeometric (5 / 4 : ℂ) (5 / 4) (2 : ℂ)

/-- Square identity for the Gauss function inside the disk. -/
private theorem disk_square {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun upper lower z = F z ^ 2 := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -k := Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have h := clausen_formula (a := (1 / 4 : ℂ)) (b := (1 / 4 : ℂ))
    (by simpa only [show (1 / 4 + 1 / 4 + 1 / 2 : ℂ) = 1 by norm_num] using hc)
    (by simpa only [show (2 * (1 / 4) + 2 * (1 / 4) : ℂ) = 1 by norm_num] using hc) hz
  rw [show (1 / 4 + 1 / 4 + 1 / 2 : ℂ) = 1 by norm_num] at h
  have hC (n : ℕ) : clausenCoeff (1 / 4) (1 / 4) n = regularizedHGFunCoeff upper lower n := by
    rw [halfCoeff]
    simp only [clausenCoeff, show (2 * (1 / 4) : ℂ) = 1 / 2 by norm_num,
      show (1 / 4 + 1 / 4 : ℂ) = 1 / 2 by norm_num, show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num,
      pochhammer_nat_one]
    ring
  have hr := radius_regularizedHGFunSeries_ge_one (a := upper) (b := lower) (by simp)
  have hp := (regularizedHGFunSeries upper lower).hasFPowerSeriesOnBall (one_pos.trans_le hr)
  simpa only [regularizedHGFun, hC] using (hp.hasSum_mul_pow (Metric.eball_subset_eball hr
    (mem_eball_one_of_norm_lt_one hz))).unique (by simpa only [hC] using h)

/-- Evaluate the weighted cubic series inside the disk. -/
private theorem disk_value {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n, unsignedTerm n * z ^ n) = F z * ((3 / 4 : ℂ) * G z + (z + 1) / 4 * J z) := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -k := Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have hEq : regularizedHGFun upper lower =ᶠ[𝓝 z] fun w => F w ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact disk_square (mem_ball_zero_iff.mp hw)
  have hD : HasDerivAt F (J z / 16) z := by
    convert hasDerivAt_ordinaryHypergeometric (a := 1 / 4) (b := 1 / 4) hc hz using 1
    simp only [J, show (1 / 4 + 1 : ℂ) = 5 / 4 by norm_num,
      show (1 + 1 : ℂ) = 2 by norm_num]
    ring
  have h₁ := (disk_hasSum hz).tsum_eq
  have h₂ : deriv (fun w : ℂ => F w ^ 2) z = 2 * F z * (J z / 16) := by
    simp only [pow_two]
    change deriv (F * F) z = _
    rw [(hD.mul hD).deriv]
    ring
  have h₃ := one_sub_mul_deriv_eq_shift_a_c (a := 1 / 4) (b := 1 / 4) hc hz
  rw [hD.deriv] at h₃
  simp only [show (1 / 4 + 1 : ℂ) = 5 / 4 by norm_num, show (1 + 1 : ℂ) = 2 by norm_num] at h₃
  change (1 : ℂ) * (1 - z) * (J z / 16) = (1 / 4) * 1 * F z - (1 / 4) * (1 - 1 / 4) * G z at h₃
  rw [h₁, disk_square hz, hEq.deriv_eq, h₂]
  linear_combination -4 * F z * h₃

/-- Regularized Gauss function with both upper parameters one quarter. -/
private abbrev Fp := regularizedGaussHypergeometric (1 / 4) (1 / 4) 1

/-- Regularized contiguous function with one raised parameter. -/
private abbrev Gp := regularizedGaussHypergeometric (5 / 4) (1 / 4) 2

/-- Regularized contiguous function with both parameters raised. -/
private abbrev Jp := regularizedGaussHypergeometric (5 / 4) (5 / 4) 2

/-- Value of complex gamma at one half. -/
private theorem Gamma_half : Gamma (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Gamma_ofReal,
    Real.Gamma_one_half_eq]

/-- Simplify the gamma denominator at the endpoint. -/
private theorem endpoint_denominator :
    Gamma (5 / 8 : ℂ) * Gamma (7 / 8 : ℂ) * (Gamma (9 / 8 : ℂ) * Gamma (11 / 8 : ℂ)) =
      (3 / 16 : ℂ) * ((√π : ℝ) : ℂ) ^ 4 * (2 : ℂ) ^ (-(1 / 2) : ℂ) := by
  let r : ℂ := ↑(√π)
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have hG := Gamma_mul_Gamma_add_half (5 / 8 : ℂ)
  have hH := Gamma_mul_Gamma_add_half (7 / 8 : ℂ)
  have hQ := Gamma_mul_Gamma_add_half (1 / 4 : ℂ)
  rw [show (5 / 8 + 1 / 2 : ℂ) = 9 / 8 by norm_num,
    show (2 * (5 / 8) : ℂ) = 5 / 4 by norm_num,
    show (1 - 5 / 4 : ℂ) = -(1 / 4) by norm_num] at hG
  rw [show (7 / 8 + 1 / 2 : ℂ) = 11 / 8 by norm_num,
    show (2 * (7 / 8) : ℂ) = 7 / 4 by norm_num,
    show (1 - 7 / 4 : ℂ) = -(3 / 4) by norm_num] at hH
  rw [show (1 / 4 + 1 / 2 : ℂ) = 3 / 4 by norm_num,
    show (2 * (1 / 4) : ℂ) = 1 / 2 by norm_num,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num] at hQ
  rw [show Gamma (1 / 2 : ℂ) = r from Gamma_half] at hQ
  have hT : Gamma (5 / 4 : ℂ) * Gamma (7 / 4 : ℂ) =
      (3 / 16 : ℂ) * (r * (2 : ℂ) ^ (1 / 2 : ℂ) * r) := by
    rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, show (7 / 4 : ℂ) = 3 / 4 + 1 by norm_num,
      Gamma_add_one _ (by norm_num), Gamma_add_one _ (by norm_num)]
    linear_combination (3 / 16 : ℂ) * hQ
  calc
    _ = (Gamma (5 / 8 : ℂ) * Gamma (9 / 8 : ℂ)) *
        (Gamma (7 / 8 : ℂ) * Gamma (11 / 8 : ℂ)) := by ring
    _ = (Gamma (5 / 4 : ℂ) * Gamma (7 / 4 : ℂ)) * r ^ 2 *
        ((2 : ℂ) ^ (-(1 / 4) : ℂ) * (2 : ℂ) ^ (-(3 / 4) : ℂ)) := by
      rw [hG, hH]
      dsimp only [r]
      ring
    _ = _ := by
      rw [hT]
      have hP : (2 : ℂ) ^ (1 / 2 : ℂ) * ((2 : ℂ) ^ (-(1 / 4) : ℂ) *
          (2 : ℂ) ^ (-(3 / 4) : ℂ)) = (2 : ℂ) ^ (-(1 / 2) : ℂ) := by
        rw [← cpow_add _ _ h₂, ← cpow_add _ _ h₂]
        congr 1
        norm_num
      change _ = (3 / 16 : ℂ) * r ^ 4 * (2 : ℂ) ^ (-(1 / 2) : ℂ)
      rw [← hP]
      ring

/-- The continued expression takes value 2/π at −1. -/
private theorem endpoint_value : Fp (-1) * ((3 / 4 : ℂ) * Gp (-1)) = 2 / (π : ℂ) := by
  have hF := regularizedGaussHypergeometric_neg_one_kummer (1 / 4) (1 / 4)
  have hG := regularizedGaussHypergeometric_neg_one_kummer (5 / 4) (1 / 4)
  rw [show (1 + 1 / 4 - 1 / 4 : ℂ) = 1 by norm_num,
    show ((1 + 1 / 4) / 2 : ℂ) = 5 / 8 by norm_num,
    show (1 + (1 / 4) / 2 - 1 / 4 : ℂ) = 7 / 8 by norm_num] at hF
  rw [show (1 + 5 / 4 - 1 / 4 : ℂ) = 2 by norm_num,
    show ((1 + 5 / 4) / 2 : ℂ) = 9 / 8 by norm_num,
    show (1 + (5 / 4) / 2 - 1 / 4 : ℂ) = 11 / 8 by norm_num] at hG
  let r : ℂ := ↑(√π)
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have hPow : (2 : ℂ) ^ (-(1 / 4) : ℂ) * (2 : ℂ) ^ (-(5 / 4) : ℂ) =
      (2 : ℂ) ^ (-(3 / 2) : ℂ) := by
    rw [← cpow_add _ _ h₂]
    congr 1
    norm_num
  have hPow' : (2 : ℂ) ^ (-(1 / 2) : ℂ) = 2 * (2 : ℂ) ^ (-(3 / 2) : ℂ) := by
    calc
      _ = (2 : ℂ) ^ (1 + -(3 / 2) : ℂ) := by congr 1; norm_num
      _ = _ := by rw [cpow_add _ _ h₂, cpow_one]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : r ^ 2 = (π : ℂ) := by
    dsimp only [r]
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hp0 : (2 : ℂ) ^ (-(3 / 2) : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h₂)
  change regularizedGaussHypergeometric (1 / 4) (1 / 4) 1 (-1) *
    ((3 / 4 : ℂ) * regularizedGaussHypergeometric (5 / 4) (1 / 4) 2 (-1)) = _
  rw [hF, hG]
  calc
    _ = ((3 / 4 : ℂ) * r ^ 2 * ((2 : ℂ) ^ (-(1 / 4) : ℂ) * (2 : ℂ) ^ (-(5 / 4) : ℂ))) /
        (Gamma (5 / 8 : ℂ) * Gamma (7 / 8 : ℂ) * (Gamma (9 / 8 : ℂ) * Gamma (11 / 8 : ℂ))) := by
      dsimp only [r]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [endpoint_denominator, hPow, hPow', show ((√π : ℝ) : ℂ) = r from rfl,
        show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]
      field_simp [hπ, hp0]
      norm_num

/-- Continuation of the weighted product of Gauss functions. -/
private def continuedValue (z : ℂ) : ℂ :=
  Fp z * ((3 / 4 : ℂ) * Gp z + (z + 1) / 4 * Jp z)

/-- Continuity of the continued expression at the endpoint. -/
private theorem continuousAt_continuedValue : ContinuousAt continuedValue (-1) := by
  have hcut : (-1 : ℂ) ∈ cutPlane := by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    norm_num
  have hF : ContinuousAt Fp (-1) :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hcut).continuousAt
  have hG : ContinuousAt Gp (-1) :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hcut).continuousAt
  have hJ : ContinuousAt Jp (-1) :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hcut).continuousAt
  have hZ : ContinuousAt (fun z : ℂ => (z + 1) / 4) (-1) := by fun_prop
  exact hF.mul ((hG.const_mul _).add (hZ.mul hJ))

/-- Regularized and ordinary Gauss functions agree in the disk when the gamma factor is one. -/
private theorem principal_eq_ordinary_disk (a b : ℂ) {c z : ℂ} (hc : 0 < c.re)
    (hΓ : Gamma c = 1) (hz : ‖z‖ < 1) :
    regularizedGaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz,
    regularizedGaussHypergeometricFun_eq_div_Gamma (Complex.ne_neg_natCast_of_re_pos hc),
    hΓ, div_one]

/-- Express the disk value by the principal Gauss functions. -/
private theorem disk_value_principal {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n, unsignedTerm n * z ^ n) = continuedValue z := by
  have hΓ : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    simp
  rw [disk_value hz]
  unfold continuedValue
  simp only [Fp, Gp, Jp, principal_eq_ordinary_disk _ _ (by norm_num) Gamma_one hz,
    principal_eq_ordinary_disk _ _ (by norm_num) hΓ hz]

/-- Evaluate the power series with alternating cubic coefficients. -/
private theorem tsum_signedTerm_mul_pow {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (∑' n, signedTerm n * (r : ℂ) ^ n) = continuedValue (-(r : ℂ)) := by
  have hz : ‖-(r : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_eq_abs, abs_of_pos hr.1] using hr.2
  rw [← disk_value_principal hz]
  apply tsum_congr
  intro n
  rw [signedTerm, neg_pow]
  ring

/-- The Ramanujan inverse-π series in its original natural order. -/
theorem evaluation_cubed :
    Tendsto (fun N : ℕ => ∑ n ∈ range N,
      (-1 : ℂ) ^ n * (4 * n + 1) * pochhammer (1 / 2) n ^ 3 /
        (n.factorial : ℂ) ^ 3) atTop (𝓝 (2 / (π : ℂ))) := by
  obtain ⟨V, hV⟩ := exists_tendsto_signedTerm
  have h := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hV
  rw [Filter.tendsto_map'_iff] at h
  have hA : Tendsto (fun r : ℝ => continuedValue (-(r : ℂ))) (𝓝[<] 1) (𝓝 V) :=
    h.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact tsum_signedTerm_mul_pow hr)
  have hNeg : ContinuousAt (fun r : ℝ => -(r : ℂ)) 1 := by fun_prop
  have hAt : ContinuousAt (fun r : ℝ => continuedValue (-(r : ℂ))) 1 :=
    ContinuousAt.comp' (by simpa only [ofReal_one] using continuousAt_continuedValue) hNeg
  have hB : Tendsto (fun r : ℝ => continuedValue (-(r : ℂ))) (𝓝[<] 1) (𝓝 (2 / (π : ℂ))) := by
    have H := hAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa only [ofReal_one, continuedValue, neg_add_cancel, zero_div, zero_mul, add_zero,
      endpoint_value] using H
  rw [tendsto_nhds_unique hA hB] at hV
  refine hV.congr fun N => sum_congr rfl fun n _ => ?_
  simp only [signedTerm, unsignedTerm]
  ring

/-- Sum the cubes of the half ratios. -/
private theorem hasSum_halfRatio_cube :
    HasSum (fun n => (halfRatio n : ℂ) ^ 3) (generalizedHypergeometric upper lower 1) := by
  have hb : LowerParametersRegular lower := by
    intro b hb j
    have h : b = 1 := by simpa using hb
    exact h ▸ Complex.ne_neg_natCast_of_re_pos (b := 1) (by norm_num) j
  refine (generalizedHypergeometric_one_hasSum (a := upper) (b := lower) (by simp) hb ?_).congr_fun
    fun n => ?_
  · norm_num [parameterExcess, upper, lower, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re]
  · simp only [ofReal_halfRatio, div_pow, generalizedHypergeometricCoeff, pochhammerProduct,
      upper, lower, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, pochhammer_nat_one]
    ring

/-- Summability of the cubed half ratios. -/
private theorem summable_halfRatio_cube : Summable (fun n => halfRatio n ^ 3) := by
  simpa only [← Complex.ofReal_pow, Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
    using hasSum_halfRatio_cube.summable.mapL Complex.reCLM

/-- Alternating fifth power summand with linear weight. -/
private def fifthTerm (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (4 * n + 1) * pochhammer (1 / 2) n ^ 5 / (n.factorial : ℂ) ^ 5

/-- Rewrite the fifth power term using real half ratios. -/
private theorem fifthTerm_eq (n : ℕ) :
    fifthTerm n = (-1 : ℂ) ^ n * (((4 * (n : ℝ) + 1) * halfRatio n ^ 5 : ℝ) : ℂ) := by
  simp only [fifthTerm, ofReal_mul, ofReal_pow, ofReal_add, ofReal_one, ofReal_natCast,
    ofReal_ofNat, ofReal_halfRatio, div_pow]
  ring

/-- Absolute summability of the fifth power terms. -/
private theorem summable_norm_fifthTerm : Summable fun n => ‖fifthTerm n‖ := by
  refine (summable_halfRatio_cube.mul_left 4).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  have hq := halfRatio_nonneg n
  rw [fifthTerm_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc
    _ = (4 * (n : ℝ) + 1) * halfRatio n ^ 3 * halfRatio n ^ 2 := by ring
    _ ≤ (4 * ((n : ℝ) + 1)) * halfRatio n ^ 3 * (1 / ((n : ℝ) + 1)) := by
      gcongr
      · linarith
      · exact halfRatio_sq_le n
    _ = _ := by field_simp [hn.ne']

/-- Convolution identity for the half ratios. -/
private theorem halfRatio_convolution (N : ℕ) :
    (∑ k ∈ range (N + 1), halfRatio k * halfRatio (N - k)) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h := pochhammer_add_eq_sum (1 / 2) (1 / 2) N
  rw [show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num, pochhammer_nat_one] at h
  rw [← div_self hN, show (N.factorial : ℂ) / (N.factorial : ℂ) =
    (∑ k ∈ range (N + 1), (N.choose k : ℂ) * pochhammer (1 / 2) k *
      pochhammer (1 / 2) (N - k)) / (N.factorial : ℂ) from congrArg (· / _) h, Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by simpa using hk
  have hF : (N.choose k : ℂ) * (k.factorial : ℂ) * ((N - k).factorial : ℂ) =
      (N.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  rw [ofReal_mul, ofReal_halfRatio, ofReal_halfRatio]
  have hK : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hNK : ((N - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
  field_simp [hN, hK, hNK]
  linear_combination -pochhammer (1 / 2) k * pochhammer (1 / 2) (N - k) * hF

/-- Half ratios decrease with the index. -/
private theorem antitone_halfRatio : Antitone halfRatio := by
  apply antitone_nat_of_succ_le
  intro n
  have hn := halfRatio_nonneg n
  rw [halfRatio_succ, div_le_iff₀ (by positivity)]
  gcongr
  linarith

/-- The index times the half ratio is monotone. -/
private theorem monotone_nat_mul_halfRatio : Monotone (fun n : ℕ => (n : ℝ) * halfRatio n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Nat.cast_succ, halfRatio_succ]
  rw [mul_div_cancel₀ _ hn.ne']
  have hq := halfRatio_nonneg n
  rw [mul_comm (halfRatio n)]
  gcongr
  norm_num

/-- Two sided estimates for quotients of half ratios. -/
private theorem halfRatio_ratio_bounds {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    1 ≤ halfRatio m / halfRatio N ∧ halfRatio m / halfRatio N ≤ (N : ℝ) / m := by
  have hN := halfRatio_pos N
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · rw [le_div_iff₀ hN, one_mul]
    exact antitone_halfRatio hmN
  · rw [div_le_div_iff₀ hN hm', mul_comm (halfRatio m) _, mul_comm (N : ℝ) _]
    simpa only [mul_comm] using monotone_nat_mul_halfRatio hmN

/-- Asymptotic quotient of shifted half ratios. -/
private theorem tendsto_halfRatio_ratio (k : ℕ) :
    Tendsto (fun N => halfRatio (N - k) / halfRatio N) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_natCast_div_add_atTop (-(k : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with N hN
    exact (halfRatio_ratio_bounds (by omega : 0 < N - k) (Nat.sub_le ..)).1
  · filter_upwards [eventually_gt_atTop k] with N hN
    simpa only [Nat.cast_sub hN.le, sub_eq_add_neg] using
      (halfRatio_ratio_bounds (by omega : 0 < N - k) (Nat.sub_le ..)).2

/-- Limit of the square root scaled half ratio. -/
private theorem tendsto_sqrt_nat_mul_halfRatio :
    Tendsto (fun N : ℕ => √(N : ℝ) * halfRatio N) atTop (𝓝 (√π)⁻¹) := by
  have h := tendsto_pochhammer_mul_cpow_div_factorial (s := 1 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by norm_num))
  rw [Gamma_half, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, ← Complex.ofReal_inv] at h
  have h' := (Complex.continuous_re.tendsto (((√π)⁻¹ : ℝ) : ℂ)).comp h
  simp only [ofReal_re] at h'
  refine h'.congr fun N => ?_
  have hcast : ((√(N : ℝ) : ℝ) : ℂ) = (N : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg N)]
    push_cast
    rfl
  change (pochhammer (1 / 2) N * (N : ℂ) ^ (1 / 2 : ℂ) / (N.factorial : ℂ)).re = _
  rw [← hcast, show pochhammer (1 / 2) N * ((√(N : ℝ) : ℝ) : ℂ) /
      (N.factorial : ℂ) = ((√(N : ℝ) : ℝ) : ℂ) * (halfRatio N : ℂ) by rw [ofReal_halfRatio]; ring,
    ← ofReal_mul, ofReal_re]

/-- Asymptotic behavior of the index times the half ratio. -/
private theorem tendsto_nat_mul_halfRatio :
    Tendsto (fun N : ℕ => (N : ℝ) * halfRatio N) atTop atTop := by
  have hπ : 0 < (√π)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hS : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hM := hS.atTop_mul_pos hπ tendsto_sqrt_nat_mul_halfRatio
  refine hM.congr fun N => ?_
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Limit of the prefactor in Whipple’s transformation. -/
private theorem tendsto_whipplePrefactor :
    Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * halfRatio N ^ 2) atTop (𝓝 (2 / π)) := by
  have h0 := squeeze_zero (fun N => sq_nonneg (halfRatio N)) halfRatio_sq_le
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs := ((tendsto_sqrt_nat_mul_halfRatio.pow 2).const_mul 2).add h0
  rw [add_zero, inv_pow, Real.sq_sqrt Real.pi_pos.le, ← div_eq_mul_inv] at hs
  refine hs.congr fun N => ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  ring

/-- Finite product weight on the left of Whipple’s identity. -/
private def leftWeight (N k : ℕ) : ℝ :=
  ∏ j ∈ range k, ((N : ℝ) - j) / ((N : ℝ) + 3 / 2 + j)

/-- The left weight lies in the closed unit interval. -/
private theorem leftWeight_mem_Icc {N k : ℕ} (hk : k ≤ N) : leftWeight N k ∈ Set.Icc 0 1 := by
  have hf (j : ℕ) (hj : j ∈ range k) :
      0 ≤ ((N : ℝ) - j) / ((N : ℝ) + 3 / 2 + j) ∧
        ((N : ℝ) - j) / ((N : ℝ) + 3 / 2 + j) ≤ 1 := by
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hj).le.trans hk
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · exact div_nonneg (sub_nonneg.mpr hjN) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith only [hj0]
  exact ⟨prod_nonneg (fun j hj => (hf j hj).1),
    prod_le_one₀ (fun j hj => (hf j hj).1) (fun j hj => (hf j hj).2)⟩

/-- The left weight tends to one for fixed index. -/
private theorem tendsto_leftWeight (k : ℕ) :
    Tendsto (fun N => leftWeight N k) atTop (𝓝 1) := by
  have h (j : ℕ) : Tendsto (fun N : ℕ =>
      ((N : ℝ) - j) / ((N : ℝ) + 3 / 2 + j)) atTop (𝓝 1) := by
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 3 / 2 + j) atTop atTop :=
      tendsto_atTop_mono
        (fun n => show (n : ℝ) ≤ (n : ℝ) + 3 / 2 + j from by
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith only [hj])
        tendsto_natCast_atTop_atTop
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hN.const_div_atTop (3 / 2 + 2 * (j : ℝ)))
    rw [sub_zero] at ht
    refine ht.congr fun N => ?_
    have hden : (N : ℝ) + 3 / 2 + j ≠ 0 := by positivity
    field_simp [hden]
    ring
  simpa only [leftWeight, prod_const_one] using tendsto_finsetProd (range k) (fun j _ => h j)

/-- Identify the signed left weight with a Pochhammer quotient. -/
private theorem leftWeight_eq (N k : ℕ) :
    (-1 : ℂ) ^ k * (leftWeight N k : ℂ) =
      pochhammer (-(N : ℂ)) k / pochhammer ((N : ℂ) + 3 / 2) k := by
  have hP (z : ℂ) : pochhammer z k = ∏ j ∈ range k, (z + j) := by
    simpa only [one_pow, mul_one] using pochhammer_mul_pow z 1 k
  have hs : (-1 : ℂ) ^ k = ∏ _j ∈ range k, (-1 : ℂ) := by
    rw [prod_const, card_range]
  rw [hP, hP, ← prod_div_distrib, leftWeight, ofReal_prod, hs, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Limit of the left side of Whipple’s transformation. -/
private theorem tendsto_leftWhipple :
    Tendsto (fun N => ∑ k ∈ range (N + 1), fifthTerm k * (leftWeight N k : ℂ)) atTop
      (𝓝 (∑' k, fifthTerm k)) := by
  let f (N k : ℕ) : ℂ := if k ≤ N then fifthTerm k * (leftWeight N k : ℂ) else 0
  have h₁ (k : ℕ) : Tendsto (fun N => f N k) atTop (𝓝 (fifthTerm k)) := by
    have ht := ((continuous_ofReal.tendsto 1).comp (tendsto_leftWeight k)).const_mul (fifthTerm k)
    simp only [ofReal_one, mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [f, hN]
  have h₂ : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ ‖fifthTerm k‖ :=
    Eventually.of_forall fun N k => by
      by_cases hk : k ≤ N
      · simp only [f, ite_eq_left hk, norm_mul, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (leftWeight_mem_Icc hk).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (leftWeight_mem_Icc hk).2
      · simp [f, hk]
  refine (tendsto_tsum_of_dominated_convergence summable_norm_fifthTerm h₁ h₂).congr fun N => ?_
  rw [tsum_eq_sum (s := range (N + 1)) (fun k hk => by simp [f, show ¬k ≤ N by simpa using hk])]
  refine sum_congr rfl fun k hk => ?_
  simp [f, show k ≤ N by simpa using hk]

/-- Express the right weight using half ratios. -/
private theorem rightWeight_eq (N k : ℕ) (hk : k ≤ N) :
    pochhammer (-(N : ℂ)) k / pochhammer (1 / 2 - (N : ℂ)) k =
      (halfRatio (N - k) / halfRatio N : ℝ) := by
  have hR := pochhammer_reflect (1 / 2 + ((N - k : ℕ) : ℂ)) k
  rw [show (1 - (1 / 2 + ((N - k : ℕ) : ℂ)) - (k : ℂ)) = 1 / 2 - (N : ℂ) by
    rw [Nat.cast_sub hk]; ring] at hR
  have hP := pochhammer_add (1 / 2) (N - k) k
  rw [Nat.sub_add_cancel hk] at hP
  have hK : ((N - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h₁ : pochhammer (1 / 2 + ((N - k : ℕ) : ℂ)) k ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by
      simp only [add_re, div_ofNat_re, one_re, natCast_re]
      positivity) k
  have h₂ : pochhammer (1 / 2 : ℂ) (N - k) ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by norm_num) _
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hk, hR, ofReal_div, ofReal_halfRatio,
    ofReal_halfRatio, hP]
  field_simp [hK, hN, h₁, h₂]

/-- Lower half of the weighted sum on the right. -/
private def rightLow (N k : ℕ) : ℝ :=
  if 2 * k ≤ N then halfRatio k ^ 3 * (halfRatio (N - k) / halfRatio N) else 0

/-- Upper half of the weighted sum on the right. -/
private def rightHigh (N k : ℕ) : ℝ :=
  if N < 2 * k then halfRatio k ^ 3 * (halfRatio (N - k) / halfRatio N) else 0

/-- Limit of the contribution from the lower indices. -/
private theorem tendsto_sum_rightLow :
    Tendsto (fun N => ∑ k ∈ range (N + 1), rightLow N k) atTop
      (𝓝 (∑' k, halfRatio k ^ 3)) := by
  have h₁ (k : ℕ) : Tendsto (fun N => rightLow N k) atTop (𝓝 (halfRatio k ^ 3)) := by
    have ht := (tendsto_halfRatio_ratio k).const_mul (halfRatio k ^ 3)
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with N hN
    simp [rightLow, hN]
  have h₂ : ∀ᶠ N in atTop, ∀ k, ‖rightLow N k‖ ≤ 2 * halfRatio k ^ 3 := by
    filter_upwards [eventually_gt_atTop 0] with N hN k
    by_cases hk : 2 * k ≤ N
    · have hq := halfRatio_nonneg k
      have hm : 0 < N - k := by omega
      have hm' : (0 : ℝ) < (↑(N - k) : ℝ) := Nat.cast_pos.mpr hm
      have hNkm : (N : ℝ) ≤ 2 * (↑(N - k) : ℝ) := by exact_mod_cast (show N ≤ 2 * (N - k) by omega)
      have hr := (halfRatio_ratio_bounds hm (Nat.sub_le N k)).2.trans ((div_le_iff₀ hm').mpr hNkm)
      have hq' := halfRatio_nonneg (N - k)
      have hqN := halfRatio_pos N
      rw [rightLow, ite_eq_left hk, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm 2]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    · simp [rightLow, hk, show 0 ≤ 2 * halfRatio k ^ 3 by have := halfRatio_nonneg k; positivity]
  refine (tendsto_tsum_of_dominated_convergence
    (summable_halfRatio_cube.mul_left 2) h₁ h₂).congr fun N => ?_
  exact tsum_eq_sum fun k hk => by
    have hk' : N < k := by simpa using hk
    simp [rightLow, show ¬2 * k ≤ N by omega]

/-- Bounds for the contribution from the upper indices. -/
private theorem sum_rightHigh_bounds {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range (N + 1), rightHigh N k) ∈ Set.Icc 0 (2 / ((N : ℝ) * halfRatio N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqN := halfRatio_pos N
  constructor
  · apply sum_nonneg
    intro k _
    unfold rightHigh
    have hq := halfRatio_nonneg k
    have hq' := halfRatio_nonneg (N - k)
    split_ifs <;> positivity
  · conv_rhs => rw [← mul_one (2 / ((N : ℝ) * halfRatio N)), ← halfRatio_convolution N, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hq := halfRatio_nonneg k
    have hq' := halfRatio_nonneg (N - k)
    unfold rightHigh
    split_ifs with hk
    · have hk' : (N : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
        exact_mod_cast (show N ≤ 2 * (k + 1) by omega)
      have hb : halfRatio k ^ 2 ≤ 2 / (N : ℝ) := (halfRatio_sq_le k).trans
        ((div_le_div_iff₀ (by positivity) hN').mpr (by simpa only [one_mul] using hk'))
      calc
        _ = halfRatio k ^ 2 * (halfRatio k * halfRatio (N - k) / halfRatio N) := by ring
        _ ≤ (2 / (N : ℝ)) * (halfRatio k * halfRatio (N - k) / halfRatio N) := by gcongr
        _ = _ := by ring
    · positivity

/-- Limit of the right side of Whipple’s transformation. -/
private theorem tendsto_rightWhipple :
    Tendsto (fun N => ∑ k ∈ range (N + 1), halfRatio k ^ 3 *
      (halfRatio (N - k) / halfRatio N)) atTop (𝓝 (∑' k, halfRatio k ^ 3)) := by
  have hH : Tendsto (fun N => ∑ k ∈ range (N + 1), rightHigh N k) atTop (𝓝 0) := by
    refine squeeze_zero'
      ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => (sum_rightHigh_bounds hN).1)
      ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => (sum_rightHigh_bounds hN).2)
      (tendsto_nat_mul_halfRatio.const_div_atTop 2)
  have ht := tendsto_sum_rightLow.add hH
  rw [add_zero] at ht
  refine ht.congr fun N => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : 2 * k ≤ N <;> simp [rightLow, rightHigh, hk, Nat.not_lt.mpr, Nat.not_le.mp]

/-- A half integer differs from every nonpositive integer. -/
private theorem half_sub_nat_ne_neg_natCast (N j : ℕ) : (1 / 2 - (N : ℂ)) ≠ -(j : ℂ) := by
  intro h
  have hh := congrArg Complex.re h
  simp only [sub_re, div_ofNat_re, one_re, natCast_re, neg_re] at hh
  have hi : ((2 * N : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact (by omega : 2 * N ≠ 2 * j + 1) (Nat.cast_injective hi)

/-- Whipple’s transformation specialized at one half. -/
private theorem whipple_at_half (N : ℕ) :
    (∑ k ∈ range (N + 1), fifthTerm k * (leftWeight N k : ℂ)) =
      (((2 * (N : ℝ) + 1) * halfRatio N ^ 2 : ℝ) : ℂ) *
        (↑(∑ k ∈ range (N + 1), halfRatio k ^ 3 * (halfRatio (N - k) / halfRatio N)) : ℂ) := by
  have h₁ (k : ℕ) : pochhammer (1 : ℂ) k ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by norm_num) k
  have h₂ (k : ℕ) : pochhammer ((N : ℂ) + 3 / 2) k ≠ 0 := by
    apply pochhammer_ne_zero_of_re_pos _ k
    norm_num [add_re, natCast_re, div_ofNat_re]
    positivity
  have h₃ (k : ℕ) : pochhammer (1 / 2 - (N : ℂ)) k ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (half_sub_nat_ne_neg_natCast N) k
  have hL : ∀ k ≤ N, pochhammerProduct
      {1, 1, 1, 1, (N : ℂ) + 3 / 2} k ≠ 0 := by
    intro k _
    simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_ne_zero_iff]
    exact ⟨h₁ k, h₁ k, h₁ k, h₁ k, h₂ k⟩
  have hR : ∀ k ≤ N, pochhammerProduct {1, 1, 1 / 2 - (N : ℂ)} k ≠ 0 := by
    intro k _
    simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_ne_zero_iff]
    exact ⟨h₁ k, h₁ k, h₃ k⟩
  have he : (1 + 1 / 2 - 1 / 2 : ℂ) = 1 := by norm_num
  have he' : (3 / 2 - 1 / 2 : ℂ) = 1 := by norm_num
  have hg : (1 / 2 + 1 / 2 - 1 / 2 : ℂ) = 1 / 2 := by norm_num
  have hN : (1 + 1 / 2 + (N : ℂ)) = (N : ℂ) + 3 / 2 := by ring
  have h := sum_veryWellPoised_whipple N (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    (by simpa only [he, hN] using hL) (by simpa only [he, hg] using hR)
  simp only [he', hg, show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num,
    pochhammer_three_halves_eq, pochhammer_nat_one] at h
  convert h using 1
  · refine sum_congr rfl fun k _ => ?_
    have hset : ({1 / 2, 1 / 2, 1 / 2, 1 / 2, -(N : ℂ)} : Multiset ℂ) =
        -(N : ℂ) ::ₘ Multiset.replicate 4 (1 / 2) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, Multiset.replicate_succ,
        show (3 : ℕ) = 2 + 1 from rfl, Multiset.replicate_succ,
        show (2 : ℕ) = 1 + 1 from rfl, Multiset.replicate_succ, Multiset.replicate_one]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    rw [hset, VeryWellPoised.coefficient_cons, VeryWellPoised.coefficient_replicate _ (by norm_num),
      show (1 + 1 / 2 - -(N : ℂ)) = (N : ℂ) + 3 / 2 by ring, ← leftWeight_eq, fifthTerm]
    ring
  · congr 1
    · simp only [ofReal_mul, ofReal_add, ofReal_one, ofReal_pow, ofReal_ofNat, ofReal_natCast,
        ofReal_halfRatio, div_pow]
      ring
    · rw [Complex.ofReal_sum, generalizedHypergeometricTruncated]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ N := by simpa using hk
      simp only [ofReal_mul, ofReal_pow, ofReal_halfRatio k, div_pow, one_pow, mul_one]
      rw [← rightWeight_eq N k hk']
      simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
        pochhammer_nat_one]
      ring

/-- Evaluate the alternating fifth power series. -/
private theorem half_fifth_value :
    (2 / (π : ℂ)) * generalizedHypergeometric upper lower 1 = 2 / Gamma (3 / 4) ^ 4 := by
  have h := WhippleSummation.generalizedHypergeometric_dixon
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2)
    (by norm_num [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re])
    (Complex.ne_neg_natCast_of_re_pos (by norm_num [Complex.add_re, Complex.div_ofNat_re]))
    (Complex.ne_neg_natCast_of_re_pos (by
      norm_num [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re]))
    (Complex.ne_neg_natCast_of_re_pos (by
      norm_num [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re]))
  simp only [show (1 + 1 / 2 / 2 : ℂ) = 5 / 4 by norm_num,
    show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num,
    show (3 / 2 - 1 / 2 : ℂ) = 1 by norm_num,
    show (5 / 4 - 1 / 2 : ℂ) = 3 / 4 by norm_num,
    show (3 / 4 - 1 / 2 : ℂ) = 1 / 4 by norm_num,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, Gamma_one, mul_one] at h
  have hA : Gamma (5 / 4 : ℂ) = (1 / 4 : ℂ) * Gamma (1 / 4 : ℂ) := by
    rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  have hB : Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Gamma (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  have hr : (((√π : ℝ) : ℂ)) ^ 2 = (π : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hd := Gamma_mul_Gamma_add_half (1 / 4 : ℂ)
  rw [show (1 / 4 + 1 / 2 : ℂ) = 3 / 4 by norm_num,
    show (2 * (1 / 4) : ℂ) = 1 / 2 by norm_num,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, Gamma_half] at hd
  have hpow : ((2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = 2 := by
    rw [pow_two, ← cpow_add _ _ (by norm_num), show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num, cpow_one]
  have hdup : Gamma (1 / 4 : ℂ) ^ 2 * Gamma (3 / 4 : ℂ) ^ 2 = 2 * (π : ℂ) ^ 2 := by
    rw [← mul_pow, hd, mul_pow, mul_pow, hr, hpow]
    ring
  have hG : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  change _ * generalizedHypergeometric {1 / 2, 1 / 2, 1 / 2} {1, 1} 1 = _
  rw [h, hA, hB, Gamma_half]
  calc
    _ = Gamma (1 / 4 : ℂ) ^ 2 / ((π : ℂ) ^ 2 * Gamma (3 / 4 : ℂ) ^ 2) := by
      rw [← hr]
      field_simp [hG, hs]
      ring
    _ = _ := by
      field_simp [hG, hπ]
      linear_combination hdup

/-- Ramanujan's absolutely convergent fifth-power series. -/
theorem evaluation_fifth :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (4 * n + 1) * pochhammer (1 / 2) n ^ 5 /
      (n.factorial : ℂ) ^ 5) (2 / Gamma (3 / 4) ^ 4) := by
  have hA := (Complex.continuous_ofReal.tendsto (2 / π)).comp tendsto_whipplePrefactor
  have hB := ((Complex.continuous_ofReal.tendsto (∑' k, halfRatio k ^ 3)).comp tendsto_rightWhipple)
  have hS : ((∑' k, halfRatio k ^ 3 : ℝ) : ℂ) = generalizedHypergeometric upper lower 1 := by
    rw [Complex.ofReal_tsum]
    simpa only [ofReal_pow] using hasSum_halfRatio_cube.tsum_eq
  simp only [ofReal_div, ofReal_ofNat] at hA
  simp only [hS] at hB
  have h := (hA.mul hB).congr (fun N => (whipple_at_half N).symm)
  rw [half_fifth_value] at h
  have he := tendsto_nhds_unique tendsto_leftWhipple h
  change HasSum fifthTerm _
  rw [← he]
  exact summable_norm_fifthTerm.of_norm.hasSum

end DLMF.Hypergeometric.RamanujanHalf
