/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.IncompleteGamma.UniformCoefficients
import DLMF.Statistical.IncompleteGamma
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.Asymptotics.UniformDiagonal
import DLMF.Gamma.Asymptotics.ScaledGammaSeries
import DLMF.Gamma.ComplexBinet
import DLMF.Gamma.Asymptotics.SectorStirling
import DLMF.Core.SectorLimits
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Negative-argument incomplete Gamma function at its central point

The Gamma reflection and shift identities relate the scaled Tricomi incomplete Gamma
function at `x = a` to the negative diagonal expansion DLMF 8.12.16. Differentiating
the same logarithmic-plane representation gives its exact derivative for nearby positive
`x`, as used in DLMF 8.11.11.
-/

public noncomputable section

open Asymptotics Complex DLMF.Core Filter Set
open scoped Real Topology

namespace DLMF.Confluent

open DLMF.Statistical

namespace IncompleteGammaCentral

/-- The factor on the negative-argument side of DLMF 8.11.11. -/
@[expose]
def negativeCentralScaled (a x : ℝ) : ℂ :=
  (x : ℂ) ^ (1 - (a : ℂ)) * tricomiIncompleteGamma (1 - (a : ℂ)) (-(x : ℂ))

/-- The elementary sine prefactor in the reflected incomplete Gamma expansion. -/
@[expose]
def negativeCentralSine (a : ℝ) : ℂ := (Real.sin (π * a) : ℂ) / π

/-- Adding πi to the logarithm reverses the sign after exponentiation. -/
private theorem exp_log_add_pi_mul_I {x : ℝ} (hx : 0 < x) :
    exp ((Real.log x : ℂ) + π * I) = -(x : ℂ) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I, ← ofReal_exp, Real.exp_log hx, mul_neg_one]

/-- Reflection rewrites reciprocal Gamma at one minus the argument. -/
private theorem inverse_Gamma_one_sub {a : ℝ} (ha : 0 < a)
    (hα : ∀ n : ℕ, (1 : ℂ) - a ≠ -(n : ℂ)) :
    (Gamma (1 - (a : ℂ)))⁻¹ = negativeCentralSine a * Gamma a := by
  have hG : Gamma (a : ℂ) ≠ 0 := by
    rw [Gamma_ofReal, ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos ha).ne'
  have hG' := Gamma_ne_zero hα
  have hr := Complex.Gamma_mul_Gamma_one_sub (a : ℂ)
  have hs : Complex.sin ((π : ℂ) * a) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hr
    exact mul_ne_zero hG hG' hr
  have hsine : Complex.sin ((π : ℂ) * a) = (Real.sin (π * a) : ℂ) := by
    rw [ofReal_sin, ofReal_mul]
  unfold negativeCentralSine
  rw [← hsine]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr' := (eq_div_iff hs).mp hr
  field_simp [hG', hπ]
  rw [mul_comm (a : ℂ) (π : ℂ)]
  linear_combination -hr'

/-- Reflection separates the exponential term in the negative central scaling. -/
private theorem negativeCentralScaled_eq_reflected {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    negativeCentralScaled a x = -exp (π * I * a) +
      (negativeCentralSine a * Gamma a) * exp (π * I * a) *
        upperIncompleteGammaOnLog (1 - (a : ℂ)) ((Real.log x : ℂ) + π * I) := by
  let α : ℂ := 1 - (a : ℂ)
  let w : ℂ := (Real.log x : ℂ) + π * I
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  by_cases hα : ∀ n : ℕ, α ≠ -(n : ℂ)
  · have hG := Gamma_ne_zero hα
    have hexp : exp (α * w) = -exp (-(π * I * a)) * (x : ℂ) ^ α := by
      unfold α w
      rw [Complex.cpow_def_of_ne_zero hx₀, ← Complex.ofReal_log hx.le]
      rw [show (1 - (a : ℂ)) * ((Real.log x : ℂ) + π * I) =
          π * I + (-(π * I * a) + (Real.log x : ℂ) * (1 - a)) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add]
      ring
    have hf := upperIncompleteGammaOnLog_eq_Gamma_sub hα w
    rw [lowerIncompleteGammaOnLog_def, exp_log_add_pi_mul_I hx, hexp] at hf
    have hr := inverse_Gamma_one_sub ha hα
    rw [← hr]
    change (x : ℂ)^α * tricomiIncompleteGamma α (-x) =
      -exp (π * I * a) + (Gamma α)⁻¹ * exp (π * I * a) * upperIncompleteGammaOnLog α w
    rw [hf]
    have he : exp (π * I * a) * exp (-(π * I * a)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, exp_zero]
    calc
      _ = -exp (π * I * a) +
          exp (π * I * a) * ((Gamma α)⁻¹ * Gamma α) +
          ((Gamma α)⁻¹ * Gamma α) *
            (exp (π * I * a) * exp (-(π * I * a))) *
              ((x : ℂ) ^ α * tricomiIncompleteGamma α (-x)) := by
        rw [inv_mul_cancel₀ hG, he]
        ring
      _ = _ := by ring
  · push Not at hα
    obtain ⟨n, hn⟩ := hα
    have ha' : a = ((n + 1 : ℕ) : ℝ) := by
      have hh := congrArg Complex.re hn
      simp only [α, Complex.sub_re, one_re, ofReal_re, neg_re, natCast_re] at hh
      push_cast
      linarith
    have hs : negativeCentralSine a = 0 := by
      rw [negativeCentralSine, ha', mul_comm π, Real.sin_nat_mul_pi, ofReal_zero, zero_div]
    have he : exp (π * I * a) = (-1 : ℂ) ^ (n + 1) := by
      rw [ha', ofReal_natCast, mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hh : (x : ℂ) ^ (-(n : ℂ)) * (-x : ℂ) ^ n = (-1 : ℂ) ^ n := by
      rw [Complex.cpow_neg, Complex.cpow_natCast, show (-x : ℂ) = -1 * (x : ℂ) by ring,
        mul_pow, ← mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hx₀), mul_one]
    rw [negativeCentralScaled, show (1 - (a : ℂ)) = α from rfl, hn,
      tricomiIncompleteGamma_neg_nat, hh, hs, zero_mul, zero_mul, zero_mul, add_zero, he, pow_succ]
    ring

/-- Derivative of the scaled negative-argument Tricomi function on the positive ray. -/
theorem hasDerivAt_negativeCentralScaled {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (negativeCentralScaled a)
      (negativeCentralSine a * Gamma a * exp (x - (a : ℂ) * Real.log x)) x := by
  let α : ℂ := 1 - (a : ℂ)
  let W : ℂ := (Real.log x : ℂ) + π * I
  let C := (negativeCentralSine a * Gamma a) * exp (π * I * a)
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hl := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.add_const (π * I)
  have hW : (fun z : ℂ => log z + π * I) (x : ℂ) = W := by
    dsimp [W]
    rw [← ofReal_log hx.le]
  have hu : HasDerivAt (upperIncompleteGammaOnLog α) (-exp (α * W - exp W))
      ((fun z : ℂ => log z + π * I) (x : ℂ)) := by
    rw [hW]
    exact hasDerivAt_upperIncompleteGammaOnLog α W
  have h := ((hu.comp (x : ℂ) hl).const_mul C).const_add (-exp (π * I * a))
  have he : exp (π * I * a) * exp (α * W - exp W) =
      -exp ((1 - (a : ℂ)) * Real.log x + x) := by
    rw [← Complex.exp_add, show exp W = -(x : ℂ) from exp_log_add_pi_mul_I hx]
    rw [show π * I * a + (α * W - -(x : ℂ)) =
        π * I + ((1 - (a : ℂ)) * Real.log x + x) by unfold α W; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hn : (x : ℂ)⁻¹ = exp (-(Real.log x : ℂ)) := by
    rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log hx]
  have hd : C * (-exp (α * W - exp W) * (x : ℂ)⁻¹) =
      negativeCentralSine a * Gamma a * exp (x - (a : ℂ) * Real.log x) := by
    unfold C
    rw [show (negativeCentralSine a * Gamma a * exp (π * I * a)) *
        (-exp (α * W - exp W) * (x : ℂ)⁻¹) =
        -(negativeCentralSine a * Gamma a) *
          ((exp (π * I * a) * exp (α * W - exp W)) * (x : ℂ)⁻¹) by ring,
      he, hn]
    rw [show -(negativeCentralSine a * Gamma a) *
        (-exp ((1 - (a : ℂ)) * Real.log x + x) * exp (-(Real.log x : ℂ))) =
        (negativeCentralSine a * Gamma a) *
          (exp ((1 - (a : ℂ)) * Real.log x + x) * exp (-(Real.log x : ℂ))) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  refine ((h.congr_deriv hd).comp_ofReal).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [negativeCentralScaled_eq_reflected ha hy]
  simp only [C, α, Function.comp_apply, ← Complex.ofReal_log hy.le]

/-- The scaled Gamma function has an inverse-linear first remainder on the positive axis. -/
theorem isBigO_gammaScaled_sub_one :
    (fun a : ℝ => gammaScaled a - 1) =O[atTop] (fun a : ℝ => (a : ℂ)⁻¹) := by
  have h := DLMF.Gamma.hasAsymptoticPowerSeries_scaledGamma_ofReal.isBigO 1
  simp only [Finset.sum_range_one, pow_zero, pow_one, one_smul,
    PowerSeries.coeff_mk, ← DLMF.Gamma.gammaStirlingCoeff_eq_stirlingG,
    IncompleteGammaUniform.gammaStirlingCoeff_zero] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [DLMF.Gamma.scaledGamma_ofReal_eq_exp_binetIntegral ha,
    IncompleteGammaUniform.gammaScaled_ofReal ha, ofReal_exp]

/-- A positive square root equals the exponential of half the logarithm. -/
private theorem sqrt_as_exp_half_log {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a : ℂ) = exp ((Real.log a : ℂ) / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, ofReal_exp]
  congr 1
  push_cast
  ring

/-- The density factor in central coordinates separates into the scaled Gamma function, an
elementary prefactor and the exponential of the real logarithmic phase. -/
theorem Gamma_mul_exp_negativeCentral {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Gamma a * exp (x - (a : ℂ) * Real.log x) =
      (Real.sqrt (2 * π) : ℂ) / Real.sqrt a * gammaScaled a *
        exp (x - a - (a : ℂ) * (Real.log x - Real.log a)) := by
  let S : ℂ := Real.sqrt (2 * π)
  let E : ℂ := (a - 1 / 2) * Real.log a - a
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hs : (2 * π : ℂ) ^ (1 / 2 : ℂ) = S := by
    unfold S
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hΓ : Gamma a = gammaScaled a * (S * exp E) := by
    rw [gammaScaled, hs, ← Complex.ofReal_log ha.le]
    change Gamma a = Gamma a / (S * exp E) * (S * exp E)
    rw [div_mul_cancel₀ _ (mul_ne_zero hS (exp_ne_zero _))]
  rw [hΓ, sqrt_as_exp_half_log ha, div_eq_mul_inv, ← Complex.exp_neg]
  calc
    _ = gammaScaled a * S *
        exp (E + (x - (a : ℂ) * Real.log x)) := by rw [Complex.exp_add]; ring
    _ = S * gammaScaled a *
        exp (-((Real.log a : ℂ) / 2) + (x - a - (a : ℂ) * (Real.log x - Real.log a))) := by
      congr 1
      · ring
      · congr 1
        unfold E
        ring
    _ = _ := by rw [Complex.exp_add]; unfold S; ring


/-- The normalized upper incomplete Gamma value on the negative diagonal. -/
private def negativeDiagonalQ (a : ℝ) : ℂ :=
  -exp (π * I * a) * Gamma ((a : ℂ) + 1) / (2 * π * I) *
    upperIncompleteGammaOnLog (-a) ((Real.log a : ℂ) + π * I) - 1 / 2

/-- The negative central scaling specializes to the normalized diagonal value. -/
private theorem negativeCentralScaled_diagonal_eq {a : ℝ} (ha : 0 < a) :
    negativeCentralScaled a a + (Real.cos (π * a) : ℂ) =
      2 * I * (Real.sin (π * a) : ℂ) * negativeDiagonalQ a +
        negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a * gammaScaled a := by
  let W : ℂ := (Real.log a : ℂ) + π * I
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hW : exp W = -(a : ℂ) := exp_log_add_pi_mul_I ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hEuler : exp (π * I * a) = (Real.cos (π * a) : ℂ) +
      (Real.sin (π * a) : ℂ) * I := by
    rw [show π * I * (a : ℂ) = ((π * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_sin, ← ofReal_cos]
  have hshift := upperIncompleteGammaOnLog_add_one (-(a : ℂ)) W
  rw [neg_add_eq_sub, hW] at hshift
  have hprod :
      exp (π * I * a) * exp (-(a : ℂ) * W - -(a : ℂ)) =
        exp (a - (a : ℂ) * Real.log a) := by
    rw [← Complex.exp_add]
    congr 1
    unfold W
    ring
  have hdens := Gamma_mul_exp_negativeCentral ha a
  rw [sub_self, sub_self, mul_zero, sub_zero, exp_zero, mul_one] at hdens
  have hQ : exp (π * I * a) * Gamma a * (-(a : ℂ)) *
      upperIncompleteGammaOnLog (-a) W = (2 * π * I) * (negativeDiagonalQ a + 1 / 2) := by
    unfold negativeDiagonalQ
    rw [sub_add_cancel, Complex.Gamma_add_one _ ha₀]
    change _ = (2 * π * I) *
      ((-exp (π * I * a) * ((a : ℂ) * Gamma a)) / (2 * π * I) *
        upperIncompleteGammaOnLog (-a) W)
    field_simp [hπ, I_ne_zero]
  rw [negativeCentralScaled_eq_reflected ha ha]
  change -exp (π * I * a) + negativeCentralSine a * Gamma a * exp (π * I * a) *
      upperIncompleteGammaOnLog (1 - (a : ℂ)) W + (Real.cos (π * a) : ℂ) = _
  rw [hshift]
  calc
    _ = -exp (π * I * a) + (Real.cos (π * a) : ℂ) +
        negativeCentralSine a *
          (exp (π * I * a) * Gamma a * (-(a : ℂ)) * upperIncompleteGammaOnLog (-a) W) +
        negativeCentralSine a *
          (Gamma a * (exp (π * I * a) * exp (-(a : ℂ) * W - -(a : ℂ)))) := by ring
    _ = _ := by
      rw [hQ, hprod, hdens, hEuler, negativeCentralSine]
      field_simp [hπ]
      ring

/-- Real logarithms tend to infinity inside a positive logarithmic sector. -/
private theorem tendsto_ofReal_log_logSector :
    Tendsto (fun a : ℝ => (Real.log a : ℂ)) atTop (logSector (π - π / 2)) := by
  refine tendsto_logSector_iff.mpr ⟨?_, ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    simp only [ofReal_re, Real.exp_log ha, id_eq]
  · exact Eventually.of_forall fun a => by
      simp only [ofReal_im, abs_zero]
      linarith [Real.pi_pos]

/-- The negative diagonal approximation has a controlled asymptotic error. -/
private theorem isBigO_negativeDiagonalQ_sub :
    (fun a : ℝ => negativeDiagonalQ a - I / (3 * Real.sqrt (2 * π) * Real.sqrt a)) =O[atTop]
      (fun a : ℝ => (a : ℂ)⁻¹) := by
  have h := (regularizedIncompleteGammaQ_negative_diagonal_asymptotic
    (δ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).isBigO 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one, smul_eq_mul,
    Nat.cast_one, ofReal_one, one_mul] at h
  have hc : gammaUniformC 0 0 = -1 / 3 := by norm_num [gammaUniformC]
  rw [hc] at h
  have h' := h.comp_tendsto tendsto_ofReal_log_logSector
  refine (h'.congr' ?_ EventuallyEq.rfl).trans (IsBigO.of_bound
    ((Real.sqrt (2 * π))⁻¹) ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hexp : exp ((Real.log a : ℂ)) = a := by
      rw [← ofReal_exp, Real.exp_log ha]
    have hS : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    dsimp only [Function.comp_apply]
    rw [hexp, sqrt_as_exp_half_log ha,
      show -(1 / 2 : ℂ) * (Real.log a : ℂ) = -((Real.log a : ℂ) / 2) by ring,
      Complex.exp_neg]
    unfold negativeDiagonalQ
    field_simp [hS, exp_ne_zero]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
    have hS : 0 < Real.sqrt (2 * π) := by positivity
    have he : -((1 : ℂ) + 1 / 2) * (Real.log a : ℂ) =
        -(Real.log a : ℂ) + -((Real.log a : ℂ) / 2) := by ring
    dsimp only [Function.comp_apply]
    rw [he, Complex.exp_add, Complex.exp_neg (Real.log a : ℂ), ← ofReal_exp,
      Real.exp_log hapos]
    simp only [norm_div, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hS,
      Complex.norm_exp, ← neg_div, div_ofNat_re, neg_re, ofReal_re]
    have hc : Real.exp (-Real.log a / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ ≤ |a|⁻¹ * 1 / Real.sqrt (2 * π) := by gcongr
      _ = _ := by ring

/-- DLMF 8.11.11 at the central point, derived from the negative diagonal expansion DLMF 8.12.16. -/
theorem isBigO_negativeCentralScaled_diagonal :
    (fun a : ℝ => negativeCentralScaled a a + (Real.cos (π * a) : ℂ) -
        negativeCentralSine a * ((2 / 3 * Real.sqrt (2 * π / a) : ℝ) : ℂ)) =O[atTop]
      (fun a : ℝ => (a : ℂ)⁻¹) := by
  obtain ⟨C₁, -, h₁⟩ := isBigO_negativeDiagonalQ_sub.exists_pos
  obtain ⟨C₂, -, h₂⟩ := isBigO_gammaScaled_sub_one.exists_pos
  refine IsBigO.of_bound (2 * C₁ + Real.sqrt (2 * π) / π * C₂) ?_
  filter_upwards [h₁.bound, h₂.bound, eventually_ge_atTop (1 : ℝ)] with a h₁a h₂a ha
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hS : 0 < Real.sqrt (2 * π) := by positivity
  have hA : 0 < Real.sqrt a := by positivity
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : 2 * I * (Real.sin (π * a) : ℂ) *
        (I / (3 * Real.sqrt (2 * π) * Real.sqrt a)) +
        negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a =
      negativeCentralSine a * ((2 / 3 * Real.sqrt (2 * π / a) : ℝ) : ℂ) := by
    have hSS : (Real.sqrt (2 * π) : ℂ)^2 = 2 * π := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * π)
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * π), negativeCentralSine]
    push_cast
    field_simp [hπ, ofReal_ne_zero.mpr hS.ne', ofReal_ne_zero.mpr hA.ne']
    rw [I_sq, hSS]
    ring
  have h₃ : ‖2 * I * (Real.sin (π * a) : ℂ)‖ ≤ 2 := by
    simp only [norm_mul, norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  have h₄ : ‖negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a‖ ≤
      Real.sqrt (2 * π) / π := by
    have hA1 : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha
    simp only [negativeCentralSine, norm_div, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hS, abs_of_pos hA]
    have hb : |Real.sin (π * a)| / π ≤ 1 / π := by gcongr; exact Real.abs_sin_le_one _
    calc
      _ ≤ (1 / π * Real.sqrt (2 * π)) / 1 := by gcongr
      _ = _ := by ring
  rw [negativeCentralScaled_diagonal_eq hapos, ← hf]
  have he :
      2 * I * (Real.sin (π * a) : ℂ) * negativeDiagonalQ a +
          negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a * gammaScaled a -
        (2 * I * (Real.sin (π * a) : ℂ) *
          (I / (3 * Real.sqrt (2 * π) * Real.sqrt a)) +
          negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a) =
      2 * I * (Real.sin (π * a) : ℂ) *
          (negativeDiagonalQ a - I / (3 * Real.sqrt (2 * π) * Real.sqrt a)) +
        negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a *
          (gammaScaled a - 1) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (2 * I * (Real.sin (π * a) : ℂ)),
    norm_mul (negativeCentralSine a * (Real.sqrt (2 * π) : ℂ) / Real.sqrt a)]
  calc
    _ ≤ 2 * (C₁ * ‖(a : ℂ)⁻¹‖) + (Real.sqrt (2 * π) / π) * (C₂ * ‖(a : ℂ)⁻¹‖) := by
      gcongr
    _ = _ := by ring

end IncompleteGammaCentral
end DLMF.Confluent
