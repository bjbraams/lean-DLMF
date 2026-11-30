/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Debye
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMF.Bessel.Asymptotics.RightHalfPlane
import DLMFMathlib.Analysis.SpecificLimits.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import DLMF.Bessel.Basic.AnalyticFamilies
import Mathlib.Analysis.Complex.SqrtDeriv
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Debye errors on the logarithmic cover

The lifted phase has the actual logarithm coordinate as its linear term.
The `I` remainder includes its finite-truncation origin normalization, whose
infinity multiplier can vanish at small orders. The cleared identity is retained
at those exceptional values. Source: Olver, *Asymptotics and Special Functions*,
Chapter 10, (7.12)–(7.17) and §8, pp. 376–382.

The endpoint normalizations use the proved ordinary right-half-plane Bessel equivalents.
Positive real scalar factors in principal powers use `TauCeti.ofReal_mul_cpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex`.
-/

public noncomputable section

open Complex Set Filter Finset Asymptotics
open scoped Real Topology ComplexOrder

namespace DLMF.Bessel.Debye

/-- The logarithmic lift of the plane cut along the two outer imaginary rays.
The turning points themselves are excluded. Olver, Chapter 10, §8, pp. 378–382. -/
@[expose]
def liftDomain : Set ℂ := {w | 1 + exp (2 * w) ∈ slitPlane}

/-- The lifted domain retains the principal square root of `1+z^2`. -/
theorem mem_liftDomain_iff (w : ℂ) : w ∈ liftDomain ↔ 1 + exp (2 * w) ∈ slitPlane :=
  Iff.rfl

/-- The Debye phase on the logarithmic cover, continued from positive arguments.
Olver, Chapter 10, (7.07), p. 375, and §8. -/
@[expose]
def phaseOnLog (w : ℂ) : ℂ :=
  sqrt (1 + exp (2 * w)) + w - log (1 + sqrt (1 + exp (2 * w)))

/-- The defining lifted phase. -/
theorem phaseOnLog_def (w : ℂ) : phaseOnLog w =
    sqrt (1 + exp (2 * w)) + w - log (1 + sqrt (1 + exp (2 * w))) := rfl

/-- The exact normalized origin value, equal to the reciprocal scaled Gamma
factor for positive real order. Olver, Chapter 10, §7.4, p. 377. -/
@[expose]
def originFactor (ν : ℂ) : ℂ :=
  (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * exp (ν * (log ν - 1)) / Gamma (ν + 1)

/-- The defining Gamma normalization at the origin. -/
theorem originFactor_def (ν : ℂ) : originFactor ν =
    (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * exp (ν * (log ν - 1)) / Gamma (ν + 1) := rfl

/-- The finite Debye coefficient sum, alternating for `K`.
Olver, Chapter 10, (7.12)–(7.13), p. 377. -/
@[expose]
def coefficientSum (k : Fin 2) (ν : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  ∑ s ∈ range n, (if k = 0 then 1 else (-1 : ℂ) ^ s) * coefficientU s t / ν ^ s

/-- The defining finite Debye coefficient sum. -/
theorem coefficientSum_def (k : Fin 2) (ν : ℂ) (n : ℕ) (t : ℂ) :
    coefficientSum k ν n t =
      ∑ s ∈ range n, (if k = 0 then 1 else (-1 : ℂ) ^ s) * coefficientU s t / ν ^ s := rfl

/-- The normalized lifted `I` or `K`, with its dominant exponential removed.
Olver, Chapter 10, (7.16)–(7.17), p. 377. -/
@[expose]
def normalizedFunction (k : Fin 2) (ν w : ℂ) : ℂ :=
  let q := (1 + exp (2 * w)) ^ (1 / 4 : ℂ)
  if k = 0 then
    (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * q * exp (-ν * phaseOnLog w) *
      besselIOnLog ν (log ν + w)
  else
    (2 * ν / Real.pi) ^ (1 / 2 : ℂ) * q * exp (ν * phaseOnLog w) *
      besselKOnLog ν (log ν + w)

/-- The defining lifted normalized Bessel functions. -/
theorem normalizedFunction_def (k : Fin 2) (ν w : ℂ) : normalizedFunction k ν w =
    let q := (1 + exp (2 * w)) ^ (1 / 4 : ℂ)
    if k = 0 then
      (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * q * exp (-ν * phaseOnLog w) *
        besselIOnLog ν (log ν + w)
    else
      (2 * ν / Real.pi) ^ (1 / 2 : ℂ) * q * exp (ν * phaseOnLog w) *
        besselKOnLog ν (log ν + w) := rfl

/-- The actual finite-truncation remainder; `I` retains its origin multiplier.
Olver, Chapter 10, (7.14)–(7.17), p. 377. -/
@[expose]
def remainder (k : Fin 2) (ν : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (if k = 0 then coefficientSum 0 ν n 1 / originFactor ν else 1) *
      normalizedFunction k ν w -
    coefficientSum k ν n ((sqrt (1 + exp (2 * w)))⁻¹)

/-- The defining actual Debye remainder, including the finite origin factor. -/
theorem remainder_def (k : Fin 2) (ν : ℂ) (n : ℕ) (w : ℂ) : remainder k ν n w =
    (if k = 0 then coefficientSum 0 ν n 1 / originFactor ν else 1) *
        normalizedFunction k ν w -
      coefficientSum k ν n ((sqrt (1 + exp (2 * w)))⁻¹) := rfl

/-- The exact cleared `I` normalization is valid even when the finite origin
sum vanishes. Division by that sum requires its explicit nonvanishing.
Olver, Chapter 10, (7.16), p. 377. -/
theorem normalizedFunction_I_cleared (ν w : ℂ) (n : ℕ) (hν : originFactor ν ≠ 0) :
    coefficientSum 0 ν n 1 * normalizedFunction 0 ν w =
      originFactor ν * (coefficientSum 0 ν n ((sqrt (1 + exp (2 * w)))⁻¹) +
        remainder 0 ν n w) := by
  rw [remainder_def, ite_eq_left rfl]
  field_simp [hν]
  ring

/-- The exact origin normalization is nonzero when the order has positive real part. -/
theorem originFactor_ne_zero {ν : ℂ} (hν : 0 < ν.re) : originFactor ν ≠ 0 := by
  have hν0 : ν ≠ 0 := by intro h; simp [h] at hν
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [originFactor_def]
  exact div_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hν0))) (exp_ne_zero _))
      (Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith [hν]))

/-- Subtracting the logarithmic coordinate from the lifted Debye phase gives the
constant `1 - log 2` at the origin. -/
theorem tendsto_phaseOnLog_sub_id_atBot : Tendsto (fun t : ℝ => phaseOnLog t - t) atBot
    (𝓝 (1 - log 2 : ℂ)) := by
  have he : Tendsto (fun t : ℝ => exp (2 * (t : ℂ))) atBot (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => exp (t : ℂ)) atBot (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, ofReal_exp, ofReal_zero] using
        (continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    simpa only [← exp_nat_mul, Nat.cast_ofNat, zero_pow (by norm_num : 2 ≠ 0)] using h.pow 2
  have hq : Tendsto (fun t : ℝ => sqrt (1 + exp (2 * (t : ℂ)))) atBot (𝓝 1) := by
    have h := (differentiableAt_sqrt (z := 1) (by simp)).continuousAt.tendsto.comp
      (by simpa only [add_zero] using he.const_add 1)
    simpa only [add_zero, sqrt_one, Function.comp_def] using h
  have harg : Tendsto (fun t : ℝ => 1 + sqrt (1 + exp (2 * (t : ℂ)))) atBot
      (𝓝 (2 : ℂ)) := by simpa only [one_add_one_eq_two] using hq.const_add 1
  have hl := (continuousAt_clog (x := 2) (by simp)).tendsto.comp harg
  have hlim := hq.sub hl
  apply hlim.congr
  intro t
  dsimp only [phaseOnLog, Function.comp_def]
  ring

/-- The normalized lifted first-kind function has its exact Gamma origin value for every
complex order, including zero and all nonpositive integer Gamma parameters. -/
theorem tendsto_normalizedFunction_I_atBot (ν : ℂ) : Tendsto (fun t : ℝ => normalizedFunction 0 ν t)
    atBot (𝓝 (originFactor ν)) := by
  by_cases hν0 : ν = 0
  · subst ν
    norm_num [normalizedFunction, originFactor]
  have he : Tendsto (fun t : ℝ => exp (2 * (t : ℂ))) atBot (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => exp (t : ℂ)) atBot (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, ofReal_exp, ofReal_zero] using
        (continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    simpa only [← exp_nat_mul, Nat.cast_ofNat, zero_pow (by norm_num : 2 ≠ 0)] using h.pow 2
  have harg : Tendsto (fun t : ℝ => 1 + exp (2 * (t : ℂ))) atBot (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using he.const_add 1
  have hq : Tendsto (fun t : ℝ => (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ)) atBot
      (𝓝 (1 : ℂ)) := by
    simpa only [one_cpow, Function.comp_def] using
      (continuousAt_cpow_const (b := (1 / 4 : ℂ)) (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp harg
  have hp := ((tendsto_phaseOnLog_sub_id_atBot.const_sub (log ν - Real.log 2)).const_mul ν)
  have hExp := Complex.continuous_exp.continuousAt.tendsto.comp hp
  have harg0 : Tendsto (fun t : ℝ => ν ^ 2 * exp (2 * (t : ℂ)) / 4) atBot (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (he.const_mul (ν ^ 2)).div_const 4
  have hF := (analyticAt_regularized0F1 (ν + 1) 0).continuousAt.tendsto.comp harg0
  have hlog2 : log (2 : ℂ) = (Real.log 2 : ℂ) := (ofReal_log two_pos.le).symm
  simp only [regularizedHGFun_zero, regularizedHGFunCoeff_empty,
    Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, add_zero, one_mul, one_div] at hF
  have hlim := (((tendsto_const_nhds
    (x := (2 * Real.pi * ν) ^ (1 / 2 : ℂ))).mul hq).mul hExp).mul hF
  have hvalue : (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * 1 *
      exp (ν * ((log ν - Real.log 2) - (1 - log 2))) * (Gamma (ν + 1))⁻¹ = originFactor ν := by
    rw [hlog2, originFactor_def, mul_one,
      show log ν - (Real.log 2 : ℂ) - (1 - Real.log 2) = log ν - 1 by ring]
    simp only [div_eq_mul_inv]
  rw [hvalue] at hlim
  apply hlim.congr
  intro t
  dsimp only [Function.comp_def]
  rw [normalizedFunction_def, besselIOnLog_def]
  simp only [ite_true]
  have hpow : (exp (log ν + (t : ℂ))) ^ 2 = ν ^ 2 * exp (2 * (t : ℂ)) := by
    rw [exp_add, exp_log hν0, mul_pow]
    congr 1
    simpa only [Nat.cast_ofNat] using (exp_nat_mul (t : ℂ) 2).symm
  rw [hpow]
  have hepoint : exp (-ν * phaseOnLog t) * exp (ν * (log ν + t - Real.log 2)) =
      exp (ν * (log ν - Real.log 2 - (phaseOnLog t - t))) := by
    rw [← exp_add]
    congr 1
    ring
  symm
  calc
    _ = (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) *
        (exp (-ν * phaseOnLog t) * exp (ν * (log ν + t - Real.log 2))) *
        regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (ν ^ 2 * exp (2 * (t : ℂ)) / 4) := by ring
    _ = _ := by rw [hepoint]
/-- The lifted Debye phase differs from its dominant real exponential by a vanishing term. -/
theorem tendsto_phaseOnLog_sub_exp_atTop :
    Tendsto (fun t : ℝ => phaseOnLog t - exp (t : ℂ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.sqrt (1 + x ^ 2) + Real.log x -
      Real.log (1 + Real.sqrt (1 + x ^ 2)) - x) atTop (𝓝 0) := by
    have hr := Real.tendsto_sqrt_add_sq_div_atTop 1
    have hr1 : Tendsto (fun x : ℝ => (1 + Real.sqrt (1 + x ^ 2)) / x) atTop
        (𝓝 1) := by
      have h := tendsto_inv_atTop_zero.add hr
      norm_num only [zero_add] at h
      exact h.congr (fun x => by simp only [one_div, add_div])
    have hl : Tendsto (fun x : ℝ => Real.log ((1 + Real.sqrt (1 + x ^ 2)) / x)) atTop
        (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hr1
    have h := (Real.tendsto_sqrt_add_sq_sub_atTop 1).sub hl
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_div (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne' hx.ne']
    ring
  have h := (continuous_ofReal.tendsto 0).comp
    (hreal.comp Real.tendsto_exp_atTop)
  simp only [ofReal_zero] at h
  apply h.congr
  intro t
  have he : 1 + exp (2 * (t : ℂ)) = ((1 + Real.exp t ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_add, ofReal_one, ofReal_pow, ofReal_exp]
    congr 1
    simpa only [Nat.cast_ofNat] using exp_nat_mul (t : ℂ) 2
  have hs : sqrt (((1 + Real.exp t ^ 2 : ℝ) : ℂ)) =
      (Real.sqrt (1 + Real.exp t ^ 2) : ℂ) := by
    simpa only [ofReal_re] using sqrt_of_nonneg
      (show (0 : ℂ) ≤ ((1 + Real.exp t ^ 2 : ℝ) : ℂ) by
        exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 + Real.exp t ^ 2))
  have hl : log (1 + (Real.sqrt (1 + Real.exp t ^ 2) : ℂ)) =
      (Real.log (1 + Real.sqrt (1 + Real.exp t ^ 2)) : ℂ) := by
    rw [← ofReal_one, ← ofReal_add,
      ← ofReal_log (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt (1 + Real.exp t ^ 2))]
  dsimp only [Function.comp_def, phaseOnLog]
  rw [he, hs, hl, Real.log_exp, ofReal_sub, ofReal_sub, ofReal_add, ofReal_exp]

/-- The normalized lifted first- and second-kind functions tend to one at infinity
when the fixed complex order has positive real part. -/
theorem tendsto_normalizedFunction_atTop {ν : ℂ} (hν : 0 < ν.re)
    (k : Fin 2) :
    Tendsto (fun t : ℝ => normalizedFunction k ν t) atTop (𝓝 1) := by
  have hν0 : ν ≠ 0 := by intro h; simp [h] at hν
  have hnν : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
  let δ : ℝ := ν.re / (2 * ‖ν‖)
  have hδ : 0 < δ := div_pos hν (mul_pos two_pos hnν)
  have hray : Tendsto (fun t : ℝ => ν * (Real.exp t : ℂ)) atTop (sectorAtTop δ) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have h := Real.tendsto_exp_atTop.const_mul_atTop hnν
      apply h.congr
      intro t
      dsimp only [Function.comp_def]
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    · apply Filter.Eventually.of_forall
      intro t
      simp only [Set.mem_ofPred_eq]
      dsimp only [δ]
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero]
      field_simp [hnν.ne']
      nlinarith [Real.exp_pos t, hν]
  have hlog (t : ℝ) : log (ν * (Real.exp t : ℂ)) = log ν + t := by
    rw [mul_comm ν, log_ofReal_mul (Real.exp_pos t) hν0, Real.log_exp]
    ring
  have hslit (t : ℝ) : ν * (Real.exp t : ℂ) ∈ slitPlane :=
    by
      left
      simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using
        (mul_pos hν (Real.exp_pos t))
  have hpower (t : ℝ) : (2 * (ν * (Real.exp t : ℂ))) ^ (-1 / 2 : ℂ) =
      (2 * ν) ^ (-1 / 2 : ℂ) * exp (-(t : ℂ) / 2) := by
    rw [show 2 * (ν * (Real.exp t : ℂ)) = (Real.exp t : ℂ) * (2 * ν) by ring,
      -- TauCeti preserves principal powers under the positive real ray dilation.
      TauCeti.ofReal_mul_cpow (Real.exp_pos t).le]
    have he : (Real.exp t : ℂ) ^ (-1 / 2 : ℂ) = exp (-(t : ℂ) / 2) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
        ← ofReal_log (Real.exp_pos t).le, Real.log_exp]
      congr 1
      ring
    rw [he, mul_comm]
  have hroot (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
      ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
    -- TauCeti also supplies the positive real square-root scaling.
    rw [TauCeti.ofReal_mul_cpow hr]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hr,
      ← Real.sqrt_eq_rpow]
  have hπ0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcancel : (2 * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ (mul_ne_zero two_ne_zero hν0),
      show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, cpow_zero]
  have hci : (2 * Real.pi * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) /
      (Real.sqrt Real.pi : ℂ) = 1 := by
    rw [show 2 * Real.pi * ν = (Real.pi : ℂ) * (2 * ν) by ring, hroot _ Real.pi_pos.le,
      mul_assoc, hcancel, mul_one, div_self hπ0]
  have hck : (2 * ν / Real.pi) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) *
      (Real.sqrt Real.pi : ℂ) = 1 := by
    rw [show 2 * ν / Real.pi = ((Real.pi : ℂ)⁻¹) * (2 * ν) by ring,
      ← ofReal_inv, hroot _ (inv_nonneg.mpr Real.pi_pos.le), Real.sqrt_inv, ofReal_inv]
    calc
      _ = ((Real.sqrt Real.pi : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ)) *
          ((2 * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ)) := by ring
      _ = _ := by rw [hcancel, inv_mul_cancel₀ hπ0, mul_one]
  have hcommon (s : ℂ) : Tendsto (fun t : ℝ =>
      (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (-(t : ℂ) / 2) *
        exp (s * (phaseOnLog t - exp (t : ℂ)))) atTop (𝓝 1) := by
    have hE := Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_phaseOnLog_sub_exp_atTop.const_mul s)
    simpa only [mul_zero, exp_zero, mul_one, Function.comp_def] using
      Complex.tendsto_one_add_exp_two_mul_cpow_mul_exp_neg_half_atTop.mul hE
  fin_cases k
  · let A : ℝ → ℂ := fun t => (2 * Real.pi * ν) ^ (1 / 2 : ℂ) *
      (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (-ν * phaseOnLog t)
    have hI := (besselI_isEquivalent_sector (by linarith : -1 / 2 < ν.re) hδ).comp_tendsto hray
    have he := (IsEquivalent.refl (u := A) (l := atTop)).mul hI
    have hleft : (fun t => A t * besselI ν (ν * (Real.exp t : ℂ))) =ᶠ[atTop]
        (fun t => normalizedFunction 0 ν t) := by
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [normalizedFunction_def]
      simp only [ite_true]
      rw [← hlog t, besselIOnLog_log ν (hslit t)]
    have hright : (fun t => A t * (exp (ν * (Real.exp t : ℂ)) *
        (2 * (ν * (Real.exp t : ℂ))) ^ (-1 / 2 : ℂ) / (Real.sqrt Real.pi : ℂ))) =ᶠ[atTop]
        (fun t => (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (-(t : ℂ) / 2) *
          exp (-ν * (phaseOnLog t - exp (t : ℂ)))) := by
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [hpower]
      dsimp only [A]
      have hE : exp (-ν * phaseOnLog t) * exp (ν * (Real.exp t : ℂ)) =
          exp (-ν * (phaseOnLog t - exp (t : ℂ))) := by
        rw [← exp_add, ofReal_exp]
        congr 1
        ring
      calc
        _ = ((2 * Real.pi * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) /
            (Real.sqrt Real.pi : ℂ)) * (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) *
            exp (-(t : ℂ) / 2) * (exp (-ν * phaseOnLog t) * exp (ν * (Real.exp t : ℂ))) := by ring
        _ = _ := by rw [hci, hE, one_mul]
    exact ((he.congr_left hleft).congr_right hright).symm.tendsto_nhds (hcommon (-ν))
  · let A : ℝ → ℂ := fun t => (2 * ν / Real.pi) ^ (1 / 2 : ℂ) *
      (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (ν * phaseOnLog t)
    have hK := (besselK_isEquivalent_sector ν hδ).comp_tendsto hray
    have he := (IsEquivalent.refl (u := A) (l := atTop)).mul hK
    have hleft : (fun t => A t * besselK ν (ν * (Real.exp t : ℂ))) =ᶠ[atTop]
        (fun t => normalizedFunction 1 ν t) := by
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [normalizedFunction_def]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [← hlog t, besselKOnLog_log ν (hslit t)]
    have hright : (fun t => A t * (exp (-(ν * (Real.exp t : ℂ))) *
        (2 * (ν * (Real.exp t : ℂ))) ^ (-1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) =ᶠ[atTop]
        (fun t => (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) * exp (-(t : ℂ) / 2) *
          exp (ν * (phaseOnLog t - exp (t : ℂ)))) := by
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [hpower]
      dsimp only [A]
      have hE : exp (ν * phaseOnLog t) * exp (-(ν * (Real.exp t : ℂ))) =
          exp (ν * (phaseOnLog t - exp (t : ℂ))) := by
        rw [← exp_add, ofReal_exp]
        congr 1
        ring
      calc
        _ = ((2 * ν / Real.pi) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) *
            (Real.sqrt Real.pi : ℂ)) * (1 + exp (2 * (t : ℂ))) ^ (1 / 4 : ℂ) *
            exp (-(t : ℂ) / 2) * (exp (ν * phaseOnLog t) * exp (-(ν * (Real.exp t : ℂ)))) := by ring
        _ = _ := by rw [hck, hE, one_mul]
    exact ((he.congr_left hleft).congr_right hright).symm.tendsto_nhds (hcommon ν)


/-- The origin and infinity factors match the canonical Bessel normalizations.
Olver, Chapter 10, §7.4, p. 377. -/
theorem normalizedFunction_limits {ν : ℂ} (hν : 0 < ν.re) :
    originFactor ν ≠ 0 ∧
      Tendsto (fun t : ℝ => normalizedFunction 0 ν t) atBot (𝓝 (originFactor ν)) ∧
      ∀ k : Fin 2, Tendsto (fun t : ℝ => normalizedFunction k ν t) atTop (𝓝 1) := by
  exact ⟨originFactor_ne_zero hν, tendsto_normalizedFunction_I_atBot ν,
    tendsto_normalizedFunction_atTop hν⟩

/-- The full `I` variation bound on any lifted progressive path from the origin.
The real part of `nu*eta` is the actual complex-order progressivity predicate.
Olver, Chapter 10, (7.14), §8.1 and §8.4, pp. 377–382. -/
theorem norm_remainder_I_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ liftDomain)
    (horigin : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atBot)
    (hargument : ∃ b : ℝ, Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 b))
    (hprogressive : MonotoneOn (fun t => (ν * phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖remainder 0 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  sorry

/-- The full `K` variation bound on lifted paths from its canonical infinity
reference. Changing the reference sheet selects a different recessive solution;
the chosen tail here approaches the positive real argument sheet.
Olver, Chapter 10, (7.15), §8.2–§8.4, pp. 377–382. -/
theorem norm_remainder_K_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ liftDomain)
    (hinfinity : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atTop)
    (hargument : Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 0))
    (hprogressive : AntitoneOn (fun t => (ν * phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖remainder 1 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  sorry

end DLMF.Bessel.Debye
