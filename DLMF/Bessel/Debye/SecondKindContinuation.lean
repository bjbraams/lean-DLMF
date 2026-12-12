/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Bessel.Debye.FirstKindUniform
import DLMF.Bessel.Asymptotics.RightHalfPlane
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Core.Basic
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The second-kind Debye expansion on the logarithmic cover

The normalized Macdonald solution satisfies the same progressive-path error system as the
first-kind solution, with the opposite phase. Its value and flux match the expansion at infinity
by the fixed-order Macdonald equivalent and the adjacent-order recurrence. See Olver,
*Asymptotics and Special Functions*, Chapter 10, (7.15) and §8, pp. 377–382.
-/

noncomputable section

open Set Filter Complex Asymptotics
open scoped Real Topology

namespace DLMF.Bessel.Debye.ComplexExpansion

/-- Principal square-root scale for the Bessel K expansion. -/
private def secondKindScale (ν : ℂ) : ℂ := (2 * ν / π) ^ (1 / 2 : ℂ)

/-- Exponential and algebraic weight normalizing the lifted Bessel K function. -/
private def secondKindReference (ν w : ℂ) : ℂ :=
  secondKindScale ν * liftedVariable w ^ (-(1 / 2) : ℂ) * exp (ν * Debye.phaseOnLog w)

/-- Logarithmic derivative of the Bessel K weight. -/
private def secondKindReferenceLogDerivative (ν w : ℂ) : ℂ :=
  -(liftedVariable w ^ 2 - 1) / 2 + ν * liftedRoot w

/-- Derivative of the logarithmic derivative of the weight. -/
private def secondKindReferenceLogSecondDerivative (ν w : ℂ) : ℂ :=
  -liftedVariable w ^ 2 * (liftedVariable w ^ 2 - 1) + ν * (liftedRoot w - liftedVariable w)

/-- Derivative of the lifted root expressed using its reciprocal. -/
private lemma liftedRoot_derivative_alt {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt liftedRoot (liftedRoot w - liftedVariable w) w := by
  have h := hasDerivAt_liftedRoot hw
  have h0 := liftedRoot_ne_zero hw
  have hsq : liftedRoot w ^ 2 = 1 + exp (2 * w) := Complex.sq_sqrt _
  refine h.congr_deriv ?_
  unfold liftedVariable
  field_simp
  linear_combination -hsq

/-- Differentiate the weight using its logarithmic derivative. -/
private lemma hasDerivAt_secondKindReference (ν : ℂ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindReference ν)
      (secondKindReferenceLogDerivative ν w * secondKindReference ν w) w := by
  have ht := liftedVariable_re_pos hw
  have hpow := (hasDerivAt_liftedVariable hw).cpow_const
    (c := (-(1 / 2) : ℂ)) (Or.inl ht)
  have he := ((hasDerivAt_phaseOnLog hw).const_mul ν).cexp
  refine ((hpow.const_mul (secondKindScale ν)).mul he).congr_deriv ?_
  rw [Complex.cpow_sub _ _ (ne_zero_of_re_pos ht), Complex.cpow_one]
  simp only [secondKindReferenceLogDerivative, secondKindReference]
  field_simp [ne_zero_of_re_pos ht]

/-- Differentiate the logarithmic derivative on the lift domain. -/
private lemma hasDerivAt_secondKindReferenceLogDerivative (ν : ℂ) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindReferenceLogDerivative ν)
      (secondKindReferenceLogSecondDerivative ν w) w := by
  refine (((((hasDerivAt_liftedVariable hw).pow 2).sub_const 1).neg.div_const 2).add
    ((liftedRoot_derivative_alt hw).const_mul ν)).congr_deriv ?_
  simp only [secondKindReferenceLogSecondDerivative, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Bessel K in the logarithmic coordinate shifted by the logarithm of the scale. -/
private def secondKindWave (ν μ w : ℂ) : ℂ := besselKOnLog μ (log ν + w)

/-- Derivative of the shifted solution at matching order and scale. -/
private def secondKindWaveDerivative (ν w : ℂ) : ℂ :=
  deriv (besselKOnLog ν) (log ν + w)

/-- Differentiate the shifted solution at matching order and scale. -/
private lemma hasDerivAt_secondKindWave (ν w : ℂ) :
    HasDerivAt (secondKindWave ν ν) (secondKindWaveDerivative ν w) w := by
  have h : HasDerivAt (besselKOnLog ν) (deriv (besselKOnLog ν) (log ν + w)) (log ν + w) :=
    ((analyticOnNhd_cylinderOnLog.2.2.2 (ν, log ν + w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
  have hz : HasDerivAt (fun z : ℂ => log ν + z) 1 w := (hasDerivAt_id w).const_add (log ν)
  exact (h.comp w hz).congr_deriv (mul_one _)

/-- Second derivative of the shifted solution from the Bessel equation. -/
private lemma hasDerivAt_secondKindWaveDerivative {ν : ℂ} (hν : ν ≠ 0) (w : ℂ) :
    HasDerivAt (secondKindWaveDerivative ν)
      (ν ^ 2 * liftedRoot w ^ 2 * secondKindWave ν ν w) w := by
  have hC : AnalyticAt ℂ (besselKOnLog ν) (log ν + w) :=
    (analyticOnNhd_cylinderOnLog.2.2.2 (ν, log ν + w) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)
  have ho := (cylinderOnLog_ode ν (log ν + w)).2.2
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at ho
  have hd := hC.deriv.differentiableAt.hasDerivAt.comp w ((hasDerivAt_id w).const_add (log ν))
  refine hd.congr_deriv ?_
  rw [mul_one, sub_eq_zero.mp ho, secondKindWave, liftedRoot, Complex.sq_sqrt,
    Complex.exp_add, Complex.exp_log hν, mul_pow, ← Complex.exp_nat_mul]
  norm_num
  exact Or.inl (by ring)

/-- Lifted Bessel K multiplied by its reference weight. -/
private def secondKindNormalized (ν μ w : ℂ) : ℂ :=
  secondKindReference ν w * secondKindWave ν μ w

/-- Product rule expression for the normalized derivative. -/
private def secondKindNormalizedDerivative (ν w : ℂ) : ℂ :=
  secondKindReference ν w * (secondKindReferenceLogDerivative ν w * secondKindWave ν ν w +
    secondKindWaveDerivative ν w)

/-- Rewrite the normalized solution using the lifted root. -/
private lemma secondKindNormalized_eq (ν μ : ℂ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    secondKindNormalized ν μ w =
      secondKindScale ν * (1 + exp (2 * w)) ^ (1 / 4 : ℂ) *
        exp (ν * Debye.phaseOnLog w) * besselKOnLog μ (log ν + w) := by
  rw [secondKindNormalized, secondKindReference, liftedVariable_cpow_half hw, secondKindWave]

/-- Explicit logarithmic representation at matching order and scale. -/
private lemma secondKindNormalized_eq_onLog (ν : ℂ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    secondKindNormalized ν ν w = Debye.normalizedFunction 1 ν w :=
  secondKindNormalized_eq ν ν hw

/-- Derivative of normalized Bessel K on the lift domain. -/
private lemma hasDerivAt_secondKindNormalized (ν : ℂ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindNormalized ν ν) (secondKindNormalizedDerivative ν w) w := by
  apply ((hasDerivAt_secondKindReference ν hw).mul (hasDerivAt_secondKindWave ν w)).congr_deriv
  unfold secondKindNormalizedDerivative
  ring

/-- The exponentially normalized second-kind solution in the same flux coordinates. -/
private lemma hasDerivAt_liftedVariable_mul_secondKindNormalizedDerivative {ν : ℂ} (hν : ν ≠ 0)
    {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (fun z => liftedVariable z * secondKindNormalizedDerivative ν z)
      (2 * ν * secondKindNormalizedDerivative ν w - potential (liftedVariable w) *
        (liftedVariable w * (liftedVariable w ^ 2 - 1)) * secondKindNormalized ν ν w) w := by
  have h₀ := (hasDerivAt_secondKindReferenceLogDerivative ν hw).mul (hasDerivAt_secondKindWave ν w)
  have h₁ := hasDerivAt_secondKindWaveDerivative hν w
  have h' := (hasDerivAt_secondKindReference ν hw).mul (h₀.add h₁)
  refine ((hasDerivAt_liftedVariable hw).mul h').congr_deriv ?_
  have hRt : liftedRoot w = (liftedVariable w)⁻¹ := by simp [liftedVariable]
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  simp only [Pi.mul_apply, Pi.add_apply, secondKindNormalizedDerivative, secondKindNormalized,
    secondKindReferenceLogDerivative, secondKindReferenceLogSecondDerivative, potential, hRt]
  field_simp
  ring


/-- Error of the alternating Debye expansion for Bessel K. -/
private def secondKindError (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  secondKindNormalized ν ν w - truncated (-ν) N (liftedVariable w)

/-- Derivative error scaled by the lifted variable. -/
private def secondKindScaledDerivativeError (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  liftedVariable w * secondKindNormalizedDerivative ν w -
    flux (liftedVariable w) * truncatedDerivative (-ν) N (liftedVariable w)

/-- Negative inverse powers give alternating signs. -/
private lemma sum_div_neg_pow_eq (S : ℕ → ℂ) (ν : ℂ) (N : ℕ) :
    (∑ s ∈ Finset.range N, S s / (-ν) ^ s) =
      ∑ s ∈ Finset.range N, (-1 : ℂ) ^ s * S s / ν ^ s := by
  apply Finset.sum_congr rfl
  intro s _
  rw [neg_pow]
  have hc : ((-1 : ℂ) ^ s)⁻¹ = (-1 : ℂ) ^ s := by rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, mul_inv, hc, div_eq_mul_inv]
  ring

/-- Identify the normalized error with the Bessel K remainder. -/
private lemma secondKindError_eq_remainder (ν : ℂ) (N : ℕ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    secondKindError ν N w = Debye.remainder 1 ν N w := by
  rw [secondKindError, secondKindNormalized_eq_onLog ν hw]
  rw [Debye.remainder_def, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), one_mul]
  congr 1
  unfold truncated Debye.coefficientSum
  apply Finset.sum_congr rfl
  intro s _
  change Debye.coefficientU s (liftedVariable w) / (-ν) ^ s =
    (if (1 : Fin 2) = 0 then 1 else (-1 : ℂ) ^ s) *
      Debye.coefficientU s (liftedVariable w) / ν ^ s
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neg_pow]
  have hc : ((-1 : ℂ) ^ s)⁻¹ = (-1 : ℂ) ^ s := by rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, mul_inv, hc, div_eq_mul_inv]
  ring

/-- Derivative of the error of the alternating expansion. -/
private lemma hasDerivAt_secondKindError (ν : ℂ) (N : ℕ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindError ν N)
      (secondKindScaledDerivativeError ν N w / liftedVariable w) w := by
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  have hc := (hasDerivAt_truncated (-ν) N (liftedVariable w)).comp w (hasDerivAt_liftedVariable hw)
  refine ((hasDerivAt_secondKindNormalized ν hw).sub hc).congr_deriv ?_
  unfold secondKindScaledDerivativeError flux
  field_simp

/-- Differential equation for the scaled derivative error. -/
private lemma hasDerivAt_secondKindScaledDerivativeError {ν : ℂ} (hν : ν ≠ 0) (N : ℕ)
    {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    let t := liftedVariable w
    HasDerivAt (secondKindScaledDerivativeError ν N)
      (2 * ν * (secondKindScaledDerivativeError ν N w / t) -
        potential t * (t * (t ^ 2 - 1)) * secondKindError ν N w -
          2 * ν * (deriv (coefficientOnLog N) w / (-ν) ^ N)) w := by
  intro t
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  have he := ((hasDerivAt_flux_mul_truncatedDerivative (neg_ne_zero.mpr hν) N t).comp w
    (hasDerivAt_liftedVariable hw))
  have h := hasDerivAt_liftedVariable_mul_secondKindNormalizedDerivative hν hw
  refine (h.sub he).congr_deriv ?_
  dsimp only [t, secondKindScaledDerivativeError, secondKindError, flux]
  rw [deriv_coefficientOnLog N hw]
  field_simp
  ring

/-- Flux correction obtained by dividing the scaled derivative error by negative twice the order. -/
private def secondKindFluxCorrection (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  secondKindScaledDerivativeError ν N w / (-(2 * ν))

/-- Error combined with the flux correction. -/
private def secondKindCompanion (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  secondKindError ν N w + secondKindFluxCorrection ν N w

/-- Forcing term for the coupled error equations. -/
private def secondKindDrive (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  -(deriv (coefficientOnLog 1) w / (-ν) * secondKindError ν N w +
    deriv (coefficientOnLog N) w / (-ν) ^ N)

/-- Evolution of the corrected error under the forcing term. -/
private lemma hasDerivAt_secondKindCompanion {ν : ℂ} (hν : ν ≠ 0) (N : ℕ)
    {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindCompanion ν N) (-secondKindDrive ν N w) w := by
  refine ((hasDerivAt_secondKindError ν N hw).add
    ((hasDerivAt_secondKindScaledDerivativeError hν N hw).div_const (-(2 * ν)))).congr_deriv ?_
  rw [secondKindDrive, deriv_coefficientOnLog 1 hw, coefficientDerivative_one]
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  field_simp
  ring

/-- Evolution of the flux correction under the forcing term. -/
private lemma hasDerivAt_secondKindFluxCorrection {ν : ℂ} (hν : ν ≠ 0) (N : ℕ)
    {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (secondKindFluxCorrection ν N)
      (-deriv (dampingPhase (-ν)) w * secondKindFluxCorrection ν N w -
        secondKindDrive ν N w) w := by
  have he : secondKindFluxCorrection ν N = secondKindCompanion ν N - secondKindError ν N := by
    funext w
    unfold secondKindCompanion
    simp
  nth_rw 1 [he]
  refine ((hasDerivAt_secondKindCompanion hν N hw).sub
    (hasDerivAt_secondKindError ν N hw)).congr_deriv ?_
  have h := ((hasDerivAt_phaseOnLog hw).const_mul (2 * (-ν))).deriv
  change deriv (dampingPhase (-ν)) w = 2 * (-ν) * liftedRoot w at h
  rw [h]
  simp only [liftedVariable, secondKindFluxCorrection]
  field_simp
  ring

/-- Separate radial and angular factors in the real part of a scaled exponential. -/
private lemma re_mul_exp_eq (ν w : ℂ) :
    (ν * exp w).re = Real.exp w.re * (ν * exp (w.im * I)).re := by
  nth_rw 1 [← Complex.re_add_im w]
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  rw [show ν * (↑(Real.exp w.re) * exp (↑w.im * I)) =
    ↑(Real.exp w.re) * (ν * exp (↑w.im * I)) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Sector control of a scaled exponential approaching infinity. -/
private lemma exists_tendsto_mul_exp_sector {l : Filter ℂ} {ν : ℂ} {b : ℝ}
    (hre : Tendsto Complex.re l atTop) (him : Tendsto Complex.im l (𝓝 b))
    (hνb : 0 < (ν * exp (b * I)).re) :
    ∃ δ > 0, Tendsto (fun w : ℂ => ν * exp w) l (sectorAtTop δ) := by
  have hν0 : ν ≠ 0 := by
    intro h
    simp [h] at hνb
  have hn := norm_pos_iff.mpr hν0
  let c : ℝ := (ν * exp (b * I)).re
  let δ : ℝ := c / (2 * ‖ν‖)
  have hδ : 0 < δ := div_pos hνb (mul_pos two_pos hn)
  have htend : Tendsto (fun w : ℂ => (ν * exp (w.im * I)).re) l (𝓝 c) := by
    have h : ContinuousAt (fun r : ℝ => (ν * exp (r * I)).re) b := by fun_prop
    exact h.tendsto.comp him
  refine ⟨δ, hδ, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩⟩
  · have h := (Real.tendsto_exp_atTop.comp hre).const_mul_atTop hn
    simpa only [Function.comp_def, norm_mul, Complex.norm_exp] using h
  · have hc : c / 2 < c := by dsimp [c]; linarith
    filter_upwards [htend.eventually (eventually_gt_nhds hc)] with w hw
    simp only [norm_mul, Complex.norm_exp]
    rw [re_mul_exp_eq ν w]
    change c / 2 < _ at hw
    have hδn : δ * ‖ν‖ = c / 2 := by dsimp [δ]; field_simp
    rw [← mul_assoc, hδn, mul_comm (c / 2)]
    gcongr

/-- Growth of the real part of the exponential in the central strip. -/
private lemma tendsto_exp_re_at_infinity {l : Filter ℂ} {b : ℝ}
    (hre : Tendsto Complex.re l atTop) (him : Tendsto Complex.im l (𝓝 b)) (hb : |b| < π / 2) :
    Tendsto (fun w : ℂ => (exp w).re) l atTop := by
  have hb' := abs_lt.mp hb
  have hc := Real.cos_pos_of_mem_Ioo ⟨hb'.1, hb'.2⟩
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp him
  have he := (Real.tendsto_exp_atTop.comp hre).atTop_mul_const (half_pos hc)
  refine tendsto_atTop_mono' _ ?_ he
  filter_upwards [hcos.eventually (eventually_gt_nhds (half_lt_self hc))] with w hw
  change Real.cos b / 2 < Real.cos w.im at hw
  change Real.exp w.re * (Real.cos b / 2) ≤ (exp w).re
  rw [Complex.exp_re]
  exact mul_le_mul_of_nonneg_left hw.le (Real.exp_pos _).le

/-- Eventual containment in the central strip from an interior limit. -/
private lemma eventually_small_im {l : Filter ℂ} {b : ℝ}
    (him : Tendsto Complex.im l (𝓝 b)) (hb : |b| < π / 2) :
    ∀ᶠ w in l, -(π / 2) < w.im ∧ w.im < π / 2 := by
  have hb' := abs_lt.mp hb
  exact him.eventually (Ioo_mem_nhds hb'.1 hb'.2)

/-- The central strip lies in the Debye lift domain. -/
private lemma mem_liftDomain_of_small_im {w : ℂ} (hw : -(π / 2) < w.im ∧ w.im < π / 2) :
    w ∈ Debye.liftDomain := by
  have hp : 0 < (exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw)
  rw [Debye.mem_liftDomain_iff, two_mul, Complex.exp_add, ← pow_two]
  simpa [rayQuadratic] using rayQuadratic_mem_slitPlane hp 1

/-- A reciprocal tends to zero when the real part diverges to positive infinity. -/
private lemma tendsto_inv_of_re_atTop {l : Filter ℂ} {f : ℂ → ℂ}
    (h : Tendsto (fun w => (f w).re) l atTop) :
    Tendsto (fun w => (f w)⁻¹) l (𝓝 0) :=
  tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp
    (tendsto_atTop_mono (fun w => Complex.re_le_norm (f w)) h))

/-- The lifted root differs from the exponential by a term tending to zero. -/
private lemma tendsto_liftedRoot_sub_exp {l : Filter ℂ}
    (hD : ∀ᶠ w in l, w ∈ Debye.liftDomain)
    (hre : Tendsto (fun w : ℂ => (exp w).re) l atTop) :
    Tendsto (fun w : ℂ => liftedRoot w - exp w) l (𝓝 0) := by
  have hsum : Tendsto (fun w : ℂ => (liftedRoot w + exp w).re) l atTop :=
    tendsto_atTop_mono' _ (hD.mono fun w hw => by
      change (exp w).re ≤ (liftedRoot w + exp w).re
      rw [Complex.add_re]
      linarith only [liftedRoot_re_pos hw]) hre
  refine (tendsto_inv_of_re_atTop hsum).congr' ?_
  filter_upwards [hD, hre.eventually (eventually_gt_atTop (0 : ℝ))] with w hw hre
  have hsum0 : liftedRoot w + exp w ≠ 0 := ne_zero_of_re_pos (by
    rw [Complex.add_re]
    exact add_pos (liftedRoot_re_pos hw) hre)
  have hs : liftedRoot w ^ 2 = 1 + exp (2 * w) := Complex.sq_sqrt _
  rw [two_mul, Complex.exp_add] at hs
  rw [inv_eq_one_div, div_eq_iff hsum0]
  linear_combination -hs

/-- The lifted root divided by the exponential tends to one. -/
private lemma tendsto_liftedRoot_div_exp {l : Filter ℂ}
    (hre : Tendsto (fun w : ℂ => (exp w).re) l atTop)
    (hdiff : Tendsto (fun w : ℂ => liftedRoot w - exp w) l (𝓝 0)) :
    Tendsto (fun w : ℂ => liftedRoot w / exp w) l (𝓝 1) := by
  have h := (hdiff.mul (tendsto_inv_of_re_atTop hre)).const_add (1 : ℂ)
  rw [mul_zero, add_zero] at h
  apply h.congr
  intro w
  field_simp [Complex.exp_ne_zero w]
  ring

/-- The lifted phase differs from the exponential by a term tending to zero. -/
private lemma tendsto_phaseOnLog_sub_exp {l : Filter ℂ}
    (hsmall : ∀ᶠ w in l, -(π / 2) < w.im ∧ w.im < π / 2)
    (hre : Tendsto (fun w : ℂ => (exp w).re) l atTop)
    (hdiff : Tendsto (fun w : ℂ => liftedRoot w - exp w) l (𝓝 0))
    (hdiv : Tendsto (fun w : ℂ => liftedRoot w / exp w) l (𝓝 1)) :
    Tendsto (fun w : ℂ => Debye.phaseOnLog w - exp w) l (𝓝 0) := by
  have hratio : Tendsto (fun w : ℂ => (1 + liftedRoot w) / exp w) l (𝓝 1) := by
    simpa only [add_div, one_div, zero_add] using (tendsto_inv_of_re_atTop hre).add hdiv
  have h1 : (1 : ℂ) ∈ slitPlane := by simp
  have hlog := (analyticAt_id.clog h1).continuousAt.tendsto.comp hratio
  simp only [id_eq, Complex.log_one] at hlog
  have h := hdiff.sub hlog
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hsmall, hre.eventually (eventually_gt_atTop (0 : ℝ))] with w hw' hre
  have hw := mem_liftDomain_of_small_im hw'
  have hx : 0 < (1 + liftedRoot w).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith only [liftedRoot_re_pos hw]
  rw [Function.comp_apply, log_div_eq_sub_log hx hre,
    Complex.log_exp (by linarith only [hw'.1, Real.pi_pos]) (by linarith only [hw'.2, Real.pi_pos]),
    Debye.phaseOnLog_def]
  change liftedRoot w - exp w - (log (1 + liftedRoot w) - w) =
    liftedRoot w + w - log (1 + liftedRoot w) - exp w
  ring

/-- The principal logarithm inverts the exponential in the central strip. -/
private lemma log_exp_of_small_im {w : ℂ} (hw : -(π / 2) < w.im ∧ w.im < π / 2) :
    log (exp w) = w :=
  Complex.log_exp (by linarith only [hw.1, Real.pi_pos]) (by linarith only [hw.2, Real.pi_pos])

/-- Principal logarithm of a scaled exponential in the central strip. -/
private lemma log_scaled_exp {ν w : ℂ} (hν : 0 < ν.re)
    (hw : -(π / 2) < w.im ∧ w.im < π / 2) : log (ν * exp w) = log ν + w := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hν))
  have he : ν * exp w = exp (log ν + w) := by
    rw [Complex.exp_add, Complex.exp_log (ne_zero_of_re_pos hν)]
  rw [he]
  apply Complex.log_exp <;> rw [Complex.add_im, Complex.log_im]
  · linarith only [ha.1, hw.1]
  · linarith only [ha.2, hw.2]

/-- Factor the inverse square root of a scaled exponential. -/
private lemma scaled_exp_cpow_neg_half {ν w : ℂ} (hν : 0 < ν.re)
    (hw : -(π / 2) < w.im ∧ w.im < π / 2) :
    (2 * (ν * exp w)) ^ (-1 / 2 : ℂ) = (2 * ν) ^ (-1 / 2 : ℂ) * exp (-w / 2) := by
  have he : 0 < (exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw)
  have hν' : 0 < (2 * ν).re := by simp [Complex.mul_re, hν]
  rw [← mul_assoc, TauCeti.mul_cpow_of_re_pos hν' he,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w), log_exp_of_small_im hw]
  congr 2
  ring

/-- Cancel the leading square-root constants for nonzero scale. -/
private lemma secondKindScale_cancel {ν : ℂ} (hν : ν ≠ 0) :
    secondKindScale ν * (2 * ν) ^ (-1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
  have hroot (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
      ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
    rw [TauCeti.ofReal_mul_cpow hr]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hr,
      ← Real.sqrt_eq_rpow]
  have hπ0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcancel : (2 * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ (mul_ne_zero two_ne_zero hν),
      show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, cpow_zero]
  rw [secondKindScale, show 2 * ν / Real.pi = ((Real.pi : ℂ)⁻¹) * (2 * ν) by ring,
    ← ofReal_inv, hroot _ (inv_nonneg.mpr Real.pi_pos.le), Real.sqrt_inv, ofReal_inv]
  calc
    _ = ((Real.sqrt Real.pi : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ)) *
        ((2 * ν) ^ (1 / 2 : ℂ) * (2 * ν) ^ (-1 / 2 : ℂ)) := by ring
    _ = _ := by rw [hcancel, inv_mul_cancel₀ hπ0, mul_one]

/-- Combine the algebraic and exponential weights on the principal branch. -/
private lemma liftedVariable_cpow_mul_exp {w : ℂ}
    (hw : -(π / 2) < w.im ∧ w.im < π / 2) :
    liftedVariable w ^ (-(1 / 2) : ℂ) * exp (-w / 2) =
      (liftedRoot w / exp w) ^ (1 / 2 : ℂ) := by
  have hD := mem_liftDomain_of_small_im hw
  have hR := liftedRoot_re_pos hD
  have he : 0 < (exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw)
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hR))
  rw [Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos (liftedVariable_re_pos hD)), liftedVariable,
    Complex.log_inv _ (by linarith only [ha.2, Real.pi_pos]), ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (div_ne_zero (liftedRoot_ne_zero hD) (Complex.exp_ne_zero w)),
    log_div_eq_sub_log hR he, log_exp_of_small_im hw]
  congr 1
  ring

/-- The second-kind amplitude tends to one at infinity. -/
private lemma tendsto_secondKindAmplitude {l : Filter ℂ}
    (hsmall : ∀ᶠ w in l, -(π / 2) < w.im ∧ w.im < π / 2)
    (hdiv : Tendsto (fun w : ℂ => liftedRoot w / exp w) l (𝓝 1)) :
    Tendsto (fun w : ℂ => liftedVariable w ^ (-(1 / 2) : ℂ) * exp (-w / 2)) l (𝓝 1) := by
  have h1 : (1 : ℂ) ∈ slitPlane := by simp
  have h : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) 1 :=
    (analyticAt_id.cpow (g := fun _ : ℂ => (1 / 2 : ℂ)) analyticAt_const h1).continuousAt
  have hc := h.tendsto.comp hdiv
  rw [one_cpow] at hc
  exact hc.congr' (hsmall.mono fun _ hw => (liftedVariable_cpow_mul_exp hw).symm)

/-- The normalized second-kind solution tends to one in the admissible sector. -/
private lemma tendsto_secondKindNormalized {l : Filter ℂ} {ν : ℂ} (hν : 0 < ν.re)
    (μ : ℂ) {b : ℝ} (hb : |b| < π / 2) (hνb : 0 < (ν * exp (b * I)).re)
    (hre : Tendsto Complex.re l atTop) (him : Tendsto Complex.im l (𝓝 b)) :
    Tendsto (secondKindNormalized ν μ) l (𝓝 1) := by
  obtain ⟨δ, hδ, hsector⟩ := exists_tendsto_mul_exp_sector hre him hνb
  have hs : ∀ᶠ w in l, ν * exp w ∈ slitPlane := by
    have hray := tendsto_principal.mp (hsector.mono_right inf_le_right)
    refine hray.mono fun w hw => Or.inl ?_
    exact (mul_pos hδ (norm_pos_iff.mpr (mul_ne_zero (ne_zero_of_re_pos hν)
      (Complex.exp_ne_zero w)))).trans_le hw
  have hsmall := eventually_small_im him hb
  have hq := tendsto_exp_re_at_infinity hre him hb
  have hR := tendsto_liftedRoot_sub_exp (hsmall.mono fun _ hw => mem_liftDomain_of_small_im hw) hq
  have hratio := tendsto_liftedRoot_div_exp hq hR
  have hphase := tendsto_phaseOnLog_sub_exp hsmall hq hR hratio
  have hA := tendsto_secondKindAmplitude hsmall hratio
  have hE := Complex.continuous_exp.continuousAt.tendsto.comp (hphase.const_mul ν)
  simp only [mul_zero, exp_zero] at hE
  have hlim := hA.mul hE
  rw [mul_one] at hlim
  have hK := (besselK_isEquivalent_sector μ hδ).comp_tendsto hsector
  have he := (IsEquivalent.refl (u := secondKindReference ν) (l := l)).mul hK
  have hleft : (fun w => secondKindReference ν w * besselK μ (ν * exp w)) =ᶠ[l]
      secondKindNormalized ν μ := by
    filter_upwards [hsmall, hs] with w hw hslit
    rw [secondKindNormalized, secondKindWave, ← log_scaled_exp hν hw, besselKOnLog_log μ hslit]
  have hright : (fun w => secondKindReference ν w * (exp (-(ν * exp w)) *
      (2 * (ν * exp w)) ^ (-1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) =ᶠ[l]
      (fun w => (liftedVariable w ^ (-(1 / 2) : ℂ) * exp (-w / 2)) *
        exp (ν * (Debye.phaseOnLog w - exp w))) := by
    filter_upwards [hsmall] with w hw
    rw [scaled_exp_cpow_neg_half hν hw, secondKindReference]
    have hcomb : exp (ν * Debye.phaseOnLog w) * exp (-(ν * exp w)) =
        exp (ν * (Debye.phaseOnLog w - exp w)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      _ = (secondKindScale ν * (2 * ν) ^ (-1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          (liftedVariable w ^ (-(1 / 2) : ℂ) * exp (-w / 2)) *
          (exp (ν * Debye.phaseOnLog w) * exp (-(ν * exp w))) := by ring
      _ = _ := by rw [secondKindScale_cancel (ne_zero_of_re_pos hν), one_mul, hcomb]
  exact ((he.congr_left hleft).congr_right hright).symm.tendsto_nhds hlim

/-- Order recurrence for the derivative of the shifted solution. -/
private lemma secondKindWaveDerivative_eq {ν : ℂ} (hν : ν ≠ 0) (w : ℂ) :
    secondKindWaveDerivative ν w =
      ν * secondKindWave ν ν w - ν * exp w * secondKindWave ν (ν + 1) w := by
  let u := log ν + w
  have hd := (modifiedCylinderOnLog_recurrences ν u).2.2.2.deriv
  have hr := (modifiedCylinderOnLog_recurrences ν u).2.2.1
  have he : exp u = ν * exp w := by
    change exp (log ν + w) = _
    rw [Complex.exp_add, Complex.exp_log hν]
  change deriv (besselKOnLog ν) u =
    ν * besselKOnLog ν u - ν * exp w * besselKOnLog (ν + 1) u
  rw [hd, ← he]
  rw [exp_neg] at hr
  field_simp at hr ⊢
  linear_combination hr

/-- Express the normalized flux through neighboring orders. -/
private lemma secondKindNormalized_flux_eq {ν : ℂ} (hν : ν ≠ 0)
    {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    let t := liftedVariable w
    t * secondKindNormalizedDerivative ν w =
      (-(t * (t ^ 2 - 1)) / 2 + ν + ν * t) * secondKindNormalized ν ν w -
        ν * (t * exp w) * secondKindNormalized ν (ν + 1) w := by
  intro t
  have h : t * liftedRoot w = 1 := inv_mul_cancel₀ (liftedRoot_ne_zero hw)
  rw [secondKindNormalizedDerivative, secondKindReferenceLogDerivative,
    secondKindWaveDerivative_eq hν]
  simp only [secondKindNormalized]
  have he : t * (-(t ^ 2 - 1) / 2 + ν * liftedRoot w) =
      -(t * (t ^ 2 - 1)) / 2 + ν := by rw [mul_add, ← mul_left_comm, h, mul_one]; ring
  change _ = _
  rw [show -(liftedVariable w ^ 2 - 1) / 2 + ν * liftedRoot w =
    -(t ^ 2 - 1) / 2 + ν * liftedRoot w from rfl, ← he]
  ring

/-- Every nonempty Debye truncation takes value one at zero. -/
private lemma complex_truncated_at_zero (ν : ℂ) {N : ℕ} (hN : 0 < N) : truncated ν N 0 = 1 := by
  have h (s : ℕ) (hs : s ≠ 0) : Debye.coefficientU s 0 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    simp [Debye.coefficientU_succ, DLMF.Core.segmentIntegral]
  rw [truncated, Finset.sum_eq_single 0 (fun s _ hs => by rw [h s hs, zero_div]) (by simp [hN])]
  simp [Debye.coefficientU_def]

/-- The lifted variable tends to zero at infinity. -/
private lemma tendsto_liftedVariable_at_infinity {l : Filter ℂ}
    (hre : Tendsto (fun w : ℂ => (exp w).re) l atTop)
    (hdiv : Tendsto (fun w : ℂ => liftedRoot w / exp w) l (𝓝 1)) :
    Tendsto liftedVariable l (𝓝 0) := by
  have h := (hdiv.inv₀ one_ne_zero).mul (tendsto_inv_of_re_atTop hre)
  rw [mul_zero] at h
  refine h.congr fun w => ?_
  rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Complex.exp_ne_zero w), one_mul]
  rfl

/-- The normalized flux tends to zero in the admissible sector. -/
private lemma tendsto_secondKindNormalized_flux {l : Filter ℂ} {ν : ℂ} (hν : 0 < ν.re)
    {b : ℝ} (hb : |b| < π / 2) (hνb : 0 < (ν * exp (b * I)).re)
    (hre : Tendsto Complex.re l atTop) (him : Tendsto Complex.im l (𝓝 b)) :
    Tendsto (fun w => liftedVariable w * secondKindNormalizedDerivative ν w) l (𝓝 0) := by
  have hD := (eventually_small_im him hb).mono fun _ hw => mem_liftDomain_of_small_im hw
  have he := tendsto_exp_re_at_infinity hre him hb
  have hdiv := tendsto_liftedRoot_div_exp he (tendsto_liftedRoot_sub_exp hD he)
  have ht := tendsto_liftedVariable_at_infinity he hdiv
  have hte := hdiv.inv₀ one_ne_zero
  have hte' : Tendsto (fun w => liftedVariable w * exp w) l (𝓝 1) := by
    rw [inv_one] at hte
    apply hte.congr
    intro w
    rw [inv_div, div_eq_mul_inv, mul_comm, liftedVariable]
  have hP (μ : ℂ) := tendsto_secondKindNormalized hν μ hb hνb hre him
  have hterm : Tendsto
      (fun w : ℂ => -(liftedVariable w * (liftedVariable w ^ 2 - 1)) / 2 + ν +
        ν * liftedVariable w) l (𝓝 ν) := by
    simpa only [zero_mul, neg_zero, zero_div, zero_add, add_zero, mul_zero] using
      (((ht.mul ((ht.pow 2).sub_const 1)).neg.div_const (2 : ℂ)).add_const ν).add
        (ht.const_mul ν)
  have h := (hterm.mul (hP ν)).sub ((hte'.const_mul ν).mul (hP (ν + 1)))
  simp only [mul_one, sub_self] at h
  exact h.congr' (hD.mono fun _ hw => (secondKindNormalized_flux_eq (ne_zero_of_re_pos hν) hw).symm)

/-- The coupled error norm tends to zero for a nonempty truncation. -/
private lemma tendsto_drivenNorm_secondKind {l : Filter ℂ} {ν : ℂ} (hν : 0 < ν.re)
    {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : |b| < π / 2) (hνb : 0 < (ν * exp (b * I)).re)
    (hre : Tendsto Complex.re l atTop) (him : Tendsto Complex.im l (𝓝 b)) :
    Tendsto (fun w => ‖secondKindCompanion ν N w‖ + ‖secondKindFluxCorrection ν N w‖) l (𝓝 0) := by
  have hD := (eventually_small_im him hb).mono fun _ hw => mem_liftDomain_of_small_im hw
  have he := tendsto_exp_re_at_infinity hre him hb
  have hdiv := tendsto_liftedRoot_div_exp he (tendsto_liftedRoot_sub_exp hD he)
  have ht := tendsto_liftedVariable_at_infinity he hdiv
  have hs := (hasDerivAt_truncated (-ν) N 0).continuousAt.tendsto.comp ht
  rw [complex_truncated_at_zero (-ν) hN] at hs
  have hE := (tendsto_secondKindNormalized hν ν hb hνb hre him).sub hs
  rw [sub_self] at hE
  have hf := ((hasDerivAt_flux_mul_truncatedDerivative
    (neg_ne_zero.mpr (ne_zero_of_re_pos hν)) N 0).continuousAt.tendsto.comp ht)
  simp only [flux, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hf
  have hy := ((tendsto_secondKindNormalized_flux hν hb hνb hre him).sub hf).div_const (-(2 * ν))
  simp only [sub_zero, zero_div] at hy
  have ht := (hE.add hy).norm.add hy.norm
  simpa only [secondKindCompanion, secondKindFluxCorrection, secondKindScaledDerivativeError,
    secondKindError, Function.comp_apply, zero_add, norm_zero, flux] using ht

/-- The exponentially matched second-kind error and its flux on a progressive path
from infinity. The limiting ray need only lie in a proper right subsector. -/
private lemma secondKindDrivenNorm_le {ν : ℂ} (hν : 0 < ν.re) {N : ℕ} (hN : 0 < N)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ Debye.liftDomain)
    (hinfinity : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atTop)
    {b : ℝ} (hb : |b| < π / 2) (hνb : 0 < (ν * exp (b * I)).re)
    (hargument : Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 b))
    (hprogressive : AntitoneOn (fun t => (ν * Debye.phaseOnLog (γ t)).re) (Ioc 0 1))
    (hV1 : BoundedVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1))
    (hVN : BoundedVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1)) :
    drivenNorm (secondKindCompanion ν N) (secondKindFluxCorrection ν N) (γ 1) ≤
      (2 / ‖ν‖ ^ N) * (eVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1)).toReal *
        Real.exp (2 / ‖ν‖ * (eVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1)).toReal) := by
  have hdrive : forcing (-ν) N (secondKindCompanion ν N) (secondKindFluxCorrection ν N) =
      secondKindDrive ν N := by
    funext w
    simp [forcing, secondKindDrive, secondKindCompanion]
  have hν0 := ne_zero_of_re_pos hν
  have hp : MonotoneOn (fun t => ((-ν) * Debye.phaseOnLog (γ t)).re) (Ioc 0 1) := by
    intro x hx y hy hxy
    simpa only [neg_mul, Complex.neg_re, neg_le_neg_iff] using hprogressive hx hy hxy
  have hz : Tendsto (fun s => drivenNorm (secondKindCompanion ν N)
      (secondKindFluxCorrection ν N) (γ s)) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto Complex.re (map γ (𝓝[>] 0)) atTop := by
      exact tendsto_map'_iff.1 hinfinity
    have hi : Tendsto Complex.im (map γ (𝓝[>] 0)) (𝓝 b) := by
      exact tendsto_map'_iff.1 hargument
    exact (tendsto_drivenNorm_secondKind hν hN hb hνb hr hi).comp tendsto_map
  have h := drivenNorm_le_exp_of_open_variation (-ν) N
    (P := secondKindCompanion ν N) (Q := secondKindFluxCorrection ν N)
    (fun w hw => by simpa only [hdrive] using hasDerivAt_secondKindCompanion hν0 N (w := w) hw)
    (fun w hw => by simpa only [hdrive] using hasDerivAt_secondKindFluxCorrection hν0 N (w := w) hw)
    hγ hregular himage hp hV1 hVN hz
  simpa only [norm_neg] using h

/-- Pathwise bound on the Bessel K remainder from coefficient variations. -/
private theorem norm_remainder_K_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ Debye.liftDomain)
    (hinfinity : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atTop)
    (hargument : Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 0))
    (hprogressive : AntitoneOn (fun t => (ν * Debye.phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => Debye.coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => Debye.coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖Debye.remainder 1 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  intro V
  have himg (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : γ s ∈ Debye.liftDomain :=
    himage (mem_image_of_mem _ hs)
  have he : secondKindError ν n (γ 1) =
      secondKindCompanion ν n (γ 1) - secondKindFluxCorrection ν n (γ 1) := by
    simp [secondKindCompanion]
  have hb : |(0 : ℝ)| < π / 2 := by simpa only [abs_zero] using half_pos Real.pi_pos
  have hνb : 0 < (ν * exp ((0 : ℝ) * I)).re := by
    simpa only [ofReal_zero, zero_mul, exp_zero, mul_one] using hν
  rw [← secondKindError_eq_remainder ν n (himg 1 ⟨zero_lt_one, le_rfl⟩), he]
  refine (norm_sub_le _ _).trans ?_
  exact (secondKindDrivenNorm_le hν hn hγ hregular himg hinfinity hb hνb hargument hprogressive
    (hvariation 1 (by simp)) (hvariation n (by simp))).trans_eq (by
      change 2 / ‖ν‖ ^ n * V n * Real.exp (2 / ‖ν‖ * V 1) =
        2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n
      rw [show 2 / ‖ν‖ * V 1 = 2 * V 1 / ‖ν‖ by ring]
      ring)

end DLMF.Bessel.Debye.ComplexExpansion
