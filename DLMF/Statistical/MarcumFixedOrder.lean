/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
public import DLMF.Bessel.LogarithmicAsymptotics
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.Confluent.Basic.IncompleteGamma

import DLMF.Bessel.Basic.Equation
import DLMF.Statistical.MarcumDerivatives
import DLMF.Statistical.MarcumRayLimits
import DLMF.Confluent.IncompleteGamma
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Marcum function for large `xy` at fixed order (Temme §11.4)

Temme, *Special Functions* (1996), Chapter 11, equations (11.66)–(11.80), pages 300–303. With
`ξ = 2√(xy)`, `ρ = √(y/x)` and the damping `σ = (ρ-1)²/(2ρ)`, the Marcum functions are
combinations of the damped Bessel tails `F_ν(ξ,σ) = ∫_ξ^∞ e^{-(1+σ)t} I_ν(t) dt`. Inserting the
large-argument expansion of `e^{-t} I_ν(t)` gives an expansion in the incomplete Gamma moments
`φₙ(ξ,σ) = ∫_ξ^∞ e^{-σt} t^{-n-1/2} dt`, uniform in `σ > 0`. The tails converge only for
`σ > 0`; at `σ = 0` (on the diagonal `x = y`) the combinations are taken as limits.

## Main definitions

* `Real.marcumXi`, `Real.marcumRho`, `Real.marcumSigma`: `ξ`, `ρ` and `σ`.
* `marcumBesselTail`: the damped Bessel tail `F_ν(ξ,σ)`.
* `Real.marcumTransitionMoment`: the moment `φₙ(ξ,σ)`.
* `marcumBesselCoefficient`: the coefficients of the expansion of `e^{-t} I_ν(t)`.

## Main results

* `marcumQ_eq_besselTail`, `marcumP_eq_besselTail`: `Q_μ` for `y > x` and `P_μ` for `y < x` as
  combinations of `F_{μ-1}` and `F_μ` (Temme (11.72)), with their diagonal limits.
* `marcumBesselCoefficient_succ`: the coefficient recursion (11.74).
* `Real.marcumTransitionMoment_eq_upperIncompleteGamma`, `Real.marcumTransitionMoment_succ`,
  `Real.marcumTransitionMoment_zero`: (11.75)–(11.77).
* `norm_marcumBesselTail_sub_sum_le`, `exists_marcumBesselTail_uniform_remainder`: the
  expansion of `F_ν` with a remainder bound uniform in `σ > 0`.
* `marcumQ_besselTail_leading_term`: the leading term `ρ^{μ-1/2} erfc(√y - √x)/2`
  (Temme (11.78)–(11.80)).
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset Asymptotics
open scoped Real Topology

namespace DLMF.Statistical

open DLMF.Bessel

/-- The large parameter `ξ = 2√(xy)` of the Marcum expansions (Temme (11.66)). -/
@[expose]
def Real.marcumXi (x y : ℝ) : ℝ := 2 * _root_.Real.sqrt (x * y)

/-- The ratio `ρ = √(y/x)`; the transition `x = y` is `ρ = 1` (Temme (11.66)). -/
@[expose]
def Real.marcumRho (x y : ℝ) : ℝ := _root_.Real.sqrt (y / x)

/-- The damping parameter `σ = (ρ-1)²/(2ρ)`, nonnegative for `ρ > 0` and zero exactly at
`ρ = 1` (Temme (11.71)). -/
@[expose]
def Real.marcumSigma (x y : ℝ) : ℝ :=
  (Real.marcumRho x y - 1) ^ 2 / (2 * Real.marcumRho x y)

/-- The defining formula of `ξ`. -/
theorem Real.marcumXi_def (x y : ℝ) :
    Real.marcumXi x y = 2 * _root_.Real.sqrt (x * y) := rfl

/-- The defining formula of `ρ`. -/
theorem Real.marcumRho_def (x y : ℝ) :
    Real.marcumRho x y = _root_.Real.sqrt (y / x) := rfl

/-- The defining formula of `σ`. -/
theorem Real.marcumSigma_def (x y : ℝ) :
    Real.marcumSigma x y =
      (Real.marcumRho x y - 1) ^ 2 / (2 * Real.marcumRho x y) := rfl

/-- The damped Bessel tail `F_ν(ξ,σ) = ∫_ξ^∞ e^{-(1+σ)t} I_ν(t) dt` (Temme (11.70)–(11.71)).
The Bochner integral converges for `ξ > 0` and `σ > 0`
(`integrableOn_marcumBesselTail_kernel`); at `σ = 0` it diverges and the value is `0`. -/
@[expose]
def marcumBesselTail (ν ξ σ : ℝ) : ℂ :=
  ∫ t in Ioi ξ, exp (-((1 + σ) * t : ℝ)) * DLMF.Bessel.besselI ν t

/-- The defining integral of the damped Bessel tail. -/
theorem marcumBesselTail_def (ν ξ σ : ℝ) :
    marcumBesselTail ν ξ σ =
      ∫ t in Ioi ξ, exp (-((1 + σ) * t : ℝ)) * DLMF.Bessel.besselI ν t := rfl

/-- The moment `φₙ(ξ,σ) = ∫_ξ^∞ e^{-σt} t^{-n-1/2} dt`, an incomplete Gamma function
(Temme (11.75)); it converges for `ξ > 0` and `σ > 0`. -/
@[expose]
def Real.marcumTransitionMoment (n : ℕ) (ξ σ : ℝ) : ℝ :=
  ∫ t in Ioi ξ, _root_.Real.exp (-σ * t) * t ^ (-(n : ℝ) - 1 / 2)

/-- The defining integral of the moment `φₙ`. -/
theorem Real.marcumTransitionMoment_def (n : ℕ) (ξ σ : ℝ) :
    Real.marcumTransitionMoment n ξ σ =
      ∫ t in Ioi ξ, _root_.Real.exp (-σ * t) * t ^ (-(n : ℝ) - 1 / 2) := rfl

/-- The coefficients `(-1)ⁿ aₙ(ν)` of the large-argument expansion
`e^{-t} I_ν(t) ∼ (2πt)^{-1/2} ∑ (-1)ⁿ aₙ(ν) t^{-n}` (Temme (11.74)), with the Hankel coefficients
`aₙ(ν) = DLMF.Bessel.largeArgumentCoefficient ν n` (DLMF 10.17.1). -/
@[expose]
def marcumBesselCoefficient (ν : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * DLMF.Bessel.largeArgumentCoefficient ν n

/-- The defining formula of the Marcum Bessel coefficients. -/
theorem marcumBesselCoefficient_def (ν : ℝ) (n : ℕ) :
    marcumBesselCoefficient ν n =
      (-1 : ℂ) ^ n * DLMF.Bessel.largeArgumentCoefficient ν n := rfl

/-- Modified Bessel function scaled by exp(−t) times the square root of 2πt. -/
private def marcumScaledBessel (ν t : ℝ) : ℂ :=
  (_root_.Real.sqrt (2 * π * t) : ℂ) * (exp (-(t : ℂ)) * besselI ν t)

/-- Remainder bound for the fixed-order expansion of the scaled Bessel function. -/
private theorem marcumScaledBessel_sub_sum_isBigO (ν : ℝ) (N : ℕ) :
    (fun t : ℝ => marcumScaledBessel ν t -
        ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n) =O[atTop]
      fun t : ℝ => (t : ℂ) ^ (-(N : ℤ)) := by
  have hExp := hasAsymptoticExpansion_besselI_sector (ν : ℂ) (δ := 1) one_pos
  have H := (hasAsymptoticExpansion_iff.mp hExp N).comp_tendsto
    (tendsto_ofReal_atTop_sectorAtTop (δ := 1) le_rfl)
  refine H.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs : (_root_.Real.sqrt (2 * π * t) : ℂ) =
      (_root_.Real.sqrt π : ℂ) * (2 * (t : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← _root_.Real.sqrt_eq_rpow,
      ← ofReal_mul, ← _root_.Real.sqrt_mul _root_.Real.pi_pos.le]
    congr 2
    ring
  simp only [Function.comp_apply, marcumScaledBessel]
  rw [hs]
  simp only [mul_assoc]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [marcumBesselCoefficient_def, smul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
  ring

/-- The scaled Bessel function tends to one at infinity. -/
private theorem tendsto_marcumScaledBessel (ν : ℝ) :
    Tendsto (marcumScaledBessel ν) atTop (𝓝 1) := by
  have hi : Tendsto (fun t : ℝ => ((t : ℂ) ^ (-(1 : ℤ)))) atTop (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    simpa only [ofReal_inv, ofReal_zero, zpow_neg, zpow_one] using H
  have h := (marcumScaledBessel_sub_sum_isBigO ν 1).trans_tendsto hi
  simp only [sum_range_one, marcumBesselCoefficient_def, largeArgumentCoefficient_zero,
    pow_zero, one_mul, div_one] at h
  have H := h.add (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop))
  simpa only [sub_add_cancel, zero_add] using H

/-- Norm formula for the scaled Bessel function. -/
private theorem norm_marcumScaledBessel (ν t : ℝ) :
    ‖marcumScaledBessel ν t‖ =
      _root_.Real.sqrt (2 * π * t) * ‖exp (-(t : ℂ)) * besselI ν t‖ := by
  rw [marcumScaledBessel, norm_mul, norm_real, _root_.Real.norm_of_nonneg (by positivity)]

/-- Continuity of the exponentially damped Bessel function on the positive ray. -/
private theorem continuousOn_damped_besselI (ν σ : ℝ) :
    ContinuousOn (fun t : ℝ => exp (-((1 + σ) * t : ℝ)) * besselI ν t) (Ioi 0) := by
  have hbel : ContinuousOn (fun t : ℝ => besselI (ν : ℂ) (t : ℂ)) (Ioi 0) := by
    intro t ht
    have hz : (t : ℂ) ∈ slitPlane := Or.inl (show 0 < t from ht)
    exact ((analyticAt_besselI (ν : ℂ) hz).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have he : Continuous (fun t : ℝ => exp (-((1 + σ) * t : ℝ))) := by
    simp_rw [← ofReal_neg, ← ofReal_exp]
    fun_prop
  exact he.continuousOn.mul hbel

/-- For `ξ > 0` and `σ > 0` the integrand `e^{-(1+σ)t} I_ν(t)` of the damped Bessel tail is
integrable on `(ξ, ∞)` (Temme (11.70)). -/
theorem integrableOn_marcumBesselTail_kernel (ν : ℝ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => exp (-((1 + σ) * t : ℝ)) *
      DLMF.Bessel.besselI ν t) (Ioi ξ) := by
  let f : ℝ → ℂ := fun t => exp (-((1 + σ) * t : ℝ)) * besselI ν t
  have htend : Tendsto (fun t => ‖marcumScaledBessel ν t‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [norm_one] using (tendsto_marcumScaledBessel ν).norm
  obtain ⟨A, hA⟩ := (eventually_atTop.mp
    (htend.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)))
  let B := max ξ (max A (1 / (2 * π)))
  have hξB : ξ ≤ B := le_max_left _ _
  have hAB : A ≤ B := (le_max_left A _).trans (le_max_right ξ _)
  have hBB : 1 / (2 * π) ≤ B := (le_max_right A _).trans (le_max_right ξ _)
  have hf : ContinuousOn f (Ioi (0 : ℝ)) := continuousOn_damped_besselI ν σ
  have hcompact : IntegrableOn f (Ioc ξ B) :=
    (hf.mono (show Icc ξ B ⊆ Ioi 0 from fun _ ht => hξ.trans_le ht.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hfar : IntegrableOn f (Ioi B) := by
    have hi := (integrableOn_exp_mul_Ioi (a := -σ) (neg_neg_of_pos hσ) B).const_mul 2
    have hsub : Ioi B ⊆ Ioi (0 : ℝ) := fun _ ht => hξ.trans (hξB.trans_lt ht)
    refine hi.mono' ((hf.mono hsub).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hξ.trans (hξB.trans_lt ht)
    have hs : 1 ≤ _root_.Real.sqrt (2 * π * t) := by
      have H := (div_le_iff₀ (by positivity : 0 < 2 * π)).mp (hBB.trans ht.le)
      rw [mul_comm t] at H
      simpa only [_root_.Real.sqrt_one] using _root_.Real.sqrt_le_sqrt H
    have hF : ‖exp (-(t : ℂ)) * besselI ν t‖ ≤ 2 := by
      have H := (hA t (hAB.trans ht.le)).le
      rw [norm_marcumScaledBessel ν t] at H
      exact (le_mul_of_one_le_left (norm_nonneg _) hs).trans H
    have he : -((1 + σ) * t : ℝ) = -σ * t + -t := by ring
    change ‖f t‖ ≤ 2 * _root_.Real.exp (-σ * t)
    rw [show f t = exp ((-σ * t : ℝ) : ℂ) * (exp (-(t : ℂ)) * besselI ν t) by
      unfold f; rw [← ofReal_neg, he, ofReal_add, Complex.exp_add, ofReal_neg, mul_assoc],
      norm_mul, norm_exp, ofReal_re, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hF (_root_.Real.exp_nonneg _)
  rw [← Ioc_union_Ioi_eq_Ioi hξB]
  exact hcompact.union hfar

/-- At zero damping the integrand `e^{-t} I_ν(t)`, of size `(2πt)^{-1/2}`, is not integrable on
`(ξ, ∞)` (Temme, after (11.72)). -/
theorem not_integrableOn_marcumBesselTail_kernel_zero (ν : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ¬IntegrableOn (fun t : ℝ => exp (-(t : ℂ)) * DLMF.Bessel.besselI ν t) (Ioi ξ) := by
  intro hi
  have htend : Tendsto (fun t => ‖marcumScaledBessel ν t‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [norm_one] using (tendsto_marcumScaledBessel ν).norm
  obtain ⟨A, hA⟩ := (eventually_atTop.mp (htend.eventually_const_lt
    (show (1 / 2 : ℝ) < 1 by norm_num)))
  let B := max ξ A
  have hξB : ξ ≤ B := le_max_left _ _
  have hAB : A ≤ B := le_max_right _ _
  have hB : 0 < B := hξ.trans_le hξB
  have hI := ((hi.mono_set (Ioi_subset_Ioi hξB)).norm).const_mul
    (2 * _root_.Real.sqrt (2 * π))
  have hp : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioi B) := by
    refine hI.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    · refine (show ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioi B) from
        fun t ht => (_root_.Real.continuousAt_rpow_const _ _
          (Or.inl (hB.trans ht).ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioi
    · intro t ht
      have ht0 : 0 < t := hB.trans ht
      have hs : 0 < _root_.Real.sqrt t := _root_.Real.sqrt_pos.mpr ht0
      have H := (hA t (hAB.trans ht.le)).le
      rw [norm_marcumScaledBessel ν t, _root_.Real.sqrt_mul (by positivity : 0 ≤ 2 * π)] at H
      rw [_root_.Real.norm_of_nonneg (_root_.Real.rpow_nonneg ht0.le _),
        _root_.Real.rpow_neg ht0.le, ← _root_.Real.sqrt_eq_rpow, ← one_div,
        div_le_iff₀ hs]
      nlinarith only [H]
  have H := (integrableOn_Ioi_rpow_iff hB).mp hp
  norm_num at H

/-- Damping rate (ρ − 1)²/(2ρ) on a fixed ray. -/
private def marcumRayDamping (ρ : ℝ) : ℝ := (ρ - 1) ^ 2 / (2 * ρ)

/-- Bessel kernel for the radial derivative along a ray of fixed ratio. -/
private def marcumRayKernel (μ ρ v : ℝ) : ℂ :=
  let σ := marcumRayDamping ρ
  (ρ : ℂ) ^ (μ : ℂ) / 2 *
    (exp (-((1 + σ) * v : ℝ)) * besselI ((μ - 1 : ℝ) : ℂ) v -
      (ρ : ℂ)⁻¹ * (exp (-((1 + σ) * v : ℝ)) * besselI μ v))

/-- Express the Marcum density along a fixed ray by a damped Bessel function. -/
private theorem marcumBesselDensity_fixed_rho_ray (ν : ℝ) {ρ v : ℝ}
    (hρ : 0 < ρ) (hv : 0 < v) :
    marcumBesselDensity ν ((2 * ρ)⁻¹ * v) (ρ / 2 * v) =
      (ρ : ℂ) ^ (ν : ℂ) * (exp (-((1 + marcumRayDamping ρ) * v : ℝ)) * besselI ν v) := by
  let x := (2 * ρ)⁻¹ * v
  let y := ρ / 2 * v
  have hratio : y / x = ρ ^ 2 := by dsimp only [x, y]; field_simp [hv.ne']
  have hprod : x * y = (v / 2) ^ 2 := by dsimp only [x, y]; field_simp
  have hroot : 2 * _root_.Real.sqrt (x * y) = v := by
    rw [hprod, _root_.Real.sqrt_sq (by positivity)]
    ring
  have hp : (y / x) ^ (ν / 2) = ρ ^ ν := by
    rw [hratio, ← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul hρ.le]
    change ρ ^ ((2 : ℝ) * (ν / 2)) = ρ ^ ν
    rw [show 2 * (ν / 2) = ν by ring]
  have he : -x - y = -((1 + marcumRayDamping ρ) * v) := by
    dsimp only [x, y, marcumRayDamping]
    field_simp
    ring
  change marcumBesselDensity ν x y = _
  rw [marcumBesselDensity, marcumCoeff, hp, he, hroot, ofReal_mul, ofReal_cpow hρ.le, ofReal_exp,
    mul_assoc, ofReal_neg]

/-- Derivative of Marcum Q along the ray of fixed ratio. -/
private theorem hasDerivAt_marcumQ_fixed_rho_ray {μ ρ v : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hv : 0 < v) :
    HasDerivAt (fun t => (marcumQ μ ((2 * ρ)⁻¹ * t) (ρ / 2 * t) : ℂ))
      (-marcumRayKernel μ ρ v) v := by
  have hc : 0 < (2 * ρ)⁻¹ := by positivity
  have hd : 0 < ρ / 2 := by positivity
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_marcumQ_mul_mul hμ hc hd hv)
  have he : (ρ : ℂ) ^ ((μ - 1 : ℝ) : ℂ) * (ρ : ℂ) = (ρ : ℂ) ^ (μ : ℂ) := by
    have hne := ofReal_ne_zero.mpr hρ.ne'
    calc
      _ = (ρ : ℂ) ^ ((μ - 1 : ℝ) : ℂ) * (ρ : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
      _ = _ := by
        rw [← cpow_add _ _ hne]
        congr 1
        push_cast
        ring
  have h' : HasDerivAt (fun t => (marcumQ μ ((2 * ρ)⁻¹ * t) (ρ / 2 * t) : ℂ)) _ v := h
  refine h'.congr_deriv ?_
  simp only [ofRealCLM_apply, ofReal_sub, ofReal_mul, ofReal_inv, ofReal_div, ofReal_ofNat]
  simp only [ofReal_re_marcumBesselDensity _ (mul_pos hc hv).le (mul_pos hd hv).le]
  rw [marcumBesselDensity_fixed_rho_ray _ hρ hv, marcumBesselDensity_fixed_rho_ray _ hρ hv]
  unfold marcumRayKernel
  dsimp only
  rw [show (ρ : ℂ) / 2 * ((ρ : ℂ) ^ ((μ - 1 : ℝ) : ℂ) *
      (exp (-((1 + marcumRayDamping ρ) * v : ℝ)) * besselI ((μ - 1 : ℝ) : ℂ) v)) =
      (ρ : ℂ) ^ (μ : ℂ) / 2 *
        (exp (-((1 + marcumRayDamping ρ) * v : ℝ)) * besselI ((μ - 1 : ℝ) : ℂ) v) by
    rw [← he]
    ring]
  field_simp [ofReal_ne_zero.mpr hρ.ne']
  ring

/-- Derivative of Marcum P along the ray of fixed ratio. -/
private theorem hasDerivAt_marcumP_fixed_rho_ray {μ ρ v : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hv : 0 < v) :
    HasDerivAt (fun t => (marcumP μ ((2 * ρ)⁻¹ * t) (ρ / 2 * t) : ℂ))
      (marcumRayKernel μ ρ v) v := by
  have h := (hasDerivAt_marcumQ_fixed_rho_ray hμ hρ hv).const_sub 1
  rw [neg_neg] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hv] with t ht
  have h₀ : 0 ≤ (2 * ρ)⁻¹ * t := by have : 0 < t := ht; positivity
  have h₁ := marcumP_add_marcumQ μ h₀ (ρ / 2 * t)
  have h₂ : (marcumP μ ((2 * ρ)⁻¹ * t) (ρ / 2 * t) : ℂ) +
      marcumQ μ ((2 * ρ)⁻¹ * t) (ρ / 2 * t) = 1 := by exact_mod_cast h₁
  linear_combination h₂

/-- Express the integrated ray kernel through Bessel tails. -/
private theorem marcumRayKernel_integral {μ ρ ξ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≠ 1) (hξ : 0 < ξ) :
    IntegrableOn (marcumRayKernel μ ρ) (Ioi ξ) ∧
      (∫ t in Ioi ξ, marcumRayKernel μ ρ t) =
        (ρ : ℂ) ^ (μ : ℂ) / 2 *
          (marcumBesselTail (μ - 1) ξ (marcumRayDamping ρ) -
            (ρ : ℂ)⁻¹ * marcumBesselTail μ ξ (marcumRayDamping ρ)) := by
  have hσ : 0 < marcumRayDamping ρ :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hρ₁)) (by positivity)
  have hμ := integrableOn_marcumBesselTail_kernel μ hξ hσ
  have hμ₁ := integrableOn_marcumBesselTail_kernel (μ - 1) hξ hσ
  have hi := hμ.const_mul (ρ : ℂ)⁻¹
  refine ⟨(hμ₁.sub hi).const_mul _, ?_⟩
  simp only [marcumRayKernel, MeasureTheory.integral_const_mul, integral_sub hμ₁ hi,
    marcumBesselTail_def]

/-- Recover the original variables from the ray coordinates. -/
private theorem marcumRay_coordinates {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let ρ := Real.marcumRho x y
    let ξ := Real.marcumXi x y
    0 < ρ ∧ 0 < ξ ∧ (2 * ρ)⁻¹ * ξ = x ∧ ρ / 2 * ξ = y ∧
      (1 < ρ ↔ x < y) ∧ (ρ < 1 ↔ y < x) := by
  let ρ := Real.marcumRho x y
  let ξ := Real.marcumXi x y
  have hp : 0 < ρ := _root_.Real.sqrt_pos.mpr (div_pos hy hx)
  have hξ : 0 < ξ := by unfold ξ Real.marcumXi; positivity
  have hs : ρ ^ 2 = y / x := _root_.Real.sq_sqrt (div_pos hy hx).le
  have hroot : _root_.Real.sqrt (x * y) = ρ * x := by
    rw [← _root_.Real.sqrt_sq (show 0 ≤ ρ * x by positivity), mul_pow, hs]
    congr 1
    field_simp
  have hX : (2 * ρ)⁻¹ * ξ = x := by
    rw [show ξ = 2 * (ρ * x) by simpa only [ξ, Real.marcumXi] using congrArg (2 * ·) hroot]
    field_simp
  have hY : ρ / 2 * ξ = y := by
    rw [show ξ = 2 * (ρ * x) by simpa only [ξ, Real.marcumXi] using congrArg (2 * ·) hroot]
    rw [show ρ / 2 * (2 * (ρ * x)) = ρ ^ 2 * x by ring, hs, div_mul_cancel₀ _ hx.ne']
  refine ⟨hp, hξ, hX, hY, ?_, ?_⟩
  · change 1 < _root_.Real.sqrt (y / x) ↔ x < y
    rw [_root_.Real.lt_sqrt (by norm_num), one_pow, one_lt_div hx]
  · change _root_.Real.sqrt (y / x) < 1 ↔ y < x
    rw [_root_.Real.sqrt_lt (div_pos hy hx).le (by norm_num), one_pow, div_lt_one hx]

/-- For `μ, x > 0` and `y > x`,
`Q_μ(x,y) = ρ^μ/2 · (F_{μ-1}(ξ,σ) - ρ⁻¹ F_μ(ξ,σ))` (Temme (11.72)). -/
theorem marcumQ_eq_besselTail {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hxy : x < y) :
    (marcumQ μ x y : ℂ) = (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y) -
        (Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y)) := by
  let ρ := Real.marcumRho x y
  let ξ := Real.marcumXi x y
  obtain ⟨hρ, hξ, hX, hY, hgt, _⟩ := marcumRay_coordinates hx (hx.trans hxy)
  have hρ' : 1 < ρ := hgt.mpr hxy
  obtain ⟨hi, hI⟩ := marcumRayKernel_integral (μ := μ) (ξ := ξ) hρ hρ'.ne' hξ
  have hlim := (continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_marcumQ_fixed_rho_ray hμ hρ')).neg
  have hlim' : Tendsto (fun v => -(marcumQ μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) : ℂ))
      atTop (𝓝 0) := by simpa only [Function.comp_apply, ofReal_zero, neg_zero] using hlim
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v hv => by
    simpa only [Pi.neg_def, neg_neg] using
      (hasDerivAt_marcumQ_fixed_rho_ray hμ hρ (hξ.trans_le hv)).neg)
    hi hlim'
  rw [hI, zero_sub, neg_neg, hX, hY] at h
  exact h.symm

/-- For `μ, y > 0` and `y < x`,
`P_μ(x,y) = ρ^μ/2 · (ρ⁻¹ F_μ(ξ,σ) - F_{μ-1}(ξ,σ))` (Temme (11.72)). -/
theorem marcumP_eq_besselTail {μ x y : ℝ} (hμ : 0 < μ) (hy : 0 < y) (hyx : y < x) :
    (marcumP μ x y : ℂ) = (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      ((Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y) -
        marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y)) := by
  let ρ := Real.marcumRho x y
  let ξ := Real.marcumXi x y
  obtain ⟨hρ, hξ, hX, hY, _, hlt⟩ := marcumRay_coordinates (hy.trans hyx) hy
  have hρ' : ρ < 1 := hlt.mpr hyx
  obtain ⟨hi, hI⟩ := marcumRayKernel_integral (μ := μ) hρ hρ'.ne hξ
  have hlim := continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_marcumP_fixed_rho_ray hμ hρ hρ')
  have hlim' : Tendsto (fun v => (marcumP μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) : ℂ))
      atTop (𝓝 0) := by simpa only [Function.comp_def, ofReal_zero] using hlim
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun v hv => hasDerivAt_marcumP_fixed_rho_ray hμ hρ (hξ.trans_le hv)) hi hlim'
  rw [hI, zero_sub, hX, hY] at h
  change (marcumP μ x y : ℂ) = (ρ : ℂ) ^ (μ : ℂ) / 2 *
    ((ρ : ℂ)⁻¹ * marcumBesselTail μ ξ (marcumRayDamping ρ) -
      marcumBesselTail (μ - 1) ξ (marcumRayDamping ρ))
  linear_combination h

/-- The combination of `marcumQ_eq_besselTail` tends to `Q_μ(x,x)` as `y → x⁺`, although
each tail diverges at `σ = 0` (Temme, after (11.72)). -/
theorem tendsto_marcumQ_besselTail_diagonal {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y) -
        (Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y)))
      (𝓝[>] x) (𝓝 (marcumQ μ x x : ℂ)) := by
  have hc : ContinuousAt (fun y => (marcumQ μ x y : ℂ)) x :=
    continuous_ofReal.continuousAt.comp (hasDerivAt_marcumQ_right hμ hx hx).continuousAt
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with y hy
  exact marcumQ_eq_besselTail hμ hx hy

/-- The combination of `marcumP_eq_besselTail` tends to `P_μ(x,x)` as `y → x⁻`
(Temme, after (11.72)). -/
theorem tendsto_marcumP_besselTail_diagonal {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      ((Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y) -
        marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y)))
      (𝓝[<] x) (𝓝 (marcumP μ x x : ℂ)) := by
  have hP : marcumP μ x = fun y => 1 - marcumQ μ x y := by
    funext y
    linarith [marcumP_add_marcumQ μ hx.le y]
  have hc : ContinuousAt (fun y => (marcumP μ x y : ℂ)) x := by
    rw [hP]
    exact continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub (hasDerivAt_marcumQ_right hμ hx hx).continuousAt)
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ y in 𝓝[<] x, 0 < y := (eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Iio x), hpos] with y hy hyp
  exact marcumP_eq_besselTail hμ hyp hy

/-- The zeroth Marcum Bessel coefficient is `1` (Temme (11.74)). -/
@[simp] theorem marcumBesselCoefficient_zero (ν : ℝ) : marcumBesselCoefficient ν 0 = 1 := by
  simp [marcumBesselCoefficient]

/-- The recursion `c_{n+1} = ((2n+1)² - 4ν²)/(8(n+1)) · cₙ` of the Marcum Bessel coefficients
(Temme (11.74)). -/
theorem marcumBesselCoefficient_succ (ν : ℝ) (n : ℕ) :
    marcumBesselCoefficient ν (n + 1) =
      (((2 * (n : ℂ) + 1) ^ 2 - 4 * (ν : ℂ) ^ 2) / (8 * (n + 1))) *
        marcumBesselCoefficient ν n := by
  rw [marcumBesselCoefficient_def, marcumBesselCoefficient_def,
    DLMF.Bessel.largeArgumentCoefficient_succ, pow_succ]
  ring

/-- For `ξ > 0` and `σ > 0` the integrand of `φₙ(ξ,σ)` is integrable on `(ξ, ∞)`
(Temme (11.75)). -/
theorem Real.integrableOn_marcumTransitionMoment_kernel (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => _root_.Real.exp (-σ * t) *
      t ^ (-(n : ℝ) - 1 / 2)) (Ioi ξ) := by
  let p : ℝ := -(n : ℝ) - 1 / 2
  have hp : p ≤ 0 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM := (integrableOn_exp_mul_Ioi (a := -σ) (neg_neg_of_pos hσ) ξ).const_mul (ξ ^ p)
  have hc : ContinuousOn (fun t : ℝ => _root_.Real.exp (-σ * t) * t ^ p) (Ioi ξ) := by
    refine (_root_.Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul ?_
    intro t ht
    exact (_root_.Real.continuousAt_rpow_const _ _ (Or.inl (hξ.trans ht).ne')).continuousWithinAt
  refine hM.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  have hnon : 0 ≤ _root_.Real.exp (-σ * t) * t ^ p :=
    mul_nonneg (_root_.Real.exp_nonneg _) (_root_.Real.rpow_nonneg (hξ.trans ht).le _)
  rw [_root_.Real.norm_of_nonneg hnon, mul_comm]
  exact mul_le_mul_of_nonneg_right (_root_.Real.rpow_le_rpow_of_nonpos hξ ht.le hp)
    (_root_.Real.exp_nonneg _)

/-- For `ξ, σ > 0`, `φₙ(ξ,σ) = σ^{n-1/2} Γ(1/2 - n, σξ)` (Temme (11.75)). -/
theorem Real.marcumTransitionMoment_eq_upperIncompleteGamma (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    (Real.marcumTransitionMoment n ξ σ : ℂ) =
      (σ ^ ((n : ℝ) - 1 / 2) : ℝ) *
        DLMF.Confluent.upperIncompleteGamma (1 / 2 - (n : ℂ)) (σ * ξ) := by
  let p : ℝ := -(n : ℝ) - 1 / 2
  let a : ℂ := 1 / 2 - (n : ℂ)
  have he : a - 1 = (p : ℂ) := by unfold a p; push_cast; ring
  have hσξ : 0 < σ * ξ := mul_pos hσ hξ
  have harg : (σ : ℂ) * (ξ : ℂ) = ((σ * ξ : ℝ) : ℂ) := ofReal_mul _ _ |>.symm
  rw [harg, DLMF.Confluent.upperIncompleteGamma_eq_integral _ hσξ]
  change ((Real.marcumTransitionMoment n ξ σ : ℝ) : ℂ) =
    ((σ ^ ((n : ℝ) - 1 / 2) : ℝ) : ℂ) *
      ∫ t in Ioi (σ * ξ), (t : ℂ) ^ (a - 1) * _root_.Real.exp (-t)
  rw [he, ← integral_comp_mul_left_Ioi'
    (fun t : ℝ => (t : ℂ) ^ (p : ℂ) * _root_.Real.exp (-t)) ξ hσ,
    Complex.real_smul, ← mul_assoc, ← integral_const_mul, Real.marcumTransitionMoment_def,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := hξ.trans ht
  have H : σ ^ ((n : ℝ) - 1 / 2) * σ * (σ * t) ^ p = t ^ p := by
    rw [_root_.Real.mul_rpow hσ.le ht0.le]
    calc σ ^ ((n : ℝ) - 1 / 2) * σ * (σ ^ p * t ^ p) =
         (σ ^ ((n : ℝ) - 1 / 2) * σ ^ p * σ) * t ^ p := by ring
      _ = _ := by
        rw [← _root_.Real.rpow_add hσ, show (n : ℝ) - 1 / 2 + p = -1 by unfold p; ring,
          _root_.Real.rpow_neg_one, inv_mul_cancel₀ hσ.ne', one_mul]
  simp only [← Complex.ofReal_cpow (mul_nonneg hσ.le ht0.le), ← Complex.ofReal_mul]
  congr 1
  rw [← H, neg_mul]
  ring

/-- For `ξ, σ > 0`, `(n + 1/2) φ_{n+1} = ξ^{-n-1/2} e^{-σξ} - σ φₙ`, by integration by parts
(Temme (11.76)). -/
theorem Real.marcumTransitionMoment_succ (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    ((n : ℝ) + 1 / 2) * Real.marcumTransitionMoment (n + 1) ξ σ =
      ξ ^ (-(n : ℝ) - 1 / 2) * _root_.Real.exp (-σ * ξ) -
        σ * Real.marcumTransitionMoment n ξ σ := by
  let a : ℂ := -(n : ℂ) - 1 / 2
  let p : ℝ := -(n : ℝ) - 1 / 2
  have hp : (p : ℂ) = a := by unfold p a; push_cast; ring
  have hx : 0 < σ * ξ := mul_pos hσ hξ
  have hrec := DLMF.Confluent.upperIncompleteGamma_add_one a
    (z := ((σ * ξ : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr hx.ne')
  rw [← hp, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at hrec
  have h1 := Real.marcumTransitionMoment_eq_upperIncompleteGamma n hξ hσ
  have h2 := Real.marcumTransitionMoment_eq_upperIncompleteGamma (n + 1) hξ hσ
  have hpar : (1 / 2 - (n : ℂ)) = (p : ℂ) + 1 := by rw [hp]; unfold a; ring
  have hpar' : (1 / 2 - ((n + 1 : ℕ) : ℂ)) = (p : ℂ) := by
    rw [hp]
    unfold a
    push_cast
    ring
  rw [hpar, ← Complex.ofReal_mul] at h1
  rw [hpar', ← Complex.ofReal_mul] at h2
  let S : ℝ := σ ^ ((n : ℝ) + 1 / 2)
  have hS : S = σ * σ ^ ((n : ℝ) - 1 / 2) := by
    unfold S
    rw [show (n : ℝ) + 1 / 2 = 1 + ((n : ℝ) - 1 / 2) by ring,
      _root_.Real.rpow_add hσ, _root_.Real.rpow_one]
  have h2' : ((Real.marcumTransitionMoment (n + 1) ξ σ : ℝ) : ℂ) =
      (S : ℂ) * DLMF.Confluent.upperIncompleteGamma (p : ℂ) (↑(σ * ξ)) := by
    convert h2 using 2
    exact_mod_cast (show S = σ ^ ((↑(n + 1) : ℝ) - 1 / 2) by
      unfold S; push_cast; ring_nf)
  have h3 : S * (σ * ξ) ^ p = ξ ^ p := by
    unfold S
    rw [_root_.Real.mul_rpow hσ.le hξ.le, ← mul_assoc, ← _root_.Real.rpow_add hσ,
      show (n : ℝ) + 1 / 2 + p = 0 by unfold p; ring, _root_.Real.rpow_zero, one_mul]
  have hrec' := congrArg (fun w : ℂ => (S : ℂ) * w) hrec
  have h4 : (S : ℂ) * DLMF.Confluent.upperIncompleteGamma ((p : ℂ) + 1) (↑(σ * ξ)) =
      (σ : ℂ) * ((Real.marcumTransitionMoment n ξ σ : ℝ) : ℂ) := by
    rw [h1, hS, ofReal_mul, mul_assoc]
  have h3C : (S : ℂ) * (((σ * ξ) ^ p : ℝ) : ℂ) = ((ξ ^ p : ℝ) : ℂ) := by
    rw [← ofReal_mul, h3]
  rw [h4, mul_add, ← mul_assoc (S : ℂ) (p : ℂ), mul_comm (S : ℂ) (p : ℂ),
    mul_assoc, ← h2', ← mul_assoc, h3C] at hrec'
  have H := congrArg Complex.re hrec'
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re] at H
  unfold p at H
  rw [← neg_mul] at H
  linear_combination H

/-- For `ξ, σ > 0`, `φ₀(ξ,σ) = √(π/σ) erfc(√(σξ))` (Temme (11.77)). -/
theorem Real.marcumTransitionMoment_zero {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    (Real.marcumTransitionMoment 0 ξ σ : ℂ) =
      _root_.Real.sqrt (π / σ) *
        DLMF.Confluent.erfc (_root_.Real.sqrt (σ * ξ)) := by
  rw [Real.marcumTransitionMoment_eq_upperIncompleteGamma 0 hξ hσ]
  simp only [Nat.cast_zero, sub_zero, zero_sub]
  have hs : 0 < σ * ξ := mul_pos hσ hξ
  have he : (σ : ℂ) * (ξ : ℂ) = ((_root_.Real.sqrt (σ * ξ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, _root_.Real.sq_sqrt hs.le, Complex.ofReal_mul]
  rw [he, DLMF.Confluent.upperIncompleteGamma_one_half_sq (_root_.Real.sqrt_pos.mpr hs),
    ← mul_assoc, ← ofReal_mul, _root_.Real.sqrt_div (by positivity : 0 ≤ π),
    _root_.Real.rpow_neg hσ.le, ← _root_.Real.sqrt_eq_rpow, div_eq_mul_inv,
    mul_comm (√σ)⁻¹ (√π)]

/-- If the `N`-term large-argument expansion of `e^{-t} I_ν(t)` has error at most
`M t^{-N-1/2}` for `t ≥ ξ`, then the `N`-term expansion of `F_ν(ξ,σ)` in the moments `φₙ` has
error at most `M φ_N(ξ,σ)`, for every `σ > 0` (Temme (11.73)–(11.76)). -/
theorem norm_marcumBesselTail_sub_sum_le {ν ξ σ M : ℝ} {N : ℕ}
    (hξ : 0 < ξ) (hσ : 0 < σ)
    (hbound : ∀ t : ℝ, ξ ≤ t →
      ‖exp (-(t : ℂ)) * DLMF.Bessel.besselI ν t -
        (_root_.Real.sqrt (2 * π * t) : ℂ)⁻¹ *
          ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n‖ ≤
        M * t ^ (-(N : ℝ) - 1 / 2)) :
    ‖marcumBesselTail ν ξ σ - (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
      ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ‖ ≤
        M * Real.marcumTransitionMoment N ξ σ := by
  -- The pointwise bound already incorporates the constant; retain its stated sign.
  let f : ℝ → ℂ := fun t => exp (-((1 + σ) * t : ℝ)) * besselI ν t
  let C : ℂ := (_root_.Real.sqrt (2 * π) : ℂ)⁻¹
  let P (n : ℕ) (t : ℝ) := _root_.Real.exp (-σ * t) * t ^ (-(n : ℝ) - 1 / 2)
  let g (n : ℕ) (t : ℝ) := (C * marcumBesselCoefficient ν n) * (P n t : ℂ)
  have hg (n : ℕ) : IntegrableOn (g n) (Ioi ξ) := by
    exact (Real.integrableOn_marcumTransitionMoment_kernel n hξ hσ).ofReal.const_mul _
  have hsum : (∫ t in Ioi ξ, ∑ n ∈ range N, g n t) =
      C * ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ := by
    rw [integral_finsetSum _ (fun n _ => hg n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold g
    rw [integral_const_mul, integral_complex_ofReal, mul_assoc]
    rfl
  have hf := integrableOn_marcumBesselTail_kernel ν hξ hσ
  have hF : IntegrableOn (fun t => f t - ∑ n ∈ range N, g n t) (Ioi ξ) :=
    hf.sub (integrable_finsetSum _ (fun n _ => hg n))
  have hi : IntegrableOn (fun t => M * P N t) (Ioi ξ) :=
    (Real.integrableOn_marcumTransitionMoment_kernel N hξ hσ).const_mul M
  have hpoint (t : ℝ) (ht : t ∈ Ioi ξ) :
      ‖f t - ∑ n ∈ range N, g n t‖ ≤ M * P N t := by
    have ht0 : 0 < t := hξ.trans ht
    have he : f t = (_root_.Real.exp (-σ * t) : ℂ) * (exp (-(t : ℂ)) * besselI ν t) := by
      unfold f
      rw [ofReal_exp, ← ofReal_neg,
        show -((1 + σ) * t : ℝ) = -σ * t + -t by ring,
        ofReal_add, Complex.exp_add, ofReal_neg, mul_assoc]
    have hnormalize (n : ℕ) : (t ^ (-(n : ℝ) - 1 / 2) : ℝ) =
        (_root_.Real.sqrt t * t ^ n)⁻¹ := by
      rw [show -(n : ℝ) - 1 / 2 = -(1 / 2 + (n : ℝ)) by ring,
        _root_.Real.rpow_neg ht0.le, _root_.Real.rpow_add ht0,
        ← _root_.Real.sqrt_eq_rpow, _root_.Real.rpow_natCast]
    have hsum' : (∑ n ∈ range N, g n t) = (_root_.Real.exp (-σ * t) : ℂ) *
        ((_root_.Real.sqrt (2 * π * t) : ℂ)⁻¹ *
          ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [g, P, C]
      rw [hnormalize, _root_.Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
      push_cast
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring
    rw [he, hsum', ← mul_sub, norm_mul, norm_real,
      _root_.Real.norm_of_nonneg (_root_.Real.exp_nonneg _)]
    unfold P
    calc _ ≤ _root_.Real.exp (-σ * t) * (M * t ^ (-(N : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (hbound t ht.le) (_root_.Real.exp_nonneg _)
      _ = _ := by ring
  change ‖(∫ t in Ioi ξ, f t) -
    C * ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ‖ ≤ _
  rw [← hsum, ← integral_sub hf (integrable_finsetSum _ (fun n _ => hg n))]
  calc ‖∫ t in Ioi ξ, f t - ∑ n ∈ range N, g n t‖ ≤
      ∫ t in Ioi ξ, ‖f t - ∑ n ∈ range N, g n t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi ξ, M * P N t := setIntegral_mono_on hF.norm hi measurableSet_Ioi hpoint
    _ = M * Real.marcumTransitionMoment N ξ σ := integral_const_mul _ _

/-- The expansion of the damped Bessel tail is uniform in the damping: for every `ν` and `N`
there are `M, R > 0` with `‖F_ν(ξ,σ) - (2π)^{-1/2} ∑_{n<N} cₙ φₙ(ξ,σ)‖ ≤ M φ_N(ξ,σ)` for
`ξ ≥ R` and all `σ > 0` (Temme (11.73)–(11.80)). -/
theorem exists_marcumBesselTail_uniform_remainder (ν : ℝ) (N : ℕ) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ ∀ ξ σ : ℝ, R ≤ ξ → 0 < σ →
      ‖marcumBesselTail ν ξ σ - (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
        ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ‖ ≤
          M * Real.marcumTransitionMoment N ξ σ := by
  obtain ⟨C, hC, hO⟩ := (marcumScaledBessel_sub_sum_isBigO ν N).exists_pos
  obtain ⟨A, hA⟩ := eventually_atTop.mp hO.bound
  let R : ℝ := max A 1
  let S : ℝ := _root_.Real.sqrt (2 * π)
  have hS : 0 < S := _root_.Real.sqrt_pos.mpr (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C / S, R, div_pos hC hS, hR, fun ξ σ hξ hσ => ?_⟩
  apply norm_marcumBesselTail_sub_sum_le (hR.trans_le hξ) hσ
  intro t ht
  have ht0 : 0 < t := hR.trans_le (hξ.trans ht)
  let s := _root_.Real.sqrt (2 * π * t)
  have hs : 0 < s := _root_.Real.sqrt_pos.mpr (by positivity)
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have he : (s : ℂ)⁻¹ * (marcumScaledBessel ν t -
        ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n) =
      exp (-(t : ℂ)) * DLMF.Bessel.besselI ν t -
        (s : ℂ)⁻¹ * ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n := by
    unfold marcumScaledBessel
    rw [mul_sub, ← mul_assoc, show (s : ℂ)⁻¹ * (_root_.Real.sqrt (2 * π * t) : ℂ) = 1
      from inv_mul_cancel₀ hs0, one_mul]
  rw [← he, norm_mul, norm_inv, norm_real, _root_.Real.norm_of_nonneg hs.le]
  have H := hA t ((le_max_left A (1 : ℝ)).trans (hξ.trans ht))
  rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_real,
    _root_.Real.norm_of_nonneg ht0.le] at H
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hs.le)).trans_eq ?_
  unfold s S
  rw [_root_.Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
    show -(N : ℝ) - 1 / 2 = -((N : ℝ) + 1 / 2) by ring,
    _root_.Real.rpow_neg ht0.le, _root_.Real.rpow_add ht0,
    _root_.Real.rpow_natCast, ← _root_.Real.sqrt_eq_rpow, div_eq_mul_inv]
  simp only [mul_inv_rev]
  ring

/-- The leading term of `marcumQ_eq_besselTail`: for real `μ` and `0 < x < y`,
`ρ^μ/2 (1 - ρ⁻¹) (2π)^{-1/2} φ₀(ξ,σ) = ρ^{μ-1/2} erfc(√y - √x)/2` (Temme (11.78)–(11.80)). -/
theorem marcumQ_besselTail_leading_term {μ x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (1 - (Real.marcumRho x y : ℂ)⁻¹) * (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
        Real.marcumTransitionMoment 0 (Real.marcumXi x y) (Real.marcumSigma x y) =
      (Real.marcumRho x y : ℂ) ^ ((μ : ℂ) - 1 / 2) *
        DLMF.Confluent.erfc (_root_.Real.sqrt y - _root_.Real.sqrt x) / 2 := by
  -- The leading coefficient calculation holds for all real orders.
  let a := _root_.Real.sqrt x
  let b := _root_.Real.sqrt y
  let r := Real.marcumRho x y
  let ξ := Real.marcumXi x y
  let σ := Real.marcumSigma x y
  have hy : 0 < y := hx.trans hxy
  have ha : 0 < a := _root_.Real.sqrt_pos.mpr hx
  have hab : a < b := _root_.Real.sqrt_lt_sqrt hx.le hxy
  have hr : r = b / a := by
    unfold r a b
    rw [Real.marcumRho_def, _root_.Real.sqrt_div hy.le]
  have hr1 : 1 < r := by rw [hr]; exact (lt_div_iff₀ ha).mpr (by simpa using hab)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hξ : 0 < ξ := by unfold ξ; rw [Real.marcumXi_def]; positivity
  have hσe : σ = (r - 1) ^ 2 / (2 * r) := rfl
  have hσ : 0 < σ := by rw [hσe]; positivity
  have hξe : ξ = 2 * a * b := by
    unfold ξ a b
    rw [Real.marcumXi_def, _root_.Real.sqrt_mul hx.le, mul_assoc]
  have hb : 0 < b := ha.trans hab
  have hσξ : σ * ξ = (b - a) ^ 2 := by
    rw [hσe, hξe, hr]
    field_simp
  have hs : _root_.Real.sqrt (σ * ξ) = b - a := by
    rw [hσξ, _root_.Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hab)]
  have hsσ : _root_.Real.sqrt (π / σ) =
      _root_.Real.sqrt (2 * π) * _root_.Real.sqrt r / (r - 1) := by
    rw [show π / σ = (2 * π * r) / (r - 1) ^ 2 by rw [hσe]; field_simp,
      _root_.Real.sqrt_div (by positivity), _root_.Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
      _root_.Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
  have hscalar : (1 - r⁻¹) * (_root_.Real.sqrt (2 * π))⁻¹ * _root_.Real.sqrt (π / σ) =
      (_root_.Real.sqrt r)⁻¹ := by
    rw [hsσ]
    have h1 : _root_.Real.sqrt (2 * π) ≠ 0 := by positivity
    have h2 : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
    have h3 : _root_.Real.sqrt r ≠ 0 := by positivity
    field_simp
    nlinarith only [_root_.Real.sq_sqrt hr0.le]
  have hhalf : (((_root_.Real.sqrt r)⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hr0.le, _root_.Real.rpow_neg hr0.le,
      ← _root_.Real.sqrt_eq_rpow]
  have hsC : (1 - (r : ℂ)⁻¹) * (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
      (_root_.Real.sqrt (π / σ) : ℂ) = (r : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [← hhalf]
    exact_mod_cast hscalar
  change (r : ℂ) ^ (μ : ℂ) / 2 * (1 - (r : ℂ)⁻¹) * (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
      Real.marcumTransitionMoment 0 ξ σ =
    (r : ℂ) ^ ((μ : ℂ) - 1 / 2) * DLMF.Confluent.erfc (b - a) / 2
  rw [Real.marcumTransitionMoment_zero hξ hσ, hs, ofReal_sub]
  rw [sub_eq_add_neg (μ : ℂ), Complex.cpow_add _ _ (ofReal_ne_zero.mpr hr0.ne')]
  linear_combination ((r : ℂ) ^ (μ : ℂ) * DLMF.Confluent.erfc ((b : ℂ) - a) / 2) * hsC

end DLMF.Statistical
