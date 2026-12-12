/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.SpecialFunctions.Sqrt

public import DLMF.Struve.Asymptotics.TurningPointEstimates
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMF.Struve.TurningTools
import ToMathlib.Analysis.Integral.Laplace
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated

/-!
# The turning-point estimate and the real phase of the scaled Anger–Weber function

The main Laplace estimate behind DLMF 11.11.16 at the turning point, and the real phase of the
inner region with its saddle and Taylor bound.


## Main definitions

* `ScaledAnger.realPhase`: the real phase `φ(s) = λs - arsinh s` of `𝐀_{-ν}(λν)` on the positive
  axis.

## Main results

* `ScaledAnger.turning_estimate`: the main estimate behind DLMF 11.11.16.
* `ScaledAnger.const_turning`, `ScaledAnger.turning_rhs`: the constant
  `π⁻¹ Γ(4/3) 6^{1/3} = 2^{4/3}/(3^{7/6} Γ(2/3))` and the right-hand side of DLMF 11.11.16 as the
  Gamma-integral leading term.
* `ScaledAnger.realPhase_taylor`: the quadratic Taylor bound at the saddle.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Struve

open DLMF.Bessel

section StruveScaled

open scoped Interval

/-- The real part of the cubic coefficient `ν e^{-3ia}/6`, `ν = ρ e^{2ia}`, of the turning-point
phase is `ρ cos a / 6`. -/
private theorem ScaledAnger.re_turningCoeff (a ρ : ℝ) :
    ((ρ : ℂ) * exp ((2 * a : ℝ) * I) * exp (((-a : ℝ) : ℂ) * I) ^ 3 / 6).re =
      ρ * Real.cos a / 6 := by
  have hνE3 : (ρ : ℂ) * exp ((2 * a : ℝ) * I) * exp (((-a : ℝ) : ℂ) * I) ^ 3 =
      ((ρ : ℝ) : ℂ) * exp (((-a : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [hνE3, show ((ρ : ℝ) : ℂ) * exp (((-a : ℝ) : ℂ) * I) / 6 =
    ((ρ / 6 : ℝ) : ℂ) * exp (((-a : ℝ) : ℂ) * I) by push_cast; ring, re_ofReal_mul,
    exp_ofReal_mul_I_re, Real.cos_neg]
  ring

set_option maxHeartbeats 400000 in
/-- Pointwise bound behind DLMF 11.11.16: on the rotated ray, the turning-point integrand differs
from its cubic model `exp(-ν (r e^{-ia})³/6)` by at most
`(e^{-βr³} + e^{-βr}) (K r + ρ K₅ r⁵)`, where `β = c₀ρ/24` and `K₅ = (1/2 + K)/5`. -/
private theorem ScaledAnger.norm_turningIntegrand_sub_le {a : ℝ} (ha : |a| < π / 2) {K c0 : ℝ}
    (hK0 : 0 ≤ K) (hc0 : 0 < c0) (hc0a : c0 ≤ Real.cos a)
    (hK : ∀ s : ℝ, 0 ≤ s →
      ‖(1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K ∧
      ‖1 - (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K * s)
    {ρ r : ℝ} (hρ0 : 0 < ρ) (hr : 0 < r) :
    ‖exp (-((ρ : ℂ) * exp ((2 * a : ℝ) * I) *
          ScaledAnger.phase 1 ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)))) *
        (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ)) -
      exp (-(((ρ : ℂ) * exp ((2 * a : ℝ) * I) * exp (((-a : ℝ) : ℂ) * I) ^ 3 / 6) *
        (r : ℂ) ^ 3))‖ ≤
      (Real.exp (-(c0 / 24 * ρ * r ^ 3)) + Real.exp (-(c0 / 24 * ρ * r))) *
        (K * r + ρ * ((1 / 2 + K) / 5) * r ^ 5) := by
  have hCre := ScaledAnger.re_turningCoeff a ρ
  have hc := ScaledAnger.cos_pos ha
  set ν : ℂ := (ρ : ℂ) * exp ((2 * a : ℝ) * I) with hν
  set E : ℂ := exp (((-a : ℝ) : ℂ) * I) with hE
  set κ : ℝ := c0 / 24 with hκ
  set K₅ : ℝ := (1 / 2 + K) / 5
  set β : ℝ := κ * ρ with hβ
  set C : ℂ := ν * E ^ 3 / 6 with hC
  set q : ℝ → ℂ := fun s => (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))
  set Ψ : ℝ → ℂ := fun s => ScaledAnger.phase 1 ((s : ℂ) * E) with hΨ
  set X : ℝ := Real.exp (-(c0 * ρ * (r ^ 3 / (12 * (1 + r ^ 2))))) with hX
  have hre := ScaledAnger.re_phase_one_ge ha hρ0.le hr.le
  rw [← hν] at hre
  have hA : (-(ν * Ψ r)).re ≤ -(c0 * ρ * (r ^ 3 / (12 * (1 + r ^ 2)))) := by
    rw [neg_re]; simp only [hΨ, hE]
    have : c0 * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) ≤
        Real.cos a * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) := by gcongr
    linarith
  have hB : (-(C * (r : ℂ) ^ 3)).re ≤ -(c0 * ρ * (r ^ 3 / (12 * (1 + r ^ 2)))) := by
    rw [neg_re, ← ofReal_pow, re_mul_ofReal, hCre, neg_le_neg_iff]
    have h1 : r ^ 3 / (12 * (1 + r ^ 2)) ≤ r ^ 3 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_nonneg hr.le 3, mul_nonneg (pow_nonneg hr.le 3) (sq_nonneg r)]
    calc c0 * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) ≤ Real.cos a * ρ * (r ^ 3 / 6) := by gcongr
      _ = _ := by ring
  have hsplit : exp (-(ν * ScaledAnger.phase 1 ((r : ℂ) * E))) *
        (1 + ((r : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ)) - exp (-(C * (r : ℂ) ^ 3)) =
      exp (-(ν * Ψ r)) * (q r - 1) + (exp (-(ν * Ψ r)) - exp (-(C * (r : ℂ) ^ 3))) := by
    simp only [Ψ, q]; ring
  have h1 : ‖exp (-(ν * Ψ r))‖ ≤ X := by
    rw [norm_exp]; exact Real.exp_le_exp.2 hA
  have h2 : ‖q r - 1‖ ≤ K * r := by rw [norm_sub_rev]; exact (hK r hr.le).2
  have hcube := ScaledAnger.phase_one_sub_cube ha (fun s hs => (hK s hs).1) hr.le
  have h3 : ‖-(ν * Ψ r) - -(C * (r : ℂ) ^ 3)‖ ≤ ρ * (K₅ * r ^ 5) := by
    have : -(ν * Ψ r) - -(C * (r : ℂ) ^ 3) = -(ν * (ScaledAnger.phase 1 ((r : ℂ) * E) -
        ((r : ℂ) * E) ^ 3 / 6)) := by
      simp only [hΨ, hC]; ring
    rw [this, norm_neg, norm_mul, hν, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left hcube hρ0.le
  have h4 := ScaledAnger.norm_exp_sub_exp_le hA hB
  have hXs := ScaledAnger.exp_split hc0.le hρ0.le hr.le
  rw [hsplit]
  calc ‖exp (-(ν * Ψ r)) * (q r - 1) + (exp (-(ν * Ψ r)) - exp (-(C * (r : ℂ) ^ 3)))‖
      ≤ ‖exp (-(ν * Ψ r))‖ * ‖q r - 1‖ + ‖-(ν * Ψ r) - -(C * (r : ℂ) ^ 3)‖ * X := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr
    _ ≤ X * (K * r) + ρ * (K₅ * r ^ 5) * X := by gcongr
    _ = X * (K * r + ρ * K₅ * r ^ 5) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa [hX, hβ, hκ, mul_assoc] using hXs

/-- The majorant `(e^{-βr³} + e^{-βr}) (K r + M r⁵)` of the turning-point estimate is integrable
on `r > 0`, with integral `K β^{-2/3} Γ(2/3)/3 + M/(3β²) + K/β² + 120 M/β⁶`. -/
private theorem ScaledAnger.integrableOn_and_integral_turningMajorant {β : ℝ} (hβ0 : 0 < β)
    (K M : ℝ) :
    IntegrableOn (fun r : ℝ => (Real.exp (-(β * r ^ 3)) + Real.exp (-(β * r))) *
        (K * r + M * r ^ 5)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), (Real.exp (-(β * r ^ 3)) + Real.exp (-(β * r))) *
        (K * r + M * r ^ 5) =
      (K * (β ^ (-(2 / 3 : ℝ)) * (1 / 3) * Real.Gamma (2 / 3)) + M * (1 / (3 * β ^ 2))) +
        (K * (1 / β ^ 2) + M * (120 / β ^ 6)) := by
  obtain ⟨i31, e31⟩ := ScaledAnger.integral_pow_exp_cube 1 hβ0
  obtain ⟨i35, e35⟩ := ScaledAnger.integral_pow_exp_cube 5 hβ0
  obtain ⟨i11, e11⟩ := ScaledAnger.integral_pow_exp 1 hβ0
  obtain ⟨i15, e15⟩ := ScaledAnger.integral_pow_exp 5 hβ0
  have hsplitH : ∀ r : ℝ, (Real.exp (-(β * r ^ 3)) + Real.exp (-(β * r))) *
      (K * r + M * r ^ 5) = (K * (Real.exp (-(β * r ^ 3)) * r ^ 1) +
      M * (Real.exp (-(β * r ^ 3)) * r ^ 5)) +
      (K * (Real.exp (-(β * r)) * r ^ 1) + M * (Real.exp (-(β * r)) * r ^ 5)) := by
    intro r; simp only [pow_one]; ring
  have j1 := (i31.const_mul K).add (i35.const_mul M)
  have j2 := (i11.const_mul K).add (i15.const_mul M)
  refine ⟨IntegrableOn.congr_fun (j1.add j2) (fun r _ => ?_) measurableSet_Ioi, ?_⟩
  · simp only [Pi.add_apply]; exact (hsplitH r).symm
  have k1 := integral_add (i31.const_mul K) (i35.const_mul M)
  have k2 := integral_add (i11.const_mul K) (i15.const_mul M)
  have k3 := integral_add j1 j2
  simp only [Pi.add_apply] at k3
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r _ => hsplitH r), k3, k1, k2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    e31, e35, e11, e15]
  have g2 : Real.Gamma ((((5 : ℕ) : ℝ) + 1) / 3) = 1 := by
    rw [show (((5 : ℕ) : ℝ) + 1) / 3 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have b2 : β ^ (-(((5 : ℕ) : ℝ) + 1) / 3) = 1 / β ^ 2 := by
    rw [show (-(((5 : ℕ) : ℝ) + 1) / 3) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ0.le,
      Real.rpow_natCast, one_div]
  rw [g2, b2, show (-(((1 : ℕ) : ℝ) + 1) / 3) = -(2 / 3 : ℝ) by norm_num,
    show (((1 : ℕ) : ℝ) + 1) / 3 = 2 / 3 by norm_num]
  norm_num [Nat.factorial]

/-- For `ρ ≥ 1` and `β = κρ`, the majorant integral of the turning-point estimate is at most
`(K (κ^{-2/3} Γ(2/3)/3 + 1/κ²) + K₅ (1/(3κ²) + 120/κ⁶)) ρ^{-2/3}`. -/
private theorem ScaledAnger.turningMajorant_le {ρ κ K K₅ : ℝ} (hρ : 1 ≤ ρ) (hκ0 : 0 < κ)
    (hK0 : 0 ≤ K) (hK₅0 : 0 ≤ K₅) :
    (K * ((κ * ρ) ^ (-(2 / 3 : ℝ)) * (1 / 3) * Real.Gamma (2 / 3)) +
        ρ * K₅ * (1 / (3 * (κ * ρ) ^ 2))) +
      (K * (1 / (κ * ρ) ^ 2) + ρ * K₅ * (120 / (κ * ρ) ^ 6)) ≤
      (K * (κ ^ (-(2 / 3 : ℝ)) * (1 / 3) * Real.Gamma (2 / 3) + 1 / κ ^ 2) +
        K₅ * (1 / (3 * κ ^ 2) + 120 / κ ^ 6)) * ρ ^ (-(2 / 3 : ℝ)) := by
  have hρ0 : 0 < ρ := by linarith
  set β : ℝ := κ * ρ with hβ
  have hm1 : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
  rw [Real.rpow_neg_one] at hm1
  have hinv : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hinv1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hp2 : 1 / β ^ 2 = 1 / κ ^ 2 * ρ⁻¹ * ρ⁻¹ := by rw [hβ]; field_simp
  have hp23 : β ^ (-(2 / 3 : ℝ)) = κ ^ (-(2 / 3 : ℝ)) * ρ ^ (-(2 / 3 : ℝ)) := by
    rw [hβ, Real.mul_rpow hκ0.le hρ0.le]
  have hr5 : ρ⁻¹ ^ 5 ≤ ρ⁻¹ := by
    calc ρ⁻¹ ^ 5 ≤ ρ⁻¹ ^ 1 := pow_le_pow_of_le_one hinv.le hinv1 (by norm_num)
      _ = ρ⁻¹ := pow_one _
  have hr2 : ρ⁻¹ * ρ⁻¹ ≤ ρ⁻¹ := by nlinarith
  set t : ℝ := ρ ^ (-(2 / 3 : ℝ))
  have e1 : ρ * K₅ * (1 / (3 * β ^ 2)) = K₅ * (1 / (3 * κ ^ 2)) * ρ⁻¹ := by
    rw [hβ]; field_simp
  have e2 : ρ * K₅ * (120 / β ^ 6) = K₅ * (120 / κ ^ 6) * ρ⁻¹ ^ 5 := by
    rw [hβ]; field_simp
  rw [hp23, e1, e2, hp2]
  have hk2 : 0 ≤ 1 / κ ^ 2 := by positivity
  have hk6 : 0 ≤ 120 / κ ^ 6 := by positivity
  have hk32 : 0 ≤ 1 / (3 * κ ^ 2) := by positivity
  have a1 : K * (1 / κ ^ 2 * ρ⁻¹ * ρ⁻¹) ≤ K * (1 / κ ^ 2) * t := by
    rw [mul_assoc (1 / κ ^ 2)]
    have := mul_le_mul_of_nonneg_left (hr2.trans hm1) (mul_nonneg hK0 hk2)
    linarith [this]
  have a2 : K₅ * (1 / (3 * κ ^ 2)) * ρ⁻¹ ≤ K₅ * (1 / (3 * κ ^ 2)) * t :=
    mul_le_mul_of_nonneg_left hm1 (mul_nonneg hK₅0 hk32)
  have a3 : K₅ * (120 / κ ^ 6) * ρ⁻¹ ^ 5 ≤ K₅ * (120 / κ ^ 6) * t :=
    mul_le_mul_of_nonneg_left (hr5.trans hm1) (mul_nonneg hK₅0 hk6)
  nlinarith [a1, a2, a3]

set_option maxHeartbeats 400000 in
/-- **The main estimate** behind DLMF 11.11.16. -/
theorem ScaledAnger.turning_estimate {a : ℝ} (ha : |a| < π / 2) {K c0 : ℝ}
    (hK0 : 0 ≤ K) (hc0 : 0 < c0)
    (hc0a : c0 ≤ Real.cos a)
    (hK : ∀ s : ℝ, 0 ≤ s →
      ‖(1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K ∧
      ‖1 - (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K * s)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ‖(∫ r in Ioi (0 : ℝ), exp (-((ρ : ℂ) * exp ((2 * a : ℝ) * I) *
          ScaledAnger.phase 1 ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)))) *
          (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))) -
      ∫ r in Ioi (0 : ℝ), exp (-(((ρ : ℂ) * exp ((2 * a : ℝ) * I) *
          exp (((-a : ℝ) : ℂ) * I) ^ 3 / 6) * (r : ℂ) ^ 3))‖ ≤
      (K * ((c0 / 24) ^ (-(2 / 3 : ℝ)) * (1 / 3) * Real.Gamma (2 / 3) + 1 / (c0 / 24) ^ 2) +
        (1 / 2 + K) / 5 * (1 / (3 * (c0 / 24) ^ 2) + 120 / (c0 / 24) ^ 6)) *
        ρ ^ (-(2 / 3 : ℝ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hc := ScaledAnger.cos_pos ha
  have hCre := ScaledAnger.re_turningCoeff a ρ
  set ν : ℂ := (ρ : ℂ) * exp ((2 * a : ℝ) * I)
  set E : ℂ := exp (((-a : ℝ) : ℂ) * I)
  set κ : ℝ := c0 / 24
  have hκ0 : 0 < κ := by positivity
  set K₅ : ℝ := (1 / 2 + K) / 5
  have hK₅0 : 0 ≤ K₅ := by positivity
  set β : ℝ := κ * ρ
  have hβ0 : 0 < β := mul_pos hκ0 hρ0
  set q : ℝ → ℂ := fun s => (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))
  set Ψ : ℝ → ℂ := fun s => ScaledAnger.phase 1 ((s : ℂ) * E)
  set F : ℝ → ℂ := fun r => exp (-(ν * Ψ r)) * q r
  set C : ℂ := ν * E ^ 3 / 6
  have hCpos : 0 < C.re := by rw [hCre]; positivity
  set G : ℝ → ℂ := fun r => exp (-(C * (r : ℂ) ^ 3))
  have hGi : IntegrableOn G (Ioi 0) := ScaledAnger.integrableOn_exp_cube hCpos
  set H : ℝ → ℝ := fun r => (Real.exp (-(β * r ^ 3)) + Real.exp (-(β * r))) *
    (K * r + ρ * K₅ * r ^ 5)
  have hbound : ∀ r : ℝ, 0 < r → ‖F r - G r‖ ≤ H r := fun r hr =>
    ScaledAnger.norm_turningIntegrand_sub_le ha hK0 hc0 hc0a hK hρ0 hr
  have hmaj := ScaledAnger.integrableOn_and_integral_turningMajorant hβ0 K (ρ * K₅)
  have hHi : IntegrableOn H (Ioi 0) := hmaj.1
  have hHint : ∫ r in Ioi (0 : ℝ), H r =
      (K * (β ^ (-(2 / 3 : ℝ)) * (1 / 3) * Real.Gamma (2 / 3)) + ρ * K₅ * (1 / (3 * β ^ 2))) +
      (K * (1 / β ^ 2) + ρ * K₅ * (120 / β ^ 6)) := hmaj.2
  -- continuity and integrability of `F`
  have hFc : ContinuousOn F (Ioi 0) := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have hΨc : ContinuousAt Ψ r := (ScaledAnger.hasDerivAt_phase_ray 1 ha hr0).continuousAt
    have hqc : ContinuousAt q r :=
      ((by fun_prop : Continuous fun s : ℝ => 1 + ((s : ℂ) * E) ^ 2).continuousAt).cpow
        continuousAt_const (ScaledAnger.mem_slitPlane ha)
    exact ((continuous_exp.continuousAt.comp (hΨc.const_mul ν).neg).mul hqc).continuousWithinAt
  have hdm : AEStronglyMeasurable (fun r => F r - G r) (volume.restrict (Ioi 0)) :=
    (hFc.sub (by fun_prop : Continuous G).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hdi : IntegrableOn (fun r => F r - G r) (Ioi 0) :=
    Integrable.mono' hHi hdm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr => hbound r hr))
  have hFi : IntegrableOn F (Ioi 0) := by
    have : IntegrableOn (fun r => (F r - G r) + G r) (Ioi 0) := hdi.add hGi
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp
  -- assemble
  change ‖(∫ r in Ioi (0 : ℝ), F r) - ∫ r in Ioi (0 : ℝ), G r‖ ≤ _
  rw [← integral_sub hFi hGi]
  refine (norm_integral_le_of_norm_le hHi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun r hr => hbound r hr))).trans ?_
  rw [hHint]
  exact ScaledAnger.turningMajorant_le hρ hκ0 hK0 hK₅0

/-- `π⁻¹ Γ(4/3) 6^{1/3} = 2^{4/3}/(3^{7/6} Γ(2/3))`. -/
theorem ScaledAnger.const_turning :
    1 / π * Real.Gamma (4 / 3) * (1 / 6 : ℝ) ^ (-(1 / 3 : ℝ)) =
      2 ^ (4 / 3 : ℝ) / (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) := by
  have h := TurningPoint.const_E
  rw [Real.sin_pi_div_six] at h
  have h2 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * 2 ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2, mul_div_assoc, ← h]
  ring

/-- The DLMF 11.11.16 right-hand side as the Gamma-integral leading term. -/
theorem ScaledAnger.turning_rhs {a : ℝ} (ha : |a| < π / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℂ) ^ (4 / 3 : ℂ) / ((3 : ℂ) ^ (7 / 6 : ℂ) * Gamma (2 / 3) *
        ((ρ : ℂ) * exp ((2 * a : ℝ) * I)) ^ (1 / 3 : ℂ)) =
      1 / π * (exp (((-a : ℝ) : ℂ) * I) * (Gamma (4 / 3) *
        ((ρ : ℂ) * exp ((2 * a : ℝ) * I) * exp (((-a : ℝ) : ℂ) * I) ^ 3 / 6) ^
          (-(1 / 3 : ℂ)))) := by
  have hb1 : -π < a := by linarith [neg_abs_le a, Real.pi_pos]
  have hb2 : a < π := by linarith [le_abs_self a, Real.pi_pos]
  have hc1 : -π < 2 * a := by linarith [neg_abs_le a]
  have hc2 : 2 * a ≤ π := by linarith [le_abs_self a]
  have hνE3 : (ρ : ℂ) * exp ((2 * a : ℝ) * I) * exp (((-a : ℝ) : ℂ) * I) ^ 3 / 6 =
      ((ρ / 6 : ℝ) : ℂ) * exp (((-a : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul, mul_assoc, ← exp_add]; push_cast; ring_nf
  rw [hνE3, ofReal_mul_exp_cpow (r := ρ / 6) (by positivity) (θ := -a) (by linarith)
    (by linarith), ofReal_mul_exp_cpow hρ hc1 hc2]
  have e1 : ((ρ / 6 : ℝ) : ℂ) ^ (-(1 / 3 : ℂ)) = (((ρ / 6) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]; push_cast; rfl
  have e2 : (ρ : ℂ) ^ (1 / 3 : ℂ) = ((ρ ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hρ.le]; push_cast; rfl
  have e3 : (2 : ℂ) ^ (4 / 3 : ℂ) = ((2 ^ (4 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  have e4 : (3 : ℂ) ^ (7 / 6 : ℂ) = ((3 ^ (7 / 6 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  have e5 : Gamma (2 / 3 : ℂ) = ((Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have e6 : Gamma (4 / 3 : ℂ) = ((Real.Gamma (4 / 3) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hx1 : exp (((-a : ℝ) : ℂ) * I * -(1 / 3 : ℂ)) = exp (((a / 3 : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  have hx2 : exp (((2 * a : ℝ) : ℂ) * I * (1 / 3 : ℂ)) = exp (((2 * a / 3 : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, hx1, hx2]
  have hρ6 : (ρ / 6) ^ (-(1 / 3 : ℝ)) * ρ ^ (1 / 3 : ℝ) = (1 / 6 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show ρ / 6 = 1 / 6 * ρ by ring, Real.mul_rpow (by norm_num) hρ.le, mul_assoc,
      ← Real.rpow_add hρ, show -(1 / 3 : ℝ) + 1 / 3 = 0 by ring, Real.rpow_zero, mul_one]
  have hk := ScaledAnger.const_turning
  have hexp : exp (((-a : ℝ) : ℂ) * I) * exp (((a / 3 : ℝ) : ℂ) * I) *
      exp (((2 * a / 3 : ℝ) : ℂ) * I) = 1 := by
    rw [← exp_add, ← exp_add]; push_cast; ring_nf; exact exp_zero
  have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < (3 : ℝ) ^ (7 / 6 : ℝ) := by positivity
  have hr3 : 0 < ρ ^ (1 / 3 : ℝ) := by positivity
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hne : ((ρ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * exp (((2 * a / 3 : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr3.ne') (exp_ne_zero _)
  have h3c : ((3 ^ (7 / 6 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h3.ne'
  have hGc : ((Real.Gamma (2 / 3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG.ne'
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero h3c hGc) hne)]
  have hk' : ((2 ^ (4 / 3 : ℝ) : ℝ) : ℂ) = 1 / π * ((Real.Gamma (4 / 3) : ℝ) : ℂ) *
      (((ρ / 6) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((ρ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      (((3 ^ (7 / 6 : ℝ) : ℝ) : ℂ) * ((Real.Gamma (2 / 3) : ℝ) : ℂ)) := by
    have : 2 ^ (4 / 3 : ℝ) = 1 / π * Real.Gamma (4 / 3) * ((ρ / 6) ^ (-(1 / 3 : ℝ)) *
        ρ ^ (1 / 3 : ℝ)) * (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) := by
      rw [hρ6, hk]; field_simp
    rw [this]; push_cast; ring
  rw [hk']
  linear_combination (-1 / π * ((Real.Gamma (4 / 3) : ℝ) : ℂ) *
      (((ρ / 6) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((ρ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      (((3 ^ (7 / 6 : ℝ) : ℝ) : ℂ) * ((Real.Gamma (2 / 3) : ℝ) : ℂ))) * hexp

/-- The norm of the DLMF 11.11.16 right-hand side. -/
theorem ScaledAnger.norm_turning_rhs (ν : ℂ) :
    ‖(2 : ℂ) ^ (4 / 3 : ℂ) / ((3 : ℂ) ^ (7 / 6 : ℂ) * Gamma (2 / 3) * ν ^ (1 / 3 : ℂ))‖ =
      2 ^ (4 / 3 : ℝ) / (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) / ‖ν‖ ^ (1 / 3 : ℝ) := by
  have e5 : Gamma (2 / 3 : ℂ) = ((Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [e5, norm_div, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hG.le,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (7 / 6 : ℂ) = ((7 / 6 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_real, norm_cpow_real, norm_cpow_real]
  simp only [Complex.norm_ofNat]
  ring

/-- The real phase `φ(s) = λ s - arsinh s` of `𝐀_{-ν}(λν)` on the positive axis. -/
@[expose]
noncomputable def ScaledAnger.realPhase (lam s : ℝ) : ℝ := lam * s - Real.arsinh s

/-- Estimate under the stated parameter and domain assumptions: `0 < Real.sqrt (1 + s ^ 2)`. -/
theorem ScaledAnger.sqrt_pos (s : ℝ) : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- Identity under the stated parameter and domain assumptions: `Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s
^ 2`. -/
theorem ScaledAnger.sqrt_sq (s : ℝ) : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Estimate under the stated parameter and domain assumptions: `|s| ≤ Real.sqrt (1 + s ^ 2)`. -/
theorem ScaledAnger.abs_le_sqrt (s : ℝ) : |s| ≤ Real.sqrt (1 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- At `s`, the function `(fun s : ℝ => Real.sqrt (1 + s ^ 2))` has derivative `(s / Real.sqrt (1
+ s ^ 2))`. -/
theorem ScaledAnger.hasDerivAt_sqrt (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s := by
  have h := ((hasDerivAt_pow 2 s).const_add 1).sqrt (by positivity)
  convert h using 1
  have := ScaledAnger.sqrt_pos s
  field_simp
  push_cast; ring

/-- At `s`, the function `(ScaledAnger.realPhase lam)` has derivative
`(lam - (Real.sqrt (1 + s ^ 2))⁻¹)`.
-/
theorem ScaledAnger.hasDerivAt_realPhase (lam s : ℝ) :
    HasDerivAt (ScaledAnger.realPhase lam) (lam - (Real.sqrt (1 + s ^ 2))⁻¹) s := by
  have h := ((hasDerivAt_id s).const_mul lam).sub (Real.hasDerivAt_arsinh s)
  exact h.congr_deriv (by simp)

/-- At `s`, the function `(fun s : ℝ => lam - (Real.sqrt (1 + s ^ 2))⁻¹)` has derivative `(s /
Real.sqrt (1 + s ^ 2) ^ 3)`. -/
theorem ScaledAnger.hasDerivAt_realPhase' (lam s : ℝ) :
    HasDerivAt (fun s : ℝ => lam - (Real.sqrt (1 + s ^ 2))⁻¹)
      (s / Real.sqrt (1 + s ^ 2) ^ 3) s := by
  have hS := ScaledAnger.sqrt_pos s
  have h := ((ScaledAnger.hasDerivAt_sqrt s).inv hS.ne').const_sub lam
  convert h using 1
  field_simp

/-- At `s`, the function `(fun s : ℝ => s / Real.sqrt (1 + s ^ 2) ^ 3)` has derivative `((1 - 2 *
s ^ 2) / Real.sqrt (1 + s ^ 2) ^ 5)`. -/
theorem ScaledAnger.hasDerivAt_realPhase'' (s : ℝ) :
    HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + s ^ 2) ^ 3)
      ((1 - 2 * s ^ 2) / Real.sqrt (1 + s ^ 2) ^ 5) s := by
  have hS := ScaledAnger.sqrt_pos s
  have h := (hasDerivAt_id s).div ((ScaledAnger.hasDerivAt_sqrt s).pow 3) (pow_pos hS 3).ne'
  refine h.congr_deriv ?_
  have h2 := ScaledAnger.sqrt_sq s
  simp only [id, Pi.pow_apply]
  field_simp
  norm_num
  rw [show Real.sqrt (1 + s ^ 2) ^ 4 = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 by ring, h2]
  ring

/-- Estimate under the stated parameter and domain assumptions: `|(1 - 2 * s ^ 2) / Real.sqrt (1 +
s ^ 2) ^ 5| ≤ 1`. -/
theorem ScaledAnger.abs_realPhase''' (s : ℝ) : |(1 - 2 * s ^ 2) /
    Real.sqrt (1 + s ^ 2) ^ 5| ≤ 1 := by
  have hS := ScaledAnger.sqrt_pos s
  have h1 := Real.one_le_sqrt_one_add_sq s
  have h2 := ScaledAnger.sqrt_sq s
  rw [abs_div, abs_of_pos (pow_pos hS 5), div_le_one (pow_pos hS 5)]
  have h4 : Real.sqrt (1 + s ^ 2) ^ 4 ≤ Real.sqrt (1 + s ^ 2) ^ 5 :=
    pow_le_pow_right₀ h1 (by norm_num)
  have h5 : Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 := by
    rw [show Real.sqrt (1 + s ^ 2) ^ 4 = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 by ring, h2]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg s, pow_nonneg (sq_nonneg s) 2]

/-- `φ''` is `1`-Lipschitz. -/
theorem ScaledAnger.realPhase''_lipschitz (u v : ℝ) :
    |u / Real.sqrt (1 + u ^ 2) ^ 3 - v / Real.sqrt (1 + v ^ 2) ^ 3| ≤ |u - v| := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => s / Real.sqrt (1 + s ^ 2) ^ 3)
    (f' := fun s => (1 - 2 * s ^ 2) / Real.sqrt (1 + s ^ 2) ^ 5) (C := 1)
    (fun x _ => (ScaledAnger.hasDerivAt_realPhase'' x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact ScaledAnger.abs_realPhase''' x)
    (mem_univ v) (mem_univ u)
  simpa [Real.norm_eq_abs] using this

/-- Quadratic Taylor bound for `φ` at a critical point. -/
theorem ScaledAnger.realPhase_taylor {lam s₀ : ℝ}
    (hcrit : lam = (Real.sqrt (1 + s₀ ^ 2))⁻¹) (t : ℝ) :
    |ScaledAnger.realPhase lam (s₀ + t) - ScaledAnger.realPhase lam s₀ -
      s₀ / Real.sqrt (1 + s₀ ^ 2) ^ 3 / 2 * t ^ 2| ≤ |t| ^ 3 := by
  set c₂ := s₀ / Real.sqrt (1 + s₀ ^ 2) ^ 3 with hc₂
  -- first derivative bound
  have h1 : ∀ x : ℝ, |lam - (Real.sqrt (1 + (s₀ + x) ^ 2))⁻¹ - c₂ * x| ≤ x ^ 2 := by
    intro x
    have := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => lam - (Real.sqrt (1 + (s₀ + y) ^ 2))⁻¹ - c₂ * y)
      (f' := fun y => (s₀ + y) / Real.sqrt (1 + (s₀ + y) ^ 2) ^ 3 - c₂) (C := |x|)
      (fun y _ => by
        have h := (ScaledAnger.hasDerivAt_realPhase' lam (s₀ + y)).comp y
            ((hasDerivAt_id y).const_add s₀)
        have h2 := h.sub ((hasDerivAt_id y).const_mul c₂)
        exact (h2.congr_deriv (by simp)).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        have := ScaledAnger.realPhase''_lipschitz (s₀ + y) s₀
        rw [show s₀ + y - s₀ = y by ring] at this
        have hy' := abs_sub_left_of_mem_uIcc hy
        simp only [sub_zero] at hy'
        exact this.trans hy')
      (left_mem_uIcc) (right_mem_uIcc)
    simp only [add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
    rw [← hcrit, sub_self, sub_zero] at this
    calc _ ≤ |x| * |x| := this
      _ = x ^ 2 := by rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg x)]
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => ScaledAnger.realPhase lam (s₀ + y) - ScaledAnger.realPhase lam s₀ -
        c₂ / 2 * y ^ 2)
    (f' := fun y => lam - (Real.sqrt (1 + (s₀ + y) ^ 2))⁻¹ - c₂ * y) (C := t ^ 2)
    (fun y _ => by
      have h := (ScaledAnger.hasDerivAt_realPhase lam (s₀ + y)).comp y
          ((hasDerivAt_id y).const_add s₀)
      have h2 := (h.sub_const (ScaledAnger.realPhase lam s₀)).sub
          ((hasDerivAt_pow 2 y).const_mul (c₂ / 2))
      exact (h2.congr_deriv (by simp; ring)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      have hy' := abs_sub_left_of_mem_uIcc hy
      simp only [sub_zero] at hy'
      refine (h1 y).trans ?_
      rw [← sq_abs y, ← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) hy' 2)
    (left_mem_uIcc) (right_mem_uIcc)
  simp only [add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, Real.norm_eq_abs] at this
  calc _ ≤ t ^ 2 * |t| := this
    _ = |t| ^ 3 := by rw [← sq_abs t]; ring

/-- The saddle `s₀ = √(1-λ²)/λ` satisfies `√(1+s₀²) = 1/λ`. -/
theorem ScaledAnger.sqrt_saddle {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Real.sqrt (1 + (Real.sqrt (1 - lam ^ 2) / lam) ^ 2) = lam⁻¹ := by
  have hs : Real.sqrt (1 - lam ^ 2) ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [div_pow, hs, show 1 + (1 - lam ^ 2) / lam ^ 2 = lam⁻¹ ^ 2 by field_simp; ring,
    Real.sqrt_sq (inv_pos.2 h0).le]

/-- Monotonicity of `φ` on both sides of the critical point. -/
theorem ScaledAnger.monotone_realPhase {lam s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hcrit : lam = (Real.sqrt (1 + s₀ ^ 2))⁻¹) :
    MonotoneOn (ScaledAnger.realPhase lam) (Ici s₀) ∧
        AntitoneOn (ScaledAnger.realPhase lam) (Icc 0 s₀) := by
  have hS : ∀ s, 0 < Real.sqrt (1 + s ^ 2) := ScaledAnger.sqrt_pos
  constructor
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₀)
      (f' := fun s => lam - (Real.sqrt (1 + s ^ 2))⁻¹)
      (fun s _ => (ScaledAnger.hasDerivAt_realPhase lam s).continuousAt.continuousWithinAt)
      (fun s _ => (ScaledAnger.hasDerivAt_realPhase lam s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    have hss : s₀ ≤ s := le_of_lt hs
    have : Real.sqrt (1 + s₀ ^ 2) ≤ Real.sqrt (1 + s ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [hcrit, sub_nonneg]
    exact inv_anti₀ (hS s₀) this
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s₀)
      (f' := fun s => lam - (Real.sqrt (1 + s ^ 2))⁻¹)
      (fun s _ => (ScaledAnger.hasDerivAt_realPhase lam s).continuousAt.continuousWithinAt)
      (fun s _ => (ScaledAnger.hasDerivAt_realPhase lam s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have : Real.sqrt (1 + s ^ 2) ≤ Real.sqrt (1 + s₀ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])
    rw [hcrit, sub_nonpos]
    exact inv_anti₀ (hS s) this

/-- Identity under the stated parameter and domain assumptions: `(1 + (s : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)`. -/
theorem ScaledAnger.cpow_half_ofReal (s : ℝ) :
    (1 + (s : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) := by
  rw [show 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
    Real.sqrt_eq_rpow]

/-- Identity under the stated parameter and domain assumptions: `(1 + (s : ℂ) ^ 2) ^ (-(1 / 2 :
ℂ)) = (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)`. -/
theorem ScaledAnger.q_ofReal (s : ℝ) :
    (1 + (s : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [cpow_neg, ScaledAnger.cpow_half_ofReal, ofReal_inv]

end StruveScaled
end DLMF.Struve
end
