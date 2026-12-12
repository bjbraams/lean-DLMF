/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.AuxiliaryData
import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Basic.Properties
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.CoalescingSaddles.CanonicalIntegrals.OscillatoryRepresentations
import DLMF.Core.ImproperIntegrals
import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
import DLMFMathlib.Analysis.Integral.OscillatoryPhase
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMFMathlib.Analysis.ODE.SineErrorZeros
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Zeros of the canonical integrals

DLMF §36.7 describes the zeros of the canonical integrals, mostly through approximate formulas
read off from the stationary-phase approximation and from numerical computation (Berry, Nye and
Wright 1979). The approximate loci 36.7.1, 36.7.2, 36.7.4–36.7.7 are definitions in
`DLMF.CoalescingSaddles.AuxiliaryData`. This file contains the exact statements.

## Main results

* `cuspoidIntegral_one_eq_zero_iff`: the zeros of `Ψ₁` are those of `Ai(x/3^{1/3})`
  (DLMF §36.7(i), from 36.2.13).
* `cuspoidIntegral_two_ne_zero_of_nonneg`: all zeros of the Pearcey integral have `y < 0`
  (DLMF §36.7(ii)).
* `existsUnique_cuspOuterZeroParam`: 36.7.3 has exactly one positive solution `ξ_n` for every
  `n` (DLMF: "the real solution").
* `ellipticUmbilicRingPlane_eq`: the exact part of 36.7.4,
  `3(π(2n - 1/2)/4)^{1/3} = 3(π/2)^{1/3}(n - 1/4)^{1/3}`.
* `ellipticUmbilicIntegral_plane_zeros`: the asymptotic form of the zeros of `Ψ^{(E)}` in the
  plane `z = 0` (DLMF 36.7.8).

## Implementation notes

The words "approximately", "close to", "deep inside" in DLMF carry no error bound and are not
formalized. The decimal value `3.48734` in 36.7.4 and Table 36.7.1 are excluded as numerical.
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory DLMF.Core
open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-! ### §36.7(i): fold -/

/-- The zeros of the fold canonical integral are those of the Airy function:
`Ψ₁(x) = 0 ↔ Ai(x/3^{1/3}) = 0` (DLMF §36.7(i), from 36.2.13). -/
@[dlmf 36.7.i]
theorem cuspoidIntegral_one_eq_zero_iff (x : ℝ) :
    cuspoidIntegral 1 ![x] = 0 ↔ DLMF.Airy.airyAi ((x / (3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) = 0 := by
  rw [cuspoidIntegral_one]
  have h3 : (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'
  have hc : 2 * (π : ℂ) / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) h3
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, mul_zero]⟩

/-! ### §36.7(ii): cusp -/

/-- All zeros of the Pearcey integral `Ψ₂(x, y)` lie in the half-plane `y < 0`
(DLMF §36.7(ii); based on the computations of Berry, Nye and Wright (1979)). -/
@[dlmf 36.7.ii]
theorem cuspoidIntegral_two_ne_zero_of_nonneg {x y : ℝ} (hy : 0 ≤ y) :
    cuspoidIntegral 2 ![x, y] ≠ 0 := by
  let p (t : ℝ) := t ^ 4 + y * t ^ 2 + x * t
  let d (t : ℝ) := 4 * t ^ 3 + 2 * y * t + x
  have hd : Continuous d := by unfold d; fun_prop
  have hp (t : ℝ) : HasDerivAt p (d t) t := by
    have h := (((hasDerivAt_id t).pow 4).add (((hasDerivAt_id t).pow 2).const_mul y)).add
      ((hasDerivAt_id t).const_mul x)
    convert h using 1
    · rfl
    · norm_num [d]
      ring
  have hdmono : StrictMono d := by
    intro a b hab
    have hq : 0 < b ^ 2 + a * b + a ^ 2 := by
      nlinarith [sq_pos_of_ne_zero (show b - a ≠ 0 by linarith), sq_nonneg (a + b)]
    have he : d b - d a = (b - a) * (4 * (b ^ 2 + a * b + a ^ 2) + 2 * y) := by
      dsimp [d]
      ring
    have hpos : 0 < (b - a) * (4 * (b ^ 2 + a * b + a ^ 2) + 2 * y) :=
      mul_pos (sub_pos.mpr hab) (by linarith)
    linarith only [he, hpos]
  let B : ℝ := 1 + |x|
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg x]
  have hBc : B ≤ B ^ 3 := by
    nth_rw 1 [← pow_one B]
    exact pow_le_pow_right₀ hB₁ (by omega)
  have hsign : (0 : ℝ) ∈ Icc (d (-B)) (d B) := by
    constructor <;> dsimp only [d] <;> nlinarith [mul_nonneg hy hB.le, le_abs_self x,
      neg_le_abs x, hBc, show B = 1 + |x| from rfl]
  obtain ⟨t₀, _, hd₀⟩ := intermediate_value_Icc (show -B ≤ B by linarith) hd.continuousOn hsign
  let rightPhase (t : ℝ) := p (t + t₀) - p t₀
  let leftPhase (t : ℝ) := p (-t + t₀) - p t₀
  let rightDerivative (t : ℝ) := d (t + t₀)
  let leftDerivative (t : ℝ) := -d (-t + t₀)
  have hRightPhase (t : ℝ) : HasDerivAt rightPhase (rightDerivative t) t := by
    simpa [rightPhase, rightDerivative] using
      ((hp (t + t₀)).comp t ((hasDerivAt_id t).add_const t₀)).sub_const (p t₀)
  have hLeftPhase (t : ℝ) : HasDerivAt leftPhase (leftDerivative t) t := by
    simpa [leftPhase, leftDerivative] using
      ((hp (-t + t₀)).comp t ((hasDerivAt_id t).neg.add_const t₀)).sub_const (p t₀)
  have hRightPhaseZero : rightPhase 0 = 0 := by simp [rightPhase]
  have hLeftPhaseZero : leftPhase 0 = 0 := by simp [leftPhase]
  have hRightDerivativeContinuous : Continuous rightDerivative := by
    unfold rightDerivative
    fun_prop
  have hLeftDerivativeContinuous : Continuous leftDerivative := by unfold leftDerivative; fun_prop
  have hRightDerivativeZero : rightDerivative 0 = 0 := by
    change d (0 + t₀) = 0
    rwa [zero_add]
  have hLeftDerivativeZero : leftDerivative 0 = 0 := by
    change -d (-0 + t₀) = 0
    rw [neg_zero, zero_add, hd₀, neg_zero]
  have hRightDerivativeMono : StrictMonoOn rightDerivative (Ici 0) :=
    fun a _ b _ hab => hdmono (by linarith)
  have hLeftDerivativeMono : StrictMonoOn leftDerivative (Ici 0) := fun a _ b _ hab =>
    neg_lt_neg (hdmono (by linarith : -b + t₀ < -a + t₀))
  let c := exp (-I * (p t₀ : ℂ))
  let f (t : ℝ) := exp (I * (p t : ℂ))
  let g (t : ℝ) := exp (I * (rightPhase t : ℂ))
  have hg : Continuous g := by unfold g rightPhase p; fun_prop
  have h : HasIntegralWholeLine f (cuspoidIntegral 2 ![x, y]) := by
    have he (t : ℝ) : cuspoidPotential 2 (t : ℂ) ![x, y] = (p t : ℂ) := by
      simp [cuspoidPotential, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, p]
      ring
    simpa only [he] using hasIntegralWholeLine_cuspoidIntegral 2 ![x, y]
  have hshift := hasIntegralWholeLine_const_mul c (hasIntegralWholeLine_comp_add_right h t₀)
  have hCg (t : ℝ) : c * f (t + t₀) = g t := by
    simp only [c, f, g, ← exp_add]
    congr 1
    simp [rightPhase]
    ring
  simp_rw [hCg] at hshift
  obtain ⟨u, w, hu, hw, huw⟩ := hshift
  have hsin (t : ℝ) : (g t).im = Real.sin (rightPhase t) := by
    simp [g, mul_comm I, exp_mul_I, ← ofReal_sin, ← ofReal_cos]
  have hRightLimit : Tendsto (fun R : ℝ => ∫ t : ℝ in 0..R, Real.sin (rightPhase t))
      atTop (𝓝 w.im) := by
    refine ((Complex.continuous_im.tendsto w).comp hw.tendsto).congr (fun R => ?_)
    have hi := intervalIntegral.intervalIntegral_im (𝕜 := ℂ) (μ := volume)
      (hg.intervalIntegrable (0 : ℝ) R)
    change (∫ t : ℝ in 0..R, (g t).im) = (∫ t : ℝ in 0..R, g t).im at hi
    simpa only [Function.comp_apply, hsin] using hi.symm
  have hLeftLimit : Tendsto (fun R : ℝ => ∫ t : ℝ in 0..R, Real.sin (leftPhase t))
      atTop (𝓝 u.im) := by
    refine ((Complex.continuous_im.tendsto u).comp (hu.tendsto.comp tendsto_neg_atTop_atBot)).congr
      (fun R => ?_)
    have he : (∫ t : ℝ in 0..R, g (-t)) = ∫ t : ℝ in -R..0, g t := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    have hi := intervalIntegral.intervalIntegral_im (𝕜 := ℂ) (μ := volume)
      ((hg.comp continuous_neg).intervalIntegrable (0 : ℝ) R)
    change (∫ t : ℝ in 0..R, (g (-t)).im) = (∫ t : ℝ in 0..R, g (-t)).im at hi
    simpa only [Function.comp_apply, he, hsin] using hi.symm
  have hn := Real.pos_of_tendsto_intervalIntegral_sin_comp_of_strictMonoOn_deriv
    hLeftPhase hLeftDerivativeContinuous hLeftPhaseZero hLeftDerivativeZero.ge
      hLeftDerivativeMono hLeftLimit
  have hp := Real.pos_of_tendsto_intervalIntegral_sin_comp_of_strictMonoOn_deriv
    hRightPhase hRightDerivativeContinuous hRightPhaseZero hRightDerivativeZero.ge
      hRightDerivativeMono hRightLimit
  intro hz
  rw [hz, mul_zero] at huw
  have hsum := congrArg Complex.im huw
  simp only [add_im, zero_im] at hsum
  linarith

/-- The left-hand side of 36.7.3 minus its right-hand side. -/
private lemma strictMonoOn_cuspZeroEquation (n : ℕ) :
    StrictMonoOn (fun ξ : ℝ => 3 * π * (8 * n + 5) / (9 + 8 * ξ) * ξ ^ (3 / 2 : ℝ) -
      27 / 16 * Real.sqrt (3 / 2) * (Real.log (1 / ξ) + 3 * Real.log (3 / 2))) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  dsimp only
  have hA : 0 < 3 * π * (8 * (n : ℝ) + 5) := by positivity
  have hc : 0 < 27 / 16 * Real.sqrt (3 / 2) := by positivity
  -- `ξ^{3/2} = ξ √ξ`
  have hpow : ∀ ξ : ℝ, 0 < ξ → ξ ^ (3 / 2 : ℝ) = ξ * Real.sqrt ξ := fun ξ hξ => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hξ.le (by norm_num)]; norm_num
  rw [hpow a ha, hpow b hb]
  have hsa := Real.sqrt_pos.mpr ha
  have hs : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have h1 : a * Real.sqrt a / (9 + 8 * a) < b * Real.sqrt b / (9 + 8 * b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ha hb, mul_lt_mul_of_pos_left hs (mul_pos ha hb)]
  have h2 : Real.log (1 / b) < Real.log (1 / a) :=
    Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt ha hab)
  have e1 : 3 * π * (8 * (n : ℝ) + 5) / (9 + 8 * a) * (a * Real.sqrt a) =
      3 * π * (8 * (n : ℝ) + 5) * (a * Real.sqrt a / (9 + 8 * a)) := by ring
  have e2 : 3 * π * (8 * (n : ℝ) + 5) / (9 + 8 * b) * (b * Real.sqrt b) =
      3 * π * (8 * (n : ℝ) + 5) * (b * Real.sqrt b / (9 + 8 * b)) := by ring
  rw [e1, e2]
  nlinarith [mul_lt_mul_of_pos_left h1 hA, mul_lt_mul_of_pos_left h2 hc]

/-- 36.7.3 has exactly one real solution `ξ_n > 0` for each `n` (DLMF: "`ξ_n` is the real
solution"); `ξ^{3/2}` and `ln(1/ξ)` require `ξ > 0`. The left side minus the right side is
strictly increasing on `(0, ∞)`, negative at `ξ = (3π(8n+5))^{-2}` and positive at `ξ = 4`. -/
@[dlmf 36.7.E3]
theorem existsUnique_cuspOuterZeroParam (n : ℕ) :
    ∃! ξ : ℝ, 0 < ξ ∧ IsCuspOuterZeroParam n ξ := by
  set A := 3 * π * (8 * (n : ℝ) + 5) with hAdef
  set c := 27 / 16 * Real.sqrt (3 / 2) with hcdef
  set f : ℝ → ℝ := fun ξ => A / (9 + 8 * ξ) * ξ ^ (3 / 2 : ℝ) -
    c * (Real.log (1 / ξ) + 3 * Real.log (3 / 2)) with hf
  have hmono : StrictMonoOn f (Ioi 0) := strictMonoOn_cuspZeroEquation n
  have hiff : ∀ ξ, IsCuspOuterZeroParam n ξ ↔ f ξ = 0 := fun ξ => by
    simp only [IsCuspOuterZeroParam, hf, hAdef, hcdef, sub_eq_zero]
  simp_rw [hiff]
  have hA45 : 45 < A := by
    have := Real.pi_gt_three
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [hAdef]; nlinarith
  have hA : 0 < A := by linarith
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    have : 1 ≤ Real.sqrt (3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith
  -- the endpoints
  set a := (A ^ 2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 4 := by
    rw [ha]
    have : 1 ≤ A ^ 2 := by nlinarith
    calc (A ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ 4 := by norm_num
  have hfa : f a < 0 := by
    simp only [hf]
    have hlog : 1 < Real.log (1 / a) := by
      rw [ha, one_div, inv_inv, Real.lt_log_iff_exp_lt (by positivity)]
      have := Real.exp_one_lt_d9
      nlinarith
    have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hpa : a ^ (3 / 2 : ℝ) ≤ a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha0, Real.rpow_one]
      have : a ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ha0.le
        (by rw [ha]; exact inv_le_one_of_one_le₀ (by nlinarith)) (by norm_num)
      nlinarith
    have hterm : A / (9 + 8 * a) * a ^ (3 / 2 : ℝ) ≤ A * a := by
      have h9 : A / (9 + 8 * a) ≤ A := div_le_self hA.le (by linarith)
      have hp : 0 ≤ a ^ (3 / 2 : ℝ) := Real.rpow_nonneg ha0.le _
      calc A / (9 + 8 * a) * a ^ (3 / 2 : ℝ) ≤ A * a ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h9 hp
        _ ≤ A * a := mul_le_mul_of_nonneg_left hpa hA.le
    have hAa : A * a < 1 := by
      rw [ha, ← div_eq_mul_inv, div_lt_one (by positivity)]; nlinarith
    nlinarith
  have hfb : 0 < f 4 := by
    simp only [hf]
    have hneg : Real.log (1 / 4) + 3 * Real.log (3 / 2) < 0 := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_neg (by positivity) (by norm_num)
    have hpos : 0 < A / (9 + 8 * 4) * (4 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  -- continuity on `[a, 4]`
  have hcont : ContinuousOn f (Icc a 4) := by
    have hpos : ∀ ξ ∈ Icc a 4, 0 < ξ := fun ξ hξ => lt_of_lt_of_le ha0 hξ.1
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun ξ hξ => by
        linarith [hpos ξ hξ]) (ContinuousOn.rpow_const continuousOn_id fun ξ hξ =>
          Or.inl (hpos ξ hξ).ne')) (continuousOn_const.mul (ContinuousOn.add ?_ continuousOn_const))
    exact ContinuousOn.log (continuousOn_const.div continuousOn_id fun ξ hξ => (hpos ξ hξ).ne')
      fun ξ hξ => (one_div_pos.mpr (hpos ξ hξ)).ne'
  obtain ⟨ξ, hξ, hfξ⟩ := intermediate_value_Icc ha1 hcont ⟨hfa.le, hfb.le⟩
  refine ⟨ξ, ⟨lt_of_lt_of_le ha0 hξ.1, hfξ⟩, fun η ⟨hη, hfη⟩ => ?_⟩
  exact hmono.injOn hη (lt_of_lt_of_le ha0 hξ.1) (hfη.trans hfξ.symm)

/-! ### §36.7(iii): elliptic umbilic -/

/-- The exact form of 36.7.4: `3(π(2n - 1/2)/4)^{1/3} = 3(π/2)^{1/3}(n - 1/4)^{1/3}` for
`n ≥ 1`; DLMF's decimal value `3(π/2)^{1/3} = 3.48734…` is excluded as numerical. -/
@[dlmf 36.7.E4]
theorem ellipticUmbilicRingPlane_eq (n : ℕ) (hn : 1 ≤ n) :
    ellipticUmbilicRingPlane n = 3 * (π / 2) ^ (1 / 3 : ℝ) * ((n : ℝ) - 1 / 4) ^ (1 / 3 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ellipticUmbilicRingPlane, show π / 4 * (2 * (n : ℝ) - 1 / 2) = π / 2 * ((n : ℝ) - 1 / 4) by
    ring, Real.mul_rpow (by positivity) (by linarith)]
  ring

open DLMF.Airy
open scoped ComplexConjugate

/-- Polar ray used to evaluate the Airy factors of the umbilic integral. -/
private def umbilicAiryRay (θ r : ℝ) : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)

/-- Positive radius gives a nonzero point on the ray. -/
private theorem umbilicAiryRay_ne_zero (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    umbilicAiryRay θ r ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)

/-- The principal argument equals the angle in its principal range. -/
private theorem umbilicAiryRay_arg (θ : ℝ) (hθ : θ ∈ Ioc (-π) π) {r : ℝ} (hr : 0 < r) :
    (umbilicAiryRay θ r).arg = θ := arg_ofReal_mul_exp_ofReal_mul_I hr hθ

/-- The norm of a ray point is the absolute radius. -/
private theorem umbilicAiryRay_norm (θ r : ℝ) : ‖umbilicAiryRay θ r‖ = |r| := by
  simp [umbilicAiryRay, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs]

/-- Complex power on the ray via polar coordinates. -/
private theorem umbilicAiryRay_cpow (θ : ℝ) (hθ : θ ∈ Ioc (-π) π) {r : ℝ} (hr : 0 < r)
    (p : ℝ) : umbilicAiryRay θ r ^ (p : ℂ) = (r ^ p : ℝ) * exp ((((p * θ : ℝ) : ℂ)) * I) := by
  unfold umbilicAiryRay
  have ha : ((r : ℂ)).arg = 0 := arg_ofReal_of_nonneg hr.le
  rw [Complex.cpow_mul_exp_ofReal_mul_I (ofReal_ne_zero.mpr hr.ne')
      (by rw [ha, zero_add]; exact hθ.1) (by rw [ha, zero_add]; exact hθ.2),
    ← Complex.ofReal_cpow hr.le]
  push_cast
  congr 2
  ring

/-- The positive ray approaches infinity in the specified sector. -/
private theorem tendsto_umbilicAiryRay_sector {θ β : ℝ} (hθ : θ ∈ Ioc (-π) π) (hβ : |θ| ≤ β) :
    Tendsto (umbilicAiryRay θ) atTop (DLMF.Core.sector β) := by
  change Tendsto (umbilicAiryRay θ) atTop (DLMF.Core.sector β)
  rw [DLMF.Core.sector_def]
  refine tendsto_inf.mpr ⟨?_, ?_⟩
  · apply tendsto_comap_iff.mpr
    change Tendsto (fun r => ‖umbilicAiryRay θ r‖) atTop atTop
    simp only [umbilicAiryRay_norm]
    exact tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun r hr => (abs_of_nonneg hr).symm)
  · apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact ⟨umbilicAiryRay_ne_zero θ hr, by rw [umbilicAiryRay_arg θ hθ hr]; exact hβ⟩

/-- Asymptotic limit of the normalized Airy function along the ray. -/
private theorem tendsto_umbilicAiryRay_normalizedAi {θ : ℝ} (hθ : |θ| < π) :
    Tendsto (fun r : ℝ => airyAi (umbilicAiryRay θ r) /
      airyPrefactor .ai (umbilicAiryRay θ r)) atTop (𝓝 1) := by
  let β := (π + |θ|) / 2
  have hβ : |θ| ≤ β := by dsimp [β]; linarith
  have hδ : 0 < π - β := by dsimp [β]; linarith
  have hδ' : π - β < π := by dsimp [β]; linarith [Real.pi_pos, abs_nonneg θ]
  have hθ' : θ ∈ Ioc (-π) π := ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩
  have ha := RotatedExpansions.airyAi_expansion hδ hδ'
  rw [sub_sub_cancel] at ha
  have hnorm : Tendsto (fun z : ℂ => ‖airyZetaComplex z‖) (DLMF.Core.sector β) atTop := by
    have ht : Tendsto (fun z : ℂ => ‖z‖) (DLMF.Core.sector β) atTop :=
      tendsto_comap.mono_left inf_le_left
    have hp := ((tendsto_rpow_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp ht).const_mul_atTop
      (show 0 < (2 / 3 : ℝ) by norm_num)
    refine hp.congr (fun z => ?_)
    simp only [Function.comp_apply, airyZetaComplex, norm_mul]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
    norm_num
  have ht : Tendsto (fun z => (airyZetaComplex z)⁻¹) (DLMF.Core.sector β) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp hnorm
  have hs : (fun z => ((airyZetaComplex z) ^ (1 : ℕ))⁻¹) =o[DLMF.Core.sector β]
      (fun z => ((airyZetaComplex z) ^ (0 : ℕ))⁻¹) := by
    simpa only [pow_one, pow_zero, inv_one] using (isLittleO_one_iff ℂ).mpr ht
  have hh := ha.tendsto_inv_smul_sub_sum 0 hs (Eventually.of_forall (fun _ => by simp))
  have hcoeff : airyExpansionCoeff .ai 0 = 1 := by simp [airyExpansionCoeff, airyU]
  simp only [pow_zero, inv_one, Finset.range_zero, Finset.sum_empty, sub_zero, one_smul,
    hcoeff] at hh
  exact hh.comp (tendsto_umbilicAiryRay_sector hθ' hβ)

/-- Multiplication by a unit exponential rotates the ray. -/
private theorem umbilicAiryRay_mul_exp (r θ β : ℝ) :
    umbilicAiryRay θ r * exp ((β : ℂ) * I) = umbilicAiryRay (θ + β) r := by
  simp only [umbilicAiryRay, mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Conjugation reverses the polar angle. -/
private theorem conj_umbilicAiryRay (r θ : ℝ) :
    conj (umbilicAiryRay θ r) = umbilicAiryRay (-θ) r := by
  simp [umbilicAiryRay, ← exp_conj, mul_neg]

/-- Reduction of the real Airy product to rotated Airy factors. -/
private theorem re_airyAi_mul_airyBi_eq_rotated (r θ : ℝ) :
    (airyAi (umbilicAiryRay θ r) * airyBi (umbilicAiryRay (-θ) r)).re =
      (2 * exp (π * I / 6) * airyAi (umbilicAiryRay θ r) *
        airyAi (umbilicAiryRay (2 * π / 3 - θ) r)).re := by
  let z := umbilicAiryRay (-θ) r
  let w := umbilicAiryRay θ r
  have hrot := airyAi_mul_omega z
  have hπ : 2 * π * I / 3 = (((2 * π / 3 : ℝ) : ℂ)) * I := by push_cast; ring
  rw [hπ, show z * exp (((2 * π / 3 : ℝ) : ℂ) * I) =
    umbilicAiryRay (2 * π / 3 - θ) r by
      rw [show z = umbilicAiryRay (-θ) r from rfl, umbilicAiryRay_mul_exp]
      rw [show -θ + 2 * π / 3 = 2 * π / 3 - θ by ring]] at hrot
  have he : exp (π * I / 6) * exp (π * I / 3) = I := by
    rw [← exp_add, show π * I / 6 + π * I / 3 = ((π : ℂ) / 2) * I by ring,
      exp_pi_div_two_mul_I]
  have hB : 2 * exp (π * I / 6) * airyAi (umbilicAiryRay (2 * π / 3 - θ) r) =
      I * airyAi z + airyBi z := by
    rw [hrot, show 2 * exp (π * I / 6) * (1 / 2 * exp (π * I / 3) *
      (airyAi z - I * airyBi z)) = (exp (π * I / 6) * exp (π * I / 3)) *
      (airyAi z - I * airyBi z) by ring, he]
    linear_combination -(airyBi z) * I_sq
  change (airyAi w * airyBi z).re = _
  rw [show 2 * exp (π * I / 6) * airyAi w * airyAi (umbilicAiryRay (2 * π / 3 - θ) r) =
      airyAi w * (2 * exp (π * I / 6) * airyAi (umbilicAiryRay (2 * π / 3 - θ) r)) by ring,
    hB, mul_add, add_re]
  -- The term involving the squared modulus of `Ai` has zero real part.
  have hz : airyAi z = conj (airyAi w) := by rw [← airyAi_conj, conj_umbilicAiryRay]
  rw [hz, ← mul_left_comm, Complex.mul_conj, I_mul_re, ofReal_im, neg_zero, zero_add]

/-- Oscillation phase of the normalized umbilic integral. -/
private def umbilicAiryPhase (θ r : ℝ) : ℝ := (4 / 3) * Real.sin (3 / 2 * θ) * r ^ (3 / 2 : ℝ)

/-- Product identity for the Airy asymptotic prefactors. -/
private theorem umbilicAiryRay_prefactors {θ r : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ π / 3)
    (hr : 0 < r) :
    ((2 * π * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (2 * exp (π * I / 6)) *
      (airyPrefactor .ai (umbilicAiryRay θ r) *
        airyPrefactor .ai (umbilicAiryRay (2 * π / 3 - θ) r)) =
      exp ((-(umbilicAiryPhase θ r) : ℝ) * I) := by
  have hπ := Real.pi_pos
  have hα : θ ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
  have hβ : 2 * π / 3 - θ ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
  let w := umbilicAiryRay θ r
  let v := umbilicAiryRay (2 * π / 3 - θ) r
  have hquarter : w ^ (1 / 4 : ℂ) * v ^ (1 / 4 : ℂ) =
      ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp (π * I / 6) := by
    change umbilicAiryRay θ r ^ (1 / 4 : ℂ) *
      umbilicAiryRay (2 * π / 3 - θ) r ^ (1 / 4 : ℂ) = _
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      umbilicAiryRay_cpow θ hα hr, umbilicAiryRay_cpow _ hβ hr, mul_mul_mul_comm,
      ← ofReal_mul, ← Real.rpow_add hr, ← exp_add]
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
    congr 2
    push_cast
    ring
  have hζw : airyZetaComplex w =
      ((2 / 3 * r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((((3 / 2 * θ : ℝ) : ℂ)) * I) := by
    dsimp only [airyZetaComplex, w]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, umbilicAiryRay_cpow θ hα hr]
    push_cast
    ring
  have hζv : airyZetaComplex v =
      -((2 / 3 * r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((-(3 / 2 * θ : ℝ) : ℂ) * I) := by
    dsimp only [airyZetaComplex, v]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, umbilicAiryRay_cpow _ hβ hr,
      show (3 / 2 : ℝ) * (2 * π / 3 - θ) = π + -(3 / 2 * θ) by ring, ofReal_add,
      add_mul, exp_add, exp_pi_mul_I]
    push_cast
    ring
  have hphase : -airyZetaComplex w + -airyZetaComplex v = (-(umbilicAiryPhase θ r) : ℝ) * I := by
    simp only [hζw, hζv, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos,
      ← ofReal_sin, umbilicAiryPhase]
    push_cast
    ring
  change ((2 * π * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (2 * exp (π * I / 6)) *
    (airyPrefactor .ai w * airyPrefactor .ai v) = _
  have hπs : (Real.sqrt π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt hπ.le
  have hc : ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  simp only [airyPrefactor]
  rw [div_mul_div_comm, ← exp_add, hphase, ← mul_div_assoc]
  have hden : 2 * (Real.sqrt π : ℂ) * w ^ (1 / 4 : ℂ) *
      (2 * (Real.sqrt π : ℂ) * v ^ (1 / 4 : ℂ)) =
      4 * (π : ℂ) * ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp (π * I / 6) := by
    calc _ = 4 * (Real.sqrt π : ℂ) ^ 2 * (w ^ (1 / 4 : ℂ) * v ^ (1 / 4 : ℂ)) := by ring
      _ = _ := by rw [hπs, hquarter]; ring
  rw [hden]
  field_simp [Real.pi_ne_zero, hc, exp_ne_zero (π * I / 6)]
  push_cast
  ring

/-- Normalized real profile for comparison with a cosine. -/
private def umbilicCosineProfile (θ r : ℝ) : ℝ :=
  (2 * π * r ^ (1 / 2 : ℝ)) *
    (airyAi (umbilicAiryRay θ r) * airyBi (umbilicAiryRay (-θ) r)).re

/-- The profile approaches its oscillatory cosine model. -/
private theorem tendsto_umbilicCosineProfile_sub_cos {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ π / 3) :
    Tendsto (fun r : ℝ => umbilicCosineProfile θ r - Real.cos (umbilicAiryPhase θ r))
      atTop (𝓝 0) := by
  let β := 2 * π / 3 - θ
  have hπ := Real.pi_pos
  have hθ' : |θ| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hβ' : |β| < π := by dsimp [β]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let A (φ r : ℝ) := airyAi (umbilicAiryRay φ r) / airyPrefactor .ai (umbilicAiryRay φ r)
  have ht : Tendsto (fun r => A θ r * A β r - 1) atTop (𝓝 (0 : ℂ)) := by
    have ht := ((tendsto_umbilicAiryRay_normalizedAi hθ').mul
      (tendsto_umbilicAiryRay_normalizedAi hβ')).sub_const 1
    simpa [A] using ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using ht.norm))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hf (φ : ℝ) : airyAi (umbilicAiryRay φ r) =
      airyPrefactor .ai (umbilicAiryRay φ r) * A φ r := by
    dsimp [A]
    field_simp [RotatedExpansions.prefactor_ne_zero .ai (umbilicAiryRay_ne_zero φ hr)]
  let E := exp ((-(umbilicAiryPhase θ r) : ℝ) * I)
  have hE : E.re = Real.cos (umbilicAiryPhase θ r) := by
    simp [E, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hF : umbilicCosineProfile θ r = (E * (A θ r * A β r)).re := by
    rw [umbilicCosineProfile, re_airyAi_mul_airyBi_eq_rotated, hf θ, hf β,
      ← re_ofReal_mul]
    change (((2 * π * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (2 * exp (π * I / 6) *
      (airyPrefactor .ai (umbilicAiryRay θ r) * A θ r) *
        (airyPrefactor .ai (umbilicAiryRay β r) * A β r))).re = _
    rw [show (((2 * π * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (2 * exp (π * I / 6) *
      (airyPrefactor .ai (umbilicAiryRay θ r) * A θ r) *
        (airyPrefactor .ai (umbilicAiryRay β r) * A β r))) =
      (((2 * π * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (2 * exp (π * I / 6)) *
        (airyPrefactor .ai (umbilicAiryRay θ r) * airyPrefactor .ai (umbilicAiryRay β r))) *
          (A θ r * A β r) by ring, umbilicAiryRay_prefactors hθ₀ hθ hr]
  rw [hF, ← hE, ← sub_re,
    show E * (A θ r * A β r) - E = E * (A θ r * A β r - 1) by ring, Real.norm_eq_abs]
  have hm := Complex.abs_re_le_norm (E * (A θ r * A β r - 1))
  rwa [norm_mul, show ‖E‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul] at hm

/-- Continuity of the normalized profile. -/
private theorem continuous_umbilicCosineProfile (θ : ℝ) : Continuous (umbilicCosineProfile θ) := by
  have hw (φ : ℝ) : Continuous (umbilicAiryRay φ) := by unfold umbilicAiryRay; fun_prop
  unfold umbilicCosineProfile
  refine (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).mul
    (Complex.continuous_re.comp ((differentiable_airyAi.continuous.comp (hw θ)).mul
      (differentiable_airyBi.continuous.comp (hw (-θ)))))

/-- Existence of profile zeros near the predicted phase values. -/
private theorem exists_umbilicCosineProfile_zeros {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 3) :
    ∃ t : ℕ → ℝ, (∀ᶠ n in atTop, 0 < t n ∧
      umbilicCosineProfile θ ((t n / ((4 / 3) * Real.sin (3 / 2 * θ))) ^ (2 / 3 : ℝ)) = 0 ∧
      |t n - ((n : ℝ) * π - π / 2)| ≤ π / 4) := by
  let k := (4 / 3 : ℝ) * Real.sin (3 / 2 * θ)
  have hπ := Real.pi_pos
  have hk : 0 < k :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
  let r (t : ℝ) := (t / k) ^ (2 / 3 : ℝ)
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (2 / 3 : ℝ))).comp (tendsto_id.atTop_div_const hk)
  have hphase {t : ℝ} (ht : 0 ≤ t) : umbilicAiryPhase θ (r t) = t := by
    change k * ((t / k) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = t
    rw [← Real.rpow_mul (div_nonneg ht hk.le), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      Real.rpow_one, mul_div_cancel₀ _ hk.ne']
  let ε (t : ℝ) := umbilicCosineProfile θ (r t) - Real.cos t
  have hε : Tendsto ε atTop (𝓝 0) := by
    refine ((tendsto_umbilicCosineProfile_sub_cos hθ₀.le hθ).comp hr).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, hphase ht, ε]
  have hεc : Continuous ε := by
    unfold ε r
    exact ((continuous_umbilicCosineProfile θ).comp ((Real.continuous_rpow_const (by norm_num)).comp
      (continuous_id.div_const k))).sub Real.continuous_cos
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hε (1 / 2) (by norm_num : 0 < (1 / 2 : ℝ))))
  have hb : ∀ᶠ n : ℕ in atTop, max R 1 ≤ (n : ℝ) * π - π / 2 - Real.arcsin (1 / 2) := by
    have ht := tendsto_atTop_add_const_right atTop (-π / 2 - Real.arcsin (1 / 2))
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hπ)
    refine (ht.eventually (eventually_ge_atTop (max R 1))).mono ?_
    intro n hn
    change max R 1 ≤ (n : ℝ) * π + (-π / 2 - Real.arcsin (1 / 2)) at hn
    linarith
  have hchosen : ∀ᶠ n : ℕ in atTop, ∃ t : ℝ, 0 < t ∧ umbilicCosineProfile θ (r t) = 0 ∧
      |t - ((n : ℝ) * π - π / 2)| ≤ π / 4 := by
    filter_upwards [hb] with n hn
    have hbound : ∀ t ∈ Icc (((n : ℤ) : ℝ) * π - π / 2 - Real.arcsin (1 / 2))
        (((n : ℤ) : ℝ) * π - π / 2 + Real.arcsin (1 / 2)), |ε t| ≤ (1 / 2 : ℝ) := by
      intro t ht
      have hx : R ≤ t := (le_max_left _ _).trans (hn.trans (by exact_mod_cast ht.1))
      exact le_of_lt (by simpa [Real.dist_eq] using hR t hx)
    obtain ⟨t, hti, hz, htd⟩ :=
      Real.exists_zero_sin_add_error (ε := ε) (η := 1 / 2) (δ := π / 2) (n : ℤ)
        (by norm_num) (by norm_num) hεc.continuousOn hbound
    have ht0 : 0 < t := by
      have hh : (1 : ℝ) ≤ t := (le_max_right _ _).trans (hn.trans (by exact_mod_cast hti.1))
      linarith
    refine ⟨t, ht0, ?_, ?_⟩
    · rw [Real.sin_add_pi_div_two] at hz
      dsimp only [ε] at hz
      linarith
    · push_cast at htd
      convert htd using 1; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hchosen
  let t (n : ℕ) := if hn : N ≤ n then (hN n hn).choose else 1
  refine ⟨t, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [show t n = (hN n hn).choose by simp [t, hn]]
  exact (hN n hn).choose_spec

/-- Profile zeros give zeros of the elliptic umbilic integral. -/
private theorem ellipticUmbilicIntegral_zero_of_umbilicCosineProfile {r θ : ℝ} (hr : 0 < r)
    (hz : umbilicCosineProfile θ r = 0) :
    let R := (12 : ℝ) ^ (1 / 3 : ℝ) * r
    ellipticUmbilicIntegral (R * Real.cos θ) (R * Real.sin θ) 0 = 0 := by
  intro R
  let d := (12 : ℝ) ^ (1 / 3 : ℝ)
  have hd : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by dsimp [d]; positivity)
  have hR : R = d * r := rfl
  have hw : (((R * Real.cos θ : ℝ) : ℂ) + I * ((R * Real.sin θ : ℝ) : ℂ)) / (d : ℂ) =
      umbilicAiryRay θ r := by
    rw [umbilicAiryRay, exp_mul_I, ← ofReal_cos, ← ofReal_sin, hR]
    push_cast
    field_simp
  have hv : (((R * Real.cos θ : ℝ) : ℂ) - I * ((R * Real.sin θ : ℝ) : ℂ)) / (d : ℂ) =
      umbilicAiryRay (-θ) r := by
    rw [umbilicAiryRay, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, hR]
    push_cast
    field_simp
    ring
  have hpos : 0 < 2 * π * r ^ (1 / 2 : ℝ) := by positivity
  have hq := (mul_eq_zero.mp hz).resolve_left hpos.ne'
  rw [ellipticUmbilicIntegral_z_zero]
  change _ * ((airyAi (_ / (d : ℂ)) * airyBi (_ / (d : ℂ))).re : ℂ) = 0
  rw [hw, hv, hq, ofReal_zero, mul_zero]

/-- Existence of large plane zeros in the first angular sector. -/
private theorem exists_ellipticUmbilicIntegral_plane_zeros_first_sector {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ ≤ π / 3) :
    ∃ r : ℕ → ℝ, (∀ᶠ n in atTop, 0 < r n ∧
        ellipticUmbilicIntegral (r n * Real.cos θ) (r n * Real.sin θ) 0 = 0) ∧
      (fun n => r n / ellipticUmbilicPlaneZeroRadius n θ - 1) =O[atTop]
        (fun n : ℕ => (1 : ℝ) / n) := by
  obtain ⟨t, ht⟩ := exists_umbilicCosineProfile_zeros hθ₀ hθ
  let s := Real.sin (3 / 2 * θ)
  let k := (4 / 3 : ℝ) * s
  let d := (12 : ℝ) ^ (1 / 3 : ℝ)
  let t₀ (n : ℕ) := (n : ℝ) * π - π / 2
  let r (n : ℕ) := d * (t n / k) ^ (2 / 3 : ℝ)
  have hπ := Real.pi_pos
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hk : 0 < k := mul_pos (by norm_num) hs
  have hd : 0 < d := by dsimp [d]; positivity
  have hconst : d * (3 / 2 : ℝ) ^ (2 / 3 : ℝ) = 3 := by
    have hc : (d * (3 / 2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (3 : ℝ) ^ (3 : ℕ) := by
      rw [mul_pow, show d ^ (3 : ℕ) = 12 by
        rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num [d],
        ← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    exact (pow_left_inj₀ (by positivity) (by norm_num) (by norm_num)).mp hc
  have hr0 (n : ℕ) (hn : 0 < n) :
      ellipticUmbilicPlaneZeroRadius n θ = d * (t₀ n / k) ^ (2 / 3 : ℝ) := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 ≤ (2 * (n : ℝ) - 1) * π / (4 * s) :=
      div_nonneg (mul_nonneg (by linarith) hπ.le) (by positivity)
    have he : t₀ n / k = (3 / 2) * ((2 * (n : ℝ) - 1) * π / (4 * s)) := by
      dsimp [t₀, k]
      field_simp [hs.ne']
    rw [ellipticUmbilicPlaneZeroRadius_def, show Real.sin (3 / 2 * θ) = s from rfl, abs_of_pos hs,
      he, Real.mul_rpow (by norm_num) hpos, ← mul_assoc, hconst]
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [ht] with n hn
    have hpos : 0 < (t n / k) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos hn.1 hk) _
    exact ⟨mul_pos hd hpos, ellipticUmbilicIntegral_zero_of_umbilicCosineProfile hpos hn.2.1⟩
  · refine (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₀
    have ht₀bound : (n : ℝ) * π / 2 ≤ t₀ n := by dsimp [t₀]; nlinarith
    have ht₀ : 0 < t₀ n := lt_of_lt_of_le (by positivity) ht₀bound
    have hratio : r n / ellipticUmbilicPlaneZeroRadius n θ = (t n / t₀ n) ^ (2 / 3 : ℝ) := by
      rw [hr0 n hn₀, show r n = d * (t n / k) ^ (2 / 3 : ℝ) from rfl,
        mul_div_mul_left _ _ hd.ne', ← Real.div_rpow (div_nonneg hn.1.le hk.le)
          (div_nonneg ht₀.le hk.le), div_div_div_cancel_right₀ hk.ne']
    let u := t n / t₀ n
    have hu : 0 < u := div_pos hn.1 ht₀
    have hcontract : |u ^ (2 / 3 : ℝ) - 1| ≤ |u - 1| := by
      rcases le_or_gt 1 u with h | h
      · have h₁ : 1 ≤ u ^ (2 / 3 : ℝ) := Real.one_le_rpow h (by norm_num)
        have h₂ : u ^ (2 / 3 : ℝ) ≤ u := by
          simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      · have h₁ : u ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hu.le h.le (by norm_num)
        have h₂ : u ≤ u ^ (2 / 3 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hu h.le (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h.le)]
        linarith
    simp only [Real.norm_eq_abs, hratio, one_mul]
    calc |u ^ (2 / 3 : ℝ) - 1| ≤ |u - 1| := hcontract
      _ = |t n - t₀ n| / t₀ n := by
        rw [show u - 1 = (t n - t₀ n) / t₀ n by
              dsimp only [u]; rw [sub_div, div_self ht₀.ne'],
          abs_div, abs_of_pos ht₀]
      _ ≤ (π / 4) / t₀ n := div_le_div_of_nonneg_right hn.2.2 ht₀.le
      _ ≤ |(1 : ℝ) / n| := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ ht₀ (by positivity)]
        linarith

/-- Rotational periodicity of the elliptic umbilic integral in polar coordinates. -/
private theorem periodic_ellipticUmbilicIntegral_polar (r : ℝ) :
    Function.Periodic (fun θ => ellipticUmbilicIntegral (r * Real.cos θ) (r * Real.sin θ) 0)
      (2 * π / 3) := by
  intro θ
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  simp only [Real.cos_add, Real.sin_add, hcos, hsin]
  have h₁ : r * (Real.cos θ * (-1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) =
      -(r * Real.cos θ) / 2 - Real.sqrt 3 / 2 * (r * Real.sin θ) := by ring
  have h₂ : r * (Real.sin θ * (-1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) =
      Real.sqrt 3 / 2 * (r * Real.cos θ) - (r * Real.sin θ) / 2 := by ring
  change ellipticUmbilicIntegral _ _ 0 = ellipticUmbilicIntegral _ _ 0
  rw [h₁, h₂, (ellipticUmbilicIntegral_rotate _ _ 0).1]

/-- Angular period of the absolute sine with frequency three halves. -/
private theorem periodic_abs_sin_three_halves :
    Function.Periodic (fun θ : ℝ => |Real.sin (3 / 2 * θ)|) (2 * π / 3) := by
  intro θ
  change |Real.sin (3 / 2 * (θ + 2 * π / 3))| = _
  rw [show (3 / 2 : ℝ) * (θ + 2 * π / 3) = (3 / 2) * θ + π by ring,
    Real.sin_add_pi, abs_neg]

/-- Reflection reduces the polar angle to its absolute value. -/
private theorem ellipticUmbilicIntegral_polar_abs (r θ : ℝ) :
    ellipticUmbilicIntegral (r * Real.cos |θ|) (r * Real.sin |θ|) 0 =
      ellipticUmbilicIntegral (r * Real.cos θ) (r * Real.sin θ) 0 := by
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.cos_neg, Real.sin_neg, mul_neg, ellipticUmbilicIntegral_neg_y]

/-- The absolute sine factor is even in the polar angle. -/
private theorem abs_sin_three_halves_abs (θ : ℝ) :
    |Real.sin (3 / 2 * |θ|)| = |Real.sin (3 / 2 * θ)| := by
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_neg]

/-- The zeros of `Ψ^{(E)}` in the plane `z = 0` (the zeros of 36.2.20) along a ray
`(x, y) = (r cos θ, r sin θ)` with `sin(3θ/2) ≠ 0`: for each large `n` there is a zero at radius
`r_n = 3((2n-1)π/(4|sin(3θ/2)|))^{2/3}(1 + O(1/n))` (DLMF 36.7.8, stated as the existence of such a
sequence of zeros). -/
@[dlmf 36.7.E8]
theorem ellipticUmbilicIntegral_plane_zeros (θ : ℝ) (hθ : Real.sin (3 / 2 * θ) ≠ 0) :
    ∃ r : ℕ → ℝ, (∀ᶠ n in atTop, 0 < r n ∧
        ellipticUmbilicIntegral (r n * Real.cos θ) (r n * Real.sin θ) 0 = 0) ∧
      (fun n => r n / ellipticUmbilicPlaneZeroRadius n θ - 1) =O[atTop]
        (fun n : ℕ => (1 : ℝ) / n) := by
  let β := θ - (Int.floor ((θ + π / 3) / (2 * π / 3)) : ℝ) * (2 * π / 3)
  let α := |β|
  have hT : (0 : ℝ) < 2 * π / 3 := by positivity
  have hl := (le_div_iff₀ hT).mp (Int.floor_le ((θ + π / 3) / (2 * π / 3)))
  have hr := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((θ + π / 3) / (2 * π / 3)))
  have hα : α ≤ π / 3 := by
    apply abs_le.mpr
    dsimp only [β]
    constructor <;> linarith
  have hs : |Real.sin (3 / 2 * α)| = |Real.sin (3 / 2 * θ)| :=
    (abs_sin_three_halves_abs β).trans (periodic_abs_sin_three_halves.sub_int_mul_eq _)
  have ha : 0 < α := by
    have hb : 0 ≤ α := abs_nonneg _
    apply hb.lt_of_ne'
    intro he
    rw [he, mul_zero, Real.sin_zero, abs_zero] at hs
    exact hθ (abs_eq_zero.mp hs.symm)
  obtain ⟨r, hp, he⟩ := exists_ellipticUmbilicIntegral_plane_zeros_first_sector ha hα
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [hp] with n hn
    have hrot := (periodic_ellipticUmbilicIntegral_polar (r n)).sub_int_mul_eq
      (x := θ) (Int.floor ((θ + π / 3) / (2 * π / 3)))
    have heq : ellipticUmbilicIntegral (r n * Real.cos α) (r n * Real.sin α) 0 =
        ellipticUmbilicIntegral (r n * Real.cos θ) (r n * Real.sin θ) 0 :=
      (ellipticUmbilicIntegral_polar_abs (r n) β).trans hrot
    exact ⟨hn.1, heq ▸ hn.2⟩
  · have hh (n : ℕ) : ellipticUmbilicPlaneZeroRadius n α = ellipticUmbilicPlaneZeroRadius n θ := by
      simp only [ellipticUmbilicPlaneZeroRadius_def, hs]
    simpa only [hh] using he

end DLMF.CoalescingSaddles
