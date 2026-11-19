/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.ComplexBesselEnvelopes
public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficients
public import DLMF.Bessel.LogarithmicMonodromy
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex simple-pole expansions on the logarithmic cover

The independent variable is `w=log(zeta)`. The comparison functions, Green kernel,
truncation residual and adaptive-weight constants are actual expressions. A fixed
radius-ratio relaxation is allowed, with its dependence retained in the constant.
Source: Olver, *Asymptotics and Special Functions*, Chapter 12,
Theorem 9.1 and §10, pp. 458–462.
-/

public noncomputable section

open Complex Set Filter ODE
open scoped Real Topology

namespace DLMF.AsymptoticApproximations.BesselComplexEnvelope

/-- The exact cost of relaxing radial monotonicity by a fixed ratio.
Olver, Chapter 12, §10.1, pp. 460–461. -/
@[expose]
def radiusWeightRatio (ν r : ℝ) : ℝ :=
  sSup {a : ℝ | ∃ z t : ℂ, 0 ≤ t.re ∧ t.re ≤ z.re ∧ z ≠ 0 ∧ t ≠ 0 ∧
    ‖t‖ ≤ r * ‖z‖ ∧ a = (weight ν t / weight ν z) ^ 2}

/-- The defining supremum over the relaxed comparison region. -/
theorem radiusWeightRatio_def (ν r : ℝ) : radiusWeightRatio ν r =
    sSup {a : ℝ | ∃ z t : ℂ, 0 ≤ t.re ∧ t.re ≤ z.re ∧ z ≠ 0 ∧ t ≠ 0 ∧
      ‖t‖ ≤ r * ‖z‖ ∧ a = (weight ν t / weight ν z) ^ 2} := rfl

/-- The actual complex simple-pole error constant; `r` measures the ratio of
`abs(zeta)`, so its square root enters the Bessel-argument ratio.
Olver, Chapter 12, §9 and §10, pp. 458–461. -/
@[expose]
def kernelConstant (ν r : ℝ) : ℝ :=
  2 * (1 + radiusWeightRatio ν (Real.sqrt r)) *
    sSup ((fun z : ℂ => ‖z‖ * modulus ν z ^ 2) '' {z | 0 ≤ z.re ∧ z ≠ 0})

/-- The defining supremum kernel constant. -/
theorem kernelConstant_def (ν r : ℝ) : kernelConstant ν r =
    2 * (1 + radiusWeightRatio ν (Real.sqrt r)) *
      sSup ((fun z : ℂ => ‖z‖ * modulus ν z ^ 2) '' {z | 0 ≤ z.re ∧ z ≠ 0}) := rfl

/-- The relaxed constant is finite and locally bounded in order and radius ratio.
The original monotone case has ratio one. The constant cannot remain bounded
as the allowed radius ratio tends to infinity. Olver, Chapter 12, §10, pp. 460–462. -/
theorem radiusWeightRatio_properties {ν : ℝ} (hν : 0 ≤ ν) :
    radiusWeightRatio ν 1 = 1 ∧
      (∀ r : ℝ, 1 ≤ r → 1 ≤ radiusWeightRatio ν r ∧ 0 < kernelConstant ν r) ∧
      Tendsto (radiusWeightRatio ν) atTop atTop ∧
      ∀ N R : ℝ, 0 ≤ N → 1 ≤ R → ∃ C : ℝ,
        ∀ (μ r : ℝ), μ ∈ Icc 0 N → r ∈ Icc 1 R → kernelConstant μ r ≤ C := by
  sorry

end DLMF.AsymptoticApproximations.BesselComplexEnvelope

namespace DLMF.AsymptoticApproximations.ComplexBesselComparison

/-- The two lifted square-root Bessel comparison functions, `I` or `K`.
Olver, Chapter 12, §9, p. 458. -/
@[expose]
def comparison (k : Fin 2) (ν : ℝ) (u w : ℂ) : ℂ :=
  exp (w / 2) * if k = 0 then DLMF.Bessel.besselIOnLog ν (log u + w / 2)
    else DLMF.Bessel.besselKOnLog ν (log u + w / 2)

/-- The defining lifted comparison function. -/
theorem comparison_def (k : Fin 2) (ν : ℝ) (u w : ℂ) : comparison k ν u w =
    exp (w / 2) * if k = 0 then DLMF.Bessel.besselIOnLog ν (log u + w / 2)
      else DLMF.Bessel.besselKOnLog ν (log u + w / 2) := rfl

/-- The consecutive-order compound companion, with the negative `K` sign.
Olver, Chapter 12, (9.02)–(9.03), p. 458. -/
@[expose]
def companion (k : Fin 2) (ν : ℝ) (u w : ℂ) : ℂ :=
  exp w / u * if k = 0 then DLMF.Bessel.besselIOnLog (ν + 1) (log u + w / 2)
    else -DLMF.Bessel.besselKOnLog (ν + 1) (log u + w / 2)

/-- The defining lifted companion. -/
theorem companion_def (k : Fin 2) (ν : ℝ) (u w : ℂ) : companion k ν u w =
    exp w / u * if k = 0 then DLMF.Bessel.besselIOnLog (ν + 1) (log u + w / 2)
      else -DLMF.Bessel.besselKOnLog (ν + 1) (log u + w / 2) := rfl

set_option maxHeartbeats 1000000 in
/-- The two consecutive-order modified Bessel comparison functions have exact logarithmic
coordinate derivatives on every sheet, for arbitrary real order and nonzero complex scale. -/
theorem hasDerivAt_comparison_and_companion (k : Fin 2) (ν : ℝ) (u w : ℂ) (hu : u ≠ 0) :
    HasDerivAt (comparison k ν u)
      (((ν : ℂ) + 1) / 2 * comparison k ν u w + u ^ 2 / 2 * companion k ν u w) w ∧
    HasDerivAt (companion k ν u)
      (exp w / 2 * comparison k ν u w - ((ν : ℂ) - 1) / 2 * companion k ν u w) w := by
  have hgeneral (C : ℂ → ℂ → ℂ) (σ : ℂ) (hσ : σ ^ 2 = 1)
      (hfirst : HasDerivAt (C ν)
        ((ν : ℂ) * C ν (log u + w / 2) +
          σ * exp (log u + w / 2) * C (ν + 1) (log u + w / 2)) (log u + w / 2))
      (hsecond : HasDerivAt (C (ν + 1))
        (σ * exp (log u + w / 2) * C ν (log u + w / 2) -
          ((ν : ℂ) + 1) * C (ν + 1) (log u + w / 2)) (log u + w / 2)) :
      HasDerivAt (fun t => exp (t / 2) * C ν (log u + t / 2))
        (((ν : ℂ) + 1) / 2 * (exp (w / 2) * C ν (log u + w / 2)) +
          u ^ 2 / 2 * (exp w / u * (σ * C (ν + 1) (log u + w / 2)))) w ∧
      HasDerivAt (fun t => exp t / u * (σ * C (ν + 1) (log u + t / 2)))
        (exp w / 2 * (exp (w / 2) * C ν (log u + w / 2)) -
          ((ν : ℂ) - 1) / 2 * (exp w / u * (σ * C (ν + 1) (log u + w / 2)))) w := by
    have ht : HasDerivAt (fun t : ℂ => log u + t / 2) (1 / 2) w :=
      ((hasDerivAt_id w).div_const 2).const_add (log u)
    have he : exp (log u + w / 2) = u * exp (w / 2) := by
      rw [exp_add, exp_log hu]
    have hew : exp (w / 2) ^ 2 = exp w := by
      rw [← exp_nat_mul]
      congr 1
      ring
    constructor
    · apply ((((hasDerivAt_id w).div_const 2).cexp).fun_mul (hfirst.comp w ht)).congr_deriv
      dsimp only [id_eq, Function.comp_def]
      rw [he, ← hew]
      field_simp [hu]
      ring
    · apply (((Complex.hasDerivAt_exp w).div_const u).fun_mul
        ((hsecond.comp w ht).const_mul σ)).congr_deriv
      dsimp only [Function.comp_def]
      rw [he, ← hew]
      field_simp [hu]
      ring_nf
      rw [hσ]
      ring
  have hI (μ t : ℂ) :
      HasDerivAt (DLMF.Bessel.besselIOnLog μ)
        (μ * DLMF.Bessel.besselIOnLog μ t +
          exp t * DLMF.Bessel.besselIOnLog (μ + 1) t) t ∧
      HasDerivAt (DLMF.Bessel.besselIOnLog (μ + 1))
        (exp t * DLMF.Bessel.besselIOnLog μ t -
          (μ + 1) * DLMF.Bessel.besselIOnLog (μ + 1) t) t := by
    constructor
    · apply (DLMF.Bessel.modifiedCylinderOnLog_recurrences μ t).2.1.congr_deriv
      have hr := (DLMF.Bessel.modifiedCylinderOnLog_recurrences μ t).1
      rw [exp_neg] at hr
      field_simp at hr ⊢
      linear_combination hr
    · have hd := (DLMF.Bessel.modifiedCylinderOnLog_recurrences (μ + 1) t).2.1
      have hr := (DLMF.Bessel.modifiedCylinderOnLog_recurrences (μ + 1) t).1
      simp only [add_sub_cancel_right] at hd hr
      apply hd.congr_deriv
      rw [exp_neg] at hr
      field_simp at hr ⊢
      linear_combination -hr
  have hK (μ t : ℂ) :
      HasDerivAt (DLMF.Bessel.besselKOnLog μ)
        (μ * DLMF.Bessel.besselKOnLog μ t -
          exp t * DLMF.Bessel.besselKOnLog (μ + 1) t) t ∧
      HasDerivAt (DLMF.Bessel.besselKOnLog (μ + 1))
        (-exp t * DLMF.Bessel.besselKOnLog μ t -
          (μ + 1) * DLMF.Bessel.besselKOnLog (μ + 1) t) t := by
    constructor
    · apply (DLMF.Bessel.modifiedCylinderOnLog_recurrences μ t).2.2.2.congr_deriv
      have hr := (DLMF.Bessel.modifiedCylinderOnLog_recurrences μ t).2.2.1
      rw [exp_neg] at hr
      field_simp at hr ⊢
      linear_combination hr
    · have hd := (DLMF.Bessel.modifiedCylinderOnLog_recurrences (μ + 1) t).2.2.2
      have hr := (DLMF.Bessel.modifiedCylinderOnLog_recurrences (μ + 1) t).2.2.1
      simp only [add_sub_cancel_right] at hd hr
      apply hd.congr_deriv
      rw [exp_neg] at hr
      field_simp at hr ⊢
      linear_combination -hr
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hP : comparison 0 ν u =
        fun t => exp (t / 2) * DLMF.Bessel.besselIOnLog ν (log u + t / 2) := by
      funext t
      simp [comparison]
    have hQ : companion 0 ν u =
        fun t => exp t / u * DLMF.Bessel.besselIOnLog (ν + 1) (log u + t / 2) := by
      funext t
      simp [companion]
    rw [hP, hQ]
    simpa using hgeneral DLMF.Bessel.besselIOnLog 1 (by norm_num)
        (by simpa only [one_mul] using (hI ν (log u + w / 2)).1)
        (by simpa only [one_mul] using (hI ν (log u + w / 2)).2)
  · have hP : comparison 1 ν u =
        fun t => exp (t / 2) * DLMF.Bessel.besselKOnLog ν (log u + t / 2) := by
      funext t
      simp [comparison]
    have hQ : companion 1 ν u =
        fun t => exp t / u * -DLMF.Bessel.besselKOnLog (ν + 1) (log u + t / 2) := by
      funext t
      simp [companion]
    rw [hP, hQ]
    simpa using hgeneral DLMF.Bessel.besselKOnLog (-1) (by norm_num)
        (by simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using
          (hK ν (log u + w / 2)).1)
        (by simpa only [neg_one_mul] using (hK ν (log u + w / 2)).2)

/-- The exact Green kernel in the `zeta` variable; its Wronskian is `-1/2`.
Olver, Chapter 12, §9, p. 459. -/
@[expose]
def greenKernel (ν : ℝ) (u w v : ℂ) : ℂ :=
  -2 * (comparison 0 ν u v * comparison 1 ν u w -
    comparison 1 ν u v * comparison 0 ν u w)

/-- The defining square-root Bessel Green kernel. -/
theorem greenKernel_def (ν : ℝ) (u w v : ℂ) : greenKernel ν u w v =
    -2 * (comparison 0 ν u v * comparison 1 ν u w -
      comparison 1 ν u v * comparison 0 ν u w) := rfl

/-- The actual finite compound expression on the logarithmic cover. -/
@[expose]
def partialSum (A B : ℕ → ℂ → ℂ) (k : Fin 2) (ν : ℝ) (u : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  simplePolePartialSum (fun s t => A s (exp t)) (fun s t => B s (exp t))
    (comparison k ν u) (companion k ν u) u n w

/-- The defining lifted finite compound sum. -/
theorem partialSum_def (A B : ℕ → ℂ → ℂ) (k : Fin 2) (ν : ℝ)
    (u : ℂ) (n : ℕ) (w : ℂ) : partialSum A B k ν u n w =
    simplePolePartialSum (fun s t => A s (exp t)) (fun s t => B s (exp t))
      (comparison k ν u) (companion k ν u) u n w := rfl

/-- The exact positive envelope on the nonzero physical right half-plane. -/
@[expose]
def envelope (k : Fin 2) (ν : ℝ) (u w : ℂ) : ℝ :=
  ‖exp (w / 2)‖ * BesselComplexEnvelope.modulus ν (u * exp (w / 2)) *
    if k = 0 then BesselComplexEnvelope.weight ν (u * exp (w / 2))
    else (BesselComplexEnvelope.weight ν (u * exp (w / 2)))⁻¹

/-- The defining adaptive comparison envelope. -/
theorem envelope_def (k : Fin 2) (ν : ℝ) (u w : ℂ) : envelope k ν u w =
    ‖exp (w / 2)‖ * BesselComplexEnvelope.modulus ν (u * exp (w / 2)) *
      if k = 0 then BesselComplexEnvelope.weight ν (u * exp (w / 2))
      else (BesselComplexEnvelope.weight ν (u * exp (w / 2)))⁻¹ := rfl

/-- The explicit derivative-kernel majorant after inserting the known
function-error bound into the Volterra equation. Prefix variations are used, so
there is no unknown error under this integral. `k=0` uses an origin tail and
`k=1` a finite initial point. Olver, Chapter12 §9 and Chapter6 §10. -/
@[expose]
def derivativeMajorant (ψ : ℂ → ℂ) (B : ℕ → ℂ → ℂ)
    (k : Fin 2) (ν : ℝ) (u : ℂ) (r : ℝ) (n : ℕ) (γ : ℝ → ℂ) : ℝ :=
  let F := fun s t => exp (γ t / 2) * B s (exp (γ t))
  let V := fun s t => (eVariationOn (F s) (if k = 0 then Ioc 0 t else Icc 0 t)).toReal
  let c := BesselComplexEnvelope.kernelConstant ν r
  ∫ t : ℝ in 0..1, ‖deriv (fun w => greenKernel ν u w (γ t)) (γ 1) / exp (γ 1)‖ *
    (‖ψ (exp (γ t))‖ * envelope k ν u (γ t) * c * Real.exp (c * V 0 t / ‖u‖) *
      V n t / ‖u‖ ^ (2 * n + 1) * ‖deriv γ t‖ +
      ‖if k = 0 then DLMF.Bessel.besselIOnLog ν (log u + γ t / 2)
        else DLMF.Bessel.besselKOnLog ν (log u + γ t / 2)‖ *
          ‖deriv (F n) t‖ / ‖u‖ ^ (2 * n))

/-- The defining differentiated-kernel integral bound. -/
theorem derivativeMajorant_def (ψ : ℂ → ℂ) (B : ℕ → ℂ → ℂ)
    (k : Fin 2) (ν : ℝ) (u : ℂ) (r : ℝ) (n : ℕ) (γ : ℝ → ℂ) :
    derivativeMajorant ψ B k ν u r n γ =
      let F := fun s t => exp (γ t / 2) * B s (exp (γ t))
      let V := fun s t => (eVariationOn (F s) (if k = 0 then Ioc 0 t else Icc 0 t)).toReal
      let c := BesselComplexEnvelope.kernelConstant ν r
      ∫ t : ℝ in 0..1, ‖deriv (fun w => greenKernel ν u w (γ t)) (γ 1) / exp (γ 1)‖ *
        (‖ψ (exp (γ t))‖ * envelope k ν u (γ t) * c * Real.exp (c * V 0 t / ‖u‖) *
          V n t / ‖u‖ ^ (2 * n + 1) * ‖deriv γ t‖ +
          ‖if k = 0 then DLMF.Bessel.besselIOnLog ν (log u + γ t / 2)
            else DLMF.Bessel.besselKOnLog ν (log u + γ t / 2)‖ *
              ‖deriv (F n) t‖ / ‖u‖ ^ (2 * n)) := rfl

set_option maxHeartbeats 1400000 in
/-- Exact differential equation, Wronskian and finite residual on the cover.
No analyticity through the puncture is asserted for nonintegral order.
Olver, Chapter 12, §9, pp. 458–459. -/
theorem comparison_and_partialSum_equations {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} {ν : ℝ} {u : ℂ} (hu : u ≠ 0)
    (hseq : IsSimplePoleCoefficientSequence ψ ν A B D) (n : ℕ) {w : ℂ} (hw : exp w ∈ D) :
    (comparison 0 ν u w * deriv (comparison 1 ν u) w -
      deriv (comparison 0 ν u) w * comparison 1 ν u w) = -exp w / 2 ∧
      ∀ k : Fin 2,
        deriv (deriv (partialSum A B k ν u n)) w - deriv (partialSum A B k ν u n) w -
          (u ^ 2 * exp w / 4 + ((ν : ℂ) ^ 2 - 1) / 4 + exp w * ψ (exp w)) *
            partialSum A B k ν u n w =
          -exp w * comparison k ν u w *
            (2 * exp w * deriv (B n) (exp w) + B n (exp w)) / (2 * u ^ (2 * n)) := by
  constructor
  ·
    have h₀ : comparison 0 ν u = fun v =>
        exp (v / 2) * DLMF.Bessel.besselIOnLog ν (log u + v / 2) := by
      funext v
      simp [comparison]
    have h₁ : comparison 1 ν u = fun v =>
        exp (v / 2) * DLMF.Bessel.besselKOnLog ν (log u + v / 2) := by
      funext v
      simp [comparison]
    have ht : HasDerivAt (fun v : ℂ => log u + v / 2) (1 / 2) w :=
      ((hasDerivAt_id w).div_const 2).const_add (log u)
    have hI : AnalyticAt ℂ (DLMF.Bessel.besselIOnLog ν) (log u + w / 2) :=
      (DLMF.Bessel.analyticOnNhd_cylinderOnLog.2.2.1 (ν, log u + w / 2) (mem_univ _)).comp
        (analyticAt_const.prod analyticAt_id)
    have hK : AnalyticAt ℂ (DLMF.Bessel.besselKOnLog ν) (log u + w / 2) :=
      (DLMF.Bessel.analyticOnNhd_cylinderOnLog.2.2.2 (ν, log u + w / 2) (mem_univ _)).comp
        (analyticAt_const.prod analyticAt_id)
    have hd₀ := ((((hasDerivAt_id w).div_const 2).cexp).fun_mul
      (hI.differentiableAt.hasDerivAt.comp w ht)).deriv
    have hd₁ := ((((hasDerivAt_id w).div_const 2).cexp).fun_mul
      (hK.differentiableAt.hasDerivAt.comp w ht)).deriv
    simp only [id_eq, Function.comp_def] at hd₀ hd₁
    rw [h₀, h₁, hd₀, hd₁]
    dsimp only [id_eq, Function.comp_def]
    have H := DLMF.Bessel.wronskian_besselIOnLog_besselKOnLog ν (log u + w / 2)
    dsimp only [ODE.wronskian] at H
    have hew : exp (w / 2) ^ 2 = exp w := by
      rw [← exp_nat_mul]
      congr 1
      ring
    calc
      _ = exp (w / 2) ^ 2 / 2 *
          (DLMF.Bessel.besselIOnLog ν (log u + w / 2) *
            deriv (DLMF.Bessel.besselKOnLog ν) (log u + w / 2) -
            DLMF.Bessel.besselKOnLog ν (log u + w / 2) *
              deriv (DLMF.Bessel.besselIOnLog ν) (log u + w / 2)) := by ring
      _ = _ := by rw [H, hew]; ring
  · intro k
    let Ω : Set ℂ := D ∩ (fun ζ : ℂ => ζ / exp w) ⁻¹' slitPlane
    let L := fun ζ : ℂ => w + log (ζ / exp w)
    let P := fun ζ => comparison k ν u (L ζ)
    let Q := fun ζ => companion k ν u (L ζ)
    let Y := simplePolePartialSum A B P Q u n
    have hΩ : IsOpen Ω := hD.inter (isOpen_slitPlane.preimage (by fun_prop))
    have hzΩ : exp w ∈ Ω := by
      refine ⟨hw, ?_⟩
      simpa only [mem_preimage, div_self (exp_ne_zero w)] using
        (show (1 : ℂ) ∈ slitPlane by simp)
    have hne (ζ : ℂ) (hζ : ζ ∈ Ω) : ζ ≠ 0 := by
      intro he
      have H := slitPlane_ne_zero hζ.2
      exact H (by dsimp only; rw [he, zero_div])
    have hLD (ζ : ℂ) (hζ : ζ ∈ Ω) : HasDerivAt L (1 / ζ) ζ := by
      apply ((((hasDerivAt_id ζ).div_const (exp w)).clog hζ.2).const_add w).congr_deriv
      field_simp [exp_ne_zero w, hne ζ hζ]
      rfl
    have hLd : DifferentiableOn ℂ L Ω := fun ζ hζ =>
      (hLD ζ hζ).differentiableAt.differentiableWithinAt
    have hLa : AnalyticOnNhd ℂ L Ω := hLd.analyticOnNhd hΩ
    have hPd₀ : DifferentiableOn ℂ (comparison k ν u) univ := fun v _ =>
      (hasDerivAt_comparison_and_companion k ν u v hu).1.differentiableAt.differentiableWithinAt
    have hQd₀ : DifferentiableOn ℂ (companion k ν u) univ := fun v _ =>
      (hasDerivAt_comparison_and_companion k ν u v hu).2.differentiableAt.differentiableWithinAt
    have hPa₀ : AnalyticOnNhd ℂ (comparison k ν u) univ := hPd₀.analyticOnNhd isOpen_univ
    have hQa₀ : AnalyticOnNhd ℂ (companion k ν u) univ := hQd₀.analyticOnNhd isOpen_univ
    have hPa : AnalyticOnNhd ℂ P Ω := fun ζ hζ =>
      (hPa₀ (L ζ) (mem_univ _)).comp (hLa ζ hζ)
    have hQa : AnalyticOnNhd ℂ Q Ω := fun ζ hζ =>
      (hQa₀ (L ζ) (mem_univ _)).comp (hLa ζ hζ)
    have hPD (ζ : ℂ) (hζ : ζ ∈ Ω) :
        deriv P ζ = ((ν : ℂ) + 1) / (2 * ζ) * P ζ + u ^ 2 / (2 * ζ) * Q ζ := by
      have H := ((hasDerivAt_comparison_and_companion k ν u (L ζ) hu).1.comp ζ (hLD ζ hζ)).deriv
      calc
        _ = _ := H
        _ = _ := by field_simp [hne ζ hζ]; ring
    have hQD (ζ : ℂ) (hζ : ζ ∈ Ω) :
        deriv Q ζ = P ζ / 2 - ((ν : ℂ) - 1) / (2 * ζ) * Q ζ := by
      have H := ((hasDerivAt_comparison_and_companion k ν u (L ζ) hu).2.comp ζ (hLD ζ hζ)).deriv
      have he : exp (L ζ) = ζ := by
        dsimp only [L]
        rw [exp_add, exp_log (div_ne_zero (hne ζ hζ) (exp_ne_zero w))]
        field_simp
      calc
        _ = _ := H
        _ = _ := by rw [he]; field_simp [hne ζ hζ]; ring
    have hseqloc : IsSimplePoleCoefficientSequence ψ ν A B Ω :=
      ⟨hseq.1.mono inter_subset_left,
        fun s => (hseq.2.1 s).mono inter_subset_left,
        fun s => (hseq.2.2.1 s).mono inter_subset_left,
        fun ζ hζ => hseq.2.2.2.1 ζ hζ.1,
        fun s ζ hζ => hseq.2.2.2.2.1 s ζ hζ.1,
        fun s ζ hζ => hseq.2.2.2.2.2 s ζ hζ.1⟩
    have hres := simplePolePartialSum_residual hΩ hseqloc hPa hQa hPD hQD hu hzΩ
      (exp_ne_zero w) n
    have hsmall : ∀ᶠ v in 𝓝 w, -π < (v - w).im ∧ (v - w).im < π := by
      have hc : Continuous (fun v : ℂ => (v - w).im) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by
          simpa only [sub_self, zero_im, mem_Ioo] using
            (show -π < (0 : ℝ) ∧ (0 : ℝ) < π from
              ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩)))
    have hLeq : (fun v => L (exp v)) =ᶠ[𝓝 w] (fun v => v) := by
      filter_upwards [hsmall] with v hv
      dsimp only [L]
      rw [← exp_sub, log_exp hv.1 hv.2.le]
      ring
    have hpart : partialSum A B k ν u n =ᶠ[𝓝 w] fun v => Y (exp v) := by
      filter_upwards [hLeq] with v hv
      dsimp only [partialSum, Y, simplePolePartialSum, P, Q]
      rw [hv]
    have hY : ContDiffAt ℂ 2 Y (exp w) := by
      apply ((hPa _ hzΩ).contDiffAt.mul ?_).add ((hQa _ hzΩ).contDiffAt.mul ?_)
      · exact ContDiffAt.sum fun s _ =>
          (((hseq.2.1 s).contDiffAt (hD.mem_nhds hw)).of_le (by norm_num)).div_const _
      · exact ContDiffAt.sum fun s _ =>
          (((hseq.2.2.1 s).contDiffAt (hD.mem_nhds hw)).of_le (by norm_num)).div_const _
    have hd₁ : deriv (fun v => Y (exp v)) w = deriv Y (exp w) * exp w := by
      exact (hY.differentiableAt (by norm_num) |>.hasDerivAt.comp w
        (Complex.hasDerivAt_exp w)).deriv
    have hd₂ := iteratedDeriv_comp_two (f := exp) (g := Y) hY
      (analyticAt_cexp (z := w)).contDiffAt
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Complex.deriv_exp, Function.comp_def] at hd₂
    rw [hpart.deriv.deriv_eq, hpart.deriv_eq, hpart.eq_of_nhds, hd₂, hd₁]
    have hPval : P (exp w) = comparison k ν u w := by
      dsimp only [P]
      rw [hLeq.eq_of_nhds]
    rw [← hPval]
    calc
      _ = exp w ^ 2 * (deriv (deriv Y) (exp w) -
          (u ^ 2 / (4 * exp w) + ((ν : ℂ) ^ 2 - 1) / (4 * exp w ^ 2) +
            ψ (exp w) / exp w) * Y (exp w)) := by
        field_simp [exp_ne_zero w]
        ring
      _ = _ := by
        rw [hres]
        field_simp [exp_ne_zero w, hu]

/-- A finite-reference `K`-type exact solution has the complete adaptive-weight
variation estimate on every progressive path, including a fixed radius-ratio
relaxation. Its derivative is given by differentiating the displayed Green
integral, which supplies an explicit integral majorant as well.
Olver, Chapter 12, Theorem 9.1 and §10, pp. 458–462. -/
theorem exists_complex_simplePole_K_expansion
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} {ν : ℝ} (hν : 0 ≤ ν)
    {u a : ℂ} (hu : u ≠ 0) (ha : exp a ∈ D)
    (hseq : IsSimplePoleCoefficientSequence ψ ν A B D) (n : ℕ) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε {w | exp w ∈ D} ∧ ε a = 0 ∧ deriv ε a = 0 ∧
      (∀ w : ℂ, exp w ∈ D →
        let W := fun t => partialSum A B 1 ν u n t + ε t
        deriv (deriv W) w - deriv W w =
          (u ^ 2 * exp w / 4 + ((ν : ℂ) ^ 2 - 1) / 4 + exp w * ψ (exp w)) * W w) ∧
      ∀ {r : ℝ}, 1 ≤ r → ∀ γ : ℝ → ℂ,
        TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = a → (∀ t ∈ Icc (0 : ℝ) 1, exp (γ t) ∈ D) →
        (∀ t ∈ Icc (0 : ℝ) 1, |(log u + γ t / 2).im| ≤ Real.pi / 2) →
        AntitoneOn (fun t => (u * exp (γ t / 2)).re) (Icc 0 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, ‖exp (γ t)‖ ≤ r * ‖exp (γ s)‖) →
        (∀ s ∈ ({0, n} : Set ℕ), BoundedVariationOn
          (fun t => exp (γ t / 2) * B s (exp (γ t))) (Icc 0 1)) →
        let F := fun s t => exp (γ t / 2) * B s (exp (γ t))
        let V := fun s => (eVariationOn (F s) (Icc 0 1)).toReal
        let c := BesselComplexEnvelope.kernelConstant ν r
        let L := partialSum A B 1 ν u n
        let residual := fun w => (deriv (deriv L) w - deriv L w -
          (u ^ 2 * exp w / 4 + ((ν : ℂ) ^ 2 - 1) / 4 + exp w * ψ (exp w)) * L w) /
            exp (2 * w)
        ‖ε (γ 1)‖ ≤ envelope 1 ν u (γ 1) * c * Real.exp (c * V 0 / ‖u‖) *
          V n / ‖u‖ ^ (2 * n + 1) ∧
        ε (γ 1) = ∫ t : ℝ in 0..1, greenKernel ν u (γ 1) (γ t) *
          (ψ (exp (γ t)) * ε (γ t) / exp (γ t) - residual (γ t)) *
            exp (γ t) * deriv γ t ∧
        deriv ε (γ 1) / exp (γ 1) = ∫ t : ℝ in 0..1,
          deriv (fun w => greenKernel ν u w (γ t)) (γ 1) / exp (γ 1) *
            (ψ (exp (γ t)) * ε (γ t) / exp (γ t) - residual (γ t)) *
              exp (γ t) * deriv γ t ∧
        ‖deriv ε (γ 1) / exp (γ 1)‖ ≤ derivativeMajorant ψ B 1 ν u r n γ := by
  sorry

/-- The `I`-type solution is normalized at the puncture. The complete weight
bound holds along progressive origin paths on the cover, with the same finite
radius-ratio cost. On other sheets the exact `I` monodromy continues the result.
Olver, Chapter 12, Theorem 9.1 and §10.3, pp. 458–462. -/
theorem exists_complex_simplePole_I_expansion
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} {ν : ℝ} (hν : 0 ≤ ν)
    {u : ℂ} (hu : u ≠ 0) (hseq : IsSimplePoleCoefficientSequence ψ ν A B D) (n : ℕ) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε {w | exp w ∈ D} ∧
      (∀ w : ℂ, exp w ∈ D →
        let W := fun t => partialSum A B 0 ν u n t + ε t
        deriv (deriv W) w - deriv W w =
          (u ^ 2 * exp w / 4 + ((ν : ℂ) ^ 2 - 1) / 4 + exp w * ψ (exp w)) * W w) ∧
      ∀ {r : ℝ}, 1 ≤ r → ∀ γ : ℝ → ℂ, ContinuousOn γ (Ioc 0 1) →
        (∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1) →
        (∀ t ∈ Ioc (0 : ℝ) 1, exp (γ t) ∈ D) →
        Tendsto (fun t => (γ t).re) (𝓝[>] 0) atBot →
        (∃ b : ℝ, Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 b)) →
        (∀ t ∈ Ioc (0 : ℝ) 1, |(log u + γ t / 2).im| ≤ Real.pi / 2) →
        MonotoneOn (fun t => (u * exp (γ t / 2)).re) (Ioc 0 1) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc s 1, ‖exp (γ s)‖ ≤ r * ‖exp (γ t)‖) →
        (∀ s ∈ ({0, n} : Set ℕ), BoundedVariationOn
          (fun t => exp (γ t / 2) * B s (exp (γ t))) (Ioc 0 1)) →
        let V := fun s => (eVariationOn
          (fun t => exp (γ t / 2) * B s (exp (γ t))) (Ioc 0 1)).toReal
        let c := BesselComplexEnvelope.kernelConstant ν r
        Tendsto (fun t => ε (γ t) / comparison 0 ν u (γ t)) (𝓝[>] 0) (𝓝 0) ∧
        ‖ε (γ 1)‖ ≤ envelope 0 ν u (γ 1) * c * Real.exp (c * V 0 / ‖u‖) *
          V n / ‖u‖ ^ (2 * n + 1) ∧
        ‖deriv ε (γ 1) / exp (γ 1)‖ ≤ derivativeMajorant ψ B 0 ν u r n γ := by
  sorry

/-- A convergent recessive infinity tail also supplies a `K` reference. All later
paths retain that same tail germ, so changing the sheet at infinity is not
silently treated as the same solution. The full prefix variations include the
infinite endpoint. Olver, Chapter12 Theorem9.1 and §10, pp. 458–462. -/
theorem exists_complex_simplePole_K_endpoint_expansion
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} {ν : ℝ} (hν : 0 ≤ ν)
    {u : ℂ} (hu : u ≠ 0) (hseq : IsSimplePoleCoefficientSequence ψ ν A B D) (n : ℕ)
    (tail : ℝ → ℂ) (htail : ContinuousOn tail (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On tail s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, exp (tail t) ∈ D)
    (hargument : ∀ t ∈ Ioc (0 : ℝ) 1, |(log u + tail t / 2).im| ≤ Real.pi / 2)
    (hinfinity : Tendsto (fun t => (u * exp (tail t / 2)).re) (𝓝[>] 0) atTop)
    (hprogressive : AntitoneOn (fun t => (u * exp (tail t / 2)).re) (Ioc 0 1))
    (hradial : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc s 1,
      ‖exp (tail t)‖ ≤ ‖exp (tail s)‖)
    (hvariation : ∀ s ∈ ({0, n} : Set ℕ), BoundedVariationOn
      (fun t => exp (tail t / 2) * B s (exp (tail t))) (Ioc 0 1)) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε {w | exp w ∈ D} ∧
      (∀ w : ℂ, exp w ∈ D →
        let W := fun t => partialSum A B 1 ν u n t + ε t
        deriv (deriv W) w - deriv W w =
          (u ^ 2 * exp w / 4 + ((ν : ℂ) ^ 2 - 1) / 4 + exp w * ψ (exp w)) * W w) ∧
      Tendsto (fun t => ε (tail t) / comparison 1 ν u (tail t)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {r : ℝ}, 1 ≤ r → ∀ γ : ℝ → ℂ, γ =ᶠ[𝓝[>] 0] tail →
        ContinuousOn γ (Ioc 0 1) →
        (∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1) →
        (∀ t ∈ Ioc (0 : ℝ) 1, exp (γ t) ∈ D) →
        (∀ t ∈ Ioc (0 : ℝ) 1, |(log u + γ t / 2).im| ≤ Real.pi / 2) →
        AntitoneOn (fun t => (u * exp (γ t / 2)).re) (Ioc 0 1) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc s 1, ‖exp (γ t)‖ ≤ r * ‖exp (γ s)‖) →
        (∀ s ∈ ({0, n} : Set ℕ), BoundedVariationOn
          (fun t => exp (γ t / 2) * B s (exp (γ t))) (Ioc 0 1)) →
        let V := fun s => (eVariationOn
          (fun t => exp (γ t / 2) * B s (exp (γ t))) (Ioc 0 1)).toReal
        let c := BesselComplexEnvelope.kernelConstant ν r
        ‖ε (γ 1)‖ ≤ envelope 1 ν u (γ 1) * c * Real.exp (c * V 0 / ‖u‖) *
          V n / ‖u‖ ^ (2 * n + 1) ∧
        ‖deriv ε (γ 1) / exp (γ 1)‖ ≤ derivativeMajorant ψ B 1 ν u r n γ := by
  sorry

end DLMF.AsymptoticApproximations.ComplexBesselComparison
