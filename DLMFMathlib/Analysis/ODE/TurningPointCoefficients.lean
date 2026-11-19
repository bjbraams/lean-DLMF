/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected


import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Turning-point compound expansion coefficients

The coefficient values are complex, while their variable may be real or complex.
The weighted primitive is equivalent to the first-order B relation on star-shaped
domains; the differential form also permits analytic continuation to other domains.
Integration constants are prescribed separately.
The compound finite sum has an exact residual for any entire Airy-equation solution.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§7 and Theorem 7.1, pp. 409–412; §9, pp. 417–419.
The radial square-root fundamental theorem identifies the Euler relation with its
weighted primitive. Iterating the weighted kernels constructs the star-shaped
coefficient sequences, and the Airy companion derivatives telescope the finite residual.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter
open scoped Real BigOperators Topology

namespace ODE

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The compound turning-point coefficient recursion. The `B` integrals have no
free constants; the derivative relation for `A_(s+1)` permits one constant at
each order. Olver, Chapter 11, §7, pp. 409–410. -/
def IsTurningPointCoefficientSequence (ψ : 𝕜 → ℂ) (A B : ℕ → 𝕜 → ℂ)
    (D : Set 𝕜) : Prop :=
  ContDiffOn 𝕜 (⊤ : ℕ∞) ψ D ∧
    (∀ s, ContDiffOn 𝕜 (⊤ : ℕ∞) (A s) D ∧ ContDiffOn 𝕜 (⊤ : ℕ∞) (B s) D) ∧
    (∀ z ∈ D, A 0 z = 1) ∧
    (∀ s z, z ∈ D → 2 * algebraMap 𝕜 ℂ z * deriv (B s) z + B s z =
      ψ z * A s z - deriv (deriv (A s)) z) ∧
    ∀ s z, z ∈ D → 2 * deriv (A (s + 1)) z = ψ z * B s z - deriv (deriv (B s)) z

/-- The explicit smoothness, weighted primitive and derivative-recursion conditions. -/
theorem isTurningPointCoefficientSequence_iff (ψ : 𝕜 → ℂ) (A B : ℕ → 𝕜 → ℂ)
    (D : Set 𝕜) : IsTurningPointCoefficientSequence ψ A B D ↔
      ContDiffOn 𝕜 (⊤ : ℕ∞) ψ D ∧
      (∀ s, ContDiffOn 𝕜 (⊤ : ℕ∞) (A s) D ∧ ContDiffOn 𝕜 (⊤ : ℕ∞) (B s) D) ∧
      (∀ z ∈ D, A 0 z = 1) ∧
      (∀ s z, z ∈ D → 2 * algebraMap 𝕜 ℂ z * deriv (B s) z + B s z =
        ψ z * A s z - deriv (deriv (A s)) z) ∧
      ∀ s z, z ∈ D → 2 * deriv (A (s + 1)) z = ψ z * B s z - deriv (deriv (B s)) z :=
  Iff.rfl

/-- Construct turning-point coefficient data from its actual defining relations. -/
theorem IsTurningPointCoefficientSequence.mk {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ}
    {D : Set 𝕜} (hψ : ContDiffOn 𝕜 (⊤ : ℕ∞) ψ D)
    (hsmooth : ∀ s, ContDiffOn 𝕜 (⊤ : ℕ∞) (A s) D ∧ ContDiffOn 𝕜 (⊤ : ℕ∞) (B s) D)
    (hzero : ∀ z ∈ D, A 0 z = 1)
    (hB : ∀ s z, z ∈ D → 2 * algebraMap 𝕜 ℂ z * deriv (B s) z + B s z =
      ψ z * A s z - deriv (deriv (A s)) z)
    (hA : ∀ s z, z ∈ D →
      2 * deriv (A (s + 1)) z = ψ z * B s z - deriv (deriv (B s)) z) :
    IsTurningPointCoefficientSequence ψ A B D := ⟨hψ, hsmooth, hzero, hB, hA⟩

/-- The removable weighted-primitive value at zero. Olver, Chapter 11,
Lemma 7.1 and the coefficient construction of §7, p. 410. -/
theorem IsTurningPointCoefficientSequence.B_zero {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ}
    {D : Set 𝕜} (h : IsTurningPointCoefficientSequence ψ A B D) (hzero : 0 ∈ D) (s : ℕ) :
    B s 0 = ψ 0 * A s 0 - deriv (deriv (A s)) 0 := by
  simpa only [map_zero, mul_zero, zero_mul, zero_add] using h.2.2.2.1 s 0 hzero

/-- On a star-shaped coefficient domain, the smooth differential relation is
exactly the weighted-integral recursion, including its removable value at zero.
Olver, Chapter 11, Lemma 7.1 and §7, pp. 409–410. -/
theorem IsTurningPointCoefficientSequence.B_eq_weightedRayPrimitive
    [IsScalarTower ℝ 𝕜 ℂ] {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ} {D : Set 𝕜}
    (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    (h : IsTurningPointCoefficientSequence ψ A B D) (s : ℕ) {z : 𝕜} (hz : z ∈ D) :
    B s z = (1 / 2 : ℂ) *
      weightedRayPrimitive (-1 / 2) (fun w => ψ w * A s w - deriv (deriv (A s)) w) z := by
  let H := fun w => ψ w * A s w - deriv (deriv (A s)) w
  have hb := (h.2.1 s).2
  have ha := (h.2.1 s).1
  have ha1 : ContDiffOn 𝕜 (⊤ : ℕ∞) (deriv (A s)) D := ha.deriv_of_isOpen hD (by simp)
  have ha2 : ContDiffOn 𝕜 (⊤ : ℕ∞) (deriv (deriv (A s))) D :=
    ha1.deriv_of_isOpen hD (by simp)
  have hH : ContinuousOn H D := ((h.1.mul ha).sub ha2).continuousOn
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ D := by
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_smul] using hzero
    · simpa only [smul_zero, zero_add] using
        hstar hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hmap (t : ℝ) : algebraMap 𝕜 ℂ (t • z) = (t : ℂ) * algebraMap 𝕜 ℂ z := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ]
    rfl
  have hdB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => B s (t • z))
        (algebraMap 𝕜 ℂ z * deriv (B s) (t • z)) t := by
    have hd := ((hb _ (hpath t ht)).contDiffAt (hD.mem_nhds (hpath t ht))).differentiableAt
      (by simp)
    have hc := (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const z)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, Algebra.smul_def, id_eq,
      map_one, one_mul] using hc
  let P := fun t : ℝ => Real.sqrt t • B s (t • z)
  have hcB : ContinuousOn (fun t : ℝ => B s (t • z)) (Icc (0 : ℝ) 1) :=
    hb.continuousOn.comp (by fun_prop) (fun t ht => hpath t ht)
  have hcP : ContinuousOn P (Icc (0 : ℝ) 1) := Real.continuous_sqrt.continuousOn.smul hcB
  have hi := intervalIntegrable_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ))
    hstar hH hz
  have hdP (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt P ((1 / 2 : ℂ) * (t ^ (-1 / 2 : ℝ) • H (t • z))) t := by
    apply ((Real.hasDerivAt_sqrt ht.1.ne').smul (hdB t ⟨ht.1.le, ht.2.le⟩)).congr_deriv
    have he : 2 * algebraMap 𝕜 ℂ (t • z) * deriv (B s) (t • z) + B s (t • z) = H (t • z) :=
      h.2.2.2.1 s (t • z) (hpath t ⟨ht.1.le, ht.2.le⟩)
    have hp : t ^ (-1 / 2 : ℝ) = (Real.sqrt t)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
      congr 1
      ring
    rw [← he, hp, hmap]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv]
    have htsq : (t : ℂ) = (Real.sqrt t : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt ht.1.le).symm
    rw [htsq]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht.1).ne']
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hcP hdP (hi.const_mul (1 / 2 : ℂ))
  rw [intervalIntegral.integral_const_mul] at hFTC
  simpa only [P, Real.sqrt_one, Real.sqrt_zero, one_smul, zero_smul, zero_smul,
    sub_zero, weightedRayPrimitive] using hFTC.symm

-- Retain the stated base-point membership hypothesis in the public API.
set_option linter.unusedVariables false in
/-- Smooth complex-valued real data admit the full coefficient recursion through
zero, with every integration constant prescribed. Olver, Chapter 11,
§7 and Theorem 7.1, pp. 409–412. -/
theorem exists_turningPointCoefficientSequence_real {D : Set ℝ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ D) (initial : ℕ → ℂ) :
    ∃ A B : ℕ → ℝ → ℂ, IsTurningPointCoefficientSequence ψ A B D ∧
      ∀ s, A (s + 1) 0 = initial s := by
  let Bfun := fun a : ℝ → ℂ => fun z : ℝ => (1 / 2 : ℂ) *
    weightedRayPrimitive (-1 / 2) (fun w => ψ w * a w - deriv (deriv a) w) z
  let T := fun s : ℕ => fun a : ℝ → ℂ => fun z : ℝ => initial s + (1 / 2 : ℂ) * (z : ℂ) *
    weightedRayPrimitive 0 (fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w) z
  have hderiv {a : ℝ → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D) :
      ContDiffOn ℝ (⊤ : ℕ∞) (deriv a) D := ha.deriv_of_isOpen hD (by simp)
  have hdiff {a : ℝ → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D) {z : ℝ} (hz : z ∈ D) :
      DifferentiableAt ℝ a z :=
    ((ha z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hB (a : ℝ → ℂ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Bfun a) D := by
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ψ w * a w - deriv (deriv a) w) D :=
      (hψ.mul ha).sub (hderiv (hderiv ha))
    have hI := contDiffOn_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ))
      hD hstar hH
    exact contDiffOn_const.mul hI
  have hT (s : ℕ) (a : ℝ → ℂ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D) :
      ContDiffOn ℝ (⊤ : ℕ∞) (T s a) D := by
    have hb := hB a ha
    have hH : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w) D :=
      (hψ.mul hb).sub (hderiv (hderiv hb))
    have hI := contDiffOn_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hH
    exact contDiffOn_const.add
      ((contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn).mul hI)
  have hBEuler (a : ℝ → ℂ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D) (z : ℝ) (hz : z ∈ D) :
      2 * (z : ℂ) * deriv (Bfun a) z + Bfun a z = ψ z * a z - deriv (deriv a) z := by
    let H := fun w => ψ w * a w - deriv (deriv a) w
    let I := weightedRayPrimitive (-1 / 2) H
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H D := (hψ.mul ha).sub (hderiv (hderiv ha))
    have hI := contDiffOn_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ))
      hD hstar hH
    have hBd : deriv (Bfun a) z = (1 / 2 : ℂ) * deriv I z :=
      ((hdiff hI hz).hasDerivAt.const_mul (1 / 2 : ℂ)).deriv
    by_cases hz0 : z = 0
    · subst z
      dsimp only [Bfun]
      rw [weightedRayPrimitive_zero (by norm_num : -1 < (-1 / 2 : ℝ))]
      simp only [ofReal_zero, mul_zero, zero_mul, zero_add, Complex.real_smul]
      norm_num
      ring
    · have he := weightedRayPrimitive_differential_equation
        (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH.continuousOn hz hz0
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at he
      simp only [Complex.real_smul] at he
      push_cast at he
      calc
        2 * (z : ℂ) * deriv (Bfun a) z + Bfun a z =
            (z : ℂ) * deriv I z + (1 / 2 : ℂ) * I z := by
          rw [hBd]
          dsimp only [Bfun, I, H]
          ring
        _ = ψ z * a z - deriv (deriv a) z := he
  have hTEuler (s : ℕ) (a : ℝ → ℂ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a D)
      (z : ℝ) (hz : z ∈ D) :
      2 * deriv (T s a) z = ψ z * Bfun a z - deriv (deriv (Bfun a)) z := by
    let H := fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w
    let I := weightedRayPrimitive 0 H
    have hb := hB a ha
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H D := (hψ.mul hb).sub (hderiv (hderiv hb))
    have hI := contDiffOn_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hH
    have hTd : deriv (T s a) z = (1 / 2 : ℂ) * I z +
        (1 / 2 : ℂ) * (z : ℂ) * deriv I z := by
      simpa only [Pi.mul_def, id_eq, Complex.ofReal_one, mul_one] using
        (((((hasDerivAt_id z).ofReal_comp).const_mul (1 / 2 : ℂ)).mul
          (hdiff hI hz).hasDerivAt).const_add (initial s)).deriv
    have he : (z : ℂ) * deriv I z + I z = H z := by
      by_cases hz0 : z = 0
      · subst z
        dsimp only [I]
        rw [weightedRayPrimitive_zero (by norm_num : -1 < (0 : ℝ))]
        norm_num
      · have he := weightedRayPrimitive_differential_equation
          (by norm_num : -1 < (0 : ℝ)) hD hstar hH.continuousOn hz hz0
        simpa only [zero_add, one_smul, Complex.real_smul] using he
    calc
      2 * deriv (T s a) z = (z : ℂ) * deriv I z + I z := by rw [hTd]; ring
      _ = ψ z * Bfun a z - deriv (deriv (Bfun a)) z := he
  let A : ℕ → ℝ → ℂ := Nat.rec (fun _ => 1) (fun s a => T s a)
  let B := fun s => Bfun (A s)
  have hAsucc (s : ℕ) : A (s + 1) = T s (A s) := rfl
  have hAa : ∀ s, ContDiffOn ℝ (⊤ : ℕ∞) (A s) D := by
    intro s
    induction s with
    | zero => exact contDiffOn_const
    | succ s hs => exact hT s (A s) hs
  have hBa (s : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (B s) D := hB (A s) (hAa s)
  refine ⟨A, B, ⟨hψ, fun s => ⟨hAa s, hBa s⟩, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro s z hz
    exact hBEuler (A s) (hAa s) z hz
  · intro s z hz
    rw [hAsucc]
    exact hTEuler s (A s) (hAa s) z hz
  · intro s
    rw [hAsucc]
    simp only [T, ofReal_zero, mul_zero, zero_mul, add_zero]

-- Retain the stated base-point membership hypothesis in the public API.
set_option linter.unusedVariables false in
/-- Analytic data admit analytic turning-point coefficients on an open star-shaped
domain, with prescribed constants at zero. Olver, Chapter 11, §9, pp. 417–419. -/
theorem exists_turningPointCoefficientSequence_complex {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D) {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ D) (initial : ℕ → ℂ) :
    ∃ A B : ℕ → ℂ → ℂ, IsTurningPointCoefficientSequence ψ A B D ∧
      (∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D) ∧
      ∀ s, A (s + 1) 0 = initial s := by
  let Bfun := fun a : ℂ → ℂ => fun z => (1 / 2 : ℂ) *
    weightedRayPrimitive (-1 / 2) (fun w => ψ w * a w - deriv (deriv a) w) z
  let T := fun s : ℕ => fun a : ℂ → ℂ => fun z => initial s + (1 / 2 : ℂ) * z *
    weightedRayPrimitive 0 (fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w) z
  have hB (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a D) : AnalyticOnNhd ℂ (Bfun a) D := by
    have hH : AnalyticOnNhd ℂ (fun w => ψ w * a w - deriv (deriv a) w) D :=
      fun w hw => ((hψ w hw).mul (ha w hw)).sub (ha.deriv.deriv w hw)
    have hI := analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ))
      hD hstar hH
    exact fun z hz => analyticAt_const.mul (hI z hz)
  have hT (s : ℕ) (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a D) :
      AnalyticOnNhd ℂ (T s a) D := by
    have hb := hB a ha
    have hH : AnalyticOnNhd ℂ
        (fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w) D :=
      fun w hw => ((hψ w hw).mul (hb w hw)).sub (hb.deriv.deriv w hw)
    have hI := analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hH
    exact fun z hz => analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul (hI z hz))
  have hBEuler (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a D) (z : ℂ) (hz : z ∈ D) :
      2 * z * deriv (Bfun a) z + Bfun a z = ψ z * a z - deriv (deriv a) z := by
    let H := fun w => ψ w * a w - deriv (deriv a) w
    let I := weightedRayPrimitive (-1 / 2) H
    have hH : AnalyticOnNhd ℂ H D :=
      fun w hw => ((hψ w hw).mul (ha w hw)).sub (ha.deriv.deriv w hw)
    have hI := analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ))
      hD hstar hH
    have hBd : deriv (Bfun a) z = (1 / 2 : ℂ) * deriv I z :=
      ((hI z hz).differentiableAt.hasDerivAt.const_mul (1 / 2 : ℂ)).deriv
    have he := weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH hz
    rw [show (((-1 / 2 : ℝ) + 1 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at he
    calc
      2 * z * deriv (Bfun a) z + Bfun a z = z * deriv I z + (1 / 2 : ℂ) * I z := by
        rw [hBd]
        dsimp only [Bfun, I, H]
        ring
      _ = ψ z * a z - deriv (deriv a) z := he
  have hTEuler (s : ℕ) (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a D) (z : ℂ) (hz : z ∈ D) :
      2 * deriv (T s a) z = ψ z * Bfun a z - deriv (deriv (Bfun a)) z := by
    let H := fun w => ψ w * Bfun a w - deriv (deriv (Bfun a)) w
    let I := weightedRayPrimitive 0 H
    have hb := hB a ha
    have hH : AnalyticOnNhd ℂ H D :=
      fun w hw => ((hψ w hw).mul (hb w hw)).sub (hb.deriv.deriv w hw)
    have hI := analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hH
    have hTd : deriv (T s a) z = (1 / 2 : ℂ) * I z + (1 / 2 : ℂ) * z * deriv I z :=
      by
        simpa only [Pi.mul_def, id_eq, mul_one] using
          ((((hasDerivAt_id z).const_mul (1 / 2 : ℂ)).mul
            (hI z hz).differentiableAt.hasDerivAt).const_add (initial s)).deriv
    have he := weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (0 : ℝ)) hD hstar hH hz
    norm_num only at he
    push_cast at he
    calc
      2 * deriv (T s a) z = z * deriv I z + I z := by rw [hTd]; ring
      _ = ψ z * Bfun a z - deriv (deriv (Bfun a)) z := by simpa only [one_mul] using he
  let A : ℕ → ℂ → ℂ := Nat.rec (fun _ => 1) (fun s a => T s a)
  let B := fun s => Bfun (A s)
  have hAsucc (s : ℕ) : A (s + 1) = T s (A s) := rfl
  have hAa : ∀ s, AnalyticOnNhd ℂ (A s) D := by
    intro s
    induction s with
    | zero => exact fun _ _ => analyticAt_const
    | succ s hs => exact hT s (A s) hs
  have hBa (s : ℕ) : AnalyticOnNhd ℂ (B s) D := hB (A s) (hAa s)
  refine ⟨A, B, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s => ⟨hAa s, hBa s⟩, ?_⟩
  · exact fun z hz => (hψ z hz).contDiffAt.contDiffWithinAt
  · exact fun s => ⟨fun z hz => (hAa s z hz).contDiffAt.contDiffWithinAt,
      fun z hz => (hBa s z hz).contDiffAt.contDiffWithinAt⟩
  · exact fun _ _ => rfl
  · intro s z hz
    simpa only [Algebra.algebraMap_self_apply] using hBEuler (A s) (hAa s) z hz
  · intro s z hz
    rw [hAsucc]
    exact hTEuler s (A s) (hAa s) z hz
  · intro s
    rw [hAsucc]
    simp only [T, mul_zero, zero_mul, add_zero]

/-- Analytic coefficient construction extends to an arbitrary simply connected
domain containing the turning point. The differential recursion gives the
continuation of the weighted primitive without requiring every straight segment
to stay in the domain. Olver, Chapter 11, §9, pp. 417–419. -/
theorem exists_turningPointCoefficientSequence_complex_on_simplyConnected
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (initial : ℕ → ℂ) :
    ∃ A B : ℕ → ℂ → ℂ, IsTurningPointCoefficientSequence ψ A B D ∧
      (∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D) ∧
      ∀ s, A (s + 1) 0 = initial s := by
  sorry

/-- The actual compound sum through `A_n,B_(n-1)`. The scale relation `v^3=u^2`
is asserted in its residual theorem; for positive real `u`, take `v=u^(2/3)`.
Olver, Chapter 11, Theorem 7.1, pp. 410–412. -/
def turningPointPartialSum (A B : ℕ → 𝕜 → ℂ) (C : ℂ → ℂ)
    (u v : ℂ) (n : ℕ) (z : 𝕜) : ℂ :=
  C (v * algebraMap 𝕜 ℂ z) * (∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)) +
    v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ z) *
      (∑ s ∈ Finset.range n, B s z / u ^ (2 * s))

/-- The defining pair of finite sums. -/
theorem turningPointPartialSum_def (A B : ℕ → 𝕜 → ℂ) (C : ℂ → ℂ)
    (u v : ℂ) (n : ℕ) (z : 𝕜) : turningPointPartialSum A B C u v n z =
      C (v * algebraMap 𝕜 ℂ z) * (∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)) +
        v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ z) *
          (∑ s ∈ Finset.range n, B s z / u ^ (2 * s)) := rfl

/-- The zero-order compound sum is the chosen Airy solution times `A_0`. -/
@[simp] theorem turningPointPartialSum_zero (A B : ℕ → 𝕜 → ℂ) (C : ℂ → ℂ)
    (u v : ℂ) (z : 𝕜) :
    turningPointPartialSum A B C u v 0 z = C (v * algebraMap 𝕜 ℂ z) * A 0 z := by
  simp [turningPointPartialSum]

/-- The exact compound residual is a single Airy factor times `B_n+2zB_n'`.
This is the derivative of the weighted coefficient `sqrt(z)*B_n`, and is the
quantity controlling the error variation. Olver, Chapter 11, Theorem 7.1,
pp. 410–412, and the complex version of §9, pp. 417–418. -/
theorem turningPointPartialSum_residual [IsScalarTower ℝ 𝕜 ℂ]
    {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ} {D : Set 𝕜}
    (hD : IsOpen D) (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {C : ℂ → ℂ} (hC : AnalyticOnNhd ℂ C univ)
    (hCode : ∀ w : ℂ, deriv (deriv C) w = w * C w)
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (n : ℕ) {z : 𝕜} (hz : z ∈ D) :
    deriv (deriv (turningPointPartialSum A B C u v n)) z -
      (u ^ 2 * algebraMap 𝕜 ℂ z + ψ z) * turningPointPartialSum A B C u v n z =
        -C (v * algebraMap 𝕜 ℂ z) *
          (B n z + 2 * algebraMap 𝕜 ℂ z * deriv (B n) z) / u ^ (2 * n) := by
  have hjets : let F := fun t : 𝕜 => C (v * algebraMap 𝕜 ℂ t)
    let G := fun t : 𝕜 => v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ t)
    ∀ a b : 𝕜 → ℂ, ContDiffAt 𝕜 2 a z → ContDiffAt 𝕜 2 b z → ∀ ψ : ℂ,
      deriv (deriv (fun t => F t * a t + G t * b t)) z -
        (u ^ 2 * algebraMap 𝕜 ℂ z + ψ) * (F z * a z + G z * b z) =
      F z * (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ * a z) +
        G z * (deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ * b z) := by
    intro F G
    have hι : ContDiff 𝕜 (⊤ : ℕ∞) (algebraMap 𝕜 ℂ) :=
      (algebraMapCLM 𝕜 ℂ).contDiff
    have hιd (t : 𝕜) : HasDerivAt (algebraMap 𝕜 ℂ) (1 : ℂ) t := by
      apply ((algebraMapCLM 𝕜 ℂ).hasDerivAt (x := t)).congr_deriv
      exact map_one (algebraMap 𝕜 ℂ)
    have hξd (t : 𝕜) : HasDerivAt (fun t : 𝕜 => v * algebraMap 𝕜 ℂ t) v t := by
      simpa only [mul_one] using (hιd t).const_mul v
    have hCtop : ContDiff ℂ (⊤ : ℕ∞) C := contDiffOn_univ.mp
      (fun t _ => (hC t (mem_univ t)).contDiffAt.contDiffWithinAt)
    have hCdtop : ContDiff ℂ (⊤ : ℕ∞) (deriv C) := contDiffOn_univ.mp
      (fun t _ => (hC.deriv t (mem_univ t)).contDiffAt.contDiffWithinAt)
    have hFtop : ContDiff 𝕜 (⊤ : ℕ∞) F :=
      (hCtop.restrict_scalars 𝕜).comp (contDiff_const.mul hι)
    have hGtop : ContDiff 𝕜 (⊤ : ℕ∞) G :=
      contDiff_const.mul ((hCdtop.restrict_scalars 𝕜).comp (contDiff_const.mul hι))
    have hFC (t : 𝕜) : HasDerivAt F (v * deriv C (v * algebraMap 𝕜 ℂ t)) t := by
      have hdC :=
        (hC (v * algebraMap 𝕜 ℂ t) (mem_univ _)).differentiableAt.hasDerivAt.hasFDerivAt
      have hd := (hdC.restrictScalars 𝕜).comp_hasDerivAt t (hξd t)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hd
    have hFd (t : 𝕜) : HasDerivAt F (u ^ 2 * G t) t := by
      apply (hFC t).congr_deriv
      dsimp only [G]
      field_simp [hu]
    have hGd (t : 𝕜) : HasDerivAt G (algebraMap 𝕜 ℂ t * F t) t := by
      have hdC :=
        (hC.deriv (v * algebraMap 𝕜 ℂ t) (mem_univ _)).differentiableAt.hasDerivAt.hasFDerivAt
      have hd := (hdC.restrictScalars 𝕜).comp_hasDerivAt t (hξd t)
      have hd' : HasDerivAt (fun t : 𝕜 => deriv C (v * algebraMap 𝕜 ℂ t))
          (v * deriv (deriv C) (v * algebraMap 𝕜 ℂ t)) t := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hd
      apply (hd'.const_mul (v / u ^ 2)).congr_deriv
      dsimp only [F]
      rw [hCode]
      calc
        v / u ^ 2 * (v * (v * algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t))) =
            (v ^ 3 / u ^ 2) * (algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t)) := by ring
        _ = algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t) := by
          rw [hscale, div_self (pow_ne_zero 2 hu), one_mul]
    have hFderiv : deriv F = fun t => u ^ 2 * G t := funext fun t => (hFd t).deriv
    have hGderiv : deriv G = fun t => algebraMap 𝕜 ℂ t * F t := funext fun t => (hGd t).deriv
    have hFsecond (t : 𝕜) : deriv (deriv F) t = u ^ 2 * algebraMap 𝕜 ℂ t * F t := by
      rw [hFderiv]
      simpa only [mul_assoc] using ((hGd t).const_mul (u ^ 2)).deriv
    have hGsecond (t : 𝕜) : deriv (deriv G) t = F t +
        u ^ 2 * algebraMap 𝕜 ℂ t * G t := by
      rw [hGderiv]
      simpa only [Pi.mul_def, one_mul, mul_assoc, mul_left_comm] using ((hιd t).mul (hFd t)).deriv
    intro a b ha hb ψ
    have hF2 : ContDiffAt 𝕜 2 F z := hFtop.contDiffAt.of_le (by simp)
    have hG2 : ContDiffAt 𝕜 2 G z := hGtop.contDiffAt.of_le (by simp)
    have hsum := iteratedDeriv_fun_add (n := 2) (hF2.mul ha) (hG2.mul hb)
    have hFA := iteratedDeriv_fun_mul (n := 2) hF2 ha
    have hGB := iteratedDeriv_fun_mul (n := 2) hG2 hb
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ] at hsum hFA hGB
    rw [hsum, hFA, hGB, hFsecond, hGsecond, hFderiv, hGderiv]
    ring

  have hsums : let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
    let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
    ContDiffAt 𝕜 2 a z ∧ ContDiffAt 𝕜 2 b z ∧
      (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ z * a z =
        -(B n z + 2 * algebraMap 𝕜 ℂ z * deriv (B n) z) / u ^ (2 * n)) ∧
      deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z = 0 := by
    intro a b
    have hA (s : ℕ) : ContDiffAt 𝕜 2 (A s) z :=
      (((hcoeff.2.1 s).1 z hz).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
    have hB (s : ℕ) : ContDiffAt 𝕜 2 (B s) z :=
      (((hcoeff.2.1 s).2 z hz).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
    have ha : ContDiffAt 𝕜 2 a z := ContDiffAt.sum fun s _ => (hA s).div_const _
    have hb : ContDiffAt 𝕜 2 b z := ContDiffAt.sum fun s _ => (hB s).div_const _
    have hsum (Y : ℕ → 𝕜 → ℂ) (hY : ∀ s, ContDiffAt 𝕜 2 (Y s) z)
        (r k : ℕ) (hk : k ≤ 2) :
        iteratedDeriv k (fun z => ∑ s ∈ Finset.range r, Y s z / u ^ (2 * s)) z =
          ∑ s ∈ Finset.range r, iteratedDeriv k (Y s) z / u ^ (2 * s) := by
      rw [iteratedDeriv_fun_sum (fun s _ => ((hY s).of_le (by exact_mod_cast hk)).div_const _)]
      simp only [iteratedDeriv_div_const]
    have ha1 : deriv a z = ∑ s ∈ Finset.range (n + 1), deriv (A s) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_one] using hsum A hA (n + 1) 1 (by omega)
    have ha2 : deriv (deriv a) z =
        ∑ s ∈ Finset.range (n + 1), deriv (deriv (A s)) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum A hA (n + 1) 2 le_rfl
    have hb1 : deriv b z = ∑ s ∈ Finset.range n, deriv (B s) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_one] using hsum B hB n 1 (by omega)
    have hb2 : deriv (deriv b) z =
        ∑ s ∈ Finset.range n, deriv (deriv (B s)) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum B hB n 2 le_rfl
    let H := fun s => B s z + 2 * algebraMap 𝕜 ℂ z * deriv (B s) z
    let K := fun s => 2 * deriv (A (s + 1)) z
    have hAc (s : ℕ) : deriv (deriv (A s)) z - ψ z * A s z = -H s := by
      dsimp only [H]
      linear_combination hcoeff.2.2.2.1 s z hz
    have hBc (s : ℕ) : deriv (deriv (B s)) z - ψ z * B s z = -K s := by
      dsimp only [K]
      linear_combination hcoeff.2.2.2.2 s z hz
    have hAr : deriv (deriv a) z - ψ z * a z =
        -(∑ s ∈ Finset.range (n + 1), H s / u ^ (2 * s)) := by
      rw [ha2]
      dsimp only [a]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      calc
        deriv (deriv (A s)) z / u ^ (2 * s) - ψ z * (A s z / u ^ (2 * s)) =
            (deriv (deriv (A s)) z - ψ z * A s z) / u ^ (2 * s) := by ring
        _ = -(H s / u ^ (2 * s)) := by rw [hAc]; ring
    have hBr : 2 * algebraMap 𝕜 ℂ z * deriv b z + b z =
        ∑ s ∈ Finset.range n, H s / u ^ (2 * s) := by
      rw [hb1]
      dsimp only [b]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [H]
      ring
    have hBs : deriv (deriv b) z - ψ z * b z =
        -(∑ s ∈ Finset.range n, K s / u ^ (2 * s)) := by
      rw [hb2]
      dsimp only [b]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      calc
        deriv (deriv (B s)) z / u ^ (2 * s) - ψ z * (B s z / u ^ (2 * s)) =
            (deriv (deriv (B s)) z - ψ z * B s z) / u ^ (2 * s) := by ring
        _ = -(K s / u ^ (2 * s)) := by rw [hBc]; ring
    have ha0 : deriv (A 0) z = 0 := by
      have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
        eventually_of_mem (hD.mem_nhds hz) fun w hw => hcoeff.2.2.1 w hw
      rw [he.deriv_eq, deriv_const]
    have hAs : 2 * u ^ 2 * deriv a z = ∑ s ∈ Finset.range n, K s / u ^ (2 * s) := by
      rw [ha1, Finset.sum_range_succ']
      norm_num only [ha0, zero_div, add_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [K]
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
      field_simp [hu]
    refine ⟨ha, hb, ?_, ?_⟩
    · calc
        deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ z * a z =
            (deriv (deriv a) z - ψ z * a z) + (2 * algebraMap 𝕜 ℂ z * deriv b z + b z) := by
          ring
        _ = -(H n / u ^ (2 * n)) := by rw [hAr, hBr, Finset.sum_range_succ]; ring
        _ = -(B n z + 2 * algebraMap 𝕜 ℂ z * deriv (B n) z) / u ^ (2 * n) := by
          dsimp only [H]
          ring
    · calc
        deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z =
            (deriv (deriv b) z - ψ z * b z) + 2 * u ^ 2 * deriv a z := by ring
        _ = 0 := by rw [hBs, hAs]; ring

  let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  obtain ⟨ha, hb, hRa, hRb⟩ := hsums
  have hp := hjets a b ha hb (ψ z)
  calc
    _ = C (v * algebraMap 𝕜 ℂ z) *
        (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ z * a z) +
      (v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ z)) *
        (deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z) := hp
    _ = _ := by rw [hRa, hRb, mul_zero, add_zero]; ring

end ODE
