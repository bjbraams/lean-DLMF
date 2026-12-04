/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.ExtremalFamily
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Contour.Primitive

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
theorem IsTurningPointCoefficientSequence.coeffB_zero {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ}
    {D : Set 𝕜} (h : IsTurningPointCoefficientSequence ψ A B D) (hzero : 0 ∈ D) (s : ℕ) :
    B s 0 = ψ 0 * A s 0 - deriv (deriv (A s)) 0 := by
  simpa only [map_zero, mul_zero, zero_mul, zero_add] using h.2.2.2.1 s 0 hzero

/-- On a star-shaped coefficient domain, the smooth differential relation is
exactly the weighted-integral recursion, including its removable value at zero.
Olver, Chapter 11, Lemma 7.1 and §7, pp. 409–410. -/
theorem IsTurningPointCoefficientSequence.coeffB_eq_weightedRayPrimitive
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

/-- Smooth complex-valued real data admit the full coefficient recursion through
zero, with every integration constant prescribed. Olver, Chapter 11,
§7 and Theorem 7.1, pp. 409–412. -/
theorem exists_turningPointCoefficientSequence_real {D : Set ℝ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {ψ : ℝ → ℂ}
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

/-- Analytic data admit analytic turning-point coefficients on an open star-shaped
domain, with prescribed constants at zero. Olver, Chapter 11, §9, pp. 417–419. -/
theorem exists_turningPointCoefficientSequence_complex {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {ψ : ℂ → ℂ}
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

/-- On a star-shaped open domain the removable equation `2 z B' + B = H` has an analytic
solution, the halved weighted ray primitive of `H`. -/
theorem exists_analyticOnNhd_two_mul_deriv_add_eq_of_starConvex {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H D) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B D ∧ ∀ z ∈ D, 2 * z * deriv B z + B z = H z := by
  have hI := analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH
  refine ⟨fun z => (1 / 2 : ℂ) * weightedRayPrimitive (-1 / 2) H z,
    fun z hz => analyticAt_const.mul (hI z hz), fun z hz => ?_⟩
  have hBd : deriv (fun z => (1 / 2 : ℂ) * weightedRayPrimitive (-1 / 2) H z) z =
      (1 / 2 : ℂ) * deriv (weightedRayPrimitive (-1 / 2) H) z :=
    ((hI z hz).differentiableAt.hasDerivAt.const_mul (1 / 2 : ℂ)).deriv
  have he := weightedRayPrimitive_complex_differential_equation
    (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH hz
  rw [show (((-1 / 2 : ℝ) + 1 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at he
  rw [hBd]
  linear_combination he

/-- On a simply connected open domain containing the origin, the removable equation
`2 z B' + B = H` has an analytic solution. The case of a proper domain is transported to the unit
disc by the normalized Riemann map `f`: with `f = z g` and `m ^ 2 = g`, the function
`B = m (b ∘ f)` solves the equation when `2 ζ b' + b = (H m / f') ∘ f⁻¹` on the disc. -/
theorem exists_analyticOnNhd_two_mul_deriv_add_eq {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) (hzero : 0 ∈ D) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H D) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B D ∧ ∀ z ∈ D, 2 * z * deriv B z + B z = H z := by
  by_cases hU : D = univ
  · subst hU
    exact exists_analyticOnNhd_two_mul_deriv_add_eq_of_starConvex isOpen_univ
      (starConvex_univ 0) hH
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hD hsc hU hzero
  have hfa : AnalyticOnNhd ℂ f D := hf.differentiableOn.analyticOnNhd hD
  have hf'ne : ∀ z ∈ D, deriv f z ≠ 0 := fun z hz =>
    hf.isPointedDiscInjectionOn.deriv_ne_zero hD hz
  set g := dslope f 0
  have hfg : ∀ z, f z = z * g z := fun z => by
    have h := sub_smul_dslope f 0 z
    rw [hf.map_base, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hga : AnalyticOnNhd ℂ g D := hfa.dslope 0
  have hgne : ∀ z ∈ D, g z ≠ 0 := by
    intro z hz hg0
    by_cases hz0 : z = 0
    · subst hz0
      exact hf'ne 0 hzero (by simpa only [g, dslope_same] using hg0)
    · exact hz0 (hf.injOn hz hzero (by rw [hfg z, hg0, mul_zero, hf.map_base]))
  obtain ⟨m, hmd, hm2⟩ := TauCeti.exists_differentiableOn_pow_eq hsc hD hga.differentiableOn
    (by rintro ⟨z, hz, he⟩; exact hgne z hz he) (by decide : 2 ≠ 0)
  have hma : AnalyticOnNhd ℂ m D := hmd.analyticOnNhd hD
  have hmne : ∀ z ∈ D, m z ≠ 0 := fun z hz he =>
    hgne z hz (by rw [← hm2 hz]; simp [he])
  have hmm' : ∀ z ∈ D, 2 * m z * deriv m z = deriv g z := by
    intro z hz
    have heq : (fun w => m w ^ 2) =ᶠ[𝓝 z] g :=
      Filter.eventually_of_mem (hD.mem_nhds hz) fun w hw => hm2 hw
    have hd : HasDerivAt (fun w => m w ^ 2) (2 * m z * deriv m z) z := by
      have h := (hasDerivAt_pow 2 (m z)).comp z (hma z hz).differentiableAt.hasDerivAt
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h
    rw [← heq.deriv_eq, hd.deriv]
  have hf' : ∀ z ∈ D, deriv f z = g z + z * deriv g z := by
    intro z hz
    rw [show f = fun w => w * g w from funext hfg]
    have h : HasDerivAt (fun w => w * g w) (1 * g z + z * deriv g z) z :=
      (hasDerivAt_id' z).mul (hga z hz).differentiableAt.hasDerivAt
    rw [h.deriv, one_mul]
  set φ := Function.invFunOn f D
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    have h := hf.differentiableOn.invFunOn hD hf.injOn
    rwa [hf.image_eq] at h
  have hφmaps : MapsTo φ (Metric.ball 0 1) D := by
    intro ζ hζ
    obtain ⟨z, hz, rfl⟩ := hf.surjOn hζ
    exact Function.invFunOn_mem ⟨z, hz, rfl⟩
  set h₂ := fun ζ => H (φ ζ) * m (φ ζ) / deriv f (φ ζ)
  have hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    refine DifferentiableOn.div ?_ ?_ fun ζ hζ => hf'ne _ (hφmaps hζ)
    · exact (hH.differentiableOn.comp hφd hφmaps).mul (hmd.comp hφd hφmaps)
    · exact hfa.deriv.differentiableOn.comp hφd hφmaps
  obtain ⟨b, hba, hbeq⟩ := exists_analyticOnNhd_two_mul_deriv_add_eq_of_starConvex
    Metric.isOpen_ball ((convex_ball 0 1).starConvex (Metric.mem_ball_self one_pos)) hh₂
  refine ⟨fun z => m z * b (f z), fun z hz =>
    (hma z hz).mul ((hba (f z) (hf.mapsTo hz)).comp (hfa z hz)), fun z hz => ?_⟩
  have hfz := hf.mapsTo hz
  have hdB : deriv (fun z => m z * b (f z)) z =
      deriv m z * b (f z) + m z * (deriv b (f z) * deriv f z) :=
    ((hma z hz).differentiableAt.hasDerivAt.mul
      ((hba _ hfz).differentiableAt.hasDerivAt.comp z
        (hfa z hz).differentiableAt.hasDerivAt)).deriv
  have hb' : (2 * f z * deriv b (f z) + b (f z)) * deriv f z = H z * m z := by
    rw [hbeq (f z) hfz]
    simp only [h₂, φ, hf.injOn.leftInvOn_invFunOn hz]
    field_simp [hf'ne z hz]
  rw [hdB]
  apply mul_left_cancel₀ (hmne z hz)
  linear_combination z * b (f z) * hmm' z hz +
    (2 * z * deriv b (f z) * deriv f z + b (f z)) * hm2 hz - b (f z) * hf' z hz -
    2 * deriv b (f z) * deriv f z * hfg z + hb'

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
  have hHull := hsc.filledHull_subset hD
  have hBex : ∀ a : {a : ℂ → ℂ // AnalyticOnNhd ℂ a D}, ∃ b : {b : ℂ → ℂ // AnalyticOnNhd ℂ b D},
      ∀ z ∈ D, 2 * z * deriv b.1 z + b.1 z = ψ z * a.1 z - deriv (deriv a.1) z := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb, hbeq⟩ := exists_analyticOnNhd_two_mul_deriv_add_eq hD hsc hzero
      (fun z hz => ((hψ z hz).mul (ha z hz)).sub (ha.deriv.deriv z hz))
    exact ⟨⟨b, hb⟩, hbeq⟩
  choose Bf hBf using hBex
  have hTex : ∀ (s : ℕ) (a : {a : ℂ → ℂ // AnalyticOnNhd ℂ a D}),
      ∃ c : {c : ℂ → ℂ // AnalyticOnNhd ℂ c D}, c.1 0 = initial s ∧
        ∀ z ∈ D, 2 * deriv c.1 z = ψ z * (Bf a).1 z - deriv (deriv (Bf a).1) z := by
    intro s a
    have hb := (Bf a).2
    have hK : AnalyticOnNhd ℂ
        (fun z => (1 / 2 : ℂ) * (ψ z * (Bf a).1 z - deriv (deriv (Bf a).1) z)) D :=
      fun z hz => analyticAt_const.mul (((hψ z hz).mul (hb z hz)).sub (hb.deriv.deriv z hz))
    obtain ⟨P, hP0, hP⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
      hK.differentiableOn).with_val_at 0 (initial s)
    have hPd : DifferentiableOn ℂ P D := fun z hz =>
      (hP z hz).differentiableAt.differentiableWithinAt
    refine ⟨⟨P, hPd.analyticOnNhd hD⟩, hP0, fun z hz => ?_⟩
    rw [(hP z hz).deriv]
    ring
  choose Tf hTf0 hTf using hTex
  let A : ℕ → {a : ℂ → ℂ // AnalyticOnNhd ℂ a D} :=
    Nat.rec ⟨fun _ => 1, fun _ _ => analyticAt_const⟩ (fun s a => Tf s a)
  refine ⟨fun s => (A s).1, fun s => (Bf (A s)).1, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun s => ⟨(A s).2, (Bf (A s)).2⟩, fun s => hTf0 s (A s)⟩
  · exact fun z hz => (hψ z hz).contDiffAt.contDiffWithinAt
  · exact fun s => ⟨fun z hz => ((A s).2 z hz).contDiffAt.contDiffWithinAt,
      fun z hz => ((Bf (A s)).2 z hz).contDiffAt.contDiffWithinAt⟩
  · exact fun _ _ => rfl
  · intro s z hz
    simpa only [Algebra.algebraMap_self_apply] using hBf (A s) z hz
  · exact fun s z hz => hTf s (A s) z hz

/-! ### Finite scaled sums and second-order Leibniz jets -/

section ScaledSums

variable {z : 𝕜}

/-- The Leibniz rule for the second derivative of `F * a + G * b` at a point where all four
functions are twice continuously differentiable. -/
theorem deriv_deriv_mul_add_mul {F G a b : 𝕜 → ℂ} (hF : ContDiffAt 𝕜 2 F z)
    (hG : ContDiffAt 𝕜 2 G z) (ha : ContDiffAt 𝕜 2 a z) (hb : ContDiffAt 𝕜 2 b z) :
    deriv (deriv (fun t => F t * a t + G t * b t)) z =
      deriv (deriv F) z * a z + 2 * deriv F z * deriv a z + F z * deriv (deriv a) z +
        (deriv (deriv G) z * b z + 2 * deriv G z * deriv b z + G z * deriv (deriv b) z) := by
  have hsum := iteratedDeriv_fun_add (n := 2) (hF.mul ha) (hG.mul hb)
  have hFA := iteratedDeriv_fun_mul (n := 2) hF ha
  have hGB := iteratedDeriv_fun_mul (n := 2) hG hb
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hsum hFA hGB
  rw [hsum, hFA, hGB]
  ring

/-- The derivative of a finite sum `∑ Y s w / c s` is the sum of the scaled derivatives. -/
theorem deriv_sum_div {Y : ℕ → 𝕜 → ℂ} (t : Finset ℕ) (c : ℕ → ℂ)
    (hY : ∀ s, DifferentiableAt 𝕜 (Y s) z) :
    deriv (fun w => ∑ s ∈ t, Y s w / c s) z = ∑ s ∈ t, deriv (Y s) z / c s := by
  simpa only [deriv_div_const] using
    deriv_fun_sum (u := t) (fun s _ => (hY s).div_const (c s))

/-- The second derivative of a finite sum `∑ Y s w / c s` of functions twice continuously
differentiable at `z` is the sum of the scaled second derivatives. -/
theorem deriv_deriv_sum_div {Y : ℕ → 𝕜 → ℂ} (t : Finset ℕ) (c : ℕ → ℂ)
    (hY : ∀ s, ContDiffAt 𝕜 2 (Y s) z) :
    deriv (deriv (fun w => ∑ s ∈ t, Y s w / c s)) z =
      ∑ s ∈ t, deriv (deriv (Y s)) z / c s := by
  have hd := iteratedDeriv_fun_sum (n := 2) (I := t) (f := fun s w => Y s w / c s) (x := z)
    (fun s _ => (hY s).div_const _)
  simpa only [iteratedDeriv_div_const, iteratedDeriv_succ, iteratedDeriv_zero] using hd

/-- Multiplying a finite sum `∑_{s ≤ n} f s / u^(2s)` with `f 0 = 0` by `u²` shifts its
index down by one. -/
theorem sq_mul_sum_range_succ_div_pow (f : ℕ → ℂ) (h0 : f 0 = 0) {u : ℂ} (hu : u ≠ 0)
    (n : ℕ) :
    u ^ 2 * ∑ s ∈ Finset.range (n + 1), f s / u ^ (2 * s) =
      ∑ s ∈ Finset.range n, f (s + 1) / u ^ (2 * s) := by
  rw [Finset.sum_range_succ', h0, zero_div, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
  field_simp [hu]

/-- At a point where the turning-point coefficient recursion holds, the two finite
coefficient sums `a = ∑_{s ≤ n} A_s / u^(2s)` and `b = ∑_{s < n} B_s / u^(2s)` satisfy the
residual relations of Olver, Chapter 11, Theorem 7.1, pp. 410–412: the `A` relation leaves
only the top-order term, and the `B` relation telescopes to zero. -/
theorem turningPointCoefficientSums_residual {ψ : 𝕜 → ℂ} {A B : ℕ → 𝕜 → ℂ} {u : ℂ}
    (hu : u ≠ 0) (n : ℕ) (hA : ∀ s, ContDiffAt 𝕜 2 (A s) z)
    (hB : ∀ s, ContDiffAt 𝕜 2 (B s) z) (hA0 : deriv (A 0) z = 0)
    (hAeq : ∀ s, 2 * algebraMap 𝕜 ℂ z * deriv (B s) z + B s z =
      ψ z * A s z - deriv (deriv (A s)) z)
    (hBeq : ∀ s, 2 * deriv (A (s + 1)) z = ψ z * B s z - deriv (deriv (B s)) z) :
    let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
    let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
    (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ z * a z =
        -(B n z + 2 * algebraMap 𝕜 ℂ z * deriv (B n) z) / u ^ (2 * n)) ∧
      deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z = 0 := by
  intro a b
  have ha1 := deriv_sum_div (Finset.range (n + 1)) (fun s => u ^ (2 * s))
    fun s => (hA s).differentiableAt (by norm_num)
  have hb1 := deriv_sum_div (Finset.range n) (fun s => u ^ (2 * s))
    fun s => (hB s).differentiableAt (by norm_num)
  have ha2 := deriv_deriv_sum_div (Finset.range (n + 1)) (fun s => u ^ (2 * s)) hA
  have hb2 := deriv_deriv_sum_div (Finset.range n) (fun s => u ^ (2 * s)) hB
  have hAs := sq_mul_sum_range_succ_div_pow (fun s => deriv (A s) z) hA0 hu n
  beta_reduce at ha1 ha2 hb1 hb2 hAs
  dsimp only [a, b]
  constructor
  · rw [ha2, hb1, Finset.sum_range_succ, Finset.sum_range_succ]
    have key : ∑ s ∈ Finset.range n, deriv (deriv (A s)) z / u ^ (2 * s) +
        2 * algebraMap 𝕜 ℂ z * ∑ s ∈ Finset.range n, deriv (B s) z / u ^ (2 * s) +
        ∑ s ∈ Finset.range n, B s z / u ^ (2 * s) -
        ψ z * ∑ s ∈ Finset.range n, A s z / u ^ (2 * s) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun s _ => by linear_combination hAeq s / u ^ (2 * s)
    linear_combination key + hAeq n / u ^ (2 * n)
  · rw [hb2, ha1, mul_assoc, hAs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun s _ => by linear_combination hBeq s / u ^ (2 * s)

end ScaledSums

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

/-- The scaled Airy pair `F(t) = C(v t)`, `G(t) = (v/u²) C'(v t)` of an entire solution of
`C'' = w C` with `v³ = u²` satisfies `F' = u² G` and `G' = t F`. -/
private theorem airyPair_hasDerivAt [IsScalarTower ℝ 𝕜 ℂ] {C : ℂ → ℂ}
    (hC : AnalyticOnNhd ℂ C univ) (hCode : ∀ w : ℂ, deriv (deriv C) w = w * C w)
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (t : 𝕜) :
    HasDerivAt (fun t : 𝕜 => C (v * algebraMap 𝕜 ℂ t))
        (u ^ 2 * (v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ t))) t ∧
      HasDerivAt (fun t : 𝕜 => v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ t))
        (algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t)) t := by
  have hιd : HasDerivAt (algebraMap 𝕜 ℂ) (1 : ℂ) t := by
    apply ((algebraMapCLM 𝕜 ℂ).hasDerivAt (x := t)).congr_deriv
    exact map_one (algebraMap 𝕜 ℂ)
  have hξd : HasDerivAt (fun t : 𝕜 => v * algebraMap 𝕜 ℂ t) v t := by
    simpa only [mul_one] using hιd.const_mul v
  constructor
  · have hdC :=
      (hC (v * algebraMap 𝕜 ℂ t) (mem_univ _)).differentiableAt.hasDerivAt.hasFDerivAt
    have hd := (hdC.restrictScalars 𝕜).comp_hasDerivAt t hξd
    have hFC : HasDerivAt (fun t : 𝕜 => C (v * algebraMap 𝕜 ℂ t))
        (v * deriv C (v * algebraMap 𝕜 ℂ t)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hd
    apply hFC.congr_deriv
    field_simp [hu]
  · have hdC :=
      (hC.deriv (v * algebraMap 𝕜 ℂ t) (mem_univ _)).differentiableAt.hasDerivAt.hasFDerivAt
    have hd := (hdC.restrictScalars 𝕜).comp_hasDerivAt t hξd
    have hd' : HasDerivAt (fun t : 𝕜 => deriv C (v * algebraMap 𝕜 ℂ t))
        (v * deriv (deriv C) (v * algebraMap 𝕜 ℂ t)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hd
    apply (hd'.const_mul (v / u ^ 2)).congr_deriv
    rw [hCode]
    calc
      v / u ^ 2 * (v * (v * algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t))) =
          (v ^ 3 / u ^ 2) * (algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t)) := by ring
      _ = algebraMap 𝕜 ℂ t * C (v * algebraMap 𝕜 ℂ t) := by
        rw [hscale, div_self (pow_ne_zero 2 hu), one_mul]

/-- The second-order jet of `F a + G b` for the scaled Airy pair `F, G` of
`airyPair_hasDerivAt`: the residual of `y'' = (u² z + ψ) y` splits into an `F` part and a
`G` part, each linear in the jets of `a` and `b`. -/
private theorem airyPair_jets [IsScalarTower ℝ 𝕜 ℂ] {C : ℂ → ℂ}
    (hC : AnalyticOnNhd ℂ C univ) (hCode : ∀ w : ℂ, deriv (deriv C) w = w * C w)
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) {z : 𝕜} {a b : 𝕜 → ℂ}
    (ha : ContDiffAt 𝕜 2 a z) (hb : ContDiffAt 𝕜 2 b z) (p : ℂ) :
    let F := fun t : 𝕜 => C (v * algebraMap 𝕜 ℂ t)
    let G := fun t : 𝕜 => v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ t)
    deriv (deriv (fun t => F t * a t + G t * b t)) z -
        (u ^ 2 * algebraMap 𝕜 ℂ z + p) * (F z * a z + G z * b z) =
      F z * (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - p * a z) +
        G z * (deriv (deriv b) z + 2 * u ^ 2 * deriv a z - p * b z) := by
  intro F G
  have hι : ContDiff 𝕜 (⊤ : ℕ∞) (algebraMap 𝕜 ℂ) := (algebraMapCLM 𝕜 ℂ).contDiff
  have hCtop : ContDiff ℂ (⊤ : ℕ∞) C := contDiffOn_univ.mp
    (fun t _ => (hC t (mem_univ t)).contDiffAt.contDiffWithinAt)
  have hCdtop : ContDiff ℂ (⊤ : ℕ∞) (deriv C) := contDiffOn_univ.mp
    (fun t _ => (hC.deriv t (mem_univ t)).contDiffAt.contDiffWithinAt)
  have hF2 : ContDiffAt 𝕜 2 F z :=
    ((hCtop.restrict_scalars 𝕜).comp (contDiff_const.mul hι)).contDiffAt.of_le (by simp)
  have hG2 : ContDiffAt 𝕜 2 G z := (contDiff_const.mul
    ((hCdtop.restrict_scalars 𝕜).comp (contDiff_const.mul hι))).contDiffAt.of_le (by simp)
  have hFd (t : 𝕜) := (airyPair_hasDerivAt hC hCode hu hscale t).1
  have hGd (t : 𝕜) := (airyPair_hasDerivAt hC hCode hu hscale t).2
  have hιd : HasDerivAt (algebraMap 𝕜 ℂ) (1 : ℂ) z := by
    apply ((algebraMapCLM 𝕜 ℂ).hasDerivAt (x := z)).congr_deriv
    exact map_one (algebraMap 𝕜 ℂ)
  have hFderiv : deriv F = fun t => u ^ 2 * G t := funext fun t => (hFd t).deriv
  have hGderiv : deriv G = fun t => algebraMap 𝕜 ℂ t * F t := funext fun t => (hGd t).deriv
  have hFsecond : deriv (deriv F) z = u ^ 2 * algebraMap 𝕜 ℂ z * F z := by
    rw [hFderiv]
    simpa only [mul_assoc] using ((hGd z).const_mul (u ^ 2)).deriv
  have hGsecond : deriv (deriv G) z = F z + u ^ 2 * algebraMap 𝕜 ℂ z * G z := by
    rw [hGderiv]
    exact (hιd.mul (hFd z)).deriv.trans (by simp only [F, G]; ring)
  rw [deriv_deriv_mul_add_mul hF2 hG2 ha hb, hFsecond, hGsecond]
  simp only [hFderiv, hGderiv]
  ring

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
  have hA (s : ℕ) : ContDiffAt 𝕜 2 (A s) z :=
    (((hcoeff.2.1 s).1 z hz).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hB (s : ℕ) : ContDiffAt 𝕜 2 (B s) z :=
    (((hcoeff.2.1 s).2 z hz).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hA0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hcoeff.2.2.1 w hw
    rw [he.deriv_eq, deriv_const]
  obtain ⟨hRa, hRb⟩ := turningPointCoefficientSums_residual (ψ := ψ) hu n hA hB hA0
    (fun s => hcoeff.2.2.2.1 s z hz) (fun s => hcoeff.2.2.2.2 s z hz)
  let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  have hp := airyPair_jets hC hCode hu hscale (a := a) (b := b)
    (ContDiffAt.sum fun s _ => (hA s).div_const _)
    (ContDiffAt.sum fun s _ => (hB s).div_const _) (ψ z)
  calc
    _ = C (v * algebraMap 𝕜 ℂ z) *
        (deriv (deriv a) z + 2 * algebraMap 𝕜 ℂ z * deriv b z + b z - ψ z * a z) +
      (v / u ^ 2 * deriv C (v * algebraMap 𝕜 ℂ z)) *
        (deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z) := hp
    _ = _ := by rw [hRa, hRb, mul_zero, add_zero]; ring

end ODE
