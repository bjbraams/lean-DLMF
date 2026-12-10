/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Analytic partial derivatives

The scalar partial derivatives of a jointly analytic function are jointly analytic. The
partial derivative can also be expressed as a restriction of the Fréchet derivative.
-/

public noncomputable section

open Filter
open scoped Topology

/-- The partial derivative in the second coordinate of a jointly analytic function
is jointly analytic. -/
theorem AnalyticAt.deriv_second {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {T : 𝕜 → 𝕜 → 𝕜} {a w : 𝕜}
    (hT : AnalyticAt 𝕜 (fun v : 𝕜 × 𝕜 => T v.1 v.2) (a, w)) :
    AnalyticAt 𝕜 (fun v : 𝕜 × 𝕜 => deriv (T v.1) v.2) (a, w) := by
  let T₂ : 𝕜 × 𝕜 → 𝕜 := fun v => T v.1 v.2
  have hF : AnalyticAt 𝕜 (fun v => fderiv 𝕜 T₂ v ((0, 1) : 𝕜 × 𝕜)) (a, w) :=
    (ContinuousLinearMap.apply 𝕜 𝕜 ((0, 1) : 𝕜 × 𝕜)).analyticAt _ |>.comp hT.fderiv
  refine hF.congr ?_
  filter_upwards [hT.eventually_analyticAt] with v hv
  have hlin : HasDerivAt (fun y : 𝕜 => ((v.1, y) : 𝕜 × 𝕜)) ((0, 1) : 𝕜 × 𝕜) v.2 :=
    HasDerivAt.prodMk (hasDerivAt_const v.2 v.1) (hasDerivAt_id v.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun y : 𝕜 => ((v.1, y) : 𝕜 × 𝕜)) (x := v.2)
    hv.differentiableAt.hasFDerivAt hlin).deriv.symm

/-- Iterated partial derivatives in the second coordinate preserve joint analyticity. -/
theorem AnalyticAt.iteratedDeriv_second {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {T : 𝕜 → 𝕜 → 𝕜} {a w : 𝕜}
    (hT : AnalyticAt 𝕜 (fun v : 𝕜 × 𝕜 => T v.1 v.2) (a, w)) (n : ℕ) :
    AnalyticAt 𝕜 (fun v : 𝕜 × 𝕜 => iteratedDeriv n (T v.1) v.2) (a, w) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hT
  | succ n ih =>
    simpa only [iteratedDeriv_succ] using AnalyticAt.deriv_second
      (T := fun a => iteratedDeriv n (T a)) ih

/-- The Fréchet derivative restricted to the second scalar coordinate is invertible
if the derivative of the slice is nonzero. -/
theorem AnalyticAt.isInvertible_fderiv_inr_of_deriv_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : 𝕜 × 𝕜 → 𝕜} {a x : 𝕜}
    (h : AnalyticAt 𝕜 f (a, x)) (hne : deriv (fun z => f (a, z)) x ≠ 0) :
    (fderiv 𝕜 f (a, x) ∘L ContinuousLinearMap.inr 𝕜 𝕜 𝕜).IsInvertible := by
  let L := fderiv 𝕜 f (a, x)
  let b := deriv (fun z => f (a, z)) x
  have hlin : HasDerivAt (fun z : 𝕜 => ((a, z) : 𝕜 × 𝕜)) (0, 1) x :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have heq : L (0, 1) = b :=
    (h.differentiableAt.hasFDerivAt.comp_hasDerivAt x hlin).deriv.symm
  have happly (z : 𝕜) : (L ∘L ContinuousLinearMap.inr 𝕜 𝕜 𝕜) z = z * b := by
    change L (0, z) = z * b
    rw [show ((0, z) : 𝕜 × 𝕜) = z • ((0, 1) : 𝕜 × 𝕜) by simp, map_smul, heq, smul_eq_mul]
  refine ContinuousLinearMap.isInvertible_iff_bijective.mpr ⟨?_, ?_⟩
  · intro x y he
    rw [happly, happly] at he
    exact mul_right_cancel₀ hne he
  · intro y
    exact ⟨y / b, by rw [happly, div_mul_cancel₀ _ hne]⟩

/-- The derivative of the real part along the real axis is the real part of the complex
  derivative. -/
theorem HasDerivAt.re_ofReal {x : ℝ} {S : ℂ → ℂ} {d : ℂ}
    (hS : HasDerivAt S d (x : ℂ)) : HasDerivAt (fun u : ℝ => (S (u : ℂ)).re) d.re x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hS.comp_ofReal
  change HasDerivAt (fun u : ℝ => (S (u : ℂ)).re) d.re x at h
  exact h

/-- Derivatives of the real part of an analytic function restricted to the real axis. -/
theorem Complex.iteratedDeriv_re_ofReal_eq {g : ℂ → ℂ} {x : ℝ}
    (hg : AnalyticAt ℂ g (x : ℂ)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (g (t : ℂ)).re) x = (iteratedDeriv n g (x : ℂ)).re := by
  induction n generalizing g with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have he : deriv (fun t : ℝ => (g (t : ℂ)).re) =ᶠ[𝓝 x]
        fun t : ℝ => (deriv g (t : ℂ)).re := by
      filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually hg.eventually_analyticAt]
        with t ht
      exact ht.differentiableAt.hasDerivAt.re_ofReal.deriv
    simp only [iteratedDeriv_succ']
    exact (he.iteratedDeriv_eq n).trans (ih hg.deriv)
