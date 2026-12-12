/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Exponential
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Oscillatory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Liouville–Green estimates with minimal real regularity

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorems 2.1–3.1
and §5, pp. 193–206. Endpoints are extended real, the positive coefficient is only twice
continuously differentiable, and the perturbation may be complex. The control primitive is
fixed by its density.

## Main results

* `LiouvilleGreen.RealInterval.Data.tendsto_exponential_error_opposite`: the error of a
  dominant Liouville–Green solution has a limit at the opposite endpoint (Theorem 3.1).
-/

public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval.Data

variable {a b : EReal}

/-- On an order-connected set, the increment of a function is bounded by the tail integral of
any function dominating its derivative. -/
theorem norm_sub_le_mul_tailIntegral {S : Set ℝ} (hS : S.OrdConnected) {g g' ψ : ℝ → ℂ}
    {K : ℝ} (hg : ∀ t ∈ S, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' S)
    (hψ : ContinuousOn ψ S) (hψi : IntegrableOn ψ S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y) (hK : ∀ t ∈ Icc x y, ‖g' t‖ ≤ K * ‖ψ t‖) (hK0 : 0 ≤ K) :
    ‖g y - g x‖ ≤ K * ∫ t in S ∩ Ici x, ‖ψ t‖ := by
  have hsub : Icc x y ⊆ S := hS.out hx hy
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hg t (hsub (uIcc_of_le hxy ▸ ht)))
    ((hg'.mono hsub).intervalIntegrable_of_Icc hxy)]
  refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
  refine (intervalIntegral.integral_mono_on hxy
    ((hg'.mono hsub).norm.intervalIntegrable_of_Icc hxy)
    (((hψ.mono hsub).norm.const_smul K).intervalIntegrable_of_Icc hxy) hK).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hxy]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (IntegrableOn.mono_set (Integrable.norm hψi) inter_subset_left)
    (Eventually.of_forall fun t => norm_nonneg _) (Eventually.of_forall ?_)) hK0
  intro t ht
  exact ⟨hsub (Ioc_subset_Icc_self ht), (mem_Ioc.mp ht).1.le⟩

/-- Along a countably generated filter of strict right tails of an order-connected set, the
tail integrals of an integrable function tend to zero. -/
theorem tendsto_tailIntegral {S : Set ℝ} (hS : S.OrdConnected) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hT : ∀ x₀ ∈ S, ∀ᶠ x in l, x₀ < x) {ψ : ℝ → ℂ}
    (hψi : IntegrableOn ψ S) : Tendsto (fun x₀ => ∫ t in S ∩ Ici x₀, ‖ψ t‖) l (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
    (F := fun x₀ t => (Ici x₀).indicator (fun t => ‖ψ t‖) t) (f := fun _ => (0 : ℝ))
    (fun t => ‖ψ t‖)
    (Eventually.of_forall fun x₀ =>
      ((Integrable.norm hψi).indicator measurableSet_Ici).aestronglyMeasurable)
    (Eventually.of_forall fun x₀ => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) t)
    (Integrable.norm hψi)
    ((ae_restrict_iff' hS.measurableSet).2 (Eventually.of_forall fun t ht =>
      tendsto_const_nhds.congr' (by
        filter_upwards [hT t ht] with x₀ h
        rw [indicator_of_notMem (not_le.mpr h)])))
  simpa [setIntegral_indicator measurableSet_Ici] using h

/-- For the scaled-error system, `e^{2uξ} η` controls `η` on a segment where `‖1 + ε‖ ≤ m`. -/
theorem norm_scaledError_le {S : Set ℝ} (hS : S.OrdConnected) {u : ℝ} (hu : 0 < u)
    {ε η ψ : ℝ → ℂ} {r ξ : ℝ → ℝ}
    (hψ : ContinuousOn ψ S) (hψi : IntegrableOn ψ S)
    (hξ : ∀ x ∈ S, HasDerivAt ξ (r x) x) (hr : ∀ x ∈ S, 0 ≤ r x)
    (hε : ∀ x ∈ S, HasDerivAt ε ((r x : ℂ) * η x) x)
    (hη : ∀ x ∈ S, HasDerivAt η (-ψ x * (1 + ε x) - 2 * (u : ℂ) * (r x : ℂ) * η x) x) :
    ∀ x₂ ∈ S, ∀ x ∈ S, x₂ ≤ x → ∀ m : ℝ, 0 ≤ m →
      (∀ t ∈ Icc x₂ x, ‖1 + ε t‖ ≤ m) →
      ‖η x‖ ≤ Real.exp (-(2 * u * (ξ x - ξ x₂))) * ‖η x₂‖ +
        m * ∫ t in S ∩ Ici x₂, ‖ψ t‖ := by
  intro x₂ hx₂ x hx hx₂x m hm hb
  have hcε : ContinuousOn ε S := fun x hx => (hε x hx).continuousAt.continuousWithinAt
  have hcξ : ContinuousOn ξ S := fun x hx => (hξ x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn ξ S := monotoneOn_of_deriv_nonneg hS.convex hcξ
    (fun x hx => (hξ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hξ x (interior_subset hx)).deriv ▸ hr x (interior_subset hx))
  set Ψ := fun x₀ => ∫ t in S ∩ Ici x₀, ‖ψ t‖
  have hu2 : (0 : ℝ) < 2 * u := by positivity
  have hF (x : ℝ) (hx : x ∈ S) : HasDerivAt (fun x => (Real.exp (2 * u * ξ x) : ℂ) * η x)
      (-((Real.exp (2 * u * ξ x) : ℂ) * (ψ x * (1 + ε x)))) x := by
    have h1 := (((hξ x hx).const_mul (2 * u)).exp).ofReal_comp
    exact (h1.mul (hη x hx)).congr_deriv (by push_cast; ring)
  have hcF : ContinuousOn (fun x => -((Real.exp (2 * u * ξ x) : ℂ) * (ψ x * (1 + ε x)))) S :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hcξ.const_smul (2 * u)))).mul
        (hψ.mul (hcε.const_add 1))).neg
  have h := norm_sub_le_mul_tailIntegral hS hF hcF hψ hψi hx₂ hx hx₂x
    (K := Real.exp (2 * u * ξ x) * m) (fun t ht => ?_) (by positivity)
  · have hn (t : ℝ) :
        ‖(Real.exp (2 * u * ξ t) : ℂ) * η t‖ = Real.exp (2 * u * ξ t) * ‖η t‖ := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    have h2 := (norm_sub_norm_le _ _).trans h
    rw [hn, hn] at h2
    have he : Real.exp (-(2 * u * (ξ x - ξ x₂))) * Real.exp (2 * u * ξ x) =
        Real.exp (2 * u * ξ x₂) := by rw [← Real.exp_add]; congr 1; ring
    have hp := Real.exp_pos (2 * u * ξ x)
    have key : Real.exp (2 * u * ξ x) * ‖η x‖ ≤ Real.exp (2 * u * ξ x) *
        (Real.exp (-(2 * u * (ξ x - ξ x₂))) * ‖η x₂‖ + m * Ψ x₂) := by
      have e2 : Real.exp (2 * u * ξ x) *
          (Real.exp (-(2 * u * (ξ x - ξ x₂))) * ‖η x₂‖ + m * Ψ x₂) =
          Real.exp (2 * u * ξ x₂) * ‖η x₂‖ + Real.exp (2 * u * ξ x) * m * Ψ x₂ := by
        rw [← he]; ring
      rw [e2]
      exact sub_le_iff_le_add'.mp h2
    exact le_of_mul_le_mul_left key hp
  · have hts : t ∈ S := hS.out hx₂ hx ht
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    have he : Real.exp (2 * u * ξ t) ≤ Real.exp (2 * u * ξ x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmono hts hx ht.2) hu2.le)
    calc Real.exp (2 * u * ξ t) * (‖ψ t‖ * ‖1 + ε t‖)
        ≤ Real.exp (2 * u * ξ x) * (‖ψ t‖ * m) := by
          gcongr
          exact hb t ht
      _ = _ := by ring

/-- For the scaled-error system, `ε + η / (2u)` varies by at most the tail integral of `ψ`
times `m / (2u)` on a segment where `‖1 + ε‖ ≤ m`. -/
theorem norm_scaledError_shift_sub_le {S : Set ℝ} (hS : S.OrdConnected) {u : ℝ}
    (hu : 0 < u) {ε η ψ : ℝ → ℂ} {r : ℝ → ℝ}
    (hψ : ContinuousOn ψ S) (hψi : IntegrableOn ψ S)
    (hε : ∀ x ∈ S, HasDerivAt ε ((r x : ℂ) * η x) x)
    (hη : ∀ x ∈ S, HasDerivAt η (-ψ x * (1 + ε x) - 2 * (u : ℂ) * (r x : ℂ) * η x) x) :
    ∀ x₂ ∈ S, ∀ x ∈ S, x₂ ≤ x → ∀ m : ℝ, 0 ≤ m →
      (∀ t ∈ Icc x₂ x, ‖1 + ε t‖ ≤ m) →
      ‖(ε x + η x / (2 * u)) - (ε x₂ + η x₂ / (2 * u))‖ ≤
        m / (2 * u) * ∫ t in S ∩ Ici x₂, ‖ψ t‖ := by
  intro x₂ hx₂ x hx hx₂x m hm hb
  have hcε : ContinuousOn ε S := fun x hx => (hε x hx).continuousAt.continuousWithinAt
  have hu2 : (0 : ℝ) < 2 * u := by positivity
  have hZ (x : ℝ) (hx : x ∈ S) : HasDerivAt (fun x => ε x + η x / (2 * u))
      (-(ψ x * (1 + ε x)) / (2 * u)) x := by
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    exact ((hε x hx).add ((hη x hx).div_const _)).congr_deriv (by field_simp; ring)
  have hcZ : ContinuousOn (fun x => -(ψ x * (1 + ε x)) / (2 * u)) S :=
    ((hψ.mul (hcε.const_add 1)).neg).div_const _
  refine norm_sub_le_mul_tailIntegral hS hZ hcZ hψ hψi hx₂ hx hx₂x (fun t ht => ?_)
    (by positivity)
  rw [norm_div, norm_neg, norm_mul, show (2 : ℂ) * u = ((2 * u : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg hu2.le]
  calc ‖ψ t‖ * ‖1 + ε t‖ / (2 * u) ≤ ‖ψ t‖ * m / (2 * u) := by
        gcongr
        exact hb t ht
    _ = _ := by ring

/-- For the scaled-error system, `‖1 + ε‖` is bounded beyond a point `x₀` at which the tail
integral of `ψ` is at most `u / 2`. -/
theorem norm_one_add_scaledError_le {S : Set ℝ} (hS : S.OrdConnected) {u : ℝ}
    (hu : 0 < u) {ε η ψ : ℝ → ℂ} {r ξ : ℝ → ℝ}
    (hψ : ContinuousOn ψ S) (hψi : IntegrableOn ψ S)
    (hξ : ∀ x ∈ S, HasDerivAt ξ (r x) x) (hr : ∀ x ∈ S, 0 ≤ r x)
    (hε : ∀ x ∈ S, HasDerivAt ε ((r x : ℂ) * η x) x)
    (hη : ∀ x ∈ S, HasDerivAt η (-ψ x * (1 + ε x) - 2 * (u : ℂ) * (r x : ℂ) * η x) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (hΨx₀ : ∫ t in S ∩ Ici x₀, ‖ψ t‖ ≤ u / 2) :
    ∀ x ∈ S, x₀ ≤ x →
      ‖1 + ε x‖ ≤ 2 * (‖1 + (ε x₀ + η x₀ / (2 * u))‖ + ‖η x₀‖ / (2 * u)) := by
  have hηb := norm_scaledError_le hS hu hψ hψi hξ hr hε hη
  have hZb := norm_scaledError_shift_sub_le hS hu hψ hψi hε hη
  have hcε : ContinuousOn ε S := fun x hx => (hε x hx).continuousAt.continuousWithinAt
  have hcξ : ContinuousOn ξ S := fun x hx => (hξ x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn ξ S := monotoneOn_of_deriv_nonneg hS.convex hcξ
    (fun x hx => (hξ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hξ x (interior_subset hx)).deriv ▸ hr x (interior_subset hx))
  set Ψ := fun x₀ => ∫ t in S ∩ Ici x₀, ‖ψ t‖
  have hu2 : (0 : ℝ) < 2 * u := by positivity
  set Z : ℝ → ℂ := fun x => ε x + η x / (2 * u) with hZdef
  intro x hx hx₀x
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hx₀x)
    ((hcε.mono (hS.out hx₀ hx)).const_add 1).norm
  have hcS : c ∈ S := hS.out hx₀ hx hc
  set m := ‖1 + ε c‖
  have hb : ∀ t ∈ Icc x₀ c, ‖1 + ε t‖ ≤ m := fun t ht =>
    hmax ⟨ht.1, ht.2.trans hc.2⟩
  have hm : 0 ≤ m := norm_nonneg _
  have h1 := hηb x₀ hx₀ c hcS hc.1 m hm hb
  have h2 := hZb x₀ hx₀ c hcS hc.1 m hm hb
  have hexp : Real.exp (-(2 * u * (ξ c - ξ x₀))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [hmono hx₀ hcS hc.1])
  have hη1 : ‖η c‖ ≤ ‖η x₀‖ + m * (u / 2) := by
    calc ‖η c‖ ≤ _ := h1
      _ ≤ 1 * ‖η x₀‖ + m * (u / 2) := by gcongr
      _ = _ := by ring
  have hZ1 : ‖Z c - Z x₀‖ ≤ m / 4 := by
    calc ‖Z c - Z x₀‖ ≤ m / (2 * u) * Ψ x₀ := h2
      _ ≤ m / (2 * u) * (u / 2) := by gcongr
      _ = m / 4 := by field_simp; ring
  have hdecomp : 1 + ε c = (1 + Z x₀) + (Z c - Z x₀) - η c / (2 * u) := by
    simp only [hZdef]; ring
  have hηn : ‖η c / (2 * u)‖ = ‖η c‖ / (2 * u) := by
    rw [norm_div, show (2 : ℂ) * u = ((2 * u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg hu2.le]
  have htri : m ≤ ‖1 + Z x₀‖ + m / 4 + ‖η c‖ / (2 * u) := by
    calc m = ‖(1 + Z x₀) + (Z c - Z x₀) - η c / (2 * u)‖ := by rw [← hdecomp]
      _ ≤ ‖(1 + Z x₀) + (Z c - Z x₀)‖ + ‖η c / (2 * u)‖ := norm_sub_le _ _
      _ ≤ ‖1 + Z x₀‖ + ‖Z c - Z x₀‖ + ‖η c / (2 * u)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [hηn]; gcongr
  have hη2 : ‖η c‖ / (2 * u) ≤ ‖η x₀‖ / (2 * u) + m / 4 := by
    calc ‖η c‖ / (2 * u) ≤ (‖η x₀‖ + m * (u / 2)) / (2 * u) := by gcongr
      _ = _ := by field_simp; ring
  exact (hmax ⟨hx₀x, le_rfl⟩).trans (by linarith)

/-- The scaled-error system `ε' = r η`, `η' = -ψ (1 + ε) - 2 u r η` with an integrable
continuous source `ψ` and a phase `ξ' = r ≥ 0` tending to infinity: `ε` has a limit and
`η` tends to zero along any filter of right tails of an order-connected set. -/
theorem exists_tendsto_of_scaledError {S : Set ℝ} (hS : S.OrdConnected) {l : Filter ℝ}
    [l.IsCountablyGenerated] {u : ℝ} (hu : 0 < u) {ε η ψ : ℝ → ℂ} {r ξ : ℝ → ℝ}
    (hlS : ∀ᶠ x in l, x ∈ S) (hT : ∀ x₀ ∈ S, ∀ᶠ x in l, x₀ < x)
    (hψ : ContinuousOn ψ S) (hψi : IntegrableOn ψ S)
    (hξ : ∀ x ∈ S, HasDerivAt ξ (r x) x) (hr : ∀ x ∈ S, 0 ≤ r x) (hξl : Tendsto ξ l atTop)
    (hε : ∀ x ∈ S, HasDerivAt ε ((r x : ℂ) * η x) x)
    (hη : ∀ x ∈ S, HasDerivAt η (-ψ x * (1 + ε x) - 2 * (u : ℂ) * (r x : ℂ) * η x) x) :
    (∃ L, Tendsto ε l (𝓝 L)) ∧ Tendsto η l (𝓝 0) := by
  by_cases hl : l.NeBot
  swap
  · rw [not_neBot] at hl
    subst hl
    exact ⟨⟨0, tendsto_bot⟩, tendsto_bot⟩
  have hTail := tendsto_tailIntegral hS hT hψi
  replace hT : ∀ x₀ ∈ S, ∀ᶠ x in l, x₀ ≤ x := fun x₀ hx₀ => (hT x₀ hx₀).mono fun _ h => h.le
  have hηb := norm_scaledError_le hS hu hψ hψi hξ hr hε hη
  have hZb := norm_scaledError_shift_sub_le hS hu hψ hψi hε hη
  set Ψ := fun x₀ => ∫ t in S ∩ Ici x₀, ‖ψ t‖
  have hu2 : (0 : ℝ) < 2 * u := by positivity
  obtain ⟨x₀, hx₀, hΨx₀⟩ := (hlS.and (hTail.eventually (ge_mem_nhds
    (half_pos hu)))).exists
  set Z : ℝ → ℂ := fun x => ε x + η x / (2 * u) with hZdef
  set M := 2 * (‖1 + Z x₀‖ + ‖η x₀‖ / (2 * u))
  have hM : ∀ x ∈ S, x₀ ≤ x → ‖1 + ε x‖ ≤ M :=
    norm_one_add_scaledError_le hS hu hψ hψi hξ hr hε hη hx₀ hΨx₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀ le_rfl)
  have hbM : ∀ x₂ ∈ S, x₀ ≤ x₂ → ∀ x ∈ S, ∀ t ∈ Icc x₂ x, ‖1 + ε t‖ ≤ M :=
    fun x₂ hx₂ h₀ x hx t ht => hM t (hS.out hx₂ hx ht) (h₀.trans ht.1)
  have hsmall : ∀ δ > 0, ∃ x₂ ∈ S, x₀ ≤ x₂ ∧ M * Ψ x₂ < δ := by
    intro δ hδ
    have h := hTail.const_mul M
    rw [mul_zero] at h
    exact ((hlS.and (hT x₀ hx₀)).and (h.eventually (gt_mem_nhds hδ))).exists.imp
      fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  have hηlim : Tendsto η l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨x₂, hx₂, h₀, hΨ₂⟩ := hsmall (e / 2) (half_pos he)
    have hdecay : Tendsto (fun x => Real.exp (-(2 * u * (ξ x - ξ x₂))) * ‖η x₂‖) l (𝓝 0) := by
      have h : Tendsto (fun x => -(2 * u * (ξ x - ξ x₂))) l atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hu2
          (tendsto_atTop_add_const_right _ _ hξl))
      simpa using (Real.tendsto_exp_atBot.comp h).mul_const ‖η x₂‖
    filter_upwards [hlS, hT x₂ hx₂, hdecay.eventually (gt_mem_nhds (half_pos he))]
      with x hx hx₂x hd
    rw [dist_zero_right]
    have := hηb x₂ hx₂ x hx hx₂x M hM0 (hbM x₂ hx₂ h₀ x hx)
    linarith
  refine ⟨?_, hηlim⟩
  have hcauchy : Cauchy (map ε l) := by
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun e he => ?_⟩
    obtain ⟨x₂, hx₂, h₀, hΨ₂⟩ := hsmall (u * e / 2) (by positivity)
    refine ⟨ε '' {x | x ∈ S ∧ x₂ ≤ x ∧ ‖η x‖ < u * e / 4}, image_mem_map ?_, ?_⟩
    · filter_upwards [hlS, hT x₂ hx₂, hηlim.norm.eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < u * e / 4 by rw [norm_zero]; positivity))]
        with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rintro _ ⟨x, ⟨hx, hx₂x, hηx⟩, rfl⟩ _ ⟨y, ⟨hy, hx₂y, hηy⟩, rfl⟩
    have hZx := hZb x₂ hx₂ x hx hx₂x M hM0 (hbM x₂ hx₂ h₀ x hx)
    have hZy := hZb x₂ hx₂ y hy hx₂y M hM0 (hbM x₂ hx₂ h₀ y hy)
    have hb : M / (2 * u) * Ψ x₂ < e / 4 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hu2]
      linarith
    have hn (z : ℂ) : ‖z / (2 * u)‖ = ‖z‖ / (2 * u) := by
      rw [norm_div, show (2 : ℂ) * u = ((2 * u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg hu2.le]
    have hdecomp : ε x - ε y = (Z x - Z x₂) - (Z y - Z x₂) - η x / (2 * u) + η y / (2 * u) := by
      simp only [hZdef]; ring
    have hηx' : ‖η x‖ / (2 * u) < e / 8 := by
      rw [div_lt_iff₀ hu2]; linarith
    have hηy' : ‖η y‖ / (2 * u) < e / 8 := by
      rw [div_lt_iff₀ hu2]; linarith
    rw [dist_eq_norm, hdecomp]
    calc _ ≤ ‖Z x - Z x₂‖ + ‖Z y - Z x₂‖ + ‖η x / (2 * u)‖ + ‖η y / (2 * u)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ < e := by rw [hn, hn]; linarith
  exact cauchy_map_iff_exists_tendsto.mp hcauchy

/-- If `A exp(κ ξ) (1 + ε)` solves the Liouville–Green equation, then the scaled error
derivative `η = A² ε'` satisfies `η' = -ψ (1 + ε) - 2 κ f^{1/2} η`. -/
theorem hasDerivAt_scaledError_of_ode (D : Data a b) {κ : ℂ} {ε : ℝ → ℂ}
    (hε : ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b))
    (hode : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      iteratedDeriv 2 (fun t => (D.amplitude t : ℂ) * exp (κ * D.phase t) * (1 + ε t)) x =
        (κ ^ 2 * (D.coefficient x : ℂ) + D.perturbation x) *
          ((D.amplitude x : ℂ) * exp (κ * D.phase x) * (1 + ε x)))
    {x : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun t => (D.amplitude t : ℂ) ^ 2 * deriv ε t)
      (-D.density x * (1 + ε x) - 2 * κ * (Real.sqrt (D.coefficient x) : ℂ) *
        ((D.amplitude x : ℂ) ^ 2 * deriv ε x)) x := by
  let S := ODE.WeightedVolterra.interval a b
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  let A := fun x => (D.amplitude x : ℂ)
  let A' := fun x => ((deriv D.amplitude x : ℝ) : ℂ)
  let A'' := fun x => ((deriv (deriv D.amplitude) x : ℝ) : ℂ)
  let E := fun x => exp (κ * (D.phase x : ℂ))
  have hAd (t : ℝ) (ht : t ∈ S) : HasDerivAt A (A' t) t := D.hasDerivAt_ofReal_amplitude ht
  have hAdd (t : ℝ) (ht : t ∈ S) : HasDerivAt A' (A'' t) t :=
    D.hasDerivAt_ofReal_deriv_amplitude ht
  have hAn : A x ≠ 0 := Complex.ofReal_ne_zero.mpr (D.amplitude_pos hx).ne'
  have hEd (t : ℝ) (ht : t ∈ S) : HasDerivAt E (κ * (A t ^ 2)⁻¹ * E t) t := by
    apply ((HasDerivAt.const_mul κ (D.hasDerivAt_ofReal_phase ht)).cexp).congr_deriv
    rw [← D.inv_amplitude_sq ht]
    ring
  have hε1 (t : ℝ) (ht : t ∈ S) : HasDerivAt ε (deriv ε t) t :=
    ((hε.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hε2 : HasDerivAt (deriv ε) (deriv (deriv ε) x) x :=
    (((hε.deriv_of_isOpen hopen (m := 1) (by norm_num)).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hP := HasDerivAt.add (HasDerivAt.mul (hAdd x hx) (hEd x hx)) (HasDerivAt.mul (hAd x hx)
    (HasDerivAt.mul (HasDerivAt.const_mul κ (HasDerivAt.inv ((hAd x hx).pow 2)
      (pow_ne_zero 2 hAn))) (hEd x hx)))
  have hQ := HasDerivAt.mul (hAd x hx) (hEd x hx)
  have hwd (t : ℝ) (ht : t ∈ S) := HasDerivAt.mul (HasDerivAt.mul (hAd t ht) (hEd t ht))
    (HasDerivAt.const_add 1 (hε1 t ht))
  have hw' := HasDerivAt.add (HasDerivAt.mul hP (HasDerivAt.const_add 1 (hε1 x hx)))
    (HasDerivAt.mul hQ hε2)
  have heq : deriv (fun t => A t * E t * (1 + ε t)) =ᶠ[𝓝 x]
      fun t => (A' t * E t + A t * (κ * (A t ^ 2)⁻¹ * E t)) * (1 + ε t) +
        A t * E t * deriv ε t := by
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact (hwd t ht).deriv.trans (by simp only [Pi.mul_apply])
  have H := hode x hx
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at H
  have H' := hw'.deriv.symm.trans (heq.deriv_eq.symm.trans H)
  clear H hwd heq hP hQ hw'
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.inv_apply] at H'
  have hη := HasDerivAt.mul ((hAd x hx).pow 2) hε2
  refine hη.congr_deriv ?_
  rw [D.density_eq_amplitude hx, ← D.inv_amplitude_sq hx, ← D.inv_amplitude_pow_four hx] at *
  have hEn : E x ≠ 0 := exp_ne_zero _
  change _ = (κ ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * (A x * E x * (1 + ε x)) at H'
  have key : 2 * A x * A' x * deriv ε x + A x ^ 2 * deriv (deriv ε) x =
      -(A x * A'' x - D.perturbation x * A x ^ 2) * (1 + ε x) - 2 * κ * deriv ε x := by
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at H'
    field_simp at H'
    apply mul_left_cancel₀ (pow_ne_zero 2 hAn)
    linear_combination H'
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat, Pi.pow_apply]
  have hc : (A x ^ 2)⁻¹ * (A x ^ 2 * deriv ε x) = deriv ε x :=
    inv_mul_cancel_left₀ (pow_ne_zero 2 hAn) _
  linear_combination key + 2 * κ * hc

/-- The scaled-error system on a Liouville–Green interval has its limits at the upper
endpoint when the phase tends to infinity there. -/
theorem exists_tendsto_scaledError_upper (D : Data a b) {u : ℝ} (hu : 0 < u)
    (hF : IntegrableOn D.density (ODE.WeightedVolterra.interval a b))
    (hphase : Tendsto D.phase (D.approach b) atTop) {ε η : ℝ → ℂ}
    (hε' : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x)
    (hη : ∀ x ∈ ODE.WeightedVolterra.interval a b, HasDerivAt η (-D.density x * (1 + ε x) -
      2 * (u : ℂ) * (Real.sqrt (D.coefficient x) : ℂ) * η x) x) :
    (∃ L, Tendsto ε (D.approach b) (𝓝 L)) ∧ Tendsto η (D.approach b) (𝓝 0) := by
  set S := ODE.WeightedVolterra.interval a b
  have : (D.approach b).IsCountablyGenerated := by rw [D.approach_def]; infer_instance
  have hlS : ∀ᶠ x in D.approach b, x ∈ S := by
    rw [D.approach_def]; exact mem_inf_of_right (mem_principal_self _)
  have hT : ∀ x₀ ∈ S, ∀ᶠ x in D.approach b, x₀ < x := by
    intro x₀ hx₀
    rw [D.approach_def]
    exact mem_inf_of_left (mem_comap.2 ⟨_, Ioi_mem_nhds hx₀.2,
      fun x hx => EReal.coe_lt_coe_iff.mp hx⟩)
  exact exists_tendsto_of_scaledError (ordConnected_Ioo.preimage_mono
    fun x y (h : x ≤ y) => EReal.coe_le_coe_iff.mpr h) hu hlS hT D.continuousOn_density hF
    D.hasDerivAt_phase (fun x _ => Real.sqrt_nonneg _) hphase hε' hη

/-- The scaled-error system on a Liouville–Green interval has its limits at the lower
endpoint when the negative phase tends to infinity there; reflection of the upper case. -/
theorem exists_tendsto_scaledError_lower (D : Data a b) {u : ℝ} (hu : 0 < u)
    (hF : IntegrableOn D.density (ODE.WeightedVolterra.interval a b))
    (hphase : Tendsto (fun x => -D.phase x) (D.approach a) atTop) {ε η : ℝ → ℂ}
    (hε' : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x)
    (hη : ∀ x ∈ ODE.WeightedVolterra.interval a b, HasDerivAt η (-D.density x * (1 + ε x) +
      2 * (u : ℂ) * (Real.sqrt (D.coefficient x) : ℂ) * η x) x) :
    (∃ L, Tendsto ε (D.approach a) (𝓝 L)) ∧ Tendsto η (D.approach a) (𝓝 0) := by
  set S := ODE.WeightedVolterra.interval a b
  have hψ := D.continuousOn_density
  set l := (D.approach a).map fun x : ℝ => -x
  have : l.IsCountablyGenerated := by
    simp only [l]; rw [D.approach_def]; infer_instance
  set S' := ODE.WeightedVolterra.interval (-b) (-a)
  have hmem (x : ℝ) : x ∈ S' ↔ -x ∈ S := ODE.WeightedVolterra.mem_interval_neg_iff
  have hlS : ∀ᶠ x in l, x ∈ S' := by
    refine eventually_map.2 ?_
    rw [D.approach_def]
    exact mem_inf_of_right (mem_principal.2 fun x hx => (hmem (-x)).2 (by rwa [neg_neg]))
  have hT : ∀ x₀ ∈ S', ∀ᶠ x in l, x₀ < x := by
    intro x₀ hx₀
    refine eventually_map.2 ?_
    rw [D.approach_def]
    exact mem_inf_of_left (mem_comap.2 ⟨_, Iio_mem_nhds ((hmem x₀).1 hx₀).1,
      fun x hx => lt_neg_of_lt_neg (EReal.coe_lt_coe_iff.mp hx)⟩)
  have hψ' : ContinuousOn (fun x => D.density (-x)) S' :=
    hψ.comp continuous_neg.continuousOn fun x hx => (hmem x).1 hx
  have hF' : IntegrableOn (fun x => D.density (-x)) S' := by
    have hpre : S' = (fun t : ℝ => -t) ⁻¹' S := by ext x; exact hmem x
    rw [hpre]
    exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding |>.2 hF
  have hξ' (x : ℝ) (hx : x ∈ S') : HasDerivAt (fun x => -D.phase (-x))
      (Real.sqrt (D.coefficient (-x))) x := by
    have h := ((D.hasDerivAt_phase (-x) ((hmem x).1 hx)).comp x (hasDerivAt_neg x)).neg
    exact h.congr_deriv (by ring)
  have hξl : Tendsto (fun x => -D.phase (-x)) l atTop := by
    simp only [l, tendsto_map'_iff]
    simpa [Function.comp_def] using hphase
  have hε'' (x : ℝ) (hx : x ∈ S') : HasDerivAt (fun x => ε (-x))
      ((Real.sqrt (D.coefficient (-x)) : ℂ) * -η (-x)) x := by
    have h := (hε' (-x) ((hmem x).1 hx)).scomp x (hasDerivAt_neg x)
    exact h.congr_deriv (by simp)
  have hη' (x : ℝ) (hx : x ∈ S') : HasDerivAt (fun x => -η (-x))
      (-D.density (-x) * (1 + ε (-x)) - 2 * (u : ℂ) *
        (Real.sqrt (D.coefficient (-x)) : ℂ) * -η (-x)) x := by
    have h := ((hη (-x) ((hmem x).1 hx)).scomp x (hasDerivAt_neg x)).neg
    exact h.congr_deriv (by simp; ring)
  obtain ⟨⟨L, hL⟩, h0⟩ := exists_tendsto_of_scaledError (ordConnected_Ioo.preimage_mono
    fun x y (h : x ≤ y) => EReal.coe_le_coe_iff.mpr h) hu hlS hT hψ' hF' hξ'
    (fun x _ => Real.sqrt_nonneg _) hξl hε'' hη'
  simp only [l, tendsto_map'_iff, Function.comp_def, neg_neg] at hL h0
  refine ⟨⟨L, hL⟩, ?_⟩
  simpa using h0.neg

/-- Let `w` solve `w'' = (u² f + g) w` on the interval and write it in the dominant
Liouville–Green form `w = f^{-1/4} exp(± u ξ) (1 + ε)`, where the sign is `+` when `left`
holds. If the error density is integrable and the phase `± ξ` tends to `+∞` at the
opposite endpoint, then `ε` has a finite limit there and `ε' / f^{1/2}` tends to zero.
No normalization of `w` is assumed: the hypothesis `hnorm` only defines `ε`, and the
recessive component of `w` is negligible at the dominant end.
Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 3.1. -/
theorem tendsto_exponential_error_opposite (D : Data a b) {u : ℝ} (hu : 0 < u)
    (left : Bool) (hF : IntegrableOn D.density (ODE.WeightedVolterra.interval a b))
    (hphase : Tendsto (fun x => if left then D.phase x else -D.phase x)
      (D.approach (if left then b else a)) atTop)
    {w ε : ℝ → ℂ} (_hw : ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b))
    (hε : ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b))
    (hode : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      iteratedDeriv 2 w x = ((u ^ 2 * D.coefficient x : ℝ) + D.perturbation x) * w x)
    (hnorm : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      w x = (D.amplitude x : ℂ) *
        exp ((if left then (1 : ℂ) else -1) * u * D.phase x) * (1 + ε x)) :
    ∃ L : ℂ, Tendsto ε (D.approach (if left then b else a)) (𝓝 L) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x))
        (D.approach (if left then b else a)) (𝓝 0) := by
  set S := ODE.WeightedVolterra.interval a b
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  set κ : ℂ := (if left then (1 : ℂ) else -1) * u with hκ
  set η : ℝ → ℂ := fun t => (D.amplitude t : ℂ) ^ 2 * deriv ε t with hηdef
  have hode' : ∀ x ∈ S, iteratedDeriv 2
      (fun t => (D.amplitude t : ℂ) * exp (κ * D.phase t) * (1 + ε t)) x =
        (κ ^ 2 * (D.coefficient x : ℂ) + D.perturbation x) *
          ((D.amplitude x : ℂ) * exp (κ * D.phase x) * (1 + ε x)) := by
    intro x hx
    have heq : w =ᶠ[𝓝 x]
        fun t => (D.amplitude t : ℂ) * exp (κ * D.phase t) * (1 + ε t) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact hnorm t ht
    rw [← heq.iteratedDeriv_eq, hode x hx, hnorm x hx]
    have hk : κ ^ 2 = (u : ℂ) ^ 2 := by cases left <;> simp [hκ]
    rw [hk]
    push_cast
    ring
  have hη : ∀ x ∈ S, HasDerivAt η (-D.density x * (1 + ε x) -
      2 * κ * (Real.sqrt (D.coefficient x) : ℂ) * η x) x :=
    fun x hx => D.hasDerivAt_scaledError_of_ode hε hode' hx
  have hε' : ∀ x ∈ S, HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x := by
    intro x hx
    refine ((hε.contDiffAt (hopen.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.congr_deriv ?_
    rw [← D.inv_amplitude_sq hx, hηdef, inv_mul_cancel_left₀ (pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr (D.amplitude_pos hx).ne'))]
  have hquot : ∀ x ∈ S, η x = deriv ε x / Real.sqrt (D.coefficient x) := by
    intro x hx
    rw [← D.inv_amplitude_sq hx, div_inv_eq_mul, hηdef, mul_comm]
  have hlS : ∀ᶠ x in D.approach (if left then b else a), x ∈ S := by
    rw [D.approach_def]; exact mem_inf_of_right (mem_principal_self _)
  suffices h : (∃ L, Tendsto ε (D.approach (if left then b else a)) (𝓝 L)) ∧
      Tendsto η (D.approach (if left then b else a)) (𝓝 0) from
    ⟨h.1.choose, h.1.choose_spec, h.2.congr' (hlS.mono hquot)⟩
  cases left
  · simp only [Bool.false_eq_true, ↓reduceIte] at hphase hη ⊢
    exact D.exists_tendsto_scaledError_lower hu hF hphase hε' fun x hx =>
      (hη x hx).congr_deriv (by simp [hκ])
  · simp only [↓reduceIte] at hphase hη ⊢
    exact D.exists_tendsto_scaledError_upper hu hF hphase hε' fun x hx =>
      (hη x hx).congr_deriv (by simp [hκ])

end LiouvilleGreen.RealInterval.Data
