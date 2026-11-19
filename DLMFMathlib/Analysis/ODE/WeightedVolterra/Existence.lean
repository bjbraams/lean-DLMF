/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Iteration
import DLMFMathlib.Analysis.ODE.WeightedVolterra.Differentiation
import Mathlib.Data.Fin.SuccPred

/-!
# Existence of normalized weighted Volterra solution jets

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 10.1, pp. 219–220,
synopsis O-6.15: existence, uniqueness, compact-uniform Picard convergence and explicit
error bounds for the actual value and path-derivative equations.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ODE.WeightedVolterra.Data

variable {a b : EReal}

/-- The sum of the actual Picard increments satisfies the complete normalized Volterra
solution-jet conditions, including both regular-point derivatives and both endpoint limits. -/
theorem isSolution_tsum_iterate_succ_sub {a b : EReal} (D : Data a b) :
    D.IsSolution (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)) := by
  let H := fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)
  let F := fun s => D.forcingCoefficient s * D.forcingFunction s +
    D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
  have hHc : ContinuousOn H (interval a b) := D.continuousOn_tsum_iterate_succ_sub
  have hHm := hHc.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet
  have hFm : AEStronglyMeasurable F (volume.restrict (interval a b)) :=
    D.aestronglyMeasurable_forcing hHm
  have hFi (u : ℝ) (hu : u ∈ interval a b) :
      IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
        (initialSegment a u) := D.integrableOn_weighted_forcing_tsum_iterate_succ_sub hu
  have hfixed : ∀ u ∈ interval a b, H u = D.transform H u :=
    D.eqOn_transform_tsum_iterate_succ_sub
  have hreg : IsOpen (interval a b \ D.exceptionalPoints) :=
    (isOpen_interval a b).sdiff D.exceptionalPoints.finite_toSet.isClosed
  have hFc (t : ℝ) (ht : t ∈ interval a b \ D.exceptionalPoints) : ContinuousAt F t := by
    have hcoef (f : ℝ → ℂ) (hf : f ∈ ({D.forcingCoefficient, D.valueCoefficient,
        D.derivativeCoefficient, D.forcingFunction} : Set (ℝ → ℂ))) : ContinuousAt f t :=
      (D.continuousOn_coefficients f hf).continuousAt (hreg.mem_nhds ht)
    have hH0 := hHc.fst.continuousAt ((isOpen_interval a b).mem_nhds ht.1)
    have hH1 := hHc.snd.continuousAt ((isOpen_interval a b).mem_nhds ht.1)
    simpa only [F, Pi.add_def, Pi.mul_def] using
      (((hcoef D.forcingCoefficient (by simp)).mul (hcoef D.forcingFunction (by simp))).add
        ((hcoef D.valueCoefficient (by simp)).mul hH0)).add
          ((hcoef D.derivativeCoefficient (by simp)).mul hH1)
  have hends := D.tendsto_normalized_tsum_iterate_succ_sub_zero
  refine ⟨hHc, hfixed, ?_, ?_, hends.1, hends.2⟩
  · intro t ht
    have hd := D.hasDerivAt_integral_kernel_mul 0 hFm hFi ht (hFc t ht)
    have h2 : (H t).2 = ∫ s in initialSegment a t,
        D.kernel 1 t s * F s * deriv D.path s := by
      simpa only [transform_def, F] using congrArg Prod.snd (hfixed t ht.1)
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, D.kernel_diagonal t ht.1,
      zero_mul, zero_add] at hd
    rw [← h2] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [(isOpen_interval a b).mem_nhds ht.1] with x hx
    simpa only [transform_def, F] using congrArg Prod.fst (hfixed x hx)
  · intro t ht
    have hd := D.hasDerivAt_integral_kernel_mul 1 hFm hFi ht (hFc t ht)
    have heq : (fun x => (H x).2) =ᶠ[𝓝 t] (fun x =>
        ∫ s in initialSegment a x, D.kernel 1 x s * F s * deriv D.path s) := by
      filter_upwards [(isOpen_interval a b).mem_nhds ht.1] with x hx
      simpa only [transform_def, F] using congrArg Prod.snd (hfixed x hx)
    exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

/-- The unique normalized Volterra solution, its explicit two-component error bound,
and compact-uniform convergence of the actual successive approximations. Uniqueness
is equality on the interval, since values outside it are immaterial.
Olver, Chapter 6, Theorem 10.1, pp. 219–220, synopsis O-6.15. -/
theorem existsUnique_isSolution (D : Data a b) :
    ∃ H : ℝ → ℂ × ℂ, D.IsSolution H ∧
      (∀ G : ℝ → ℂ × ℂ, D.IsSolution G → EqOn G H (interval a b)) ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ interval a b →
        TendstoUniformlyOn D.iterate H atTop K) ∧
      ∀ t ∈ interval a b,
        let B := D.zeroWeightBound * D.variation D.valueCoefficient t +
          D.firstWeightBound * D.variation D.derivativeCoefficient t
        ‖(H t).1‖ / D.weight 0 t ≤
          D.forcingBound * D.variation D.forcingCoefficient t * Real.exp B ∧
        ‖(H t).2‖ / D.weight 1 t ≤
          D.forcingBound * D.variation D.forcingCoefficient t * Real.exp B := by
  let H := fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)
  refine ⟨H, D.isSolution_tsum_iterate_succ_sub, ?_, ?_, ?_⟩
  · intro G hG
    exact hG.eqOn D.isSolution_tsum_iterate_succ_sub
  · intro K hK hKD
    exact D.tendstoUniformlyOn_iterate_tsum hK hKD
  · intro t ht B
    simpa only [couplingVariation_def] using D.norm_tsum_iterate_succ_sub_div_le ht


end ODE.WeightedVolterra.Data

namespace ODE.WeightedVolterra.Data
/-- The derivative component of every normalized solution has the explicit Leibniz
formula given by the diagonal kernel and the second coordinate jet. -/
theorem IsSolution.hasDerivAt_snd {a b : EReal} {D : Data a b} {H : ℝ → ℂ × ℂ}
    (hH : D.IsSolution H) {t : ℝ} (ht : t ∈ interval a b \ D.exceptionalPoints) :
    let F := fun s => D.forcingCoefficient s * D.forcingFunction s +
      D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
    HasDerivAt (fun x => (H x).2)
      (D.kernel 1 t t * F t * deriv D.path t + deriv D.path t *
        ∫ s in initialSegment a t, D.kernel 2 t s * F s * deriv D.path s) t := by
  intro F
  have hHm := hH.1.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet
  have hFm : AEStronglyMeasurable F (volume.restrict (interval a b)) :=
    D.aestronglyMeasurable_forcing hHm
  have hFi (u : ℝ) (hu : u ∈ interval a b) :
      IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
        (initialSegment a u) := by
    obtain ⟨C, hC, hbound⟩ := hH.exists_initial_norm_bound hu
    exact D.integrableOn_weighted_forcing_of_initial_bound hHm hu hC hbound
  have hreg : IsOpen (interval a b \ D.exceptionalPoints) :=
    (isOpen_interval a b).sdiff D.exceptionalPoints.finite_toSet.isClosed
  have hcoef (f : ℝ → ℂ) (hf : f ∈ ({D.forcingCoefficient, D.valueCoefficient,
      D.derivativeCoefficient, D.forcingFunction} : Set (ℝ → ℂ))) : ContinuousAt f t :=
    (D.continuousOn_coefficients f hf).continuousAt (hreg.mem_nhds ht)
  have hH0 := hH.1.fst.continuousAt ((isOpen_interval a b).mem_nhds ht.1)
  have hH1 := hH.1.snd.continuousAt ((isOpen_interval a b).mem_nhds ht.1)
  have hFc : ContinuousAt F t := by
    simpa only [F, Pi.add_def, Pi.mul_def] using
      (((hcoef D.forcingCoefficient (by simp)).mul (hcoef D.forcingFunction (by simp))).add
        ((hcoef D.valueCoefficient (by simp)).mul hH0)).add
          ((hcoef D.derivativeCoefficient (by simp)).mul hH1)
  have hd := D.hasDerivAt_integral_kernel_mul 1 hFm hFi ht hFc
  have hcast : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hsucc : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [hcast, hsucc] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_interval a b).mem_nhds ht.1] with x hx
  simpa only [transform_def, F] using congrArg Prod.snd (hH.2.1 x hx)
end ODE.WeightedVolterra.Data
