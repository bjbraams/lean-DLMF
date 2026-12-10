/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Symmetric squares of complex integrals

The square of the norm of an integral can be written as an integral over the square of its
original interval. Passing to the half-sum and half-difference coordinates produces a diamond
and permits either order of the iterated integral. The same change of variables applies to
integrable functions on any finite-dimensional real vector space with a Haar measure.
-/

public section

open Filter Set MeasureTheory
open scoped Interval ComplexConjugate ENNReal

noncomputable section

namespace Complex

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def symmetricSquareCoordinates : (E × E) ≃ᵐ (E × E) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := ((2⁻¹ : ℝ) • (p.1 + p.2), (2⁻¹ : ℝ) • (p.1 - p.2))
  left_inv p := by
    apply Prod.ext
    all_goals dsimp; module
  right_inv p := by
    apply Prod.ext
    all_goals dsimp; module
  measurable_toFun := by
    change Measurable (fun p : E × E => (p.1 + p.2, p.1 - p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : E × E => ((2⁻¹ : ℝ) • (p.1 + p.2), (2⁻¹ : ℝ) • (p.1 - p.2)))
    fun_prop

private theorem map_prod_symmetricSquareCoordinates (μ : Measure E) [μ.IsAddHaarMeasure] :
    Measure.map symmetricSquareCoordinates (μ.prod μ) =
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E)⁻¹ • (μ.prod μ) := by
  let shearRight (p : E × E) := (p.1 + p.2, p.2)
  let scale (p : E × E) := (p.1, (-2 : ℝ) • p.2)
  let shearLeft (p : E × E) := (p.1, p.1 + p.2)
  have he : (symmetricSquareCoordinates : E × E → E × E) =
      shearLeft ∘ scale ∘ shearRight := by
    funext p
    apply Prod.ext
    · rfl
    · dsimp [symmetricSquareCoordinates, shearRight, scale, shearLeft]
      module
  have hR : MeasurePreserving shearRight (μ.prod μ) (μ.prod μ) :=
    measurePreserving_add_prod μ μ
  have hL : MeasurePreserving shearLeft (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_add μ μ
  have hs : Measurable scale := by unfold scale; fun_prop
  have hS : Measure.map scale (μ.prod μ) =
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E)⁻¹ • (μ.prod μ) := by
    change Measure.map (Prod.map id ((-2 : ℝ) • ·)) (μ.prod μ) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id,
      Measure.map_addHaar_smul μ (by norm_num : (-2 : ℝ) ≠ 0), Measure.prod_smul_right,
      abs_inv, abs_pow]
    norm_num
  rw [he, ← Measure.map_map hL.measurable (hs.comp hR.measurable),
    ← Measure.map_map hs hR.measurable, hR.map_eq, hS,
    Measure.map_smul _ hL.measurable.aemeasurable, hL.map_eq]

/-- On a finite-dimensional real vector space, the squared norm of an integral is the
integral of its conjugate product written in the half-sum and half-difference coordinates,
times the Jacobian factor. -/
theorem normSq_integral_eq_integral_halfSumHalfDifference
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} (hf : Integrable f μ) :
    Integrable (fun p : E × E => f (p.1 + p.2) * conj (f (p.1 - p.2))) (μ.prod μ) ∧
    ((‖∫ x, f x ∂μ‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) ^ Module.finrank ℝ E *
      ∫ p : E × E, f (p.1 + p.2) * conj (f (p.1 - p.2)) ∂(μ.prod μ) := by
  let F (p : E × E) := f p.1 * conj (f p.2)
  let G (p : E × E) := F (symmetricSquareCoordinates p)
  let κ : ℝ := ((2 : ℝ) ^ Module.finrank ℝ E)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hfc : Integrable (fun x => conj (f x)) μ := hf.mono
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ => by rw [norm_conj])
  have hF : Integrable F (μ.prod μ) := hf.mul_prod hfc
  have hG : Integrable G (μ.prod μ) := by
    change Integrable (F ∘ (symmetricSquareCoordinates : E × E → E × E)) (μ.prod μ)
    apply symmetricSquareCoordinates.measurableEmbedding.integrable_map_iff.mp
    rw [map_prod_symmetricSquareCoordinates]
    exact hF.smul_measure (by finiteness)
  have hS : (∫ p : E × E, G p ∂(μ.prod μ)) = (κ : ℂ) * ∫ p : E × E, F p ∂(μ.prod μ) := by
    change (∫ p : E × E, F (symmetricSquareCoordinates p) ∂(μ.prod μ)) = _
    rw [← symmetricSquareCoordinates.measurableEmbedding.integral_map F,
      map_prod_symmetricSquareCoordinates, integral_smul_measure]
    change (ENNReal.ofReal κ).toReal • _ = _
    rw [ENNReal.toReal_ofReal hκ, Complex.real_smul]
  have hbox : (∫ p, F p ∂(μ.prod μ)) = ((‖∫ x, f x ∂μ‖ ^ 2 : ℝ) : ℂ) := by
    trans (∫ x, f x ∂μ) * (∫ x, conj (f x) ∂μ)
    · exact integral_prod_mul f (fun x => conj (f x))
    rw [integral_conj, mul_conj, normSq_eq_norm_sq]
  refine ⟨hG, ?_⟩
  change _ = _ * (∫ p : E × E, G p ∂(μ.prod μ))
  rw [hS, ← mul_assoc, show (κ : ℂ) = ((2 : ℂ) ^ Module.finrank ℝ E)⁻¹ by
    simp only [κ, ofReal_inv, ofReal_pow, ofReal_ofNat],
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, hbox]

end Haar

private theorem map_volume_symmetricSquareCoordinates :
    Measure.map symmetricSquareCoordinates volume =
      ENNReal.ofReal (1 / 2) • (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod, map_prod_symmetricSquareCoordinates]
  norm_num [Module.finrank_self]

private theorem symmetricSquareCoordinates_mem_box_iff (R u v : ℝ) :
    u + v ∈ Icc (-R) R ∧ u - v ∈ Icc (-R) R ↔ |v| ≤ R - |u| := by
  simp only [mem_Icc]
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]
    constructor
    · intro h; linarith [h.1.2]
    · intro h; constructor <;> constructor <;> linarith
  · rw [abs_of_nonneg hu, abs_of_neg hv]
    constructor
    · intro h; linarith [h.2.2]
    · intro h; constructor <;> constructor <;> linarith
  · rw [abs_of_neg hu, abs_of_nonneg hv]
    constructor
    · intro h; linarith [h.2.1]
    · intro h; constructor <;> constructor <;> linarith
  · rw [abs_of_neg hu, abs_of_neg hv]
    constructor
    · intro h; linarith [h.1.1]
    · intro h; constructor <;> constructor <;> linarith

/-- The nonnegative half-length of a section of the symmetric integration square. -/
@[expose] def symmetricSquareSectionLength (R u : ℝ) : ℝ := max (R - |u|) 0

/-- The inner integral of the product `f(t) conj(f(s))` on a symmetric integration square,
in the coordinates `t = u + v` and `s = u - v`. If `swap = true`, the inner coordinate
is the average `(t + s) / 2` and the outer coordinate is the half-difference. -/
@[expose] def symmetricSquareSection (swap : Bool) (F : ℝ → ℂ) (R u : ℝ) : ℂ :=
  ∫ v in -(symmetricSquareSectionLength R u)..symmetricSquareSectionLength R u,
    if swap then F (v + u) * conj (F (v - u))
    else F (u + v) * conj (F (u - v))

set_option maxHeartbeats 600000 in
/-- The squared norm of an integral over a symmetric interval is twice the integral of the
sections in the half-sum and half-difference coordinates. This holds in both integration orders. -/
theorem normSq_intervalIntegral_eq_integral_symmetricSquareSection
    {F : ℝ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R) (swap : Bool) :
    Integrable (symmetricSquareSection swap F R) ∧
      ((‖∫ t in -R..R, F t‖ ^ 2 : ℝ) : ℂ) =
        2 * ∫ u : ℝ, symmetricSquareSection swap F R u := by
  let f := (Icc (-R) R).indicator (F)
  let product (p : ℝ × ℝ) := f p.1 * conj (f p.2)
  let G (p : ℝ × ℝ) := product (symmetricSquareCoordinates p)
  let Gswap (p : ℝ × ℝ) := if swap then G p.swap else G p
  have hf : Integrable f := integrable_indicator_iff measurableSet_Icc |>.mpr
    (hF.continuousOn.integrableOn_compact isCompact_Icc)
  have hfc : Integrable (fun t => conj (f t)) := hf.mono
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ => by rw [norm_conj])
  have hproduct : Integrable product := by
    rw [Measure.volume_eq_prod]
    exact hf.mul_prod hfc
  have hG : Integrable G := by
    change Integrable (product ∘ (symmetricSquareCoordinates : ℝ × ℝ → ℝ × ℝ)) volume
    apply symmetricSquareCoordinates.measurableEmbedding.integrable_map_iff.mp
    rw [map_volume_symmetricSquareCoordinates]
    exact hproduct.smul_measure (by finiteness)
  have hGs : Integrable Gswap := by
    cases swap
    · exact hG
    · change Integrable (G ∘ Prod.swap) volume
      rw [Measure.volume_eq_prod] at hG ⊢
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).measurableEmbedding).mpr hG
  have hI : (∫ p : ℝ × ℝ, Gswap p) = (∫ p : ℝ × ℝ, G p) := by
    cases swap
    · rfl
    · rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.integral_comp
        (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).measurableEmbedding G
  have hS : (∫ p : ℝ × ℝ, G p) = (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, product p := by
    change (∫ p : ℝ × ℝ, product (symmetricSquareCoordinates p)) = _
    rw [← symmetricSquareCoordinates.measurableEmbedding.integral_map product,
      map_volume_symmetricSquareCoordinates, integral_smul_measure]
    norm_num [Complex.real_smul]
  have hbox : (∫ p : ℝ × ℝ, product p) = ((‖∫ t in -R..R, F t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Measure.volume_eq_prod]
    change (∫ p : ℝ × ℝ, f p.1 * conj (f p.2) ∂(volume.prod volume)) = _
    trans (∫ t, f t) * (∫ t, conj (f t))
    · exact integral_prod_mul f (fun t => conj (f t))
    rw [integral_conj, mul_conj, normSq_eq_norm_sq]
    congr 3
    change (∫ t, (Icc (-R) R).indicator (F) t) = _
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hsection (u : ℝ) : symmetricSquareSection swap F R u = ∫ v : ℝ, Gswap (u, v) := by
    let g (v : ℝ) := if swap then F (v + u) * conj (F (v - u))
      else F (u + v) * conj (F (u - v))
    have he (v : ℝ) : Gswap (u, v) = (Icc (-(R - |u|)) (R - |u|)).indicator g v := by
      have hm : v ∈ Icc (-(R - |u|)) (R - |u|) ↔ |v| ≤ R - |u| := abs_le.symm
      cases swap
      · have hk := (symmetricSquareCoordinates_mem_box_iff R u v).trans hm.symm
        by_cases hb : v ∈ Icc (-(R - |u|)) (R - |u|)
        · have hi := hk.mpr hb
          rw [indicator_of_mem hb]
          simp [Gswap, G, product, f, symmetricSquareCoordinates, g, hi.1, hi.2]
        · have hi : ¬ (u + v ∈ Icc (-R) R ∧ u - v ∈ Icc (-R) R) := fun h => hb (hk.mp h)
          rw [not_and_or] at hi
          rw [indicator_of_notMem hb]
          rcases hi with h | h <;> simp [Gswap, G, product, f, symmetricSquareCoordinates, h]
      · have hk : v + u ∈ Icc (-R) R ∧ v - u ∈ Icc (-R) R ↔
            v ∈ Icc (-(R - |u|)) (R - |u|) := by
          rw [symmetricSquareCoordinates_mem_box_iff R v u, hm]
          constructor <;> intro h <;> linarith
        by_cases hb : v ∈ Icc (-(R - |u|)) (R - |u|)
        · have hi := hk.mpr hb
          rw [indicator_of_mem hb]
          simp [Gswap, G, product, f, symmetricSquareCoordinates, g, hi.1, hi.2]
        · have hi : ¬ (v + u ∈ Icc (-R) R ∧ v - u ∈ Icc (-R) R) := fun h => hb (hk.mp h)
          rw [not_and_or] at hi
          rw [indicator_of_notMem hb]
          rcases hi with h | h <;> simp [Gswap, G, product, f, symmetricSquareCoordinates, h]
    simp_rw [he]
    rw [integral_indicator measurableSet_Icc]
    by_cases h : 0 ≤ R - |u|
    · change ∫ v in -(max (R - |u|) 0)..max (R - |u|) 0, g v = _
      rw [max_eq_left h, intervalIntegral.integral_of_le (by linarith),
        integral_Icc_eq_integral_Ioc]
    · have hlt : R - |u| < 0 := lt_of_not_ge h
      change ∫ v in -(max (R - |u|) 0)..max (R - |u|) 0, g v = _
      rw [max_eq_right hlt.le, neg_zero, intervalIntegral.integral_same,
        Icc_eq_empty (by linarith), setIntegral_empty]
  have hGsv : Integrable Gswap (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hprod := integral_prod Gswap hGsv
  simp_rw [← hsection] at hprod
  rw [← Measure.volume_eq_prod, hI, hS, hbox] at hprod
  refine ⟨?_, ?_⟩
  · simpa only [← hsection] using hGsv.integral_prod_left
  · linear_combination 2 * hprod

end Complex
