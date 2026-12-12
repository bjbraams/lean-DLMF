/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonIntegral
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMFMathlib.Analysis.Analytic.ParameterShift
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Askey–Wilson and Nassrallah–Rahman beta integrals

The ordinary real-angle integrals of Andrews, Askey and Roy, *Special Functions*,
§10.8. The products are paired complex products and remain meaningful for complex bases.
For the Nassrallah–Rahman integral, the angular integrand and the product evaluation satisfy the
same two-parameter `q`-difference equation. The equation is given by Dolan and Osborn,
[arXiv:0801.4947](https://arxiv.org/abs/0801.4947), §5, Eqs. (5.16)–(5.18).
Analytic uniqueness extends the Askey–Wilson values on the coordinate axes.
-/

public section

open Finset MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

open DLMF.QSeries DLMF.QHypergeometric

/-- The Askey–Wilson integral for a complex base in the unit disk.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.8.1. -/
theorem askey_wilson_integral {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    IntegrableOn
      (fun θ : ℝ => pairedShiftedFactorial 1 q (2 * θ) /
        (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
          pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ))
      (Set.Ioo 0 Real.pi) ∧
    (∫ θ in Set.Ioo 0 Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
      (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
        pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ)) =
      2 * Real.pi * qPochhammerInf (a * b * c * d) q /
        (qPochhammerInf q q * qPochhammerInf (a * b) q *
          qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
          qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
          qPochhammerInf (c * d) q) := by
  have hW : Continuous (fun θ : ℝ => pairedShiftedFactorial 1 q (2 * θ) /
      (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
        pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ)) := by
    apply ((continuous_pairedShiftedFactorial 1 hq).comp (by fun_prop)).div
      ((((continuous_pairedShiftedFactorial a hq).mul
        (continuous_pairedShiftedFactorial b hq)).mul
          (continuous_pairedShiftedFactorial c hq)).mul
            (continuous_pairedShiftedFactorial d hq))
    intro θ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pairedShiftedFactorial_ne_zero ha hq θ)
      (pairedShiftedFactorial_ne_zero hb hq θ)) (pairedShiftedFactorial_ne_zero hc hq θ))
        (pairedShiftedFactorial_ne_zero hd hq θ)
  have hi : IntegrableOn (fun θ : ℝ => pairedShiftedFactorial 1 q (2 * θ) /
      (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
        pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ))
      (Set.Icc 0 Real.pi) := hW.integrableOn_Icc
  refine ⟨hi.mono_set Set.Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integral_askeyWilson_weight hq ha hb hc hd

namespace NassrallahRahman

open Complex Filter Metric Set
open scoped Topology

/-- Angular weight in the continuous beta integral. -/
private def weight (a b c d e q : ℂ) (θ : ℝ) : ℂ :=
  pairedShiftedFactorial 1 q (2 * θ) * pairedShiftedFactorial (a * b * (c * d * e)) q θ /
    (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
      pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ * pairedShiftedFactorial e q θ)

/-- Continuous beta integral over the angle. -/
private def integral (a b c d e q : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, weight a b c d e q θ

/-- Infinite product evaluating the beta integral. -/
private def product (a b c d e q : ℂ) : ℂ :=
  2 * Real.pi *
    (qPochhammerInf (b * c * d * e) q * qPochhammerInf (a * c * d * e) q *
      qPochhammerInf (a * b * d * e) q * qPochhammerInf (a * b * c * e) q *
      qPochhammerInf (a * b * c * d) q) /
    (qPochhammerInf q q * qPochhammerInf (a * b) q * qPochhammerInf (a * c) q *
      qPochhammerInf (a * d) q * qPochhammerInf (a * e) q * qPochhammerInf (b * c) q *
      qPochhammerInf (b * d) q * qPochhammerInf (b * e) q * qPochhammerInf (c * d) q *
      qPochhammerInf (c * e) q * qPochhammerInf (d * e) q)

/-- Continuity of the angular weight for admissible parameters. -/
private theorem continuous_weight {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    Continuous (weight a b c d e q) := by
  have hw (r : ℂ) := continuous_pairedShiftedFactorial r hq
  have hn (r : ℂ) (hr : ‖r‖ < 1) := pairedShiftedFactorial_ne_zero hr hq
  apply (((hw 1).comp (by fun_prop)).mul (hw _)).div
    (((((hw a).mul (hw b)).mul (hw c)).mul (hw d)).mul (hw e))
  intro t
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hn a ha t) (hn b hb t)) (hn c hc t)) (hn d hd t)) (hn e he t)

/-- Conjugate-angle pair of shifted factorials with complex parameter. -/
private def complexPaired (q : ℂ) (a t : ℂ) : ℂ :=
  qPochhammerInf (a * exp (I * t)) q * qPochhammerInf (a * exp (-I * t)) q

/-- Analyticity of the paired factors in the parameter. -/
private theorem analyticAt_complexPaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ℂ} (hq : ‖q‖ < 1) {r s : E → ℂ} {x : E}
    (hr : AnalyticAt ℂ r x) (hs : AnalyticAt ℂ s x) :
    AnalyticAt ℂ (fun y => complexPaired q (r y) (s y)) x := by
  have hp (F : E → ℂ) (hF : AnalyticAt ℂ F x) :
      AnalyticAt ℂ (fun y => qPochhammerInf (F y) q) x :=
    (analyticOnNhd_qPochhammerInf hq _ (Set.mem_univ _)).comp hF
  exact (hp _ (hr.fun_mul (analyticAt_const.fun_mul hs).cexp)).fun_mul
    (hp _ (hr.fun_mul (analyticAt_const.fun_mul hs).cexp))

/-- Angular weight with complex first parameter. -/
private def complexWeight (b c d e q : ℂ) (p : ℂ × ℂ) : ℂ :=
  complexPaired q 1 (2 * p.2) * complexPaired q (p.1 * b * (c * d * e)) p.2 /
    (complexPaired q p.1 p.2 * complexPaired q b p.2 * complexPaired q c p.2 *
      complexPaired q d p.2 * complexPaired q e p.2)

/-- Real specialization recovers the original weight. -/
private theorem complexWeight_ofReal (a b c d e q : ℂ) (t : ℝ) :
    complexWeight b c d e q (a, t) = weight a b c d e q t := by
  simp only [complexWeight, complexPaired, weight, pairedShiftedFactorial_def, ofReal_mul,
    ofReal_ofNat]

/-- Analyticity of the complex weight in its first parameter. -/
private theorem analyticAt_complexWeight {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) (t : ℝ) :
    AnalyticAt ℂ (complexWeight b c d e q) (a, (t : ℂ)) := by
  have hcst (r : ℂ) : AnalyticAt ℂ (fun z : ℂ × ℂ => complexPaired q r z.2) (a, (t : ℂ)) :=
    analyticAt_complexPaired hq analyticAt_const analyticAt_snd
  have hfst : AnalyticAt ℂ (fun z : ℂ × ℂ => complexPaired q z.1 z.2) (a, (t : ℂ)) :=
    analyticAt_complexPaired hq analyticAt_fst analyticAt_snd
  have hnum : AnalyticAt ℂ (fun z : ℂ × ℂ =>
      complexPaired q 1 (2 * z.2) * complexPaired q (z.1 * b * (c * d * e)) z.2) (a, (t : ℂ)) :=
    (analyticAt_complexPaired hq analyticAt_const (analyticAt_const.fun_mul analyticAt_snd)).fun_mul
      (analyticAt_complexPaired hq ((analyticAt_fst.fun_mul analyticAt_const).fun_mul
        analyticAt_const) analyticAt_snd)
  have hn (r : ℂ) (hr : ‖r‖ < 1) : complexPaired q r (t : ℂ) ≠ 0 :=
    pairedShiftedFactorial_ne_zero hr hq t
  exact hnum.fun_div (((((hfst.fun_mul (hcst b)).fun_mul (hcst c)).fun_mul (hcst d)).fun_mul
    (hcst e))) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hn a ha) (hn b hb)) (hn c hc)) (hn d hd)) (hn e he))

/-- The integral is analytic in the first parameter. -/
private theorem analyticOnNhd_integral_left {b c d e q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    AnalyticOnNhd ℂ (fun a => integral a b c d e q) (ball 0 1) := by
  intro a ha
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) Real.pi
  let φ : ℝ → ℂ := fun θ => ((projIcc 0 Real.pi Real.pi_pos.le θ : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (θ : ℝ) : φ θ ∈ K :=
    ⟨_, (projIcc 0 Real.pi Real.pi_pos.le θ).property, rfl⟩
  have hA : ∀ z ∈ K, AnalyticAt ℂ (complexWeight b c d e q) (a, z) := by
    rintro z ⟨t, _, rfl⟩
    exact analyticAt_complexWeight hq (mem_ball_zero_iff.mp ha) hb hc hd he t
  have hg : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ))
      (b := Real.pi) (c := (1 : ℂ))).1
  have h := TauCeti.analyticAt_integral_smul
    (μ := volume.restrict (Ioc (0 : ℝ) Real.pi)) (g := fun _ : ℝ => (1 : ℂ)) hK hφ hφK hA hg
  apply h.congr
  exact Filter.Eventually.of_forall fun r => by
    dsimp only [integral]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [one_smul, φ, projIcc_of_mem Real.pi_pos.le (Ioc_subset_Icc_self ht)]
    exact complexWeight_ofReal r b c d e q t

/-- The product is analytic in the first parameter. -/
private theorem analyticOnNhd_product_left {b c d e q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    AnalyticOnNhd ℂ (fun a => product a b c d e q) (ball 0 1) := by
  intro a ha
  have ha' := mem_ball_zero_iff.mp ha
  have hP (f : ℂ → ℂ) (hf : AnalyticAt ℂ f a) :
      AnalyticAt ℂ (fun r => qPochhammerInf (f r) q) a :=
    (analyticOnNhd_qPochhammerInf hq _ (Set.mem_univ _)).comp hf
  have hn (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : qPochhammerInf (u * v) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (TauCeti.norm_mul_lt_one _ _ hu hv) hq
  have hC (r : ℂ) : AnalyticAt ℂ (fun _ : ℂ => qPochhammerInf r q) a := analyticAt_const
  have hi : AnalyticAt ℂ (fun z : ℂ => z) a := analyticAt_id
  have hL (r : ℂ) : AnalyticAt ℂ (fun v => qPochhammerInf (v * r) q) a :=
    hP _ (hi.fun_mul (analyticAt_const (v := r)))
  have hR (r s t : ℂ) : AnalyticAt ℂ (fun v => qPochhammerInf (v * r * s * t) q) a :=
    hP _ (((hi.fun_mul (analyticAt_const (v := r))).fun_mul (analyticAt_const (v := s))).fun_mul
      (analyticAt_const (v := t)))
  have hN := (((((hC (b * c * d * e)).fun_mul (hR c d e)).fun_mul
    (hR b d e)).fun_mul (hR b c e)).fun_mul (hR b c d))
  have hD₁ := ((((hC q).fun_mul (hL b)).fun_mul (hL c)).fun_mul (hL d)).fun_mul (hL e)
  have hD₂ := ((hD₁.fun_mul (hC (b * c))).fun_mul (hC (b * d))).fun_mul (hC (b * e))
  have hD := ((hD₂.fun_mul (hC (c * d))).fun_mul (hC (c * e))).fun_mul (hC (d * e))
  refine (analyticAt_const.fun_mul hN).fun_div hD ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (hn _ _ ha' hb)) (hn _ _ ha' hc))
      (hn _ _ ha' hd)) (hn _ _ ha' he)) (hn _ _ hb hc)) (hn _ _ hb hd)) (hn _ _ hb he))
      (hn _ _ hc hd)) (hn _ _ hc he)) (hn _ _ hd he)

/-- The weight is symmetric in its first two parameters. -/
private theorem weight_swap (a b c d e q : ℂ) (t : ℝ) :
    weight a b c d e q t = weight b a c d e q t := by
  simp only [weight, mul_comm a b, mul_comm (pairedShiftedFactorial a q t) _]

/-- Swapping the first two parameters preserves the integral. -/
private theorem integral_swap (a b c d e q : ℂ) :
    integral a b c d e q = integral b a c d e q := by
  simp only [integral, weight_swap a b]

/-- Swapping the first two parameters preserves the product. -/
private theorem product_swap (a b c d e q : ℂ) :
    product a b c d e q = product b a c d e q := by
  simp only [product, mul_assoc, mul_comm, mul_left_comm]

/-- Paired elementary factor for a single base shift. -/
private def linearFactor (a : ℂ) (θ : ℝ) : ℂ :=
  (1 - a * exp (I * θ)) * (1 - a * exp (-I * θ))

/-- One base shift removes the leading paired factor. -/
private theorem pairedShiftedFactorial_shift {a q : ℂ} (hq : ‖q‖ < 1) (t : ℝ) :
    pairedShiftedFactorial a q t = linearFactor a t * pairedShiftedFactorial (a * q) q t := by
  simp only [pairedShiftedFactorial_def, linearFactor]
  rw [qPochhammerInf_shift (a := a * exp (I * t)) hq,
    qPochhammerInf_shift (a := a * exp (-I * t)) hq]
  rw [show a * exp (I * t) * q = (a * q) * exp (I * t) by ring,
    show a * exp (-I * t) * q = (a * q) * exp (-I * t) by ring]
  ac_rfl

/-- The paired factor does not vanish inside the parameter disk. -/
private theorem linearFactor_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (t : ℝ) :
    linearFactor a t ≠ 0 := by
  intro h
  exact pairedShiftedFactorial_ne_zero ha hq t
    ((pairedShiftedFactorial_shift hq t).trans (by rw [h, zero_mul]))

/-- Expansion of the paired factor through the angular cosine. -/
private theorem linearFactor_eq (a : ℂ) (θ : ℝ) :
    linearFactor a θ = 1 - a * (exp (I * θ)+exp (-I * θ)) + a ^ 2 := by
  have h : exp (I * θ) * exp (-I * θ) = 1 := by rw [← exp_add]; simp [neg_mul]
  unfold linearFactor
  linear_combination a ^ 2 * h

/-- Transformation of the weight under a first-parameter shift. -/
private theorem weight_shift_left {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) (t : ℝ) :
    linearFactor (a * b * (c * d * e)) t * weight (a * q) b c d e q t =
      linearFactor a t * weight a b c d e q t := by
  have hn (r : ℂ) (hr : ‖r‖ < 1) := pairedShiftedFactorial_ne_zero hr hq t
  unfold weight
  rw [show a * q * b * (c * d * e) = (a * b * (c * d * e)) * q by ring]
  rw [pairedShiftedFactorial_shift (a := a * b * (c * d * e)) hq t,
    pairedShiftedFactorial_shift (a := a) hq t]
  field_simp [hn _ (TauCeti.norm_mul_lt_one _ _ ha hq), hn _ hb, hn _ hc, hn _ hd, hn _ he,
    linearFactor_ne_zero hq ha t]

/-- Two-parameter shift identity for the weight. -/
private theorem weight_shift_equation {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) (t : ℝ) :
    (b - a * b * (c * d * e)) * (1 - b * (a * b * (c * d * e))) * weight (a * q) b c d e q t -
      (a - a * b * (c * d * e)) * (1 - a * (a * b * (c * d * e))) * weight a (b * q) c d e q t =
      (b - a) * (1 - a * b) * weight a b c d e q t := by
  let A := a * b * (c * d * e)
  have hA : ‖A‖ < 1 :=
    TauCeti.norm_mul_lt_one _ _ (TauCeti.norm_mul_lt_one _ _ ha hb)
      (TauCeti.norm_mul_lt_one _ _ (TauCeti.norm_mul_lt_one _ _ hc hd) he)
  have hl := weight_shift_left hq ha hb hc hd he t
  have hr := weight_shift_left hq hb ha hc hd he t
  rw [mul_comm b a, weight_swap (b * q) a, weight_swap b a] at hr
  change linearFactor A t * weight (a * q) b c d e q t = _ at hl
  change linearFactor A t * weight a (b * q) c d e q t = _ at hr
  change (b - A) * (1 - b * A) * weight (a * q) b c d e q t -
    (a - A) * (1 - a * A) * weight a (b * q) c d e q t = _
  have hlin : (b - A) * (1 - b * A) * linearFactor a t - (a - A) * (1 - a * A) * linearFactor b t =
      (b - a) * (1 - a * b) * linearFactor A t := by
    simp only [linearFactor_eq]
    ring
  refine mul_left_cancel₀ (linearFactor_ne_zero hq hA t) ?_
  linear_combination (b - A) * (1 - b * A) * hl - (a - A) * (1 - a * A) * hr +
    weight a b c d e q t * hlin

/-- Integration preserves the shift identity. -/
private theorem integral_shift_equation {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    (b - a * b * (c * d * e)) * (1 - b * (a * b * (c * d * e))) * integral (a * q) b c d e q -
      (a - a * b * (c * d * e)) * (1 - a * (a * b * (c * d * e))) * integral a (b * q) c d e q =
      (b - a) * (1 - a * b) * integral a b c d e q := by
  have h₁ := Continuous.intervalIntegrable
    (continuous_weight hq (TauCeti.norm_mul_lt_one _ _ ha hq) hb hc hd he) (μ := volume) 0 Real.pi
  have h₂ := Continuous.intervalIntegrable
    (continuous_weight hq ha (TauCeti.norm_mul_lt_one _ _ hb hq) hc hd he) (μ := volume) 0 Real.pi
  unfold integral
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub (h₁.const_mul _) (h₂.const_mul _)]
  exact intervalIntegral.integral_congr fun t _ => weight_shift_equation hq ha hb hc hd he t

/-- First-parameter shift formula for the product. -/
private theorem product_shift_left {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    ((1 - a * c * d * e) * (1 - a * b * d * e) * (1 - a * b * c * e) * (1 - a * b * c * d)) *
        product (a * q) b c d e q =
      ((1 - a * b) * (1 - a * c) * (1 - a * d) * (1 - a * e)) * product a b c d e q := by
  unfold product
  rw [show a * q * c * d * e = (a * c * d * e) * q by ring,
    show a * q * b * d * e = (a * b * d * e) * q by ring,
    show a * q * b * c * e = (a * b * c * e) * q by ring,
    show a * q * b * c * d = (a * b * c * d) * q by ring,
    show a * q * b = (a * b) * q by ring, show a * q * c = (a * c) * q by ring,
    show a * q * d = (a * d) * q by ring, show a * q * e = (a * e) * q by ring]
  rw [qPochhammerInf_shift (a := a * c * d * e) hq, qPochhammerInf_shift (a := a * b * d * e) hq,
    qPochhammerInf_shift (a := a * b * c * e) hq, qPochhammerInf_shift (a := a * b * c * d) hq,
    qPochhammerInf_shift (a := a * b) hq, qPochhammerInf_shift (a := a * c) hq,
    qPochhammerInf_shift (a := a * d) hq, qPochhammerInf_shift (a := a * e) hq]
  have hfac (r s : ℂ) (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) : 1 - r * s ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (TauCeti.norm_mul_lt_one _ _ hr hs)
  have hg : (1 - a * b) * (1 - a * c) * (1 - a * d) * (1 - a * e) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hfac _ _ ha hb) (hfac _ _ ha hc))
      (hfac _ _ ha hd)) (hfac _ _ ha he)
  let F := (1 - a * c * d * e) * (1 - a * b * d * e) * (1 - a * b * c * e) * (1 - a * b * c * d)
  let G := (1 - a * b) * (1 - a * c) * (1 - a * d) * (1 - a * e)
  let N := 2 * (Real.pi : ℂ) *
    (qPochhammerInf (b * c * d * e) q * qPochhammerInf (a * c * d * e * q) q *
      qPochhammerInf (a * b * d * e * q) q * qPochhammerInf (a * b * c * e * q) q *
        qPochhammerInf (a * b * c * d * q) q)
  let D := qPochhammerInf q q * qPochhammerInf (a * b * q) q * qPochhammerInf (a * c * q) q *
    qPochhammerInf (a * d * q) q * qPochhammerInf (a * e * q) q * qPochhammerInf (b * c) q *
    qPochhammerInf (b * d) q * qPochhammerInf (b * e) q * qPochhammerInf (c * d) q *
    qPochhammerInf (c * e) q * qPochhammerInf (d * e) q
  have factor_four_pairs (x r s t u w y z v : ℂ) :
      x * (r * w) * (s * y) * (t * z) * (u * v) = (r * s * t * u) * (x * w * y * z * v) := by
    ac_rfl
  calc
    _ = F * (N / D) := rfl
    _ = G * (F * N / (G * D)) := by
      rw [← mul_div_assoc G, mul_div_mul_left (F * N) D (show G ≠ 0 from hg)]
      exact (mul_div_assoc F N D).symm
    _ = _ := by
      dsimp only [N, D]
      rw [mul_left_comm F (2 * (Real.pi : ℂ))]
      rw [factor_four_pairs (qPochhammerInf (b * c * d * e) q),
        factor_four_pairs (qPochhammerInf q q)]
      simp only [F, G, mul_assoc]

/-- The product satisfies the same shift relation as the integral. -/
private theorem product_shift_equation {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    (b - a * b * (c * d * e)) * (1 - b * (a * b * (c * d * e))) * product (a * q) b c d e q -
      (a - a * b * (c * d * e)) * (1 - a * (a * b * (c * d * e))) * product a (b * q) c d e q =
      (b - a) * (1 - a * b) * product a b c d e q := by
  have hl := product_shift_left hq ha hb hc hd he
  have hr := product_shift_left hq hb ha hc hd he
  rw [mul_comm b a, product_swap (b * q) a, product_swap b a] at hr
  have hfac (r s : ℂ) (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) : 1 - r * s ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (TauCeti.norm_mul_lt_one _ _ hr hs)
  have hab := TauCeti.norm_mul_lt_one _ _ ha hb
  have hD : ((1 - a * b * d * e) * (1 - a * b * c * e) * (1 - a * b * c * d)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hfac _ _ (TauCeti.norm_mul_lt_one _ _ hab hd) he)
      (hfac _ _ (TauCeti.norm_mul_lt_one _ _ hab hc) he))
      (hfac _ _ (TauCeti.norm_mul_lt_one _ _ hab hc) hd)
  refine mul_left_cancel₀ hD ?_
  linear_combination b * (1 - b * (a * b * (c * d * e))) * hl -
    a * (1 - a * (a * b * (c * d * e))) * hr

/-- Evaluation when the first parameter vanishes. -/
private theorem integral_eq_product_zero_left {b c d e q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    integral 0 b c d e q = product 0 b c d e q := by
  simpa only [integral, weight, pairedShiftedFactorial_def 0, product, zero_mul, mul_zero,
    qPochhammerInf_zero_param, one_mul, mul_one] using integral_askeyWilson_weight hq hb hc hd he

/-- The continuous beta integral equals its infinite product. -/
private theorem integral_eq_product {a b c d e q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    integral a b c d e q = product a b c d e q := by
  apply sub_eq_zero.mp
  refine Complex.eq_zero_of_analyticOnNhd_of_parameter_shift hq
    (H := fun u v => integral u v c d e q - product u v c d e q)
    (B := fun u v => (v - u * v * (c * d * e)) * (1 - v * (u * v * (c * d * e))))
    (C := fun u v => (v - u) * (1 - u * v))
    (D := fun u v => (u - u * v * (c * d * e)) * (1 - u * (u * v * (c * d * e))))
    ?_ ?_ ?_ (fun _ => by fun_prop) (fun _ => by fun_prop) (fun _ => by fun_prop)
    (by intro v; simp) (by intro v; simp) (by intro v hv; simpa using hv) ?_ ha hb
  · intro v hv
    exact (analyticOnNhd_integral_left hq hv hc hd he).sub
      (analyticOnNhd_product_left hq hv hc hd he)
  · intro v hv
    exact sub_eq_zero.mpr (integral_eq_product_zero_left hq hv hc hd he)
  · intro u hu
    rw [integral_swap u 0, product_swap u 0, integral_eq_product_zero_left hq hu hc hd he, sub_self]
  · intro u v hu hv
    linear_combination integral_shift_equation hq hu hv hc hd he -
      product_shift_equation hq hu hv hc hd he

end NassrallahRahman

open NassrallahRahman Set in
/-- The Nassrallah–Rahman extension, with products of the other four parameters at
zero parameters. Andrews–Askey–Roy, *Special Functions*, Theorem 10.8.2. -/
theorem nassrallah_rahman_integral (a : Fin 5 → ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ i, ‖a i‖ < 1) :
    IntegrableOn
      (fun θ : ℝ => pairedShiftedFactorial 1 q (2 * θ) *
        pairedShiftedFactorial (∏ i, a i) q θ /
        (∏ i, pairedShiftedFactorial (a i) q θ)) (Set.Ioo 0 Real.pi) ∧
    (∫ θ in Set.Ioo 0 Real.pi, pairedShiftedFactorial 1 q (2 * θ) *
      pairedShiftedFactorial (∏ i, a i) q θ /
      (∏ i, pairedShiftedFactorial (a i) q θ)) =
      2 * Real.pi * (∏ i : Fin 5, qPochhammerInf (∏ j ∈ univ.erase i, a j) q) /
        (qPochhammerInf q q *
          ∏ i : Fin 5, ∏ j ∈ univ.filter (i < ·), qPochhammerInf (a i * a j) q) := by
  have hw (θ : ℝ) :
      pairedShiftedFactorial 1 q (2 * θ) * pairedShiftedFactorial (∏ i, a i) q θ /
        (∏ i, pairedShiftedFactorial (a i) q θ) = weight (a 0) (a 1) (a 2) (a 3) (a 4) q θ := by
    simp only [Fin.prod_univ_five, weight]
    rw [show a 0 * a 1 * a 2 * a 3 * a 4 = a 0 * a 1 * (a 2 * a 3 * a 4) by ring]
  simp_rw [hw]
  refine ⟨(continuous_weight hq (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  change integral (a 0) (a 1) (a 2) (a 3) (a 4) q = _
  rw [integral_eq_product hq (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)]
  have he0 : univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have he1 : univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have he2 : univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have he3 : univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have he4 : univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  have hf0 : univ.filter ((0 : Fin 5) < ·) = {1, 2, 3, 4} := by decide
  have hf1 : univ.filter ((1 : Fin 5) < ·) = {2, 3, 4} := by decide
  have hf2 : univ.filter ((2 : Fin 5) < ·) = {3, 4} := by decide
  have hf3 : univ.filter ((3 : Fin 5) < ·) = {4} := by decide
  have hf4 : univ.filter ((4 : Fin 5) < ·) = ∅ := by decide
  simp only [Fin.prod_univ_five, he0, he1, he2, he3, he4, hf0, hf1, hf2, hf3, hf4]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty,
    mul_one]
  simp only [product, mul_assoc]


end DLMF.OrthogonalPolynomials
