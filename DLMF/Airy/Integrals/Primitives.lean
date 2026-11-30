/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Bessel
public import DLMF.Airy.Framework
public import DLMF.Airy.Basic.Scorer
import DLMF.Airy.IntegralTools
import DLMF.Airy.Scorer.Representations
import DLMF.Airy.ModulusTools
import DLMF.Airy.Asymptotics.SectorRemainders
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Airy.Basic.Properties

/-!
# Airy primitives through Scorer functions

Integrals of `Ai` and `Bi` expressed through Scorer functions, improper integrals over
half-lines and their asymptotics, and antiderivatives of moments of Airy solutions
(DLMF 9.10.1–9.10.12).

## Main results

* `airyAi_integral_scorerGi`, `airyAi_integral_scorerHi`, `airyBi_integral_scorer`: `∫₀^z Ai`
  and `∫₀^z Bi` through the Scorer functions (DLMF 9.10.1–9.10.3).
* `airyAi_lower_integral_scorerHi`, `airyBi_lower_integral_scorer`: the improper integrals
  from `-∞`.
* `airyAi_tail_integral_asymptotic`, `airyBi_integral_asymptotic`: DLMF 9.10.4, 9.10.5.
* `airyAi_negative_integral_asymptotic`, `airyBi_negative_integral_asymptotic`:
  DLMF 9.10.6, 9.10.7.
* `airy_linear_antiderivative`, `airy_quadratic_antiderivative`,
  `airy_moment_antiderivative_recurrence`: DLMF 9.10.8–9.10.10.
* `airyAi_positive_integral`, `airyAi_negative_integral`: DLMF 9.10.11, 9.10.12.

## Implementation notes

DLMF 9.10.7 prints a plus sign in front of the leading term; the correct sign is minus, and
`airyBi_negative_integral_asymptotic` is stated with it.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology

open DLMF.Core

namespace DLMF.Airy

/-- `Gi' = Bi'(1/3 - ∫Ai) + Ai' ∫Bi`, the derivative of 9.12.4. -/
theorem scorerGiDeriv_variation (z : ℂ) :
    scorerGiDeriv z = airyBiDeriv z * (1 / 3 - primitive airyAi z) +
      airyAiDeriv z * primitive airyBi z := by
  have hfun : scorerGi = fun z => airyBi z * (1 / 3 - primitive airyAi z) +
      airyAi z * primitive airyBi z := funext scorerGi_variation
  have pA := hasDerivAt_primitive differentiable_airyAi z
  have pB := hasDerivAt_primitive differentiable_airyBi z
  have hd := (((hasDerivAt_airyBi z).mul ((hasDerivAt_const z (1 / 3 : ℂ)).sub pA)).add
      ((hasDerivAt_airyAi z).mul pB))
  rw [scorerGiDeriv, hfun]
  refine hd.deriv.trans ?_
  simp only [Pi.sub_apply]; ring

/-- `Hi' = Bi'(2/3 + ∫Ai) - Ai' ∫Bi`, the derivative of 9.12.5. -/
theorem scorerHiDeriv_variation (z : ℂ) :
    scorerHiDeriv z = airyBiDeriv z * (2 / 3 + primitive airyAi z) -
      airyAiDeriv z * primitive airyBi z := by
  have h := scorerGiDeriv_eq z
  rw [scorerGiDeriv_variation] at h
  linear_combination h

/-- `1/3 - ∫₀^z Ai = π (Ai(z) Gi'(z) - Ai'(z) Gi(z))` (DLMF 9.10.1). -/
@[dlmf 9.10.E1]
theorem airyAi_integral_scorerGi (z : ℂ) :
    1 / 3 - primitive airyAi z = π * (airyAi z * scorerGiDeriv z - airyAiDeriv z * scorerGi z) := by
  rw [scorerGiDeriv_variation, scorerGi_variation]
  have hW := wronskian_airyAi_airyBi z
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show airyAi z * (airyBiDeriv z * (1 / 3 - primitive airyAi z) +
      airyAiDeriv z * primitive airyBi z) - airyAiDeriv z *
          (airyBi z * (1 / 3 - primitive airyAi z) +
      airyAi z * primitive airyBi z) = (airyAi z * airyBiDeriv z - airyAiDeriv z * airyBi z) *
      (1 / 3 - primitive airyAi z) by ring, hW]
  field_simp

/-- `2/3 + ∫₀^z Ai = π (Ai(z) Hi'(z) - Ai'(z) Hi(z))` (DLMF 9.10.2). -/
@[dlmf 9.10.E2]
theorem airyAi_integral_scorerHi (z : ℂ) :
    2 / 3 + primitive airyAi z = π * (airyAi z * scorerHiDeriv z - airyAiDeriv z * scorerHi z) := by
  rw [scorerHiDeriv_variation, scorerHi_variation]
  have hW := wronskian_airyAi_airyBi z
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show airyAi z * (airyBiDeriv z * (2 / 3 + primitive airyAi z) -
      airyAiDeriv z * primitive airyBi z) - airyAiDeriv z *
          (airyBi z * (2 / 3 + primitive airyAi z) -
      airyAi z * primitive airyBi z) = (airyAi z * airyBiDeriv z - airyAiDeriv z * airyBi z) *
      (2 / 3 + primitive airyAi z) by ring, hW]
  field_simp

/-- `∫₀^z Bi = π (Bi'(z) Gi(z) - Bi(z) Gi'(z)) = π (Bi(z) Hi'(z) - Bi'(z) Hi(z))` (DLMF 9.10.3). -/
@[dlmf 9.10.E3]
theorem airyBi_integral_scorer (z : ℂ) :
    primitive airyBi z = π * (airyBiDeriv z * scorerGi z - airyBi z * scorerGiDeriv z) ∧
      primitive airyBi z = π * (airyBi z * scorerHiDeriv z - airyBiDeriv z * scorerHi z) := by
  have hW := wronskian_airyAi_airyBi z
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rw [scorerGiDeriv_variation, scorerGi_variation]
    rw [show airyBiDeriv z *
        (airyBi z * (1 / 3 - primitive airyAi z) + airyAi z * primitive airyBi z) -
        airyBi z * (airyBiDeriv z * (1 / 3 - primitive airyAi z) + airyAiDeriv z *
            primitive airyBi z) =
        (airyAi z * airyBiDeriv z - airyAiDeriv z * airyBi z) * primitive airyBi z by ring, hW]
    field_simp
  · rw [scorerHiDeriv_variation, scorerHi_variation]
    rw [show airyBi z * (airyBiDeriv z * (2 / 3 + primitive airyAi z) - airyAiDeriv z *
        primitive airyBi z) -
        airyBiDeriv z * (airyBi z * (2 / 3 + primitive airyAi z) - airyAi z * primitive airyBi z) =
        (airyAi z * airyBiDeriv z - airyAiDeriv z * airyBi z) * primitive airyBi z by ring, hW]
    field_simp

/-- For real `x`, `∫_{-∞}^x Ai = 2/3 + ∫₀^x Ai` as a convergent improper integral (DLMF 9.10.2). -/
@[dlmf 9.10.E2]
theorem airyAi_lower_integral_scorerHi (x : ℝ) :
    HasIntegralAtBot (fun t => airyAi t) x (2 / 3 + primitive airyAi x) :=
  IntegralRepresentation.hasIntegralAtBot_of_cross differentiable_airyAi
    (g := fun z => airyAi z * scorerHiDeriv z - airyAiDeriv z * scorerHi z)
    (fun x => airyAi_integral_scorerHi x)
    (IntegralRepresentation.tendsto_cross_atBot IntegralRepresentation.ai_neg_isBigO
        IntegralRepresentation.aiDeriv_neg_isBigO) x

/-- For real `x`, `∫_{-∞}^x Bi = ∫₀^x Bi` as a convergent improper integral (DLMF 9.10.3). -/
@[dlmf 9.10.E3]
theorem airyBi_lower_integral_scorer (x : ℝ) :
    HasIntegralAtBot (fun t => airyBi t) x (primitive airyBi x) := by
  have h := IntegralRepresentation.hasIntegralAtBot_of_cross differentiable_airyBi (c := 0)
    (g := fun z => airyBi z * scorerHiDeriv z - airyBiDeriv z * scorerHi z)
    (fun x => by rw [zero_add]; exact (airyBi_integral_scorer x).2)
    (IntegralRepresentation.tendsto_cross_atBot IntegralRepresentation.bi_neg_isBigO
        IntegralRepresentation.biDeriv_neg_isBigO) x
  simpa using h

/-- `∫₀^∞ Ai(t) dt = 1/3` (DLMF 9.10.11). -/
@[dlmf 9.10.E11]
theorem airyAi_positive_integral  :
    HasIntegralAtTop (fun t => airyAi t) 0 (1 / 3) := by
  have hc : Continuous (fun t : ℝ => airyAi t) :=
    differentiable_airyAi.continuous.comp continuous_ofReal
  refine ⟨fun R _ => hc.intervalIntegrable 0 R, ?_⟩
  have h := ((IntegralRepresentation.tendsto_cross_gi_atTop.const_mul
      (π : ℂ)).const_sub (1 / 3 : ℂ))
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun R => ?_
  rw [← airyAi_integral_scorerGi, ← IntegralRepresentation.primitive_ofReal differentiable_airyAi]
  ring

/-- `∫_x^∞ Ai(t) dt ∼ e^{-ζ}/(2√π x^{3/4})` as `x → ∞`, with `ζ = (2/3) x^{3/2}` (DLMF 9.10.4). -/
@[dlmf 9.10.E4]
theorem airyAi_tail_integral_asymptotic  :
    (fun x : ℝ => improperAtTop (fun t => airyAi t) x) ~[atTop]
      (fun x : ℝ => ((Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  set v : ℝ → ℂ := fun x => ((Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ)
    with hvdef
  have hv : ∀ x : ℝ, 0 < x → ‖v x‖ = Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ)) :=
    fun x hx => by rw [hvdef, norm_real, Real.norm_of_nonneg (by positivity)]
  have hval : ∀ x : ℝ, improperAtTop (fun t => airyAi t) x =
      π * (airyAi x * scorerGiDeriv x - airyAiDeriv x * scorerGi x) := by
    intro x
    have hc : Continuous fun t : ℝ => airyAi t :=
        differentiable_airyAi.continuous.comp continuous_ofReal
    have hI : HasIntegralAtTop (fun t => airyAi t) x (1 / 3 - primitive airyAi x) := by
      refine ⟨fun _ _ => hc.intervalIntegrable _ _, ?_⟩
      have h := airyAi_positive_integral.tendsto.sub_const (primitive airyAi x)
      refine h.congr fun R => ?_
      rw [IntegralRepresentation.primitive_ofReal differentiable_airyAi,
        intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)]
    unfold improperAtTop
    exact hI.limUnder_eq.trans (airyAi_integral_scorerGi x)
  refine IsEquivalent.congr_left ?_ (Eventually.of_forall fun x => (hval x).symm)
  refine IntegralRepresentation.cross_equiv_atTop (A := fun x => airyAi x)
      (A' := fun x => airyAiDeriv x) ?_ ?_
  · refine (IntegralRepresentation.poincare0_real .ai).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [RealRemainders.norm_prefactor_ai hx, one_mul, Real.norm_of_nonneg (by positivity), hv x hx]
    obtain ⟨-, h2, -⟩ := IntegralRepresentation.quarter_rpow hx
    have p1 : 0 < x ^ (1 / 4 : ℝ) := by positivity
    have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
    apply le_of_eq
    field_simp
    exact h2.symm
  · have hP : ∀ x : ℝ, 0 < x → airyAiDeriv x + x * v x =
        airyFunction .aiDeriv x - airyPrefactor .aiDeriv x := by
      intro x hx
      obtain ⟨h1, -, -⟩ := IntegralRepresentation.quarter_rpow hx
      have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
      have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
      simp only [airyFunction, airyPrefactor, hvdef]
      have R : x * (Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ))) =
          x ^ (1 / 4 : ℝ) * Real.exp (-airyZeta x) / (2 * Real.sqrt π) := by
        calc x * (Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ)))
            = (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) *
              (Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ))) := by rw [h1]
          _ = _ := by field_simp
      have key : (x : ℂ) *
          ((Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ) =
          (((x ^ (1 / 4 : ℝ)) * Real.exp (-airyZeta x) / (2 * Real.sqrt π) : ℝ) : ℂ) := by
        rw [← ofReal_mul, R]
      rw [key, IntegralRepresentation.cpow_quarter_ofReal hx, RealRemainders.zeta_ofReal hx]
      push_cast; ring
    refine ((IntegralRepresentation.poincare_real .aiDeriv).congr' ?_ EventuallyEq.rfl).trans
      (IsBigO.of_bound (3 / 2) ?_)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (hP x hx).symm
    · filter_upwards [eventually_gt_atTop 0] with x hx
      obtain ⟨-, -, h3⟩ := IntegralRepresentation.quarter_rpow hx
      rw [IntegralRepresentation.norm_div_zeta .aiDeriv hx,
          RealRemainders.norm_prefactor_aiDeriv hx,
        Real.norm_of_nonneg (by positivity), hv x hx]
      have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
      have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
      apply le_of_eq
      field_simp
      rw [← h3]; ring

/-- `∫₀^x Bi(t) dt ∼ e^{ζ}/(√π x^{3/4})` as `x → ∞`, with `ζ = (2/3) x^{3/2}` (DLMF 9.10.5). -/
@[dlmf 9.10.E5]
theorem airyBi_integral_asymptotic  :
    (fun x : ℝ => primitive airyBi x) ~[atTop]
      (fun x : ℝ => ((Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  set v : ℝ → ℂ := fun x => ((Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ)
    with hvdef
  have hv : ∀ x : ℝ, 0 < x → ‖v x‖ = Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ)) :=
    fun x hx => by rw [hvdef, norm_real, Real.norm_of_nonneg (by positivity)]
  suffices hmain : (fun x : ℝ => (π : ℂ) * ((-airyBi x) * scorerGiDeriv x -
      (-airyBiDeriv x) * scorerGi x)) ~[atTop] v by
    refine hmain.congr_left (Eventually.of_forall fun x => ?_)
    simp only
    rw [(airyBi_integral_scorer x).1]; ring
  refine IntegralRepresentation.cross_equiv_atTop (A := fun x => -airyBi x)
      (A' := fun x => -airyBiDeriv x) ?_ ?_
  · refine (IntegralRepresentation.poincare0_real .bi).neg_left.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [StieltjesBounds.norm_prefactor_bi hx, one_mul, Real.norm_of_nonneg (by positivity), hv x hx]
    obtain ⟨-, h2, -⟩ := IntegralRepresentation.quarter_rpow hx
    have p1 : 0 < x ^ (1 / 4 : ℝ) := by positivity
    have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
    apply le_of_eq
    field_simp
    exact h2.symm
  · have hP : ∀ x : ℝ, 0 < x → -airyBiDeriv x + x * v x =
        -(airyFunction .biDeriv x - airyPrefactor .biDeriv x) := by
      intro x hx
      obtain ⟨h1, -, -⟩ := IntegralRepresentation.quarter_rpow hx
      have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
      have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
      simp only [airyFunction, airyPrefactor, hvdef]
      have R : x * (Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ))) =
          x ^ (1 / 4 : ℝ) * Real.exp (airyZeta x) / Real.sqrt π := by
        calc x * (Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ)))
            = (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) *
              (Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ))) := by rw [h1]
          _ = _ := by field_simp
      have key : (x : ℂ) * ((Real.exp (airyZeta x) / (Real.sqrt π * x ^ (3 / 4 : ℝ)) : ℝ) : ℂ) =
          (((x ^ (1 / 4 : ℝ)) * Real.exp (airyZeta x) / Real.sqrt π : ℝ) : ℂ) := by
        rw [← ofReal_mul, R]
      rw [key, IntegralRepresentation.cpow_quarter_ofReal hx, RealRemainders.zeta_ofReal hx]
      push_cast; ring
    refine ((IntegralRepresentation.poincare_real .biDeriv).neg_left.congr' ?_
        EventuallyEq.rfl).trans
      (IsBigO.of_bound (3 / 2) ?_)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (hP x hx).symm
    · filter_upwards [eventually_gt_atTop 0] with x hx
      obtain ⟨-, -, h3⟩ := IntegralRepresentation.quarter_rpow hx
      rw [IntegralRepresentation.norm_div_zeta .biDeriv hx,
          IntegralRepresentation.norm_prefactor_biDeriv hx,
        Real.norm_of_nonneg (by positivity), hv x hx]
      have p3 : 0 < x ^ (3 / 4 : ℝ) := by positivity
      have ps : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
      apply le_of_eq
      field_simp
      rw [← h3]; ring

/-- As `x → -∞`, `∫_{-∞}^x Ai(t) dt = cos((2/3)(-x)^{3/2} + π/4)/(√π (-x)^{3/4}) + O(|x|^{-9/4})`
(DLMF 9.10.6). -/
@[dlmf 9.10.E6]
theorem airyAi_negative_integral_asymptotic  :
    IsBigO atBot (fun x : ℝ => improperAtBot (fun t => airyAi t) x -
      ((Real.cos (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) /
        (Real.sqrt π * (-x) ^ (3 / 4 : ℝ)) : ℝ) : ℂ))
      (fun x : ℝ => |x| ^ (-9 / 4 : ℝ)) := by
  have h := (IntegralRepresentation.cross_expansion (f := airyAi) (f' := airyAiDeriv)
    (φ := fun s => Real.sin (airyZeta s - π / 4)) (fun s => Real.abs_sin_le_one _)
    IntegralRepresentation.ai_neg_isBigO IntegralRepresentation.aiDeriv_neg_sub).comp_tendsto
        tendsto_neg_atBot_atTop
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with x hx
    have hs : 0 < -x := by linarith
    have hv : improperAtBot (fun t => airyAi t) x = 2 / 3 + primitive airyAi x :=
      (airyAi_lower_integral_scorerHi x).tendsto.limUnder_eq
    simp only [Function.comp_apply, ofReal_neg, neg_neg]
    rw [hv, airyAi_integral_scorerHi]
    have hc : Real.cos (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) =
        -Real.sin (airyZeta (-x) - π / 4) := by
      rw [airyZeta, show 2 / 3 * (-x) ^ (3 / 2 : ℝ) - π / 4 =
        (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) - π / 2 by ring, Real.sin_sub_pi_div_two]
      ring
    have hc' : (-x) ^ (-(3 / 4) : ℝ) / Real.sqrt π * Real.sin (airyZeta (-x) - π / 4) =
        -(Real.cos (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) / (Real.sqrt π * (-x) ^ (3 / 4 : ℝ))) := by
      rw [hc, Real.rpow_neg hs.le]
      field_simp
    rw [hc', ofReal_neg]; ring
  · filter_upwards [eventually_lt_atBot 0] with x hx
    simp only [Function.comp_apply]
    rw [abs_of_neg hx]; norm_num

/-- Asymptotics of `∫_{-∞}^x Bi` as `x → -∞` (DLMF 9.10.7), corrected:
`∫_{-∞}^x Bi(t) dt = -π^{-1/2} (-x)^{-3/4} sin(⅔(-x)^{3/2} + π/4) + O(|x|^{-9/4})` as `x → -∞`.

DLMF prints a plus sign in front of the leading term. Evidence for the erratum: at `x = -10`
the integral is `-0.01504…` while the printed formula gives `+0.01240…`, and by 9.7.11 the
derivative of the printed leading term is `-Bi(x)` (whereas 9.10.6 checks out). -/
@[dlmf 9.10.E7 "source erratum: leading term has a minus sign"]
theorem airyBi_negative_integral_asymptotic :
    IsBigO atBot (fun x : ℝ => improperAtBot (fun t => airyBi t) x +
      ((Real.sin (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) /
        (Real.sqrt π * (-x) ^ (3 / 4 : ℝ)) : ℝ) : ℂ))
      (fun x : ℝ => |x| ^ (-9 / 4 : ℝ)) := by
  have h := (IntegralRepresentation.cross_expansion (f := airyBi) (f' := airyBiDeriv)
    (φ := fun s => Real.cos (airyZeta s - π / 4)) (fun s => Real.abs_cos_le_one _)
    IntegralRepresentation.bi_neg_isBigO IntegralRepresentation.biDeriv_neg_sub).comp_tendsto
        tendsto_neg_atBot_atTop
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with x hx
    have hs : 0 < -x := by linarith
    have hv : improperAtBot (fun t => airyBi t) x = primitive airyBi x :=
      (airyBi_lower_integral_scorer x).tendsto.limUnder_eq
    simp only [Function.comp_apply, ofReal_neg, neg_neg]
    rw [hv, (airyBi_integral_scorer x).2]
    have hc : Real.sin (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) = Real.cos (airyZeta (-x) - π / 4) := by
      rw [airyZeta, show 2 / 3 * (-x) ^ (3 / 2 : ℝ) - π / 4 =
        (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hc' : (-x) ^ (-(3 / 4) : ℝ) / Real.sqrt π * Real.cos (airyZeta (-x) - π / 4) =
        Real.sin (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4) / (Real.sqrt π * (-x) ^ (3 / 4 : ℝ)) := by
      rw [hc, Real.rpow_neg hs.le]
      field_simp
    rw [hc']
  · filter_upwards [eventually_lt_atBot 0] with x hx
    simp only [Function.comp_apply]
    rw [abs_of_neg hx]; norm_num

/-- For an Airy solution `w`, an antiderivative of `z w(z)` is `w'(z)` (DLMF 9.10.8). -/
@[dlmf 9.10.E8]
theorem airy_linear_antiderivative {w w' : ℂ → ℂ} (hw : IsAirySolution w w') (z : ℂ) :
    HasDerivAt w' (z * w z) z := by
  exact (hw z).2

/-- For an Airy solution `w`, an antiderivative of `z² w(z)` is `z w'(z) - w(z)` (DLMF 9.10.9). -/
@[dlmf 9.10.E9]
theorem airy_quadratic_antiderivative {w w' : ℂ → ℂ} (hw : IsAirySolution w w') (z : ℂ) :
    HasDerivAt (fun t => t * w' t - w t) (z ^ 2 * w z) z := by
  have h := ((hasDerivAt_id z).mul (hw z).2).sub (hw z).1
  exact h.congr_deriv (by simp only [id]; ring)

/-- For an Airy solution `w`, `z^{n+2} w' - (n+2) z^{n+1} w` is an antiderivative of
`z^{n+3} w - (n+1)(n+2) z^n w`, the recurrence for the moments `∫ z^n w` (DLMF 9.10.10). -/
@[dlmf 9.10.E10]
theorem airy_moment_antiderivative_recurrence {w w' : ℂ → ℂ} (hw : IsAirySolution w w')
    (n : ℕ) (z : ℂ) :
    HasDerivAt (fun t => t ^ (n + 2) * w' t - (n + 2 : ℂ) * t ^ (n + 1) * w t)
      (z ^ (n + 3) * w z - (n + 1 : ℂ) * (n + 2 : ℂ) * z ^ n * w z) z := by
  have h := ((hasDerivAt_pow (n + 2) z).mul (hw z).2).sub
    (((hasDerivAt_pow (n + 1) z).mul (hw z).1).const_mul (n + 2 : ℂ))
  convert h using 1
  · funext t
    change t ^ (n + 2) * w' t - (n + 2 : ℂ) * t ^ (n + 1) * w t =
      t ^ (n + 2) * w' t - (n + 2 : ℂ) * (t ^ (n + 1) * w t)
    ring
  · simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
    ring

/-- `∫_{-∞}^0 Ai(t) dt = 2/3` (DLMF 9.10.11). -/
@[dlmf 9.10.E11]
theorem airyAi_negative_integral  :
    HasIntegralAtBot (fun t => airyAi t) 0 (2 / 3) := by
  simpa [primitive_zero] using airyAi_lower_integral_scorerHi 0

end DLMF.Airy
end
