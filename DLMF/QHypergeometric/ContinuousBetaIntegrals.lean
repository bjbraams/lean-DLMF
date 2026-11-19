/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic
public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import DLMF.QHypergeometric.AskeyWilsonIntegral
import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Askey–Wilson and Nassrallah–Rahman beta integrals

The ordinary real-angle integrals of Andrews, Askey and Roy, *Special Functions*,
§10.8. The products are paired complex products and remain meaningful for complex bases.
-/

public section

open Finset MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.QHypergeometric

open DLMF.QSeries

/-- The Askey–Wilson integral for a complex base in the unit disk.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.8.1
(synopsis AAR-10.8.1–10.8.2). -/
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

/-- The Nassrallah–Rahman extension, with products of the other four parameters at
zero parameters. Andrews–Askey–Roy, *Special Functions*, Theorem 10.8.2
(synopsis AAR-10.8.1–10.8.2). -/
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
  sorry

end DLMF.QHypergeometric
