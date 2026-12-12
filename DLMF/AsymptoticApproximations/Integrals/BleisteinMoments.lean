/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Integrals.Basic
public import DLMF.AsymptoticApproximations.Integrals.ExpansionCoefficients
public import DLMF.ParabolicCylinder.Basic.Functions
import DLMF.ParabolicCylinder.EquationAndIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Parabolic-cylinder evaluation of the Bleistein moments

Olver, *Asymptotics and Special Functions*, Chapter 9, §9,
pp. 344–346. This exact finite moment reduction is independent
of a remainder estimate for extending a finite endpoint integral to infinity.
-/

public noncomputable section
open Complex MeasureTheory Set
namespace DLMF.AsymptoticApproximations

/-- Parabolic cylinder integral kernel with real linear parameter and positive argument. -/
private def parabolicCylinderIntegralTerm (l y : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((l : ℂ) - 1) * exp (-(t : ℂ) ^ 2 / 2 - (-(y : ℂ)) * t)

/-- Evaluate a positive-order half-line moment by a parabolic cylinder function. -/
private theorem integral_parabolicCylinderIntegralTerm {l : ℝ} (hl : 0 < l) (y : ℝ) :
    (∫ t in Ioi (0 : ℝ), parabolicCylinderIntegralTerm l y t) =
      exp ((y : ℂ) ^ 2 / 4) * Gamma l * DLMF.Confluent.parabolicCylinderU (l - 1 / 2) (-y) := by
  have ha : -1 / 2 < ((l : ℂ) - 1 / 2).re := by simp; linarith
  have hG : Gamma (l : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hl)
  rw [DLMF.Confluent.parabolicCylinderU_eq_integral ha]
  rw [show (1 / 2 : ℂ) + (l - 1 / 2) = l by ring_nf,
    show (l : ℂ) - 1 / 2 - 1 / 2 = l - 1 by ring_nf, neg_sq]
  unfold parabolicCylinderIntegralTerm
  rw [mul_assoc, ← mul_assoc (Gamma (l : ℂ)), ← mul_div_assoc, mul_div_cancel_left₀ _ hG,
    ← mul_assoc, ← exp_add, show (y : ℂ) ^ 2 / 4 + -(y : ℂ) ^ 2 / 4 = 0 by ring_nf,
    exp_zero, one_mul]

/-- Every polynomial centered Gaussian moment is a finite combination of the
canonical Weber U function. Olver, Chapter 9, §9, pp. 344–346. -/
theorem bleisteinF_eq_sum_parabolicCylinderU {lam : ℝ} (hlam : 0 < lam)
    (s : ℕ) (y : ℝ) :
    (bleisteinF lam s y : ℂ) = exp ((y : ℂ) ^ 2 / 4) *
      ∑ k ∈ Finset.range (s + 1), (s.choose k : ℂ) * (-(y : ℂ)) ^ (s - k) *
        Gamma (lam + k) * DLMF.Confluent.parabolicCylinderU (lam + k - 1 / 2) (-y) := by
  let c (k : ℕ) : ℂ := (s.choose k : ℂ) * (-(y : ℂ)) ^ (s - k)
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ((Real.exp (-(t ^ 2 / 2) + y * t) * (t - y) ^ s * t ^ (lam - 1) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (s + 1), c k * parabolicCylinderIntegralTerm (lam + k) y t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [ofReal_mul, ofReal_mul, ofReal_exp, ofReal_cpow ht.le]
    push_cast
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hpow : (t : ℂ) ^ ((lam : ℂ) - 1 + k) = (t : ℂ) ^ ((lam : ℂ) - 1) * (t : ℂ) ^ k := by
      rw [cpow_add _ _ ht0, cpow_natCast]
    simp only [c, parabolicCylinderIntegralTerm, ofReal_add, ofReal_natCast]
    rw [show (lam : ℂ) + k - 1 = lam - 1 + k by ring_nf, hpow]
    ring_nf
  have hint (k : ℕ) : IntegrableOn (fun t => c k * parabolicCylinderIntegralTerm (lam + k) y t) (Ioi
      0) := by
    have hpar : -1 < (((lam + k : ℝ) : ℂ) - 1).re := by simp; positivity
    exact (DLMF.Confluent.integrableOn_parabolicCylinderIntegrand hpar (-(y : ℂ))).const_mul (c k)
  rw [bleisteinF_def, ← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi he,
    integral_finsetSum _ (fun k _ => hint k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hl : 0 < lam + (k : ℝ) := by positivity
  rw [integral_const_mul, integral_parabolicCylinderIntegralTerm hl]
  push_cast
  dsimp only [c]
  ring_nf

end DLMF.AsymptoticApproximations
