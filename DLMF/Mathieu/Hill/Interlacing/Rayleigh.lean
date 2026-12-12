/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.ModeCompleteness
import all DLMF.Mathieu.Hill.SobolevModes
import all DLMF.Mathieu.Hill.SobolevOperator
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Rayleigh quotients for the periodic Hill operator

The classical eigenfunctions lie in the Sobolev domain of the unshifted operator. Expansion
in their orthonormal basis expresses a quadratic form value as a sum of the eigenvalues
times squared coordinates. Opposite half-period signs give orthogonality even when the
potentials differ.
-/

noncomputable section

open Complex Set Filter MeasureTheory TauCeti CircleSobolev
open scoped Real InnerProductSpace ComplexConjugate Topology

namespace DLMF.Mathieu

/-- Hill operator without the spectral shift. -/
private def hillUnshiftedOperator {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) : HillSobolev 2 →L[ℂ] HillSobolev 0 :=
  hillFreeOperator 0 - (hillPotentialOperator (hillPotentialLoop hQ)).comp hillSobolevL2Inclusion

/-- The unshifted Hill operator is symmetric under the Sobolev inclusion. -/
private theorem inner_hillUnshiftedOperator_inclusion {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (a b : HillSobolev 2) :
    ⟪hillUnshiftedOperator hQ a, hillSobolevL2Inclusion b⟫_ℂ =
      ⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ b⟫_ℂ := by
  simp only [hillUnshiftedOperator, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
    inner_sub_right, inner_hillFreeOperator_inclusion,
    (hillPotentialOperator_symmetric (hillPotentialLoop_real hQ)).apply_clm]

/-- Existence of a Sobolev representative for a Hill eigenmode. -/
private theorem exists_hillSobolev_eigenmode {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w) (n : ℕ) :
    ∃ a : HillSobolev 2, hillSobolevL2Inclusion a = hillEigenL2 hw n ∧
      hillUnshiftedOperator hQ a = (hillEigenvalueHat Q n : ℂ) • hillEigenL2 hw n := by
  obtain ⟨a, ha, heq⟩ := exists_hillSobolev_of_isHillSolution hQ (hw.1 n).1
    (fun x => congrArg Complex.ofReal ((hw.1 n).2 x))
  have hJ : hillSobolevL2Inclusion a = hillEigenL2 hw n := by
    have : Fact (0 < hillPeriod) := ⟨by dsimp only [hillPeriod]; positivity⟩
    rw [← ofContinuousMap_toContinuousMap hillPeriod (by norm_num : (1 / 2 : ℝ) < 2) a, ha]
    rfl
  refine ⟨a, hJ, ?_⟩
  let P := hillPotentialLoop hQ
  have he : hillUnshiftedOperator hQ a =
      hillShiftedOperator P a - (hillShift P : ℂ) • hillSobolevL2Inclusion a := by
    simp [hillUnshiftedOperator, hillShiftedOperator, hillFreeOperator, P]
    abel
  rw [he, heq, add_smul, add_sub_cancel_left, hJ]

/-- A real weighted product of conjugate pairings gives the weighted squared norm. -/
private theorem re_inner_mul_inner_eq_norm_sq (x y : HillSobolev 0) (t : ℝ) :
    (⟪x, y⟫_ℂ * ((t : ℂ) * ⟪y, x⟫_ℂ)).re = t * ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  rw [← inner_conj_symm x y]
  rw [show (conj ⟪y, x⟫_ℂ) * ((t : ℂ) * ⟪y, x⟫_ℂ) =
    (t : ℂ) * (⟪y, x⟫_ℂ * conj ⟪y, x⟫_ℂ) by ring,
    Complex.mul_conj, ← ofReal_mul, ofReal_re, Complex.sq_norm]

/-- Spectral expansion of the Hill quadratic form. -/
private theorem hasSum_hillRayleigh {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hw) (a : HillSobolev 2) :
    HasSum (fun n => hillEigenvalueHat Q n * ‖⟪B n, hillSobolevL2Inclusion a⟫_ℂ‖ ^ 2)
      (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a⟫_ℂ).re := by
  have hc (n : ℕ) : ⟪B n, hillUnshiftedOperator hQ a⟫_ℂ =
      (hillEigenvalueHat Q n : ℂ) * ⟪B n, hillSobolevL2Inclusion a⟫_ℂ := by
    obtain ⟨v, hJ, hA⟩ := exists_hillSobolev_eigenmode hQ hw n
    rw [show B n = hillEigenL2 hw n from congrFun hB n, ← hJ,
      ← inner_hillUnshiftedOperator_inclusion hQ, hA, inner_smul_left, conj_ofReal, hJ]
  have hs := Complex.reCLM.hasSum (B.hasSum_inner_mul_inner
    (hillSobolevL2Inclusion a) (hillUnshiftedOperator hQ a))
  refine hs.congr_fun fun n => ?_
  rw [Complex.reCLM_apply, hc, re_inner_mul_inner_eq_norm_sq]

/-- Parseval identity in the Hill eigenbasis. -/
private theorem hasSum_hillBasis_norm_sq (B : HilbertBasis ℕ ℂ (HillSobolev 0))
    (x : HillSobolev 0) : HasSum (fun n => ‖⟪B n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hs := Complex.reCLM.hasSum (B.hasSum_inner_mul_inner x x)
  have he : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [Complex.reCLM_apply, he] at hs
  refine hs.congr_fun fun n => ?_
  simpa only [one_mul, ofReal_one, Complex.reCLM_apply] using
    (re_inner_mul_inner_eq_norm_sq x (B n) 1).symm

/-- Upper spectral bound for the Hill Rayleigh quotient. -/
private theorem hillRayleigh_le {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hw)
    (a : HillSobolev 2) (M : ℝ)
    (hM : ∀ n : ℕ, ⟪B n, hillSobolevL2Inclusion a⟫_ℂ ≠ 0 → hillEigenvalueHat Q n ≤ M) :
    (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a⟫_ℂ).re ≤
      M * ‖hillSobolevL2Inclusion a‖ ^ 2 := by
  refine hasSum_le (fun n => ?_) (hasSum_hillRayleigh hQ hw B hB a)
    ((hasSum_hillBasis_norm_sq B (hillSobolevL2Inclusion a)).mul_left M)
  by_cases hn : ⟪B n, hillSobolevL2Inclusion a⟫_ℂ = 0
  · simp [hn]
  · exact mul_le_mul_of_nonneg_right (hM n hn) (sq_nonneg _)

/-- Lower spectral bound for the Hill Rayleigh quotient. -/
private theorem hillRayleigh_ge {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hw)
    (a : HillSobolev 2) (M : ℝ)
    (hM : ∀ n : ℕ, ⟪B n, hillSobolevL2Inclusion a⟫_ℂ ≠ 0 → M ≤ hillEigenvalueHat Q n) :
    M * ‖hillSobolevL2Inclusion a‖ ^ 2 ≤
      (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a⟫_ℂ).re := by
  refine hasSum_le (fun n => ?_) ((hasSum_hillBasis_norm_sq B
    (hillSobolevL2Inclusion a)).mul_left M) (hasSum_hillRayleigh hQ hw B hB a)
  by_cases hn : ⟪B n, hillSobolevL2Inclusion a⟫_ℂ = 0
  · simp [hn]
  · exact mul_le_mul_of_nonneg_right (hM n hn) (sq_nonneg _)

/-- Orthogonality of Hill eigenfunctions of opposite signs under translation. -/
private theorem inner_hillEigenL2_eq_zero_of_opposite_sign {P Q : ℝ → ℝ} {v w : ℕ → ℝ → ℝ}
    (hP : IsHillPotential (fun x => (P x : ℂ))) (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (hv : IsHillEigenfunctionFamily P v) (hw : IsHillEigenfunctionFamily Q w)
    {m n : ℕ} (h : (hillHatIndex m).1 ≠ (hillHatIndex n).1) :
    ⟪hillEigenL2 hv m, hillEigenL2 hw n⟫_ℂ = 0 := by
  have hm := (hillEigen_mem_multiplier hP hv m).2
  have hn := (hillEigen_mem_multiplier hQ hw n).2
  let g (x : ℝ) : ℂ := (v m x : ℂ) * (w n x : ℂ)
  have hg : Continuous g := (hv.1 m).1.differentiable.continuous.mul
    (hw.1 n).1.differentiable.continuous
  have hsign : (hillSign (hillHatIndex m).1 : ℂ) * (hillSign (hillHatIndex n).1 : ℂ) = -1 := by
    cases hm' : (hillHatIndex m).1 <;> cases hn' : (hillHatIndex n).1 <;>
      simp [hillSign, hm', hn'] at h ⊢
  have hanti (x : ℝ) : g (x + π) = -g x := by
    change (v m (x + π) : ℂ) * (w n (x + π) : ℂ) = -g x
    have hm' := hm x
    have hn' := hn x
    change (v m (x + π) : ℂ) = (hillSign (hillHatIndex m).1 : ℂ) * (v m x : ℂ) at hm'
    change (w n (x + π) : ℂ) = (hillSign (hillHatIndex n).1 : ℂ) * (w n x : ℂ) at hn'
    rw [hm', hn']
    change ((hillSign (hillHatIndex m).1 : ℂ) * (v m x : ℂ)) *
      ((hillSign (hillHatIndex n).1 : ℂ) * (w n x : ℂ)) = -g x
    rw [mul_mul_mul_comm, hsign, neg_one_mul]
  have hi := Complex.intervalIntegral_eq_zero_of_antiperiodic hg hanti
  have hi' : ∫ x in (0 : ℝ)..2 * π, v m x * w n x = 0 := by
    apply Complex.ofReal_injective
    simpa only [ofReal_zero, ← intervalIntegral.integral_ofReal, ofReal_mul, g] using hi
  rw [hillEigenL2, hillEigenL2, hillEigenLoop, hillEigenLoop, inner_of_realHillLoops,
    hillIntervalPairing, hi', mul_zero, ofReal_zero]

end DLMF.Mathieu
