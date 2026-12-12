/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.Floquet.EigenvalueData
import all DLMF.Mathieu.Hill.Interlacing.Rayleigh
import all DLMF.Mathieu.Hill.ModeCompleteness
import all DLMF.Mathieu.Hill.SobolevOperator
import all DLMFMathlib.Analysis.ODE.SturmSpectrum
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Variational comparison of Hill counting indices

In the span of the first `k + 1` modes of one potential and one half-period sign, a nonzero
vector can be chosen orthogonal to the first `k` modes of another potential with that sign.
The two Rayleigh bounds compare the eigenvalues at index `k` by the perturbation in the
quadratic form.
-/

noncomputable section

open Complex Set Filter MeasureTheory TauCeti CircleSobolev
open scoped Real InnerProductSpace ComplexConjugate Topology

namespace DLMF.Mathieu

/-- The ordered Hill eigenvalues increase weakly within each multiplier class. -/
private theorem monotone_hillValue {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (b : Bool) :
    Monotone (fun k : ℕ => hillValue Q (b, k)) := by
  obtain ⟨hinf, hfin⟩ := hillDiscriminant_levelSet_infinite_finite_Iic hQ (hillSign_cases_complex b)
  have he := support_hillEigenMultiplicity hQ (hillSign_cases_complex b)
  have h := ODE.finsum_threshold_spec_isLeast (w := hillEigenMultiplicity Q (hillSign b))
    (fun t => by rw [he]; exact (hfin t).subset fun _ hx => ⟨hx.2, hx.1⟩) (he ▸ hinf)
  intro k j hkj
  exact (h.1 k).2.2 ((Nat.succ_le_succ hkj).trans (h.1 j).2.1)

/-- Distinct Hill indices occupy distinct positions in the combined enumeration. -/
private theorem injective_hillHatPlace : Function.Injective hillHatPlace :=
  Function.LeftInverse.injective hillHatIndex_place

/-- Recover the indexed eigenvalue from the combined enumeration. -/
private theorem hillEigenvalueHat_place (Q : ℝ → ℝ) (b : Bool) (k : ℕ) :
    hillEigenvalueHat Q (hillHatPlace (b, k)) = hillValue Q (b, k) := by
  rw [hillEigenvalueHat_eq_value, hillHatIndex_place]

/-- Span of the first k basis modes with a fixed multiplier. -/
private def hillInitialModeSpan (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (b : Bool) (k : ℕ) :
    Submodule ℂ (HillSobolev 0) :=
  Submodule.span ℂ (range fun i : Fin k => B (hillHatPlace (b, i)))

/-- The span of the first k modes has dimension k. -/
private theorem finrank_hillInitialModeSpan (B : HilbertBasis ℕ ℂ (HillSobolev 0))
    (b : Bool) (k : ℕ) : Module.finrank ℂ (hillInitialModeSpan B b k) = k := by
  rw [hillInitialModeSpan, finrank_span_eq_card,
    Fintype.card_fin]
  exact B.orthonormal.linearIndependent.comp _ (fun i j h => Fin.ext
    (congrArg Prod.snd (injective_hillHatPlace h)))

/-- Orthogonality to the generating modes implies orthogonality to their span. -/
private theorem inner_eq_zero_of_mem_hillInitialModeSpan
    {B : HilbertBasis ℕ ℂ (HillSobolev 0)} {b : Bool} {k : ℕ} {x y : HillSobolev 0}
    (hx : x ∈ hillInitialModeSpan B b k) (h : ∀ i : Fin k, ⟪y, B (hillHatPlace (b, i))⟫_ℂ = 0) :
    ⟪y, x⟫_ℂ = 0 := by
  let L := (innerSL ℂ y).toLinearMap
  have hh : hillInitialModeSpan B b k ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (h i))
  exact LinearMap.mem_ker.mp (hh hx)

/-- Upper Rayleigh bound on an initial mode span. -/
private theorem hillRayleigh_le_of_mem_hillInitialModeSpan
    {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hw)
    {a : HillSobolev 2} {b : Bool} {k : ℕ}
    (ha : hillSobolevL2Inclusion a ∈ hillInitialModeSpan B b (k + 1)) :
    (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a⟫_ℂ).re ≤
      hillValue Q (b, k) * ‖hillSobolevL2Inclusion a‖ ^ 2 := by
  refine hillRayleigh_le hQ hw B hB a _ fun j hj => ?_
  by_contra! h
  apply hj
  refine inner_eq_zero_of_mem_hillInitialModeSpan ha fun i => ?_
  have he : j ≠ hillHatPlace (b, i) := by
    rintro rfl
    rw [hillEigenvalueHat_place] at h
    exact h.not_ge (monotone_hillValue hQ b (Nat.le_of_lt_succ i.2))
  rw [(orthonormal_iff_ite.mp B.orthonormal), ite_eq_right he]

/-- Lower Rayleigh bound under orthogonality to the initial modes. -/
private theorem hillRayleigh_ge_of_mem_hillInitialModeSpan
    {P Q : ℝ → ℝ} {v w : ℕ → ℝ → ℝ}
    (hP : IsHillPotential (fun x => (P x : ℂ))) (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (hv : IsHillEigenfunctionFamily P v) (hw : IsHillEigenfunctionFamily Q w)
    (B C : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hv) (hC : ⇑C = hillEigenL2 hw)
    {a : HillSobolev 2} {b : Bool} {k : ℕ}
    (ha : hillSobolevL2Inclusion a ∈ hillInitialModeSpan B b (k + 1))
    (horth : ∀ i : Fin k, ⟪C (hillHatPlace (b, i)), hillSobolevL2Inclusion a⟫_ℂ = 0) :
    hillValue Q (b, k) * ‖hillSobolevL2Inclusion a‖ ^ 2 ≤
      (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a⟫_ℂ).re := by
  refine hillRayleigh_ge hQ hw C hC a _ fun j hj => ?_
  by_cases hb : (hillHatIndex j).1 = b
  · have hi : j = hillHatPlace (b, (hillHatIndex j).2) := injective_hillHatIndex (by
      rw [hillHatIndex_place]
      exact Prod.ext hb rfl)
    have hge : k ≤ (hillHatIndex j).2 := by
      by_contra! hlt
      exact hj (hi ▸ horth ⟨(hillHatIndex j).2, hlt⟩)
    rw [hillEigenvalueHat_eq_value, show hillHatIndex j = (b, (hillHatIndex j).2) from
      Prod.ext hb rfl]
    exact monotone_hillValue hQ b hge
  · exfalso
    apply hj
    refine inner_eq_zero_of_mem_hillInitialModeSpan ha fun i => ?_
    rw [congrFun hC j, congrFun hB (hillHatPlace (b, i))]
    refine inner_hillEigenL2_eq_zero_of_opposite_sign hQ hP hw hv ?_
    simpa only [hillHatIndex_place] using hb

/-- The initial mode span lies in the range of the Sobolev inclusion. -/
private theorem hillInitialModeSpan_le_range {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    (B : HilbertBasis ℕ ℂ (HillSobolev 0)) (hB : ⇑B = hillEigenL2 hw) (b : Bool) (k : ℕ) :
    hillInitialModeSpan B b k ≤
      LinearMap.range (hillSobolevL2Inclusion : HillSobolev 2 →ₗ[ℂ] HillSobolev 0) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change B (hillHatPlace (b, i)) ∈ LinearMap.range
    (hillSobolevL2Inclusion : HillSobolev 2 →ₗ[ℂ] HillSobolev 0)
  rw [congrFun hB (hillHatPlace (b, i))]
  obtain ⟨a, ha, -⟩ := exists_hillSobolev_eigenmode hQ hw (hillHatPlace (b, i))
  exact ⟨a, ha⟩

/-- Bound eigenvalue displacement by a bound on the operator difference. -/
private theorem hillValue_le_of_operator_diff {P Q : ℝ → ℝ}
    (hP : IsHillPotential (fun x => (P x : ℂ))) (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (D : ℝ) (hD : ∀ a : HillSobolev 2,
      (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator hQ a - hillUnshiftedOperator hP a⟫_ℂ).re ≤
        D * ‖hillSobolevL2Inclusion a‖ ^ 2)
    (b : Bool) (k : ℕ) : hillValue Q (b, k) ≤ hillValue P (b, k) + D := by
  obtain ⟨v, hv⟩ := exists_orthonormal_hillEigenfunctionFamily hP
  obtain ⟨w, hw⟩ := exists_orthonormal_hillEigenfunctionFamily hQ
  obtain ⟨B, hB⟩ := exists_hillEigenbasis hP hv
  obtain ⟨C, hC⟩ := exists_hillEigenbasis hQ hw
  let W := hillInitialModeSpan B b (k + 1)
  have hf : Module.finrank ℂ W = k + 1 := finrank_hillInitialModeSpan B b _
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by rw [hf]; omega)
  let L : W →ₗ[ℂ] Fin k → ℂ :=
    LinearMap.pi fun i => (innerSL ℂ (C (hillHatPlace (b, i)))).toLinearMap.comp W.subtype
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by rw [Module.finrank_fin_fun, hf]; omega))
  obtain ⟨a, ha⟩ := hillInitialModeSpan_le_range hP hv B hB b (k + 1) x.2
  change hillSobolevL2Inclusion a = (x : HillSobolev 0) at ha
  have haW : hillSobolevL2Inclusion a ∈ W := ha.symm ▸ x.2
  have horth (i : Fin k) : ⟪C (hillHatPlace (b, i)), hillSobolevL2Inclusion a⟫_ℂ = 0 := by
    rw [ha]
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have hup := hillRayleigh_le_of_mem_hillInitialModeSpan hP hv B hB haW
  have hlo := hillRayleigh_ge_of_mem_hillInitialModeSpan hP hQ hv hw B C hB hC haW horth
  have hdiff := hD a
  rw [inner_sub_right, sub_re] at hdiff
  have hpos : 0 < ‖hillSobolevL2Inclusion a‖ ^ 2 := by
    apply sq_pos_of_ne_zero
    rw [norm_ne_zero_iff, ha]
    exact fun h => hx₀ (Subtype.ext h)
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [add_mul]
  linarith

end DLMF.Mathieu
