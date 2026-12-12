/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.SobolevOperator
import DLMF.Mathieu.Hill.Floquet.Solutions
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Classical and Sobolev eigenfunctions of Hill's equation

A solution with period `2π` belongs to the Fourier Sobolev space `H²`. Conversely, the continuous
representative of a weak eigenfunction has two classical derivatives because the potential is
continuous. The two realizations have the same eigenvalue.
-/

noncomputable section

open Complex MeasureTheory TauCeti CircleSobolev
open scoped Real InnerProductSpace ComplexConjugate

namespace DLMF.Mathieu

local instance : Fact (0 < hillPeriod) := ⟨by unfold hillPeriod; positivity⟩

/-- The continuous circle representative of a second-order Sobolev vector. -/
private abbrev hillSobolevToLoop : HillSobolev 2 →L[ℂ] C(AddCircle hillPeriod, ℂ) :=
  toContinuousMap hillPeriod (by norm_num)

/-- The continuous circle representative of its first derivative. -/
private abbrev hillSobolevDerivativeToLoop : HillSobolev 2 →L[ℂ] C(AddCircle hillPeriod, ℂ) :=
  (toContinuousMap hillPeriod (s := 1) (by norm_num)).comp
    (derivative hillPeriod (s := 1) (t := 2) (by norm_num))

/-- The quotient map gives a periodic lift with the Hill period. -/
private theorem hillQuotientLoop_periodic (f : C(AddCircle hillPeriod, ℂ)) :
    Function.Periodic (fun x : ℝ => f x) hillPeriod := fun x =>
  congrArg f (AddCircle.coe_add_period hillPeriod x)

/-- Differentiation preserves the period of a periodic complex-valued function. -/
private theorem hillPeriodic_deriv_complex {u : ℝ → ℂ} (hu : Function.Periodic u hillPeriod) :
    Function.Periodic (deriv u) hillPeriod := fun x => by
  have h := congrArg (fun f => deriv f x)
    (show (fun x => u (x + hillPeriod)) = u from funext hu)
  rwa [deriv_comp_add_const] at h

/-- Embedding continuous circle data recovers their original L² class. -/
private theorem toLp_ofContinuousMap_hill (F : C(AddCircle hillPeriod, ℂ)) :
    toLpₗᵢ hillPeriod (ofContinuousMap hillPeriod F) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F := by
  refine fourierBasis.repr.injective (lp.ext (funext fun n => ?_))
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLpₗᵢ, coeff_ofContinuousMap,
    fourierCoeff_toLp]

/-- Multiplication by the Hill potential agrees with pointwise multiplication of continuous
representatives. -/
private theorem hillPotentialOperator_apply_inclusion (P : C(AddCircle hillPeriod, ℂ))
    (a : HillSobolev 2) : hillPotentialOperator P (hillSobolevL2Inclusion a) =
      ofContinuousMap hillPeriod (P * hillSobolevToLoop a) := by
  apply (toLpₗᵢ hillPeriod).injective
  rw [hillPotentialOperator, toLpₗᵢ_multiplicationOperator,
    toLpₗᵢ_inclusion_eq_toLp_toContinuousMap hillPeriod (by norm_num), toLp_ofContinuousMap_hill]
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (E := ℂ)
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ P)
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (hillSobolevToLoop a)),
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle P,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle (hillSobolevToLoop a),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
      (P * hillSobolevToLoop a)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- The expected second-derivative relation on Fourier coefficients gives `H²` membership. -/
private theorem exists_hillSobolev_of_fourier (F : C(AddCircle hillPeriod, ℂ))
    (g : HillSobolev 0) (hg : ∀ n : ℤ, g.coeff n = -(n : ℝ) ^ 2 • fourierCoeff F n) :
    ∃ a : HillSobolev 2, hillSobolevToLoop a = F ∧ hillSobolevSecondDerivative a = g := by
  let a := hillFreeInverse (M := 1) le_rfl (ofContinuousMap hillPeriod F - g)
  have hc (n : ℤ) : a.coeff n = fourierCoeff F n := by
    change (hillFreeInverse (M := 1) le_rfl _).coeff n = _
    rw [coeff_hillFreeInverse, coeff_sub, Pi.sub_apply, coeff_ofContinuousMap, hg]
    have he : fourierCoeff F n - (-(n : ℝ) ^ 2) • fourierCoeff F n =
        (1 + (n : ℝ) ^ 2) • fourierCoeff F n := by
      rw [add_smul, one_smul, neg_smul, sub_neg_eq_add]
    rw [he, smul_smul, inv_mul_cancel₀ (hillFreeMultiplier_pos (M := 1) le_rfl n).ne', one_smul]
  exact ⟨a, (toContinuousMap_eq_iff hillPeriod (by norm_num) a F).2 (fun n => (hc n).symm),
    CircleSobolev.ext (funext fun n => by rw [coeff_hillSobolevSecondDerivative, hc, hg])⟩

/-- The lifted first derivative differentiates the continuous Sobolev representative. -/
private theorem hasDerivAt_hillSobolev_toLoop (a : HillSobolev 2) (x : ℝ) :
    HasDerivAt (fun y : ℝ => hillSobolevToLoop a y) (hillSobolevDerivativeToLoop a x) x :=
  hasDerivAt_toContinuousMap hillPeriod (by norm_num : (1 : ℝ) / 2 < 1)
    (by norm_num) a x

/-- A continuous second derivative representative differentiates the first derivative pointwise.
-/
private theorem hasDerivAt_hillSobolev_derivativeToLoop (a : HillSobolev 2)
    (g : C(AddCircle hillPeriod, ℂ))
    (hg : hillSobolevSecondDerivative a = ofContinuousMap hillPeriod g) (x : ℝ) :
    HasDerivAt (fun y : ℝ => hillSobolevDerivativeToLoop a y) (g x) x :=
  hasDerivAt_toContinuousMap_of_derivative_eq hillPeriod
    (derivative hillPeriod (s := 1) (t := 2) (by norm_num) a) g hg x

/-- Evaluation of the potential loop recovers the real Hill potential. -/
private theorem hillPotentialLoop_coe {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (x : ℝ) :
    hillPotentialLoop hQ (x : AddCircle hillPeriod) = Q x := hillLoop_coe _ _ _

/-- The source loop evaluates to the right-hand side of the Hill equation. -/
private theorem hillSourceLoop_coe {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (lam : ℂ)
    (F : C(AddCircle hillPeriod, ℂ)) (x : ℝ) :
    ((-lam) • F - hillPotentialLoop hQ * F) (x : AddCircle hillPeriod) =
      -(lam + Q x) * F x := by
  change -lam * F x - hillPotentialLoop hQ x * F x = _
  rw [hillPotentialLoop_coe]
  ring

/-- A weak eigenfunction has a classical periodic representative. -/
private theorem isHillSolution_of_shiftedOperator_apply {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {lam : ℂ} (a : HillSobolev 2)
    (ha : hillShiftedOperator (hillPotentialLoop hQ) a =
      ((hillShift (hillPotentialLoop hQ) : ℂ) + lam) • hillSobolevL2Inclusion a) :
    IsHillSolution (fun x => (Q x : ℂ)) lam (fun x : ℝ => hillSobolevToLoop a x) := by
  let P := hillPotentialLoop hQ
  let F := hillSobolevToLoop a
  let G := (-lam) • F - P * F
  have hF : ofContinuousMap hillPeriod F = hillSobolevL2Inclusion a :=
    ofContinuousMap_toContinuousMap hillPeriod (by norm_num) a
  have hD : hillSobolevSecondDerivative a = ofContinuousMap hillPeriod G := by
    change (hillShift P : ℂ) • hillSobolevL2Inclusion a - hillSobolevSecondDerivative a -
      hillPotentialOperator P (hillSobolevL2Inclusion a) =
        ((hillShift P : ℂ) + lam) • hillSobolevL2Inclusion a at ha
    rw [hillPotentialOperator_apply_inclusion P a, ← hF, add_smul] at ha
    change (hillShift P : ℂ) • ofContinuousMap hillPeriod F - hillSobolevSecondDerivative a -
      ofContinuousMap hillPeriod (P * F) = _ at ha
    simp only [G, map_sub, neg_smul, map_neg, map_smul]
    calc
      _ = (hillShift P : ℂ) • ofContinuousMap hillPeriod F -
          ofContinuousMap hillPeriod (P * F) - ((hillShift P : ℂ) • ofContinuousMap hillPeriod F -
            hillSobolevSecondDerivative a - ofContinuousMap hillPeriod (P * F)) := by abel
      _ = _ := by rw [ha]; abel
  have hd (x : ℝ) := hasDerivAt_hillSobolev_toLoop a x
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  have hderiv : deriv (fun x : ℝ => F x) = fun x : ℝ => hillSobolevDerivativeToLoop a x :=
    funext fun x => (hd x).deriv
  change HasDerivAt (deriv fun x : ℝ => F x) _ x
  rw [hderiv]
  simpa only [G, P, hillSourceLoop_coe] using hasDerivAt_hillSobolev_derivativeToLoop a G hD x

/-- A classical `2π`-periodic solution lies in the domain of the shifted operator. -/
private theorem exists_hillSobolev_of_isHillSolution {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {lam : ℂ} {w : ℝ → ℂ}
    (hw : IsHillSolution (fun x => (Q x : ℂ)) lam w) (hp : Function.Periodic w hillPeriod) :
    ∃ a : HillSobolev 2, hillSobolevToLoop a = hillLoop hw.differentiable.continuous hp ∧
      hillShiftedOperator (hillPotentialLoop hQ) a =
        ((hillShift (hillPotentialLoop hQ) : ℂ) + lam) • hillSobolevL2Inclusion a := by
  let P := hillPotentialLoop hQ
  let F := hillLoop hw.differentiable.continuous hp
  let G := (-lam) • F - P * F
  let V := hillLoop (continuous_iff_continuousAt.2 fun x => (hw.hasDerivAt_deriv x).continuousAt)
    (hillPeriodic_deriv_complex hp)
  have hF (x : ℝ) : HasDerivAt (fun y : ℝ => F y) (V x) x := by
    simpa only [F, V, hillLoop_coe] using (hw.differentiable x).hasDerivAt
  have hV (x : ℝ) : HasDerivAt (fun y : ℝ => V y) (G x) x := by
    simpa only [G, P, F, V, hillSourceLoop_coe, hillLoop_coe] using hw.hasDerivAt_deriv x
  have hcoeff (n : ℤ) : (ofContinuousMap hillPeriod G).coeff n =
      -(n : ℝ) ^ 2 • fourierCoeff F n := by
    rw [coeff_ofContinuousMap, fourierCoeff_of_hasDerivAt hV G.continuous,
      fourierCoeff_of_hasDerivAt hF V.continuous, hillFrequency_eq]
    simp only [← Complex.coe_smul, smul_eq_mul]
    push_cast
    linear_combination (n : ℂ) ^ 2 * fourierCoeff F n * I_mul_I
  obtain ⟨a, ha, hg⟩ := exists_hillSobolev_of_fourier F (ofContinuousMap hillPeriod G) hcoeff
  have hFa : ofContinuousMap hillPeriod F = hillSobolevL2Inclusion a := by
    rw [← ha, ofContinuousMap_toContinuousMap]
  refine ⟨a, ha, ?_⟩
  change (hillShift P : ℂ) • hillSobolevL2Inclusion a - hillSobolevSecondDerivative a -
    hillPotentialOperator P (hillSobolevL2Inclusion a) =
      ((hillShift P : ℂ) + lam) • hillSobolevL2Inclusion a
  rw [hillPotentialOperator_apply_inclusion P a, ha, hg, ← hFa, add_smul]
  simp only [G, map_sub, neg_smul, map_neg, map_smul]
  abel

end DLMF.Mathieu
