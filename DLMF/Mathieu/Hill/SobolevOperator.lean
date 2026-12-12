/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Mathieu.Hill.Basic
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Sobolev.Circle.Multiplier
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The shifted Hill operator on the circle

On the circle of length `2π`, the operator `M - ∂²` is inverted coefficientwise between
`H²` and `H⁰`. Its inverse, followed by inclusion into `H⁰`, has norm at most `1/M`.
The reciprocal bound lets a Neumann series invert `M - ∂² - Q` for sufficiently large `M`.
-/

noncomputable section

open Complex MeasureTheory TauCeti CircleSobolev
open scoped Real InnerProductSpace ComplexConjugate

namespace DLMF.Mathieu

/-- The complex Sobolev space of order s on the circle. -/
private abbrev HillSobolev (s : ℝ) := CircleSobolev s ℂ

/-- The common period 2π for both signs of the Hill multiplier. -/
private abbrev hillPeriod : ℝ := 2 * π

local instance : Fact (0 < hillPeriod) := ⟨by unfold hillPeriod; positivity⟩

/-- Two successive circle derivatives mapping Sobolev order two to order zero. -/
private def hillSobolevSecondDerivative : HillSobolev 2 →L[ℂ] HillSobolev 0 :=
  (derivative hillPeriod (s := 0) (t := 1) (by norm_num)).comp
    (derivative hillPeriod (s := 1) (t := 2) (by norm_num))

/-- For period 2π the differentiation multiplier simplifies to i times the integer frequency. -/
private theorem hillFrequency_eq (n : ℤ) :
    (2 * (π : ℂ) * I * n / (hillPeriod : ℂ)) = I * n := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold hillPeriod
  push_cast
  field_simp

/-- The second derivative multiplies Fourier coefficients by minus the squared frequency. -/
private theorem coeff_hillSobolevSecondDerivative (a : HillSobolev 2) (n : ℤ) :
    (hillSobolevSecondDerivative a).coeff n = -(n : ℝ) ^ 2 • a.coeff n := by
  simp only [hillSobolevSecondDerivative, ContinuousLinearMap.comp_apply, coeff_derivative,
    hillFrequency_eq, ← Complex.coe_smul, smul_eq_mul]
  push_cast
  linear_combination (n : ℂ) ^ 2 * a.coeff n * I_mul_I

/-- The diagonal operator `M - ∂²` has multiplier `M + n²`. -/
private def hillFreeOperator (M : ℝ) : HillSobolev 2 →L[ℂ] HillSobolev 0 :=
  (M : ℂ) • inclusion (by norm_num) - hillSobolevSecondDerivative

/-- The free shifted Hill operator has symbol M+n². -/
private theorem coeff_hillFreeOperator (M : ℝ) (a : HillSobolev 2) (n : ℤ) :
    (hillFreeOperator M a).coeff n = (M + (n : ℝ) ^ 2) • a.coeff n := by
  simp only [hillFreeOperator, sub_apply, smul_apply,
    coeff_sub, Pi.sub_apply, coeff_smul, Pi.smul_apply, coeff_inclusion,
    coeff_hillSobolevSecondDerivative, ← Complex.coe_smul, smul_eq_mul]
  push_cast
  ring

/-- The Fourier multiplier dividing by the shifted free symbol. -/
private def hillFreeInverseCoeff (M : ℝ) (a : HillSobolev 0) (n : ℤ) : ℂ :=
  (M + (n : ℝ) ^ 2)⁻¹ • a.coeff n

/-- A positive shift makes every free Fourier multiplier positive. -/
private theorem hillFreeMultiplier_pos {M : ℝ} (hM : 1 ≤ M) (n : ℤ) :
    0 < M + (n : ℝ) ^ 2 := by positivity

/-- The inverse symbol controls the order-two weighted coefficient by twice the order-zero one. -/
private theorem hillFreeInverse_weighted_bound {M : ℝ} (hM : 1 ≤ M)
    (a : HillSobolev 0) (n : ℤ) :
    weight 2 n * ‖hillFreeInverseCoeff M a n‖ ≤ 2 * (weight 0 n * ‖a.coeff n‖) := by
  have hp := hillFreeMultiplier_pos hM n
  rw [hillFreeInverseCoeff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    ← mul_assoc, weight_zero_left, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_inv_le_iff₀ hp, weight_def, Real.rpow_two]
  nlinarith [sq_nonneg (|(n : ℝ)| - 1), sq_abs (n : ℝ)]

/-- The inverse Fourier coefficients satisfy the order-two Sobolev summability condition. -/
private theorem hillFreeInverse_mem {M : ℝ} (hM : 1 ≤ M) (a : HillSobolev 0) :
    Memℓp (fun n => weight 2 n • hillFreeInverseCoeff M a n) 2 := by
  rw [memℓp_weight_smul_iff]
  refine ((hasSum_sq_weight_mul_norm_coeff a).summable.mul_left 4).of_nonneg_of_le
    (fun n => sq_nonneg _) fun n => ?_
  calc
    _ ≤ (2 * (weight 0 n * ‖a.coeff n‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity [weight_nonneg 2 n])
        (hillFreeInverse_weighted_bound hM a n) 2
    _ = _ := by ring

/-- The inverse multiplier as an order-two Sobolev element. -/
private def hillFreeInverseFun {M : ℝ} (hM : 1 ≤ M) (a : HillSobolev 0) : HillSobolev 2 :=
  ⟨hillFreeInverseCoeff M a, hillFreeInverse_mem hM a⟩

/-- The bounded inverse of the shifted free Hill operator. -/
private def hillFreeInverse {M : ℝ} (hM : 1 ≤ M) : HillSobolev 0 →L[ℂ] HillSobolev 2 :=
  LinearMap.mkContinuous
    { toFun := hillFreeInverseFun hM
      map_add' := fun a b => CircleSobolev.ext (funext fun n => by
        change (M + (n : ℝ) ^ 2)⁻¹ • (a.coeff n + b.coeff n) = _
        exact smul_add _ _ _)
      map_smul' := fun c a => CircleSobolev.ext (funext fun n => by
        change (M + (n : ℝ) ^ 2)⁻¹ • (c • a.coeff n) = _
        exact smul_comm _ _ _) }
    2 fun a => norm_le_of_forall_le (hillFreeInverse_weighted_bound hM a)

/-- The inverse multiplies each coefficient by the reciprocal free symbol. -/
private theorem coeff_hillFreeInverse {M : ℝ} (hM : 1 ≤ M) (a : HillSobolev 0) (n : ℤ) :
    (hillFreeInverse hM a).coeff n = (M + (n : ℝ) ^ 2)⁻¹ • a.coeff n := rfl

/-- The free operator cancels its inverse on order-zero inputs. -/
private theorem hillFreeOperator_inverse {M : ℝ} (hM : 1 ≤ M) (a : HillSobolev 0) :
    hillFreeOperator M (hillFreeInverse hM a) = a := by
  apply CircleSobolev.ext
  funext n
  rw [coeff_hillFreeOperator, coeff_hillFreeInverse, smul_smul,
    mul_inv_cancel₀ (hillFreeMultiplier_pos hM n).ne', one_smul]

/-- The inverse cancels the free operator on order-two inputs. -/
private theorem hillFreeInverse_operator {M : ℝ} (hM : 1 ≤ M) (a : HillSobolev 2) :
    hillFreeInverse hM (hillFreeOperator M a) = a := by
  apply CircleSobolev.ext
  funext n
  rw [coeff_hillFreeInverse, coeff_hillFreeOperator, smul_smul,
    inv_mul_cancel₀ (hillFreeMultiplier_pos hM n).ne', one_smul]

/-- The included free inverse has operator norm at most the reciprocal shift. -/
private theorem hillFreeInverse_inclusion_norm {M : ℝ} (hM : 1 ≤ M) :
    ‖(inclusion (s := 2) (t := 0) (by norm_num)).comp (hillFreeInverse hM)‖ ≤ M⁻¹ := by
  have hM0 : 0 < M := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hM0.le) fun a => ?_
  apply norm_le_of_forall_le
  intro n
  simp only [ContinuousLinearMap.comp_apply, coeff_inclusion, coeff_hillFreeInverse,
    weight_zero_left, one_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hillFreeMultiplier_pos hM n).le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hM0 (le_add_of_nonneg_right (sq_nonneg _)))
    (norm_nonneg _)

/-- A continuous periodic function, viewed on the quotient circle. -/
private def hillLoop {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f hillPeriod) : C(AddCircle hillPeriod, ℂ) :=
  ⟨hp.lift, continuous_coinduced_dom.2 hf⟩

/-- The periodic lift evaluates at a real representative as the original function. -/
@[simp]
private theorem hillLoop_coe {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f hillPeriod)
    (x : ℝ) : hillLoop hf hp (x : AddCircle hillPeriod) = f x := hp.lift_coe x

/-- The Hill potential descended to the circle of length 2π. -/
private def hillPotentialLoop {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) : C(AddCircle hillPeriod, ℂ) :=
  hillLoop hQ.continuous (fun x => by
    rw [show x + hillPeriod = x + π + π by unfold hillPeriod; ring]
    exact (hQ.periodic (x + π)).trans (hQ.periodic x))

/-- The lifted Hill potential is fixed by complex conjugation. -/
private theorem hillPotentialLoop_real {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (x : AddCircle hillPeriod) :
    conj (hillPotentialLoop hQ x) = hillPotentialLoop hQ x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have he : hillPotentialLoop hQ (y : AddCircle hillPeriod) = (Q y : ℂ) :=
    hillLoop_coe _ _ _
  rw [he, conj_ofReal]

/-- Multiplication by the lifted potential on the order-zero Sobolev space. -/
private def hillPotentialOperator (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 0 →L[ℂ] HillSobolev 0 :=
  multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ P)

/-- The inclusion from Sobolev order two into order zero. -/
private abbrev hillSobolevL2Inclusion : HillSobolev 2 →L[ℂ] HillSobolev 0 :=
  inclusion (by norm_num)

/-- A spectral shift exceeding the potential operator norm by one. -/
private def hillShift (P : C(AddCircle hillPeriod, ℂ)) : ℝ := ‖hillPotentialOperator P‖ + 1

/-- The chosen spectral shift is at least one. -/
private theorem one_le_hillShift (P : C(AddCircle hillPeriod, ℂ)) : 1 ≤ hillShift P := by
  unfold hillShift
  linarith [norm_nonneg (hillPotentialOperator P)]

/-- The shifted free operator minus multiplication by the Hill potential. -/
private def hillShiftedOperator (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 2 →L[ℂ] HillSobolev 0 :=
  hillFreeOperator (hillShift P) - (hillPotentialOperator P).comp hillSobolevL2Inclusion

/-- The potential composed with the free inverse and Sobolev inclusion. -/
private def hillNeumannPerturbation (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 0 →L[ℂ] HillSobolev 0 :=
  (hillPotentialOperator P).comp
    (hillSobolevL2Inclusion.comp (hillFreeInverse (one_le_hillShift P)))

/-- Subtracting the strict Neumann perturbation from the identity gives an invertible operator. -/
private theorem hillNeumann_isUnit (P : C(AddCircle hillPeriod, ℂ)) :
    IsUnit (1 - hillNeumannPerturbation P) := by
  apply isUnit_one_sub_of_norm_lt_one
  calc
    ‖hillNeumannPerturbation P‖ ≤ ‖hillPotentialOperator P‖ * (hillShift P)⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hillFreeInverse_inclusion_norm (one_le_hillShift P))
          (norm_nonneg _))
    _ < 1 := by
      rw [mul_inv_lt_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_hillShift P)), one_mul, hillShift]
      linarith

/-- The continuous linear equivalence arising from the Neumann inverse criterion. -/
private def hillNeumannEquiv (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 0 ≃L[ℂ] HillSobolev 0 :=
  ContinuousLinearEquiv.ofUnit (hillNeumann_isUnit P).unit

/-- The Neumann equivalence subtracts the perturbation from its input. -/
private theorem hillNeumannEquiv_apply (P : C(AddCircle hillPeriod, ℂ)) (a : HillSobolev 0) :
    hillNeumannEquiv P a = a - hillNeumannPerturbation P a := by
  change (↑(hillNeumann_isUnit P).unit : HillSobolev 0 →L[ℂ] HillSobolev 0) a = _
  rw [IsUnit.unit_spec]
  rfl

/-- Composing the shifted Hill operator with the free inverse gives the Neumann equivalence. -/
private theorem hillShiftedOperator_freeInverse (P : C(AddCircle hillPeriod, ℂ))
    (a : HillSobolev 0) :
    hillShiftedOperator P (hillFreeInverse (one_le_hillShift P) a) = hillNeumannEquiv P a := by
  simp only [hillShiftedOperator, hillNeumannEquiv_apply, hillNeumannPerturbation,
    sub_apply, ContinuousLinearMap.comp_apply, hillFreeOperator_inverse]

/-- The resolvent maps the square-integrable space into the second-order Sobolev space. -/
private def hillResolvent (P : C(AddCircle hillPeriod, ℂ)) : HillSobolev 0 →L[ℂ] HillSobolev 2 :=
  (hillFreeInverse (one_le_hillShift P)).comp (hillNeumannEquiv P).symm.toContinuousLinearMap

/-- The shifted Hill operator cancels the resolvent on order-zero data. -/
private theorem hillShiftedOperator_resolvent (P : C(AddCircle hillPeriod, ℂ)) (a : HillSobolev 0) :
    hillShiftedOperator P (hillResolvent P a) = a := by
  change hillShiftedOperator P (hillFreeInverse (one_le_hillShift P)
    ((hillNeumannEquiv P).symm a)) = a
  rw [hillShiftedOperator_freeInverse, ContinuousLinearEquiv.apply_symm_apply]

/-- The resolvent cancels the shifted Hill operator on order-two data. -/
private theorem hillResolvent_shiftedOperator (P : C(AddCircle hillPeriod, ℂ)) (a : HillSobolev 2) :
    hillResolvent P (hillShiftedOperator P a) = a := by
  nth_rw 1 [← hillFreeInverse_operator (one_le_hillShift P) a]
  change hillFreeInverse (one_le_hillShift P)
    ((hillNeumannEquiv P).symm (hillShiftedOperator P (hillFreeInverse (one_le_hillShift P)
      (hillFreeOperator (hillShift P) a)))) = a
  rw [hillShiftedOperator_freeInverse, ContinuousLinearEquiv.symm_apply_apply,
    hillFreeInverse_operator]

/-- Multiplication by the real potential is symmetric. -/
private theorem hillPotentialOperator_symmetric {P : C(AddCircle hillPeriod, ℂ)}
    (hP : ∀ x, conj (P x) = P x) :
    ((hillPotentialOperator P : HillSobolev 0 →L[ℂ] HillSobolev 0) :
      HillSobolev 0 →ₗ[ℂ] HillSobolev 0).IsSymmetric := by
  let p := ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ P
  have hp : star p = p := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star p, ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ)
      AddCircle.haarAddCircle P] with x hx hPx
    rw [hx, Pi.star_apply, hPx]
    exact hP x
  have hself : IsSelfAdjoint (Lp.multiplicationOperator (E := ℂ) p) := by
    change (Lp.multiplicationOperator (E := ℂ) p).adjoint = _
    rw [Lp.adjoint_multiplicationOperator, hp]
  intro x y
  change ⟪hillPotentialOperator P x, y⟫_ℂ = ⟪x, hillPotentialOperator P y⟫_ℂ
  rw [← (toLpₗᵢ hillPeriod).inner_map_map, ← (toLpₗᵢ hillPeriod).inner_map_map,
    hillPotentialOperator, toLpₗᵢ_multiplicationOperator, toLpₗᵢ_multiplicationOperator]
  exact hself.isSymmetric.apply_clm _ _

/-- The free shifted operator is symmetric under the order-zero pairing. -/
private theorem inner_hillFreeOperator_inclusion (M : ℝ) (a b : HillSobolev 2) :
    ⟪hillFreeOperator M a, hillSobolevL2Inclusion b⟫_ℂ =
      ⟪hillSobolevL2Inclusion a, hillFreeOperator M b⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  congr 1
  funext n
  simp only [coeff_hillFreeOperator, coeff_inclusion, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

/-- The shifted Hill operator is symmetric on the order-two domain. -/
private theorem inner_hillShiftedOperator_inclusion {P : C(AddCircle hillPeriod, ℂ)}
    (hP : ∀ x, conj (P x) = P x) (a b : HillSobolev 2) :
    ⟪hillShiftedOperator P a, hillSobolevL2Inclusion b⟫_ℂ =
      ⟪hillSobolevL2Inclusion a, hillShiftedOperator P b⟫_ℂ := by
  simp only [hillShiftedOperator, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
    inner_sub_right, inner_hillFreeOperator_inclusion,
    (hillPotentialOperator_symmetric hP).apply_clm]

/-- The shifted inverse considered as a bounded operator on `H⁰`. -/
private def hillCompactInverse (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 0 →L[ℂ] HillSobolev 0 :=
  hillSobolevL2Inclusion.comp (hillResolvent P)

/-- The included resolvent is compact by Sobolev inclusion. -/
private theorem hillCompactInverse_isCompact (P : C(AddCircle hillPeriod, ℂ)) :
    IsCompactOperator (hillCompactInverse P) :=
  (isCompactOperator_inclusion (show (0 : ℝ) < 2 by norm_num)).comp_clm (hillResolvent P)

/-- The inverse identity makes the included resolvent injective. -/
private theorem injective_hillCompactInverse (P : C(AddCircle hillPeriod, ℂ)) :
    Function.Injective (hillCompactInverse P) := by
  intro a b h
  have h' : hillResolvent P a = hillResolvent P b :=
    inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num) h
  calc
    a = hillShiftedOperator P (hillResolvent P a) := (hillShiftedOperator_resolvent P a).symm
    _ = hillShiftedOperator P (hillResolvent P b) := congrArg _ h'
    _ = b := hillShiftedOperator_resolvent P b

/-- The included resolvent is symmetric on the order-zero space. -/
private theorem hillCompactInverse_symmetric {P : C(AddCircle hillPeriod, ℂ)}
    (hP : ∀ x, conj (P x) = P x) :
    ((hillCompactInverse P : HillSobolev 0 →L[ℂ] HillSobolev 0) :
      HillSobolev 0 →ₗ[ℂ] HillSobolev 0).IsSymmetric := by
  intro a b
  exact ((inner_hillShiftedOperator_inclusion hP (hillResolvent P a) (hillResolvent P b)).trans
    (congrArg (fun x => ⟪hillCompactInverse P a, x⟫_ℂ)
      (hillShiftedOperator_resolvent P b))).symm.trans
    (congrArg (fun x => ⟪x, hillCompactInverse P b⟫_ℂ)
      (hillShiftedOperator_resolvent P a))

end DLMF.Mathieu
