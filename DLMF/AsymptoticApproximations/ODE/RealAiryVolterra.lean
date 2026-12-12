/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopes
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel
import DLMF.Airy.Basic.Properties
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import DLMFMathlib.Analysis.ODE.WeightedVolterra.SelfForcing
import DLMFMathlib.Analysis.ODE.WeightedVolterra.Existence
import DLMFMathlib.Analysis.ODE.WeightedVolterra.Iteration

/-!
# Real Airy Green kernels and endpoint-normalized perturbations

The Ai–Bi Green determinant and its first derivative obey the weighted Cauchy–Schwarz bounds
of Olver, *Asymptotics and Special Functions*, Chapter 11, §3. A positive source factor and
a cubic coordinate normalize the kernel for the weighted Volterra theorem. Both factors
cancel in the ordinary Airy equation. The Ai solution uses the reflected parameter.
-/

public noncomputable section

open DLMF.Airy Filter Set MeasureTheory ODE.WeightedVolterra
open scoped Real Topology

namespace DLMF.AsymptoticApproximations.Real.AiryGreen

/-- The oriented real argument of a scaled Airy pair. -/
private def argument (forward : Bool) (scale x : ℝ) : ℝ :=
  if forward then scale * x else -scale * x

/-- The Ai–Bi pair ordered so its Wronskian is positive in the parameter direction. -/
private def pair (forward : Bool) (scale x : ℝ) : ℝ × ℝ :=
  let z := argument forward scale x
  if forward then (Airy.Real.airyAi z, Airy.Real.airyBi z)
  else (Airy.Real.airyBi z, Airy.Real.airyAi z)

/-- The derivatives of the oriented scaled pair with respect to the real parameter. -/
private def pairDeriv (forward : Bool) (scale x : ℝ) : ℝ × ℝ :=
  let z := argument forward scale x
  if forward then (scale * Airy.Real.airyAiDeriv z, scale * Airy.Real.airyBiDeriv z)
  else (-scale * Airy.Real.airyBiDeriv z, -scale * Airy.Real.airyAiDeriv z)

/-- The Airy exponential weight in the chosen increasing parameter direction. -/
private def weight (forward : Bool) (scale x : ℝ) : ℝ :=
  let e := AiryEnvelope.weight (argument forward scale x)
  if forward then e else e⁻¹

/-- The unperturbed Airy equation coefficient in the real parameter. -/
private def coefficient (forward : Bool) (scale x : ℝ) : ℝ :=
  scale ^ 2 * argument forward scale x

/-- The oriented and scaled Airy argument is continuous. -/
private theorem continuous_argument (forward : Bool) (scale : ℝ) :
    Continuous (argument forward scale) := by
  cases forward
  · exact continuous_const.mul continuous_id
  · exact continuous_const.mul continuous_id

/-- The oriented Airy weight is strictly positive. -/
private theorem weight_pos (forward : Bool) (scale x : ℝ) : 0 < weight forward scale x := by
  have h : 0 < AiryEnvelope.weight (argument forward scale x) :=
    zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _)
  unfold weight
  split
  · exact h
  · exact inv_pos.mpr h

/-- The oriented Airy weight varies continuously. -/
private theorem continuous_weight (forward : Bool) (scale : ℝ) :
    Continuous (weight forward scale) := by
  have h := AiryEnvelope.weight_properties.1.comp (continuous_argument forward scale)
  have hpos (x : ℝ) : 0 < AiryEnvelope.weight (argument forward scale x) :=
    zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _)
  cases forward
  · exact h.inv₀ (fun x => (hpos x).ne')
  · exact h

/-- For positive scale the oriented Airy weight is nondecreasing. -/
private theorem monotone_weight (forward : Bool) {scale : ℝ} (hscale : 0 < scale) :
    Monotone (weight forward scale) := by
  have hmono := AiryEnvelope.weight_properties.2.1
  intro x y hxy
  cases forward
  · change (AiryEnvelope.weight (-scale * x))⁻¹ ≤ (AiryEnvelope.weight (-scale * y))⁻¹
    apply inv_le_inv₀ (zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _))
      (zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _)) |>.2
    exact hmono (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hscale.le))
  · exact hmono (mul_le_mul_of_nonneg_left hxy hscale.le)

/-- The scaled Airy pair differentiates componentwise to its derivative pair. -/
private theorem hasDerivAt_pair (forward : Bool) (scale x : ℝ) :
    HasDerivAt (fun t => (pair forward scale t).1) (pairDeriv forward scale x).1 x ∧
      HasDerivAt (fun t => (pair forward scale t).2) (pairDeriv forward scale x).2 x := by
  cases forward
  · have h := (hasDerivAt_id x).const_mul (-scale)
    exact ⟨((Airy.Real.hasDerivAt_airyBi (-scale * x)).comp x h).congr_deriv
      (by simp [pairDeriv, argument]; ring),
      ((Airy.Real.hasDerivAt_airyAi (-scale * x)).comp x h).congr_deriv
        (by simp [pairDeriv, argument]; ring)⟩
  · have h := (hasDerivAt_id x).const_mul scale
    exact ⟨((Airy.Real.hasDerivAt_airyAi (scale * x)).comp x h).congr_deriv
      (by simp [pairDeriv, argument]; ring),
      ((Airy.Real.hasDerivAt_airyBi (scale * x)).comp x h).congr_deriv
        (by simp [pairDeriv, argument]; ring)⟩

/-- Both components of the scaled pair satisfy the unperturbed second-order equation. -/
private theorem hasDerivAt_pairDeriv (forward : Bool) (scale x : ℝ) :
    HasDerivAt (fun t => (pairDeriv forward scale t).1)
      (coefficient forward scale x * (pair forward scale x).1) x ∧
    HasDerivAt (fun t => (pairDeriv forward scale t).2)
      (coefficient forward scale x * (pair forward scale x).2) x := by
  cases forward
  · have h := (hasDerivAt_id x).const_mul (-scale)
    constructor
    · apply (((Airy.Real.hasDerivAt_airyBiDeriv (-scale * x)).comp x h).const_mul
        (-scale)).congr_deriv
      simp [coefficient, pair, argument]; ring
    · apply (((Airy.Real.hasDerivAt_airyAiDeriv (-scale * x)).comp x h).const_mul
        (-scale)).congr_deriv
      simp [coefficient, pair, argument]; ring
  · have h := (hasDerivAt_id x).const_mul scale
    constructor
    · apply (((Airy.Real.hasDerivAt_airyAiDeriv (scale * x)).comp x h).const_mul
        scale).congr_deriv
      simp [coefficient, pair, argument]; ring
    · apply (((Airy.Real.hasDerivAt_airyBiDeriv (scale * x)).comp x h).const_mul
        scale).congr_deriv
      simp [coefficient, pair, argument]; ring

/-- The Wronskian of the oriented solution pair is the scale divided by `π`. -/
private theorem wronskian_pair (forward : Bool) (scale x : ℝ) :
    (pair forward scale x).1 * (pairDeriv forward scale x).2 -
      (pairDeriv forward scale x).1 * (pair forward scale x).2 = scale / π := by
  have h := Airy.wronskian_airyReal (argument forward scale x)
  cases forward <;> simp [pair, pairDeriv] <;> linear_combination scale * h

/-- The weighted sum of squares of the solution pair equals the squared Airy modulus. -/
private theorem pair_weight_sq (forward : Bool) (scale x : ℝ) :
    (weight forward scale x * (pair forward scale x).1) ^ 2 +
      ((pair forward scale x).2 / weight forward scale x) ^ 2 =
        AiryEnvelope.modulus (argument forward scale x) ^ 2 := by
  rw [AiryEnvelope.modulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  cases forward
  · dsimp [weight, pair]
    rw [div_inv_eq_mul, ← div_eq_inv_mul]
    ring
  · rfl

/-- The weighted derivative squares sum to the squared scale times the squared derivative modulus.
-/
private theorem pairDeriv_weight_sq (forward : Bool) (scale x : ℝ) :
    (weight forward scale x * (pairDeriv forward scale x).1) ^ 2 +
      ((pairDeriv forward scale x).2 / weight forward scale x) ^ 2 =
        scale ^ 2 * AiryEnvelope.derivativeModulus (argument forward scale x) ^ 2 := by
  rw [AiryEnvelope.derivativeModulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  cases forward
  · dsimp [weight, pairDeriv]
    rw [div_inv_eq_mul]
    simp only [div_eq_mul_inv]
    ring
  · dsimp [weight, pairDeriv]
    simp only [div_eq_mul_inv]
    ring

/-- The weighted Cauchy–Schwarz bound for the Green determinant of the oriented Airy pair. -/
private theorem abs_greenDeterminant_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {s t a b m : ℝ} (hst : s ≤ t) (hm : 0 ≤ m)
    (hM : (weight forward scale t * a) ^ 2 + (b / weight forward scale t) ^ 2 = m ^ 2) :
    |b * (pair forward scale s).1 - a * (pair forward scale s).2| ≤
      (m * weight forward scale t) * (AiryEnvelope.modulus (argument forward scale s) /
        weight forward scale s) := by
  let E := weight forward scale t
  let e := weight forward scale s
  let p := (pair forward scale s).1
  let q := (pair forward scale s).2
  let L := AiryEnvelope.modulus (argument forward scale s)
  have hE : 0 < E := weight_pos forward scale t
  have he : 0 < e := weight_pos forward scale s
  have hL : 0 ≤ L := (AiryEnvelope.modulus_properties.2.2 _).1.le
  have hratio : (e / E) ^ 2 ≤ 1 := by
    have H := (div_le_one hE).2 (monotone_weight forward hscale hst)
    exact pow_le_one₀ (div_nonneg he.le hE.le) H
  have hnorm : (e * p) ^ 2 + (q / e) ^ 2 = L ^ 2 := pair_weight_sq forward scale s
  let A := E * a
  let B := b / E
  let C := e * p
  let D := q / e
  let R := (e / E) ^ 2
  have hDR : (D * R) ^ 2 ≤ D ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) hratio)
  have hsquare : (B * C - A * (D * R)) ^ 2 ≤ (m * L) ^ 2 := calc
    _ ≤ (B ^ 2 + A ^ 2) * (C ^ 2 + (D * R) ^ 2) := by
      rw [sq_add_sq_mul_sq_add_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (B ^ 2 + A ^ 2) * (C ^ 2 + D ^ 2) := by gcongr
    _ = _ := by
      rw [add_comm (B ^ 2), show A ^ 2 + B ^ 2 = m ^ 2 from hM,
        show C ^ 2 + D ^ 2 = L ^ 2 from hnorm, mul_pow]
  change |b * p - a * q| ≤ m * E * (L / e)
  rw [show b * p - a * q = (E / e) * (B * C - A * (D * R)) by
    dsimp only [A, B, C, D, R]
    field_simp [hE.ne', he.ne'], abs_mul, abs_of_pos (div_pos hE he)]
  exact (mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq hsquare (mul_nonneg hm hL))
    (div_nonneg hE.le he.le)).trans_eq (by ring)

/-- A cubic reparametrization whose derivative compensates the growth of the derivative
modulus in the Volterra input bound. -/
private def coordinate (scale x : ℝ) : ℝ := x + scale ^ 2 * x ^ 3 / 3

/-- The positive speed of the real cubic reparametrization. -/
private def speed (scale x : ℝ) : ℝ := 1 + (scale * x) ^ 2

/-- The derivative of the positive cubic speed. -/
private def speedDeriv (scale x : ℝ) : ℝ := 2 * scale ^ 2 * x

/-- The coordinate speed is strictly positive at positive scale. -/
private theorem speed_pos (scale x : ℝ) : 0 < speed scale x := by unfold speed; positivity

/-- The derivative of the transformed coordinate is its speed. -/
private theorem hasDerivAt_coordinate (scale x : ℝ) :
    HasDerivAt (coordinate scale) (speed scale x) x := by
  have h := (hasDerivAt_id x).add ((((hasDerivAt_id x).pow 3).const_mul (scale ^ 2)).div_const 3)
  exact h.congr_deriv (by simp [speed]; ring)

/-- The speed differentiates to the prescribed speed derivative. -/
private theorem hasDerivAt_speed (scale x : ℝ) :
    HasDerivAt (speed scale) (speedDeriv scale x) x := by
  have h := (((hasDerivAt_id x).const_mul scale).pow 2).const_add 1
  exact h.congr_deriv (by simp [speedDeriv]; ring)

/-- The scaled Airy Green kernel multiplied by the chosen control weight at its source. -/
private def kernelValue (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) : ℝ :=
  π / scale * factor (argument forward scale s) *
    ((pair forward scale t).2 * (pair forward scale s).1 -
      (pair forward scale t).1 * (pair forward scale s).2)

/-- The real-parameter derivative of the weighted Airy Green kernel. -/
private def kernelDeriv (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) : ℝ :=
  π / scale * factor (argument forward scale s) *
    ((pairDeriv forward scale t).2 * (pair forward scale s).1 -
      (pairDeriv forward scale t).1 * (pair forward scale s).2)

/-- The first coordinate derivative jet, divided by the positive path speed. -/
private def kernelFirst (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) : ℝ :=
  kernelDeriv forward scale factor t s / speed scale t

/-- The second coordinate derivative of the weighted Airy Green kernel. -/
private def kernelSecond (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (coefficient forward scale t * kernelValue forward scale factor t s -
    speedDeriv scale t * kernelFirst forward scale factor t s) / speed scale t ^ 2

/-- Differentiation in the first variable gives the Green kernel derivative. -/
private theorem hasDerivAt_kernelValue (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) :
    HasDerivAt (fun x => kernelValue forward scale factor x s)
      (kernelDeriv forward scale factor t s) t := by
  have h := hasDerivAt_pair forward scale t
  exact ((h.2.mul_const _).sub (h.1.mul_const _)).const_mul _

/-- The second Green kernel derivative is the equation coefficient times the kernel. -/
private theorem hasDerivAt_kernelDeriv (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) :
    HasDerivAt (fun x => kernelDeriv forward scale factor x s)
      (coefficient forward scale t * kernelValue forward scale factor t s) t := by
  have h := hasDerivAt_pairDeriv forward scale t
  apply (((h.2.mul_const _).sub (h.1.mul_const _)).const_mul _).congr_deriv
  unfold kernelValue
  ring

/-- Differentiating the first normalized kernel gives the second times the coordinate speed. -/
private theorem hasDerivAt_kernelFirst (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t s : ℝ) :
    HasDerivAt (fun x => kernelFirst forward scale factor x s)
      (speed scale t * kernelSecond forward scale factor t s) t := by
  have hp := speed_pos scale t
  apply ((hasDerivAt_kernelDeriv forward scale factor t s).div (hasDerivAt_speed scale t)
    hp.ne').congr_deriv
  unfold kernelSecond kernelFirst
  field_simp [hp.ne']

/-- The Green kernel vanishes on the diagonal. -/
private theorem kernelValue_diagonal (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (t : ℝ) :
    kernelValue forward scale factor t t = 0 := by
  unfold kernelValue
  rw [mul_comm (pair forward scale t).2, sub_self, mul_zero]

/-- For positive scale the diagonal derivative equals the input factor at the scaled argument. -/
private theorem kernelDeriv_diagonal (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    (factor : ℝ → ℝ) (t : ℝ) :
    kernelDeriv forward scale factor t t = factor (argument forward scale t) := by
  unfold kernelDeriv
  have hd : (pairDeriv forward scale t).2 * (pair forward scale t).1 -
      (pairDeriv forward scale t).1 * (pair forward scale t).2 = scale / π := by
    rw [mul_comm (pairDeriv forward scale t).2, wronskian_pair]
  rw [hd]
  field_simp [hscale.ne', Real.pi_ne_zero]

/-- The modulation of the oriented pair. -/
private abbrev modulus (forward : Bool) (scale x : ℝ) : ℝ :=
  AiryEnvelope.modulus (argument forward scale x)

/-- The derivative modulation of the oriented pair. -/
private abbrev derivativeModulus (forward : Bool) (scale x : ℝ) : ℝ :=
  AiryEnvelope.derivativeModulus (argument forward scale x)

/-- The value weight of the Airy Green kernel. -/
private def valueWeight (forward : Bool) (scale t : ℝ) : ℝ :=
  modulus forward scale t * weight forward scale t

/-- The normalized derivative weight of the Airy Green kernel. -/
private def firstWeight (forward : Bool) (scale t : ℝ) : ℝ :=
  scale * derivativeModulus forward scale t * weight forward scale t / speed scale t

/-- The positive upper bound for the second coordinate derivative. -/
private def secondWeight (forward : Bool) (scale t : ℝ) : ℝ :=
  (|coefficient forward scale t| * valueWeight forward scale t +
    |speedDeriv scale t| * firstWeight forward scale t + 1) / speed scale t ^ 2

/-- The source weight shared by the value and derivative bounds for the Airy Green kernel. -/
private def inputWeight (forward : Bool) (scale : ℝ) (factor : ℝ → ℝ) (s : ℝ) : ℝ :=
  π / scale * factor (argument forward scale s) * (modulus forward scale s / weight forward scale s)

/-- The weight for the kernel value is strictly positive at positive scale. -/
private theorem valueWeight_pos (forward : Bool) (scale t : ℝ) : 0 < valueWeight forward scale t :=
  mul_pos (AiryEnvelope.modulus_properties.2.2 _).1 (weight_pos forward scale t)

/-- The first derivative weight is strictly positive at positive scale. -/
private theorem firstWeight_pos (forward : Bool) {scale : ℝ} (hscale : 0 < scale) (t : ℝ) :
    0 < firstWeight forward scale t :=
  div_pos (mul_pos (mul_pos hscale (AiryEnvelope.modulus_properties.2.2 _).2)
    (weight_pos forward scale t)) (speed_pos scale t)

/-- The second derivative weight is strictly positive at positive scale. -/
private theorem secondWeight_pos (forward : Bool) {scale : ℝ} (hscale : 0 < scale) (t : ℝ) :
    0 < secondWeight forward scale t := by
  have h₀ := mul_nonneg (abs_nonneg (coefficient forward scale t))
    (valueWeight_pos forward scale t).le
  have h₁ := mul_nonneg (abs_nonneg (speedDeriv scale t)) (firstWeight_pos forward hscale t).le
  exact div_pos (add_pos_of_nonneg_of_pos (add_nonneg h₀ h₁) zero_lt_one)
    (sq_pos_of_pos (speed_pos scale t))

/-- Positive scale and factor give a positive input weight. -/
private theorem inputWeight_pos (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ t, 0 < f t) (s : ℝ) : 0 < inputWeight forward scale f s :=
  mul_pos (mul_pos (div_pos Real.pi_pos hscale) (hf _))
    (div_pos (AiryEnvelope.modulus_properties.2.2 _).1 (weight_pos forward scale s))

/-- The product of output and input weights bounds the absolute Green kernel. -/
private theorem abs_kernelValue_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) {t s : ℝ} (hst : s ≤ t) :
    |kernelValue forward scale f t s| ≤
      valueWeight forward scale t * inputWeight forward scale f s := by
  have h := abs_greenDeterminant_le forward hscale hst
    (AiryEnvelope.modulus_properties.2.2 _).1.le (pair_weight_sq forward scale t)
  have hp := mul_pos (div_pos Real.pi_pos hscale) (hf (argument forward scale s))
  unfold kernelValue valueWeight inputWeight
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)

/-- The first derivative weight times the input weight bounds the normalized first kernel. -/
private theorem abs_kernelFirst_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) {t s : ℝ} (hst : s ≤ t) :
    |kernelFirst forward scale f t s| ≤
      firstWeight forward scale t * inputWeight forward scale f s := by
  have hN : 0 < derivativeModulus forward scale t := (AiryEnvelope.modulus_properties.2.2 _).2
  have hsq := pairDeriv_weight_sq forward scale t
  rw [← mul_pow] at hsq
  have h := abs_greenDeterminant_le forward hscale hst (mul_pos hscale hN).le hsq
  have hp := mul_pos (div_pos Real.pi_pos hscale) (hf (argument forward scale s))
  unfold kernelFirst kernelDeriv firstWeight inputWeight
  rw [abs_div, abs_of_pos (speed_pos scale t), abs_mul, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le)
    (speed_pos scale t).le).trans_eq (by ring)

/-- The second derivative weight times the input weight bounds the normalized second kernel. -/
private theorem abs_kernelSecond_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) {t s : ℝ} (hst : s ≤ t) :
    |kernelSecond forward scale f t s| ≤
      secondWeight forward scale t * inputWeight forward scale f s := by
  have h0 := abs_kernelValue_le forward hscale hf hst
  have h1 := abs_kernelFirst_le forward hscale hf hst
  have hi := (inputWeight_pos forward hscale hf s).le
  unfold secondWeight kernelSecond
  rw [abs_div, abs_of_nonneg (sq_nonneg (speed scale t)), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ |coefficient forward scale t * kernelValue forward scale f t s| +
          |speedDeriv scale t * kernelFirst forward scale f t s| := abs_sub _ _
    _ ≤ |coefficient forward scale t| *
          (valueWeight forward scale t * inputWeight forward scale f s) +
        |speedDeriv scale t| * (firstWeight forward scale t * inputWeight forward scale f s) := by
      rw [abs_mul, abs_mul]
      gcongr
    _ ≤ _ := by
      linear_combination hi

/-- The diagonal weight product is bounded by the Airy error constant divided by the scale. -/
private theorem valueWeight_mul_inputWeight (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ x, π * AiryEnvelope.modulus x ^ 2 * f x ≤ AiryEnvelope.errorConstant)
    (t : ℝ) :
    valueWeight forward scale t * inputWeight forward scale f t ≤
      AiryEnvelope.errorConstant / scale := by
  have hp := (weight_pos forward scale t).ne'
  unfold valueWeight inputWeight
  calc
    _ = (π * modulus forward scale t ^ 2 * f (argument forward scale t)) / scale := by
      field_simp [hscale.ne', hp]
    _ ≤ _ := div_le_div_of_nonneg_right (hf _) hscale.le

/-- The normalized derivative estimate controls the first weight times the input weight. -/
private theorem firstWeight_mul_inputWeight (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < f x)
    (hfactor : ∀ x, π * AiryEnvelope.modulus x ^ 2 * f x ≤ AiryEnvelope.errorConstant)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x,
      AiryEnvelope.derivativeModulus x / ((1 + x ^ 2) * AiryEnvelope.modulus x) ≤ C)
    (t : ℝ) : firstWeight forward scale t * inputWeight forward scale f t ≤
      C * AiryEnvelope.errorConstant := by
  let z := argument forward scale t
  have hs : speed scale t = 1 + z ^ 2 := by cases forward <;> simp [speed, z, argument]
  have hw := (weight_pos forward scale t).ne'
  have hm := (AiryEnvelope.modulus_properties.2.2 z).1.ne'
  have hp := (speed_pos scale t).ne'
  unfold firstWeight inputWeight
  calc
    _ = (derivativeModulus forward scale t / (speed scale t * modulus forward scale t)) *
        (π * modulus forward scale t ^ 2 * f z) := by
      field_simp [hscale.ne', hw, hm, hp]
      ring
    _ ≤ _ := mul_le_mul (by rw [hs]; exact hbound z) (hfactor z)
      (mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (hf z).le) hC.le

/-- The weighted second solution is bounded by the reciprocal scale. -/
private theorem inputWeight_mul_abs_second (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {f : ℝ → ℝ}
    (hAi : ∀ x, π * AiryEnvelope.weight x * AiryEnvelope.modulus x *
      |Airy.Real.airyAi x| * f x ≤ 1)
    (hBi : ∀ x, π / AiryEnvelope.weight x * AiryEnvelope.modulus x *
      |Airy.Real.airyBi x| * f x ≤ 1) (t : ℝ) :
    inputWeight forward scale f t * |(pair forward scale t).2| ≤ 1 / scale := by
  let z := argument forward scale t
  have hp := (zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 z)).ne'
  cases forward
  · change π / scale * f z * (AiryEnvelope.modulus z / (AiryEnvelope.weight z)⁻¹) *
      |Airy.Real.airyAi z| ≤ 1 / scale
    rw [div_inv_eq_mul]
    apply le_trans ?_ (div_le_div_of_nonneg_right (hAi z) hscale.le)
    apply le_of_eq
    ring
  · change π / scale * f z * (AiryEnvelope.modulus z / AiryEnvelope.weight z) *
      |Airy.Real.airyBi z| ≤ 1 / scale
    apply le_trans ?_ (div_le_div_of_nonneg_right (hBi z) hscale.le)
    apply le_of_eq
    ring

/-- The factor and its feedback, forcing, and normalized derivative bounds. -/
private structure InputBounds where
  /-- A real weight for the Volterra kernel estimates. -/
  factor : ℝ → ℝ
  /-- The weight varies continuously along the real axis. -/
  continuous_factor : Continuous factor
  /-- The weight is strictly positive, so division by it preserves inequalities. -/
  factor_pos : ∀ x, 0 < factor x
  /-- The weight dominates the square root of the absolute argument. -/
  sqrt_le_factor : ∀ x, Real.sqrt |x| ≤ factor x
  /-- The weighted squared Airy modulus times `π` is bounded by the error constant. -/
  feedback_bound : ∀ x, π * AiryEnvelope.modulus x ^ 2 * factor x ≤ AiryEnvelope.errorConstant
  /-- The weighted `Ai` forcing term has absolute value at most one. -/
  ai_bound : ∀ x, π * AiryEnvelope.weight x * AiryEnvelope.modulus x *
    |Airy.Real.airyAi x| * factor x ≤ 1
  /-- The `Bi` forcing term with reciprocal Airy weight has absolute value at most one. -/
  bi_bound : ∀ x, π / AiryEnvelope.weight x * AiryEnvelope.modulus x *
    |Airy.Real.airyBi x| * factor x ≤ 1
  /-- A uniform bound for the normalized Airy derivative modulus. -/
  derivativeBound : ℝ
  /-- The derivative estimate uses a strictly positive constant. -/
  derivativeBound_pos : 0 < derivativeBound
  /-- The derivative modulus divided by `(1 + x²)` times the modulus obeys the uniform bound. -/
  derivative_bound : ∀ x, AiryEnvelope.derivativeModulus x /
    ((1 + x ^ 2) * AiryEnvelope.modulus x) ≤ derivativeBound

/-- The Airy envelope bounds provide all input estimates for the Green kernel. -/
private theorem nonempty_inputBounds : Nonempty InputBounds := by
  obtain ⟨f, hfc, hfp, hfs, hf⟩ := AiryEnvelope.exists_continuous_kernel_input_factor
  obtain ⟨C, hCp, hC⟩ := AiryEnvelope.exists_derivativeModulus_div_modulus_bound
  exact ⟨⟨f, hfc, hfp, hfs, fun x => (hf x).1, fun x => (hf x).2.1, fun x => (hf x).2.2,
    C, hCp, hC⟩⟩

/-- The input coefficient that cancels both the auxiliary factor and the coordinate speed. -/
private def inputCoefficient (forward : Bool) (scale : ℝ) (B : InputBounds)
    (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t / ((B.factor (argument forward scale t) * speed scale t : ℝ) : ℂ)

/-- A continuous perturbation gives a continuous input coefficient. -/
private theorem continuousOn_inputCoefficient (forward : Bool) (scale : ℝ) (B : InputBounds)
    {g : ℝ → ℂ} {s : Set ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (inputCoefficient forward scale B g) s := by
  have h := B.continuous_factor.comp (continuous_argument forward scale)
  have hs : Continuous (speed scale) := by unfold speed; fun_prop
  exact hg.div (Complex.continuous_ofReal.comp (h.mul hs)).continuousOn
    (fun t _ => Complex.ofReal_ne_zero.mpr (mul_pos (B.factor_pos _) (speed_pos scale t)).ne')

/-- Complexifying the real coordinate gives the complexified speed as derivative. -/
private theorem deriv_coordinate_ofReal (scale t : ℝ) :
    deriv (fun x => (coordinate scale x : ℂ)) t = (speed scale t : ℂ) :=
  (hasDerivAt_coordinate scale t).ofReal_comp.deriv

/-- The input coefficient norm times the speed cancels to the perturbation norm divided by the
factor. -/
private theorem norm_inputCoefficient_mul_speed (forward : Bool) (scale : ℝ) (B : InputBounds)
    (g : ℝ → ℂ) (t : ℝ) :
    ‖inputCoefficient forward scale B g t‖ * ‖deriv (fun x => (coordinate scale x : ℂ)) t‖ =
      ‖g t‖ / B.factor (argument forward scale t) := by
  have hp := speed_pos scale t
  rw [deriv_coordinate_ofReal, inputCoefficient, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (mul_pos (B.factor_pos _) hp).le,
    div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne']

/-- The square-root bound on the factor controls the weighted input by the singular perturbation
norm. -/
private theorem norm_inputCoefficient_mul_speed_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    (B : InputBounds) (g : ℝ → ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖inputCoefficient forward scale B g t‖ * ‖deriv (fun x => (coordinate scale x : ℂ)) t‖ ≤
      (‖g t‖ / Real.sqrt |t|) / Real.sqrt scale := by
  have habs : |argument forward scale t| = scale * |t| := by
    cases forward <;> simp [argument, abs_mul, abs_of_pos hscale]
  rw [norm_inputCoefficient_mul_speed, ← div_mul_eq_div_div,
    mul_comm (Real.sqrt |t|), ← Real.sqrt_mul hscale.le, ← habs]
  exact div_le_div_of_nonneg_left (norm_nonneg _)
    (by rw [habs]; exact Real.sqrt_pos.mpr (mul_pos hscale (abs_pos.mpr ht))) (B.sqrt_le_factor _)

/-- Weighted integrability of the perturbation implies integrability of the input norm times
speed. -/
private theorem integrableOn_inputCoefficient_mul_speed (forward : Bool) {scale : ℝ}
    (hscale : 0 < scale) (B : InputBounds) {g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : ContinuousOn g s) (hgi : IntegrableOn (fun x => ‖g x‖ / Real.sqrt |x|) s) :
    IntegrableOn (fun x => ‖inputCoefficient forward scale B g x‖ *
      ‖deriv (fun t => (coordinate scale t : ℂ)) x‖) s := by
  have hc := (continuousOn_inputCoefficient forward scale B hg).aestronglyMeasurable
    (μ := volume) hs
  have hd : Continuous (fun x => (speed scale x : ℂ)) := by unfold speed; fun_prop
  refine (hgi.div_const (Real.sqrt scale)).mono' ?_ ?_
  · simp only [deriv_coordinate_ofReal]
    exact hc.norm.mul hd.aestronglyMeasurable.norm
  · have hne : ∀ᵐ x : ℝ ∂volume.restrict s, x ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hne] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_inputCoefficient_mul_speed_le forward hscale B g ht

/-- Both members of the oriented Airy pair are continuous. -/
private theorem continuous_pair_components (forward : Bool) (scale : ℝ) :
    Continuous (fun x => (pair forward scale x).1) ∧
      Continuous (fun x => (pair forward scale x).2) :=
  ⟨continuous_iff_continuousAt.2 (fun x => (hasDerivAt_pair forward scale x).1.continuousAt),
    continuous_iff_continuousAt.2 (fun x => (hasDerivAt_pair forward scale x).2.continuousAt)⟩

/-- Both derivatives of the oriented Airy pair are continuous. -/
private theorem continuous_pairDeriv_components (forward : Bool) (scale : ℝ) :
    Continuous (fun x => (pairDeriv forward scale x).1) ∧
      Continuous (fun x => (pairDeriv forward scale x).2) :=
  ⟨continuous_iff_continuousAt.2 (fun x => (hasDerivAt_pairDeriv forward scale x).1.continuousAt),
    continuous_iff_continuousAt.2 (fun x => (hasDerivAt_pairDeriv forward scale x).2.continuousAt)⟩

/-- The three Green-kernel components ordered by coordinate derivative. -/
private def kernel (forward : Bool) (scale : ℝ) (B : InputBounds) : Fin 3 → ℝ → ℝ → ℂ :=
  ![fun t s => (kernelValue forward scale B.factor t s : ℂ),
    fun t s => (kernelFirst forward scale B.factor t s : ℂ),
    fun t s => (kernelSecond forward scale B.factor t s : ℂ)]

/-- The corresponding value, first derivative, and second derivative weights. -/
private def kernelWeight (forward : Bool) (scale : ℝ) : Fin 3 → ℝ → ℝ :=
  ![valueWeight forward scale, firstWeight forward scale, secondWeight forward scale]

/-- The indexed Volterra kernels are jointly continuous in their two arguments. -/
private theorem continuous_kernel (forward : Bool) (scale : ℝ) (B : InputBounds) (j : Fin 3) :
    Continuous (Function.uncurry (kernel forward scale B j)) := by
  have hc := continuous_argument forward scale
  have h₀ := B.continuous_factor.comp hc
  have h₁ := continuous_pair_components forward scale
  have h₂ := continuous_pairDeriv_components forward scale
  have hs : Continuous (speed scale) := by unfold speed; fun_prop
  have h₃ : Continuous (fun p : ℝ × ℝ => kernelValue forward scale B.factor p.1 p.2) :=
    (continuous_const.mul (h₀.comp continuous_snd)).mul
      (((h₁.2.comp continuous_fst).mul (h₁.1.comp continuous_snd)).sub
        ((h₁.1.comp continuous_fst).mul (h₁.2.comp continuous_snd)))
  have h₄ : Continuous (fun p : ℝ × ℝ => kernelFirst forward scale B.factor p.1 p.2) :=
    ((continuous_const.mul (h₀.comp continuous_snd)).mul
      (((h₂.2.comp continuous_fst).mul (h₁.1.comp continuous_snd)).sub
        ((h₂.1.comp continuous_fst).mul (h₁.2.comp continuous_snd)))).div
      (hs.comp continuous_fst) (fun p => (speed_pos scale p.1).ne')
  have hcoef : Continuous (coefficient forward scale) := continuous_const.mul hc
  have hspeedDeriv : Continuous (speedDeriv scale) := by unfold speedDeriv; fun_prop
  have h₅ : Continuous (fun p : ℝ × ℝ => kernelSecond forward scale B.factor p.1 p.2) :=
    (((hcoef.comp continuous_fst).mul h₃).sub ((hspeedDeriv.comp continuous_fst).mul h₄)).div
      ((hs.comp continuous_fst).pow _) (fun p => pow_ne_zero _ (speed_pos scale p.1).ne')
  fin_cases j
  · exact Complex.continuous_ofReal.comp h₃
  · exact Complex.continuous_ofReal.comp h₄
  · exact Complex.continuous_ofReal.comp h₅

/-- The indexed kernel weights vary continuously. -/
private theorem continuous_kernelWeight (forward : Bool) (scale : ℝ) (j : Fin 3) :
    Continuous (kernelWeight forward scale j) := by
  have hc := continuous_argument forward scale
  have hE := continuous_weight forward scale
  have hM := AiryEnvelope.modulus_properties.1.comp hc
  have hN := AiryEnvelope.modulus_properties.2.1.comp hc
  have hs : Continuous (speed scale) := by unfold speed; fun_prop
  have h₀ : Continuous (valueWeight forward scale) := hM.mul hE
  have h₁ : Continuous (firstWeight forward scale) :=
    ((continuous_const.mul hN).mul hE).div hs (fun t => (speed_pos scale t).ne')
  have hcoef : Continuous (coefficient forward scale) := continuous_const.mul hc
  have hd : Continuous (speedDeriv scale) := by unfold speedDeriv; fun_prop
  have h₂ : Continuous (secondWeight forward scale) :=
    ((hcoef.abs.mul h₀).add (hd.abs.mul h₁) |>.add continuous_const).div (hs.pow _)
      (fun t => pow_ne_zero _ (speed_pos scale t).ne')
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

/-- The continuous positive factor yields a continuous input weight. -/
private theorem continuous_inputWeight (forward : Bool) (scale : ℝ) (B : InputBounds) :
    Continuous (inputWeight forward scale B.factor) := by
  have hc := continuous_argument forward scale
  exact (continuous_const.mul (B.continuous_factor.comp hc)).mul
    ((AiryEnvelope.modulus_properties.1.comp hc).div (continuous_weight forward scale)
      (fun x => (weight_pos forward scale x).ne'))

/-- Each of the first two indexed kernels differentiates to the next times the speed. -/
private theorem hasDerivAt_kernel (forward : Bool) (scale : ℝ) (B : InputBounds)
    (j : Fin 2) (t s : ℝ) :
    HasDerivAt (fun x => kernel forward scale B j.castSucc x s)
      ((speed scale t : ℂ) * kernel forward scale B j.succ t s) t := by
  fin_cases j
  · have hh := (hasDerivAt_kernelValue forward scale B.factor t s).ofReal_comp
    apply hh.congr_deriv
    change (kernelDeriv forward scale B.factor t s : ℂ) =
      (speed scale t : ℂ) * (kernelFirst forward scale B.factor t s : ℂ)
    rw [← Complex.ofReal_mul, kernelFirst, mul_div_cancel₀ _ (speed_pos scale t).ne']
  · have hh := (hasDerivAt_kernelFirst forward scale B.factor t s).ofReal_comp
    change HasDerivAt (fun x => (kernelFirst forward scale B.factor x s : ℂ))
      ((speed scale t : ℂ) * (kernelSecond forward scale B.factor t s : ℂ)) t
    simpa only [Complex.ofReal_mul] using hh

/-- Every indexed output weight is positive for positive scale. -/
private theorem kernelWeight_pos (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    (j : Fin 3) (t : ℝ) :
    0 < kernelWeight forward scale j t := by
  fin_cases j
  · exact valueWeight_pos forward scale t
  · exact firstWeight_pos forward hscale t
  · exact secondWeight_pos forward hscale t

/-- The kernel norm is bounded by the corresponding output weight times the input weight. -/
private theorem norm_kernel_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale) (B : InputBounds)
    (j : Fin 3) {t s : ℝ} (hst : s ≤ t) :
    ‖kernel forward scale B j t s‖ ≤
      kernelWeight forward scale j t * inputWeight forward scale B.factor s := by
  fin_cases j
  · change ‖(kernelValue forward scale B.factor t s : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_kernelValue_le forward hscale B.factor_pos hst
  · change ‖(kernelFirst forward scale B.factor t s : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_kernelFirst_le forward hscale B.factor_pos hst
  · change ‖(kernelSecond forward scale B.factor t s : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_kernelSecond_le forward hscale B.factor_pos hst

/-- The derivative-free weighted Volterra data for the real Airy Green kernel. -/
private def volterraData (forward : Bool) {scale : ℝ} (hscale : 0 < scale) (B : InputBounds)
    {a b : EReal} (hab : a < b) (φ ψ : ℝ → ℂ)
    (hφ : ContinuousOn φ (interval a b)) (hψ : ContinuousOn ψ (interval a b))
    (hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b))
    (hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) : Data a b where
  lower_lt_upper := hab
  path := fun x => (coordinate scale x : ℂ)
  exceptionalPoints := ∅
  continuousOn_path := by unfold coordinate; fun_prop
  contDiffOn_path := by
    have H : ContDiff ℝ 2 (coordinate scale) := by unfold coordinate; fun_prop
    exact (Complex.ofRealCLM.contDiff.comp H).contDiffOn
  deriv_path_ne_zero := fun x _ => by
    rw [deriv_coordinate_ofReal]
    exact Complex.ofReal_ne_zero.mpr (speed_pos scale x).ne'
  kernel := kernel forward scale B
  weight := kernelWeight forward scale
  inputWeight := inputWeight forward scale B.factor
  forcingCoefficient := inputCoefficient forward scale B φ
  valueCoefficient := inputCoefficient forward scale B ψ
  derivativeCoefficient := fun _ => 0
  forcingFunction := fun x => ((pair forward scale x).2 : ℂ)
  forcingBound := 1 / scale
  zeroWeightBound := AiryEnvelope.errorConstant / scale
  firstWeightBound := B.derivativeBound * AiryEnvelope.errorConstant
  continuousOn_weight := fun j => (continuous_kernelWeight forward scale j).continuousOn
  weight_pos := fun j t _ => kernelWeight_pos forward hscale j t
  continuousOn_inputWeight := (continuous_inputWeight forward scale B).continuousOn
  inputWeight_pos := fun t _ => inputWeight_pos forward hscale B.factor_pos t
  continuousOn_kernel := fun j => (continuous_kernel forward scale B j).continuousOn
  hasDerivWithinAt_kernel := fun j t s _ _ _ => by
    rw [deriv_coordinate_ofReal]
    exact (hasDerivAt_kernel forward scale B j t s).hasDerivWithinAt
  kernel_diagonal := fun t _ => by simp [kernel, kernelValue_diagonal]
  kernel_bound := fun j _ _ _ _ hst => norm_kernel_le forward hscale B j hst
  forcingBound_nonneg := by positivity
  zeroWeightBound_nonneg := div_nonneg AiryEnvelope.errorConstant_bounds.2.2.2.1.le hscale.le
  firstWeightBound_nonneg := mul_nonneg B.derivativeBound_pos.le
    AiryEnvelope.errorConstant_bounds.2.2.2.1.le
  forcing_bound := fun t _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact inputWeight_mul_abs_second forward hscale B.ai_bound B.bi_bound t
  zeroWeight_bound := fun t _ => valueWeight_mul_inputWeight forward hscale B.feedback_bound t
  firstWeight_bound := fun t _ => firstWeight_mul_inputWeight forward hscale B.factor_pos
    B.feedback_bound B.derivativeBound_pos B.derivative_bound t
  continuousOn_coefficients := fun g hg => by
    simp only [Finset.coe_empty, sdiff_empty]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact continuousOn_inputCoefficient forward scale B hφ
    · exact continuousOn_inputCoefficient forward scale B hψ
    · exact continuousOn_const
    · exact (Complex.continuous_ofReal.comp
        (continuous_pair_components forward scale).2).continuousOn
  integrableOn_coefficients := fun g hg t ht => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact (integrableOn_inputCoefficient_mul_speed forward hscale B
        (isOpen_interval a b).measurableSet hφ hφi).mono_set (initialSegment_subset_interval ht)
    · exact (integrableOn_inputCoefficient_mul_speed forward hscale B
        (isOpen_interval a b).measurableSet hψ hψi).mono_set (initialSegment_subset_interval ht)
    · simpa only [norm_zero, zero_mul] using integrableOn_zero

/-- The input of a solution jet for the derivative-free Airy approximation. -/
private abbrev solutionInput {a b : EReal} (V : Data a b) (H : ℝ → ℂ × ℂ) (s : ℝ) : ℂ :=
  V.forcingCoefficient s * V.forcingFunction s + V.valueCoefficient s * (H s).1 +
    V.derivativeCoefficient s * (H s).2

/-- The integrated second kernel is determined by the two solution components and the coordinate
speed. -/
private theorem integral_kernelSecond_eq {a b : EReal} {forward : Bool} {scale : ℝ}
    {hscale : 0 < scale} {B : InputBounds} {hab : a < b} {φ ψ : ℝ → ℂ}
    {hφ : ContinuousOn φ (interval a b)} {hψ : ContinuousOn ψ (interval a b)}
    {hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b)}
    {hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)}
    {H : ℝ → ℂ × ℂ} (hH : (volterraData forward hscale B hab φ ψ hφ hψ hφi hψi).IsSolution H)
    {t : ℝ} (ht : t ∈ interval a b) :
    let V := volterraData forward hscale B hab φ ψ hφ hψ hφi hψi
    (∫ s in initialSegment a t, V.kernel 2 t s * solutionInput V H s * deriv V.path s) =
      ((coefficient forward scale t : ℂ) * (H t).1 - (speedDeriv scale t : ℂ) * (H t).2) /
        (speed scale t : ℂ) ^ 2 := by
  intro V
  let L (j : Fin 3) (s : ℝ) := V.kernel j t s * solutionInput V H s * deriv V.path s
  have hS := measurableSet_initialSegment a t
  have hFm : AEStronglyMeasurable (solutionInput V H) (volume.restrict (interval a b)) :=
    V.aestronglyMeasurable_forcing (hH.1.aestronglyMeasurable (isOpen_interval a b).measurableSet)
  obtain ⟨C, hC, hbound⟩ := hH.exists_initial_norm_bound ht
  have hFi := V.integrableOn_weighted_forcing_of_initial_bound
    (hH.1.aestronglyMeasurable (isOpen_interval a b).measurableSet) ht hC hbound
  have hL (j : Fin 3) : IntegrableOn (L j) (initialSegment a t) :=
    V.integrableOn_kernel_mul j hFm ht hFi
  have hfixed := hH.2.1 t ht
  have h0 : (∫ s in initialSegment a t, L 0 s) = (H t).1 := (congrArg Prod.fst hfixed).symm
  have h1 : (∫ s in initialSegment a t, L 1 s) = (H t).2 := (congrArg Prod.snd hfixed).symm
  let q : ℂ := coefficient forward scale t
  let p : ℂ := speed scale t
  let p' : ℂ := speedDeriv scale t
  have heq (s : ℝ) : L 2 s = (q / p ^ 2) * L 0 s - (p' / p ^ 2) * L 1 s := by
    change (↑(kernelSecond forward scale B.factor t s) : ℂ) * _ * _ = _
    dsimp only [L, V, volterraData]
    change (↑(kernelSecond forward scale B.factor t s) : ℂ) * _ * _ =
      (q / p ^ 2) * ((kernelValue forward scale B.factor t s : ℂ) * _ * _) -
      (p' / p ^ 2) * ((kernelFirst forward scale B.factor t s : ℂ) * _ * _)
    rw [kernelSecond]
    push_cast
    change (q * _ - p' * _) / p ^ 2 * _ * _ = _
    ring
  change (∫ s in initialSegment a t, L 2 s) = (q * (H t).1 - p' * (H t).2) / p ^ 2
  simp_rw [heq]
  rw [integral_sub ((hL 0).const_mul _) ((hL 1).const_mul _),
    integral_const_mul, integral_const_mul, h0, h1]
  ring

/-- The Volterra solution satisfies the differentiated forced Airy equation. -/
private theorem hasDerivAt_volterraSolution {a b : EReal} {forward : Bool} {scale : ℝ}
    {hscale : 0 < scale} {B : InputBounds} {hab : a < b} {φ ψ : ℝ → ℂ}
    {hφ : ContinuousOn φ (interval a b)} {hψ : ContinuousOn ψ (interval a b)}
    {hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b)}
    {hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)}
    {H : ℝ → ℂ × ℂ} (hH : (volterraData forward hscale B hab φ ψ hφ hψ hφi hψi).IsSolution H)
    {t : ℝ} (ht : t ∈ interval a b) :
    HasDerivAt (fun x => (H x).1) ((speed scale t : ℂ) * (H t).2) t ∧
      HasDerivAt (fun x => (speed scale x : ℂ) * (H x).2)
        ((coefficient forward scale t : ℂ) * (H t).1 +
          φ t * (pair forward scale t).2 + ψ t * (H t).1) t := by
  let V := volterraData forward hscale B hab φ ψ hφ hψ hφi hψi
  have htV : t ∈ interval a b \ V.exceptionalPoints := ⟨ht, by simp [V, volterraData]⟩
  have hd0 := hH.2.2.1 t htV
  have hd1 := hH.hasDerivAt_snd htV
  have hp : deriv V.path t = (speed scale t : ℂ) := deriv_coordinate_ofReal scale t
  refine ⟨by rwa [hp] at hd0, ?_⟩
  have hI := integral_kernelSecond_eq hH ht
  change HasDerivAt (fun x => (H x).2)
    (V.kernel 1 t t * solutionInput V H t * deriv V.path t + deriv V.path t *
      ∫ s in initialSegment a t, V.kernel 2 t s * solutionInput V H s * deriv V.path s) t at hd1
  change (∫ s in initialSegment a t, V.kernel 2 t s * solutionInput V H s * deriv V.path s) =
      _ at hI
  have hdiag : V.kernel 1 t t =
      (B.factor (argument forward scale t) : ℂ) / (speed scale t : ℂ) := by
    change (kernelFirst forward scale B.factor t t : ℂ) = _
    rw [kernelFirst, kernelDeriv_diagonal forward hscale, Complex.ofReal_div]
  rw [hp, hI, hdiag] at hd1
  apply ((hasDerivAt_speed scale t).ofReal_comp.mul hd1).congr_deriv
  have hp₀ : (speed scale t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (speed_pos scale t).ne'
  have hf₀ : (B.factor (argument forward scale t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (B.factor_pos _).ne'
  dsimp only [solutionInput, V, volterraData, inputCoefficient]
  push_cast
  field_simp [hp₀, hf₀]
  ring

/-- The first component of the Volterra solution is twice continuously differentiable on the
interval. -/
private theorem contDiffOn_volterraSolution {a b : EReal} {forward : Bool} {scale : ℝ}
    {hscale : 0 < scale} {B : InputBounds} {hab : a < b} {φ ψ : ℝ → ℂ}
    {hφ : ContinuousOn φ (interval a b)} {hψ : ContinuousOn ψ (interval a b)}
    {hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b)}
    {hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)}
    {H : ℝ → ℂ × ℂ} (hH : (volterraData forward hscale B hab φ ψ hφ hψ hφi hψi).IsSolution H) :
    ContDiffOn ℝ 2 (fun t => (H t).1) (interval a b) := by
  have hD := isOpen_interval a b
  have hq : Continuous (fun t => (coefficient forward scale t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_argument forward scale))
  have hf : Continuous (fun t => ((pair forward scale t).2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_pair_components forward scale).2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hD]
  refine ⟨fun t ht => (hasDerivAt_volterraSolution hH ht).1.differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have heq : EqOn (deriv fun t => (H t).1) (fun t => (speed scale t : ℂ) * (H t).2)
      (interval a b) := fun t ht => (hasDerivAt_volterraSolution hH ht).1.deriv
  rw [contDiffOn_congr heq, show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hD]
  refine ⟨fun t ht => (hasDerivAt_volterraSolution hH ht).2.differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have heq' : EqOn (deriv fun t => (speed scale t : ℂ) * (H t).2)
      (fun t => (coefficient forward scale t : ℂ) * (H t).1 +
          φ t * (pair forward scale t).2 + ψ t * (H t).1) (interval a b) :=
    fun t ht => (hasDerivAt_volterraSolution hH ht).2.deriv
  rw [contDiffOn_congr heq', contDiffOn_zero]
  exact ((hq.continuousOn.mul hH.1.fst).add (hφ.mul hf.continuousOn)).add (hψ.mul hH.1.fst)

/-- The weighted perturbation integral bounds the input variation after rescaling. -/
private theorem variation_input_le (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    (B : InputBounds) {g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : ContinuousOn g s) (hgi : IntegrableOn (fun x => ‖g x‖ / Real.sqrt |x|) s) :
    (∫ x in s, ‖inputCoefficient forward scale B g x‖ *
      ‖deriv (fun t => (coordinate scale t : ℂ)) x‖) ≤
        (∫ x in s, ‖g x‖ / Real.sqrt |x|) / Real.sqrt scale := by
  rw [← integral_div]
  apply integral_mono_ae (integrableOn_inputCoefficient_mul_speed forward hscale B hs hg hgi)
    (hgi.div_const _)
  have hne : ∀ᵐ x : ℝ ∂volume.restrict s, x ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hne] with t ht
  exact norm_inputCoefficient_mul_speed_le forward hscale B g ht

/-- The self-forcing estimate is bounded by an exponential increment in the scaled variation. -/
private theorem selfForcingBound_le {scale Φ variation : ℝ} (hscale : 0 < scale)
    (hvar : Φ ≤ variation / Real.sqrt scale) :
    let lam := AiryEnvelope.errorConstant
    selfForcingBound (1 / scale) (lam / scale) Φ ≤
      1 / lam * (Real.exp (lam * variation / (scale * Real.sqrt scale)) - 1) := by
  intro lam
  have hlam := AiryEnvelope.errorConstant_bounds.2.2.2.1
  rw [selfForcingBound_def, ite_eq_right (div_pos hlam hscale).ne',
    div_div_div_cancel_right₀ hscale.ne']
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
    (one_div_nonneg.mpr hlam.le)
  calc
    _ ≤ (lam / scale) * (variation / Real.sqrt scale) :=
      mul_le_mul_of_nonneg_left hvar (div_nonneg hlam.le hscale.le)
    _ = _ := by rw [div_mul_eq_div_div]; ring

/-- The oriented real Airy perturbation equation, with its source exponential majorant. -/
private theorem exists_oriented_perturbation (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (interval a b))
    (hint : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ t ∈ interval a b, deriv (deriv ε) t = (coefficient forward scale t : ℂ) * ε t +
        ψ t * ((pair forward scale t).2 + ε t)) ∧
      Tendsto (fun t => ε t / (valueWeight forward scale t : ℂ))
        (comap (fun t : ℝ => (t : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun t => deriv ε t /
          (scale * derivativeModulus forward scale t * weight forward scale t : ℝ))
        (comap (fun t : ℝ => (t : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ t ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let V := ∫ s in initialSegment a t, ‖ψ s‖ / Real.sqrt |s|
        let bound := 1 / lam * (Real.exp (lam * V / (scale * Real.sqrt scale)) - 1)
        ‖ε t‖ / valueWeight forward scale t ≤ bound ∧
          ‖deriv ε t‖ /
            (scale * derivativeModulus forward scale t * weight forward scale t) ≤ bound := by
  obtain ⟨B⟩ := nonempty_inputBounds
  let V := volterraData forward hscale B hab ψ ψ hψ hψ hint hint
  obtain ⟨H, hH, _, _, _⟩ := V.existsUnique_isSolution
  let ε := fun t => (H t).1
  have hd {t : ℝ} (ht : t ∈ interval a b) :
      deriv ε t = (speed scale t : ℂ) * (H t).2 := (hasDerivAt_volterraSolution hH ht).1.deriv
  have hnorm {t : ℝ} (ht : t ∈ interval a b) :
      deriv ε t / (scale * derivativeModulus forward scale t * weight forward scale t : ℝ) =
        (H t).2 / (V.weight 1 t : ℂ) := by
    rw [hd ht]
    change (↑(speed scale t) : ℂ) * (H t).2 /
      (↑(scale * derivativeModulus forward scale t * weight forward scale t) : ℂ) =
      (H t).2 / (firstWeight forward scale t : ℂ)
    rw [firstWeight, Complex.ofReal_div, div_div_eq_mul_div, mul_comm (H t).2]
  refine ⟨ε, contDiffOn_volterraSolution hH, ?_, hH.2.2.2.2.1, ?_, ?_⟩
  · intro t ht
    have H' := (hasDerivAt_volterraSolution hH ht).2
    have heq : (fun x => (speed scale x : ℂ) * (H x).2) =ᶠ[nhds t] deriv ε := by
      filter_upwards [(isOpen_interval a b).mem_nhds ht] with x hx
      exact (hd hx).symm
    rw [(H'.congr_of_eventuallyEq heq.symm).deriv]
    ring
  · apply hH.2.2.2.2.2.congr'
    filter_upwards [Filter.eventually_inf_principal.mpr (by simp :
      ∀ᶠ t : ℝ in comap (fun t : ℝ => (t : EReal)) (nhds a),
        t ∈ interval a b → t ∈ interval a b)] with t ht
    exact (hnorm ht).symm
  · intro t ht lam variation bound
    have hhs := V.norm_isSolution_le_selfForcingBound rfl rfl hH ht
    have hv : V.variation V.forcingCoefficient t ≤ variation / Real.sqrt scale := by
      have hs := initialSegment_subset_interval ht
      exact variation_input_le forward hscale B (measurableSet_initialSegment _ _)
        (hψ.mono hs) (hint.mono_set hs)
    have hm : selfForcingBound V.forcingBound V.zeroWeightBound
        (V.variation V.forcingCoefficient t) ≤ bound := selfForcingBound_le hscale hv
    have hn := congrArg norm (hnorm ht)
    rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg
        (mul_nonneg hscale.le (AiryEnvelope.modulus_properties.2.2 _).2.le)
        (weight_pos forward scale t).le),
      Real.norm_of_nonneg (V.weight_pos 1 t ht).le] at hn
    exact ⟨hhs.1.trans hm, hn.trans_le (hhs.2.trans hm)⟩

/-- Adding the unperturbed Airy component to its error gives the perturbed equation. -/
private theorem deriv_deriv_add_second {a b : EReal} (forward : Bool) (scale : ℝ)
    {ψ ε : ℝ → ℂ} (hε : ContDiffOn ℝ 2 ε (interval a b))
    (hODE : ∀ t ∈ interval a b, deriv (deriv ε) t =
      (coefficient forward scale t : ℂ) * ε t + ψ t * ((pair forward scale t).2 + ε t))
    {t : ℝ} (ht : t ∈ interval a b) :
    deriv (deriv (fun x => (pair forward scale x).2 + ε x)) t =
      ((coefficient forward scale t : ℂ) + ψ t) * ((pair forward scale t).2 + ε t) := by
  have hD := isOpen_interval a b
  have h1 (x : ℝ) (hx : x ∈ interval a b) :
      deriv (fun s => (pair forward scale s).2 + ε s) x =
        ((pairDeriv forward scale x).2 : ℂ) + deriv ε x := by
    have H := (hε.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
    exact ((hasDerivAt_pair forward scale x).2.ofReal_comp.add H.hasDerivAt).deriv
  have hdε := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hD).1 hε |>.2.2
  have hdε' := (hdε.differentiableOn (by norm_num) t ht).differentiableAt (hD.mem_nhds ht)
  have heq : deriv (fun x => (pair forward scale x).2 + ε x) =ᶠ[nhds t]
      fun x => ((pairDeriv forward scale x).2 : ℂ) + deriv ε x := by
    filter_upwards [hD.mem_nhds ht] with x hx
    exact h1 x hx
  have H := ((hasDerivAt_pairDeriv forward scale t).2.ofReal_comp.add hdε'.hasDerivAt)
    |>.congr_of_eventuallyEq heq
  rw [H.deriv, hODE t ht]
  push_cast
  ring

/-- The perturbed Bi solution normalized at the left endpoint. -/
theorem exists_left_perturbation {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (interval a b))
    (hint : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ x ∈ interval a b,
        let W := fun x : ℝ => Airy.airyBi (scale * x) + ε x
        deriv (deriv W) x = ((scale ^ 3 * x : ℝ) + ψ x) * W x) ∧
      Tendsto (fun x => ε x / (M x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun x => deriv ε x / (scale * N x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ x ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let V := ∫ s in interval a b ∩ Iic x, ‖ψ s‖ / Real.sqrt |s|
        let bound := 1 / lam * (Real.exp (lam * V / (scale * Real.sqrt scale)) - 1)
        ‖ε x‖ / (M x * E x) ≤ bound ∧ ‖deriv ε x‖ / (scale * N x * E x) ≤ bound := by
  intro E M N
  obtain ⟨ε, hε, hODE, hlim, hdlim, hbound⟩ :=
    exists_oriented_perturbation true hscale hab ψ hψ hint
  refine ⟨ε, hε, ?_, hlim, hdlim, fun x hx => ?_⟩
  · intro x hx
    have H := deriv_deriv_add_second true scale hε hODE hx
    change deriv (deriv (fun t => (Airy.Real.airyBi (scale * t) : ℂ) + ε t)) x =
      ((scale ^ 2 * (scale * x) : ℝ) + ψ x) * ((Airy.Real.airyBi (scale * x) : ℂ) + ε x) at H
    have he : scale ^ 2 * (scale * x) = scale ^ 3 * x := by ring
    dsimp only
    simp_rw [← Complex.ofReal_mul, Airy.airyBi_ofReal_eq]
    rw [he] at H
    exact H
  · have H := hbound x hx
    dsimp only at H ⊢
    rw [initialSegment_eq_interval_inter_Iic hx] at H
    exact H

/-- Negation reflects the interval and reverses its endpoints. -/
private theorem mapsTo_neg_interval (a b : EReal) :
    MapsTo (fun x : ℝ => -x) (interval a b) (interval (-b) (-a)) :=
  fun _ hx => mem_interval_neg_iff.mpr (by simpa only [neg_neg] using hx)

/-- Reflection takes the upper endpoint filter to the reflected lower endpoint filter. -/
private theorem tendsto_neg_interval {a b : EReal} :
    Tendsto (fun x : ℝ => -x)
      (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b))
      (comap (fun x : ℝ => (x : EReal)) (nhds (-b)) ⊓ 𝓟 (interval (-b) (-a))) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have hc : Tendsto (fun x : ℝ => (x : EReal))
        (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b)) (nhds b) :=
      tendsto_comap.mono_left inf_le_left
    simpa only [Function.comp_def, EReal.coe_neg] using
      ((continuous_neg : Continuous (fun x : EReal => -x)).tendsto b).comp hc
  · exact eventually_inf_principal.mpr (Eventually.of_forall (mapsTo_neg_interval a b))

/-- Reflection preserves integrability with the reciprocal square-root weight. -/
private theorem integrableOn_reflected_perturbation {a b : EReal} {ψ : ℝ → ℂ}
    (hint : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    IntegrableOn (fun y => ‖ψ (-y)‖ / Real.sqrt |y|) (interval (-b) (-a)) := by
  have he : (fun x : ℝ => -x) ⁻¹' (interval a b) = interval (-b) (-a) :=
    Set.ext fun _ => mem_interval_neg_iff.symm
  have H := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (f := fun x => ‖ψ x‖ / Real.sqrt |x|) (s := interval a b)
    (Homeomorph.neg ℝ).measurableEmbedding
  simpa only [he, Function.comp_def, abs_neg] using H.mpr hint

/-- The initial integral after reflection equals the original terminal integral. -/
private theorem integral_reflected_perturbation {a b : EReal} {ψ : ℝ → ℂ}
    {x : ℝ} (hx : x ∈ interval a b) :
    (∫ y in initialSegment (-b) (-x), ‖ψ (-y)‖ / Real.sqrt |y|) =
      ∫ y in interval a b ∩ Ici x, ‖ψ y‖ / Real.sqrt |y| := by
  rw [initialSegment_eq_interval_inter_Iic (mapsTo_neg_interval a b hx)]
  have he : (fun y : ℝ => -y) ⁻¹' (interval a b ∩ Ici x) = interval (-b) (-a) ∩ Iic (-x) := by
    ext y
    refine and_congr mem_interval_neg_iff.symm ?_
    change x ≤ -y ↔ y ≤ -x
    constructor <;> intro H <;> linarith
  have H := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun t => ‖ψ t‖ / Real.sqrt |t|)
    (interval a b ∩ Ici x)
  simpa only [he, Function.comp_def, abs_neg] using H

/-- The perturbed Ai solution normalized at the right endpoint. -/
theorem exists_right_perturbation {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (interval a b))
    (hint : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ x ∈ interval a b,
        let W := fun x : ℝ => Airy.airyAi (scale * x) + ε x
        deriv (deriv W) x = ((scale ^ 3 * x : ℝ) + ψ x) * W x) ∧
      Tendsto (fun x => ε x / (M x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun x => deriv ε x / (scale * N x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ x ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let V := ∫ s in interval a b ∩ Ici x, ‖ψ s‖ / Real.sqrt |s|
        let bound := 1 / lam * (Real.exp (lam * V / (scale * Real.sqrt scale)) - 1)
        ‖ε x‖ / (M x / E x) ≤ bound ∧ ‖deriv ε x‖ / (scale * N x / E x) ≤ bound := by
  intro E M N
  let ψR := fun x : ℝ => ψ (-x)
  have hc : ContinuousOn ψR (interval (-b) (-a)) := hψ.comp continuous_neg.continuousOn
    (fun _ hx => mem_interval_neg_iff.mp hx)
  obtain ⟨ε, hε, hODE, hlim, hdlim, hbound⟩ := exists_oriented_perturbation false hscale
    (EReal.neg_lt_neg_iff.mpr hab) ψR hc (integrableOn_reflected_perturbation hint)
  have harg (x : ℝ) : argument false scale (-x) = scale * x := neg_mul_neg scale x
  have hW (x : ℝ) : (pair false scale (-x)).2 = Airy.Real.airyAi (scale * x) := by
    change Airy.Real.airyAi (argument false scale (-x)) = _
    rw [harg]
  have hback (x : ℝ) : weight false scale (-x) = (E x)⁻¹ := by
    change (AiryEnvelope.weight (argument false scale (-x)))⁻¹ = _
    rw [harg]
  have hT := tendsto_neg_interval (a := a) (b := b)
  refine ⟨fun x => ε (-x), hε.comp contDiff_neg.contDiffOn (mapsTo_neg_interval a b),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    let W := fun t => ((pair false scale t).2 : ℂ) + ε t
    have H := deriv_deriv_add_second false scale hε hODE (mapsTo_neg_interval a b hx)
    change deriv (deriv W) (-x) = _ at H
    have heq : (fun t : ℝ => Airy.airyAi (scale * t) + ε (-t)) = fun t => W (-t) := by
      funext t
      simp only [W, hW, ← Complex.ofReal_mul, Airy.airyAi_ofReal_eq]
    dsimp only
    rw [heq]
    have hd : deriv (fun t => W (-t)) = fun t => -deriv W (-t) := funext (deriv_comp_neg W)
    rw [hd, show (fun t => -deriv W (-t)) = -(fun t => deriv W (-t)) from rfl,
      deriv.neg, deriv_comp_neg, neg_neg, H]
    have he : scale ^ 2 * (scale * x) = scale ^ 3 * x := by ring
    simp only [coefficient, harg, he, ψR, neg_neg, hW, ← Complex.ofReal_mul, Airy.airyAi_ofReal_eq]
  · simpa only [Function.comp_def, valueWeight, modulus, harg, hback, M, div_eq_mul_inv]
      using hlim.comp hT
  · simpa only [Function.comp_def, derivativeModulus, harg, hback, N, div_eq_mul_inv,
      deriv_comp_neg, neg_zero, neg_mul] using (hdlim.comp hT).neg
  · intro x hx lam variation bound
    have Hb := hbound (-x) (mapsTo_neg_interval a b hx)
    dsimp only [ψR] at Hb
    rw [integral_reflected_perturbation hx] at Hb
    rw [deriv_comp_neg, norm_neg]
    dsimp only [bound, variation, lam]
    simpa only [valueWeight, modulus, derivativeModulus, harg, hback, M, N, div_eq_mul_inv]
      using Hb

/-- Scaled forcing and perturbation variations give the exponential majorant for the forced
solution. -/
private theorem forcedMajorant_le {scale Φ Ψ Vφ Vψ : ℝ} (hscale : 0 < scale)
    (hΦ : 0 ≤ Φ) (hφVar : Φ ≤ Vφ / Real.sqrt scale) (hψVar : Ψ ≤ Vψ / Real.sqrt scale) :
    let lam := AiryEnvelope.errorConstant
    (1 / scale) * Φ * Real.exp ((lam / scale) * Ψ) ≤
      Vφ / (scale * Real.sqrt scale) * Real.exp (lam * Vψ / (scale * Real.sqrt scale)) := by
  intro lam
  have hp : (1 / scale) * (Vφ / Real.sqrt scale) = Vφ / (scale * Real.sqrt scale) := by
    rw [div_mul_eq_div_div]; ring
  have he : (lam / scale) * (Vψ / Real.sqrt scale) =
      lam * Vψ / (scale * Real.sqrt scale) := by rw [div_mul_eq_div_div]; ring
  rw [← hp, ← he]
  have hs : 0 ≤ 1 / scale := one_div_nonneg.mpr hscale.le
  have hlam : 0 ≤ lam / scale := div_nonneg AiryEnvelope.errorConstant_bounds.2.2.2.1.le hscale.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hφVar hs)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hψVar hlam))
    (Real.exp_nonneg _) (mul_nonneg hs (hΦ.trans hφVar))

/-- The oriented real Airy equation with independent forcing and feedback densities. -/
private theorem exists_oriented_forced (forward : Bool) {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (φ ψ : ℝ → ℂ)
    (hφ : ContinuousOn φ (interval a b)) (hψ : ContinuousOn ψ (interval a b))
    (hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b))
    (hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ t ∈ interval a b, deriv (deriv ε) t =
        ((coefficient forward scale t : ℂ) + ψ t) * ε t + φ t * (pair forward scale t).2) ∧
      Tendsto (fun t => ε t / (valueWeight forward scale t : ℂ))
        (comap (fun t : ℝ => (t : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun t => deriv ε t /
          (scale * derivativeModulus forward scale t * weight forward scale t : ℝ))
        (comap (fun t : ℝ => (t : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ t ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let Vφ := ∫ s in initialSegment a t, ‖φ s‖ / Real.sqrt |s|
        let Vψ := ∫ s in initialSegment a t, ‖ψ s‖ / Real.sqrt |s|
        let bound := Vφ / (scale * Real.sqrt scale) *
          Real.exp (lam * Vψ / (scale * Real.sqrt scale))
        ‖ε t‖ / valueWeight forward scale t ≤ bound ∧
          ‖deriv ε t‖ /
            (scale * derivativeModulus forward scale t * weight forward scale t) ≤ bound := by
  obtain ⟨B⟩ := nonempty_inputBounds
  let V := volterraData forward hscale B hab φ ψ hφ hψ hφi hψi
  obtain ⟨H, hH, _, _, hBound⟩ := V.existsUnique_isSolution
  let ε := fun t => (H t).1
  have hd {t : ℝ} (ht : t ∈ interval a b) :
      deriv ε t = (speed scale t : ℂ) * (H t).2 := (hasDerivAt_volterraSolution hH ht).1.deriv
  have hnorm {t : ℝ} (ht : t ∈ interval a b) :
      deriv ε t / (scale * derivativeModulus forward scale t * weight forward scale t : ℝ) =
        (H t).2 / (V.weight 1 t : ℂ) := by
    rw [hd ht]
    change (↑(speed scale t) : ℂ) * (H t).2 /
      (↑(scale * derivativeModulus forward scale t * weight forward scale t) : ℂ) =
      (H t).2 / (firstWeight forward scale t : ℂ)
    rw [firstWeight, Complex.ofReal_div, div_div_eq_mul_div, mul_comm (H t).2]
  refine ⟨ε, contDiffOn_volterraSolution hH, ?_, hH.2.2.2.2.1, ?_, ?_⟩
  · intro t ht
    have H' := (hasDerivAt_volterraSolution hH ht).2
    have heq : deriv ε =ᶠ[nhds t] (fun x => (speed scale x : ℂ) * (H x).2) := by
      filter_upwards [(isOpen_interval a b).mem_nhds ht] with x hx using hd hx
    rw [(H'.congr_of_eventuallyEq heq).deriv]
    ring
  · apply hH.2.2.2.2.2.congr'
    filter_upwards [Filter.eventually_inf_principal.mpr
      (Eventually.of_forall fun t : ℝ => (id : t ∈ interval a b → t ∈ interval a b))] with t ht
    exact (hnorm ht).symm
  · intro t ht lam Vφ Vψ bound
    have hz : V.variation V.derivativeCoefficient t = 0 := by
      simp [V, volterraData, Data.variation_def]
    have hb := hBound t ht
    dsimp only at hb
    rw [hz, mul_zero, add_zero] at hb
    have hsub := initialSegment_subset_interval ht
    have hmeas := measurableSet_initialSegment a t
    have hφVar : V.variation V.forcingCoefficient t ≤ Vφ / Real.sqrt scale :=
      variation_input_le forward hscale B hmeas (hφ.mono hsub) (hφi.mono_set hsub)
    have hψVar : V.variation V.valueCoefficient t ≤ Vψ / Real.sqrt scale :=
      variation_input_le forward hscale B hmeas (hψ.mono hsub) (hψi.mono_set hsub)
    have hmajor : V.forcingBound * V.variation V.forcingCoefficient t *
        Real.exp (V.zeroWeightBound * V.variation V.valueCoefficient t) ≤ bound :=
      forcedMajorant_le hscale (V.variation_nonneg _ _) hφVar hψVar
    have hn := congrArg norm (hnorm ht)
    rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg
        (mul_nonneg hscale.le (AiryEnvelope.modulus_properties.2.2 _).2.le)
        (weight_pos forward scale t).le),
      Real.norm_of_nonneg (V.weight_pos 1 t ht).le] at hn
    exact ⟨hb.1.trans hmajor, hn.trans_le (hb.2.trans hmajor)⟩

/-- The forced Bi error normalized at the left endpoint. -/
theorem exists_left_forced {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (φ ψ : ℝ → ℂ)
    (hφ : ContinuousOn φ (interval a b)) (hψ : ContinuousOn ψ (interval a b))
    (hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b))
    (hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ x ∈ interval a b,
        deriv (deriv ε) x = ((scale ^ 3 * x : ℝ) + ψ x) * ε x +
          φ x * Airy.airyBi (scale * x)) ∧
      Tendsto (fun x => ε x / (M x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun x => deriv ε x / (scale * N x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds a) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ x ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let Vφ := ∫ s in interval a b ∩ Iic x, ‖φ s‖ / Real.sqrt |s|
        let Vψ := ∫ s in interval a b ∩ Iic x, ‖ψ s‖ / Real.sqrt |s|
        let bound := Vφ / (scale * Real.sqrt scale) *
          Real.exp (lam * Vψ / (scale * Real.sqrt scale))
        ‖ε x‖ / (M x * E x) ≤ bound ∧ ‖deriv ε x‖ / (scale * N x * E x) ≤ bound := by
  intro E M N
  obtain ⟨ε, hε, hODE, hlim, hdlim, hbound⟩ :=
    exists_oriented_forced true hscale hab φ ψ hφ hψ hφi hψi
  refine ⟨ε, hε, ?_, hlim, hdlim, fun x hx => ?_⟩
  · intro x hx
    have H := hODE x hx
    change deriv (deriv ε) x = ((scale ^ 2 * (scale * x) : ℝ) + ψ x) * ε x +
      φ x * (Airy.Real.airyBi (scale * x) : ℂ) at H
    rw [show scale ^ 2 * (scale * x) = scale ^ 3 * x by ring] at H
    simpa only [← Complex.ofReal_mul, Airy.airyBi_ofReal_eq] using H
  · have H := hbound x hx
    dsimp only at H ⊢
    rw [initialSegment_eq_interval_inter_Iic hx] at H
    exact H

/-- The forced Ai error normalized at the right endpoint. -/
theorem exists_right_forced {scale : ℝ} (hscale : 0 < scale)
    {a b : EReal} (hab : a < b) (φ ψ : ℝ → ℂ)
    (hφ : ContinuousOn φ (interval a b)) (hψ : ContinuousOn ψ (interval a b))
    (hφi : IntegrableOn (fun x => ‖φ x‖ / Real.sqrt |x|) (interval a b))
    (hψi : IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    ∃ ε : ℝ → ℂ, ContDiffOn ℝ 2 ε (interval a b) ∧
      (∀ x ∈ interval a b,
        deriv (deriv ε) x = ((scale ^ 3 * x : ℝ) + ψ x) * ε x +
          φ x * Airy.airyAi (scale * x)) ∧
      Tendsto (fun x => ε x / (M x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      Tendsto (fun x => deriv ε x / (scale * N x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (nhds b) ⊓ 𝓟 (interval a b)) (nhds 0) ∧
      ∀ x ∈ interval a b,
        let lam := AiryEnvelope.errorConstant
        let Vφ := ∫ s in interval a b ∩ Ici x, ‖φ s‖ / Real.sqrt |s|
        let Vψ := ∫ s in interval a b ∩ Ici x, ‖ψ s‖ / Real.sqrt |s|
        let bound := Vφ / (scale * Real.sqrt scale) *
          Real.exp (lam * Vψ / (scale * Real.sqrt scale))
        ‖ε x‖ / (M x / E x) ≤ bound ∧ ‖deriv ε x‖ / (scale * N x / E x) ≤ bound := by
  intro E M N
  let φR := fun x : ℝ => φ (-x)
  let ψR := fun x : ℝ => ψ (-x)
  have hcφ : ContinuousOn φR (interval (-b) (-a)) := hφ.comp continuous_neg.continuousOn
    (fun _ hx => mem_interval_neg_iff.mp hx)
  have hcψ : ContinuousOn ψR (interval (-b) (-a)) := hψ.comp continuous_neg.continuousOn
    (fun _ hx => mem_interval_neg_iff.mp hx)
  obtain ⟨ε, hε, hODE, hlim, hdlim, hbound⟩ := exists_oriented_forced false hscale
    (EReal.neg_lt_neg_iff.mpr hab) φR ψR hcφ hcψ (integrableOn_reflected_perturbation hφi)
    (integrableOn_reflected_perturbation hψi)
  have harg (x : ℝ) : argument false scale (-x) = scale * x := neg_mul_neg scale x
  have hW (x : ℝ) : (pair false scale (-x)).2 = Airy.Real.airyAi (scale * x) := by
    change Airy.Real.airyAi (argument false scale (-x)) = _
    rw [harg]
  have hback (x : ℝ) : weight false scale (-x) = (E x)⁻¹ := by
    change (AiryEnvelope.weight (argument false scale (-x)))⁻¹ = _
    rw [harg]
  have hT := tendsto_neg_interval (a := a) (b := b)
  refine ⟨fun x => ε (-x), hε.comp contDiff_neg.contDiffOn (mapsTo_neg_interval a b),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have H := hODE (-x) (mapsTo_neg_interval a b hx)
    have heq : deriv (fun t => ε (-t)) = -(fun t => deriv ε (-t)) :=
      funext (deriv_comp_neg ε)
    rw [heq, deriv.neg, deriv_comp_neg, neg_neg, H]
    have he : scale ^ 2 * (scale * x) = scale ^ 3 * x := by ring
    simp only [coefficient, harg, he, φR, ψR, neg_neg, hW,
      ← Complex.ofReal_mul, Airy.airyAi_ofReal_eq]
  · simpa only [Function.comp_def, valueWeight, modulus, harg, hback, M, div_eq_mul_inv]
      using hlim.comp hT
  · simpa only [Function.comp_def, derivativeModulus, harg, hback, N, div_eq_mul_inv,
      deriv_comp_neg, neg_zero, neg_mul] using (hdlim.comp hT).neg
  · intro x hx lam Vφ Vψ bound
    have Hb := hbound (-x) (mapsTo_neg_interval a b hx)
    dsimp only [φR, ψR] at Hb
    rw [integral_reflected_perturbation (ψ := φ) hx,
      integral_reflected_perturbation (ψ := ψ) hx] at Hb
    rw [deriv_comp_neg, norm_neg]
    dsimp only [bound, Vφ, Vψ, lam]
    simpa only [valueWeight, modulus, derivativeModulus, harg, hback, M, N, div_eq_mul_inv]
      using Hb

end DLMF.AsymptoticApproximations.Real.AiryGreen
