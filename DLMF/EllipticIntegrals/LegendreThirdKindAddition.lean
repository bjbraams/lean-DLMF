/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Elliptic.Basic.Jacobi
public import DLMF.EllipticIntegrals.Basic.Symmetric
public import DLMF.Elliptic.Basic.Amplitude
import DLMF.Elliptic.ThirdKind
import DLMF.Elliptic.JacobiIdentities
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAddition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Addition of Legendre's third-kind integral in Jacobi arguments (DLMF §19.11)

For a real parameter `0 ≤ m < 1` and characteristic `n < 1`, express the incomplete
integral `Π(am(u), n, m)` in the real Jacobi argument. Its derivative is
`1 / (1 - n sn²(u|m))`. The `R_C` correction is a quadratic-kernel tail
whose lower endpoint depends on the three Jacobi sines at `u`, `v`, and `u + v`.

## Main result

* `incompleteEllipticPiOfParameter_comp_jacobiAmOfParameter_add`: the
  third-kind addition law for two arguments in the open first quarter-period,
  with the branch condition that makes the correction endpoint positive.
-/

public noncomputable section

open Complex Set Filter MeasureTheory DLMF.Elliptic
open scoped Real Topology

namespace DLMF.EllipticIntegrals
namespace LegendreThirdKindAddition

/-- The factor (1-n,operatorname{sn}^2) in the derivative in the elliptic argument. -/
private def characteristicWeight (m n u : ℝ) : ℝ := 1 - n * Real.jacobiSnOfParameter u m ^ 2

/-- The factor in the third-kind integrand is positive when the characteristic is below one. -/
private lemma characteristicWeight_pos {m n : ℝ} (hn : n < 1) (u : ℝ) :
    0 < characteristicWeight m n u :=
  TauCeti.one_sub_mul_sin_sq_pos hn (Real.jacobiAmOfParameter u m)

/-- The reciprocal characteristic factors combine with the three powers of cosecant. -/
private lemma one_div_sn_sq_sub_eq_div_weight {m n u : ℝ}
    (h : Real.jacobiSnOfParameter u m ≠ 0) :
    1 / Real.jacobiSnOfParameter u m ^ 2 - n =
      characteristicWeight m n u / Real.jacobiSnOfParameter u m ^ 2 := by
  unfold characteristicWeight
  field_simp

/-- The third-kind correction in the elliptic argument is a quadratic tail with this endpoint. -/
private def correctionEndpoint (m n u v : ℝ) : ℝ :=
  characteristicWeight m n u /
      (Real.jacobiSnOfParameter u m * Real.jacobiSnOfParameter v m *
        Real.jacobiSnOfParameter (u + v) m) -
    n * Real.jacobiCnOfParameter u m * Real.jacobiDnOfParameter u m /
      Real.jacobiSnOfParameter u m

/-- Multiplying the addition formula by its positive denominator. -/
private lemma jacobiSn_mul_additionDenominator {m : ℝ} (hm : m < 1) (u v : ℝ) :
    Real.jacobiSnOfParameter (u + v) m *
        (1 - m * Real.jacobiSnOfParameter u m ^ 2 * Real.jacobiSnOfParameter v m ^ 2) =
      Real.jacobiSnOfParameter u m * Real.jacobiCnOfParameter v m * Real.jacobiDnOfParameter v m +
        Real.jacobiSnOfParameter v m * Real.jacobiCnOfParameter u m *
          Real.jacobiDnOfParameter u m :=
  (eq_div_iff (Real.one_sub_mul_jacobiSnOfParameter_sq_mul_sq_pos hm u v).ne').mp
    (Real.jacobiSnOfParameter_add hm u v)

/-- Multiplying the cosine addition formula by its positive denominator. -/
private lemma jacobiCn_mul_additionDenominator {m : ℝ} (hm : m < 1) (u v : ℝ) :
    Real.jacobiCnOfParameter (u + v) m *
        (1 - m * Real.jacobiSnOfParameter u m ^ 2 * Real.jacobiSnOfParameter v m ^ 2) =
      Real.jacobiCnOfParameter u m * Real.jacobiCnOfParameter v m -
        Real.jacobiSnOfParameter u m * Real.jacobiSnOfParameter v m *
          Real.jacobiDnOfParameter u m * Real.jacobiDnOfParameter v m :=
  (eq_div_iff (Real.one_sub_mul_jacobiSnOfParameter_sq_mul_sq_pos hm u v).ne').mp
    (Real.jacobiCnOfParameter_add hm u v)

/-- The product of the two variable Jacobi sines differentiates to their squared difference
times the reciprocal fixed sine. -/
private lemma jacobiSn_mul_additionSlope {m : ℝ} (hm : m < 1) (u v : ℝ) :
    Real.jacobiSnOfParameter u m *
        (Real.jacobiCnOfParameter v m * Real.jacobiDnOfParameter v m *
            Real.jacobiSnOfParameter (u + v) m +
          Real.jacobiSnOfParameter v m * Real.jacobiCnOfParameter (u + v) m *
            Real.jacobiDnOfParameter (u + v) m) =
      Real.jacobiSnOfParameter (u + v) m ^ 2 - Real.jacobiSnOfParameter v m ^ 2 := by
  let s := Real.jacobiSnOfParameter u m
  let t := Real.jacobiSnOfParameter v m
  let q := Real.jacobiSnOfParameter (u + v) m
  let e := Real.jacobiCnOfParameter v m
  let f := Real.jacobiDnOfParameter v m
  let E := Real.jacobiCnOfParameter (u + v) m
  let D := Real.jacobiDnOfParameter (u + v) m
  have hr := jacobiSn_mul_additionDenominator hm (u + v) (-v)
  obtain ⟨hSn, hCn, hDn⟩ := jacobi_neg hm v
  rw [add_neg_cancel_right, hSn, hCn, hDn, neg_sq] at hr
  have h : s * (1 - m * q ^ 2 * t ^ 2) = q * e * f - t * E * D := by
    change s * (1 - m * q ^ 2 * t ^ 2) = _ at hr
    linear_combination hr
  have he : e ^ 2 = 1 - t ^ 2 := by
    linear_combination Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq v m
  have hf : f ^ 2 = 1 - m * t ^ 2 := by
    linear_combination Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm v
  have hE : E ^ 2 = 1 - q ^ 2 := by
    linear_combination Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq (u + v) m
  have hD : D ^ 2 = 1 - m * q ^ 2 := by
    linear_combination Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm (u + v)
  have hc := Real.one_sub_mul_jacobiSnOfParameter_sq_mul_sq_pos hm (u + v) v
  change s * (e * f * q + t * E * D) = q ^ 2 - t ^ 2
  apply mul_right_cancel₀ hc.ne'
  calc
    _ = (q * e * f) ^ 2 - (t * E * D) ^ 2 := by
      linear_combination (q * e * f + t * E * D) * h
    _ = _ := by
      simp only [mul_pow, he, hf, hE, hD]
      ring

/-- The algebraic relations for the three sines in the third-kind addition formula. -/
private lemma correctionEndpoint_relations {m n u v : ℝ} (hm : m < 1)
    (hs : Real.jacobiSnOfParameter u m ≠ 0) (ht : Real.jacobiSnOfParameter v m ≠ 0)
    (hq : Real.jacobiSnOfParameter (u + v) m ≠ 0) :
    let s := Real.jacobiSnOfParameter u m
    let t := Real.jacobiSnOfParameter v m
    let q := Real.jacobiSnOfParameter (u + v) m
    let γ := (1 / s ^ 2 - n) * (1 / t ^ 2 - n) * (1 / q ^ 2 - n)
    let δ := n * (1 - n) * (n - m)
    γ - δ = correctionEndpoint m n u v ^ 2 ∧
      correctionEndpoint m n u v =
        (1 - n * (1 - Real.jacobiCnOfParameter u m * Real.jacobiCnOfParameter v m *
          Real.jacobiCnOfParameter (u + v) m)) / (s * t * q) := by
  intro s t q γ δ
  let c := Real.jacobiCnOfParameter u m
  let d := Real.jacobiDnOfParameter u m
  let e := Real.jacobiCnOfParameter v m
  let f := Real.jacobiDnOfParameter v m
  let E := Real.jacobiCnOfParameter (u + v) m
  let D := 1 - m * s ^ 2 * t ^ 2
  have hD : 0 < D := Real.one_sub_mul_jacobiSnOfParameter_sq_mul_sq_pos hm u v
  have hqD : q * D = s * e * f + t * c * d := jacobiSn_mul_additionDenominator hm u v
  have hED : E * D = c * e - s * t * d * f := jacobiCn_mul_additionDenominator hm u v
  have hc : c ^ 2 = 1 - s ^ 2 := by
    linear_combination Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq u m
  have hd : d ^ 2 = 1 - m * s ^ 2 := by
    linear_combination Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm u
  have he : e ^ 2 = 1 - t ^ 2 := by
    linear_combination Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq v m
  have hf : f ^ 2 = 1 - m * t ^ 2 := by
    linear_combination Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm v
  have heC : c - t * q * d = e * E := by
    apply mul_right_cancel₀ hD.ne'
    calc
      _ = e * (E * D) + c * (D - t ^ 2 * d ^ 2 - e ^ 2) := by
        linear_combination -t * d * hqD - e * hED
      _ = _ := by rw [hd, he]; dsimp only [D]; ring
  have hqSq : q ^ 2 * D + t ^ 2 - s ^ 2 = 2 * t * q * c * d := by
    apply mul_right_cancel₀ hD.ne'
    have h := congrArg (fun b : ℝ => b ^ 2) hqD
    change (q * D) ^ 2 = (s * e * f + t * c * d) ^ 2 at h
    have hprod₁ : (s * e * f) ^ 2 = s ^ 2 * (1 - t ^ 2) * (1 - m * t ^ 2) := by
      rw [mul_pow, mul_pow, he, hf]
    have hprod₂ : (t * c * d) ^ 2 = t ^ 2 * (1 - s ^ 2) * (1 - m * s ^ 2) := by
      rw [mul_pow, mul_pow, hc, hd]
    have hcross : (q * D) ^ 2 - 2 * t * (q * D) * c * d =
        (s * e * f) ^ 2 - (t * c * d) ^ 2 := by
      linear_combination h - 2 * t * c * d * hqD
    rw [hprod₁, hprod₂] at hcross
    dsimp only [D] at hcross ⊢
    linear_combination hcross
  let A := s ^ 2
  let B := t ^ 2
  let C := q ^ 2
  let L := A + B + C - m * A * B * C
  have hL : L - 2 * A = 2 * t * q * c * d := by
    dsimp only [L, A, B, C, D] at hqSq ⊢
    linear_combination hqSq
  have hLsq : L ^ 2 = 4 * (A * B + B * C + C * A - (1 + m) * A * B * C) := by
    have h := congrArg (fun b : ℝ => b ^ 2) hL
    change (L - 2 * A) ^ 2 = (2 * t * q * c * d) ^ 2 at h
    rw [mul_pow, mul_pow, mul_pow, hc, hd] at h
    dsimp only [L, A, B, C] at h ⊢
    linear_combination h
  have hLcos : L / 2 = 1 - c * e * E := by
    have he' : c * (c - t * q * d) = c * (e * E) := congrArg (c * ·) heC
    have hcsq : c ^ 2 = 1 - A := hc
    linear_combination hL / 2 - he' + hcsq
  have hw : correctionEndpoint m n u v = (1 - n * L / 2) / (s * t * q) := by
    change (1 - n * s ^ 2) / (s * t * q) - n * c * d / s = _
    have hs' : s ≠ 0 := hs
    have ht' : t ≠ 0 := ht
    have hq' : q ≠ 0 := hq
    field_simp [hs', ht', hq']
    linear_combination n * hL
  refine ⟨?_, ?_⟩
  · rw [hw, div_pow, mul_pow, mul_pow]
    have hs' : s ≠ 0 := hs
    have ht' : t ≠ 0 := ht
    have hq' : q ≠ 0 := hq
    dsimp only [γ, δ]
    field_simp [hs', ht', hq']
    dsimp only [L, A, B, C] at hLsq ⊢
    linear_combination -(n ^ 2) * hLsq
  · rw [hw]
    change _ = (1 - n * (1 - c * e * E)) / _
    rw [show n * L / 2 = n * (L / 2) by ring, hLcos]

/-- On the first half of its real period, the Jacobi sine is positive. -/
private lemma jacobiSnOfParameter_pos_of_mem_Ioo {m u : ℝ} (hm : m < 1)
    (hu : u ∈ Ioo 0 (2 * Real.completeEllipticKOfParameter m)) :
    0 < Real.jacobiSnOfParameter u m := by
  have hA : StrictMono (fun v => Real.jacobiAmOfParameter v m) := by
    simp only [Real.jacobiAmOfParameter, hm, ↓reduceDIte]
    exact (Real.incompleteEllipticFOfParameterOrderIso hm).symm.strictMono
  have h0 := hA hu.1
  change Real.jacobiAmOfParameter 0 m < Real.jacobiAmOfParameter u m at h0
  rw [Real.jacobiAmOfParameter_zero hm] at h0
  have hπ := hA hu.2
  change Real.jacobiAmOfParameter u m < Real.jacobiAmOfParameter (2 * _) m at hπ
  rw [← zero_add (2 * _), Real.jacobiAmOfParameter_add_two_completeEllipticKOfParameter hm,
    Real.jacobiAmOfParameter_zero hm, zero_add] at hπ
  exact Real.sin_pos_of_pos_of_lt_pi h0 hπ

/-- The Jacobi cosine is positive up to its first positive zero. -/
private lemma jacobiCnOfParameter_pos_of_mem_Ioo {m u : ℝ} (hm : m < 1)
    (hu : u ∈ Ioo 0 (Real.completeEllipticKOfParameter m)) :
    0 < Real.jacobiCnOfParameter u m := by
  have hA : StrictMono (fun v => Real.jacobiAmOfParameter v m) := by
    simp only [Real.jacobiAmOfParameter, hm, ↓reduceDIte]
    exact (Real.incompleteEllipticFOfParameterOrderIso hm).symm.strictMono
  have h0 := hA hu.1
  change Real.jacobiAmOfParameter 0 m < Real.jacobiAmOfParameter u m at h0
  rw [Real.jacobiAmOfParameter_zero hm] at h0
  have hπ := hA hu.2
  change Real.jacobiAmOfParameter u m < Real.jacobiAmOfParameter (_ : ℝ) m at hπ
  rw [Real.jacobiAmOfParameter_completeEllipticKOfParameter hm] at hπ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩

/-- For (nle m<1), the quadratic tail endpoint in the third-kind correction is positive. -/
private lemma correctionEndpoint_pos_of_le {m n u v : ℝ} (hm0 : 0 ≤ m) (hm : m < 1)
    (hn : n ≤ m) (hu : u ∈ Ioo 0 (Real.completeEllipticKOfParameter m))
    (hs : 0 < Real.jacobiSnOfParameter u m) (ht : 0 < Real.jacobiSnOfParameter v m)
    (hq : 0 < Real.jacobiSnOfParameter (u + v) m) : 0 < correctionEndpoint m n u v := by
  let s := Real.jacobiSnOfParameter u m
  let c := Real.jacobiCnOfParameter u m
  let d := Real.jacobiDnOfParameter u m
  let t := Real.jacobiSnOfParameter v m
  let q := Real.jacobiSnOfParameter (u + v) m
  have hc : 0 < c := jacobiCnOfParameter_pos_of_mem_Ioo hm hu
  have hd : 0 < d := Real.jacobiDnOfParameter_pos hm u
  have hsw : 0 < characteristicWeight m n u := characteristicWeight_pos (hn.trans_lt hm) u
  have hstq : 0 < s * t * q := mul_pos (mul_pos hs ht) hq
  change 0 < characteristicWeight m n u / (s * t * q) - n * c * d / s
  by_cases hn0 : n ≤ 0
  · have hterm : n * c * d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn0 hc.le) hd.le
    exact sub_pos.mpr ((div_nonpos_of_nonpos_of_nonneg hterm hs.le).trans_lt (div_pos hsw hstq))
  have hmd : m * c < d := by
    have h₁ := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq u m
    have h₂ := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm u
    change s ^ 2 + c ^ 2 = 1 at h₁
    change m * s ^ 2 + d ^ 2 = 1 at h₂
    have hdiff : d ^ 2 - (m * c) ^ 2 = (1 - m) * (1 + m * c ^ 2) := by
      linear_combination h₂ - m * h₁
    have h : 0 < d ^ 2 - (m * c) ^ 2 := by rw [hdiff]; positivity
    apply lt_of_not_ge
    intro hge
    exact h.not_ge (sub_nonpos.mpr (pow_le_pow_left₀ hd.le hge 2))
  have hD : 0 < 1 - m * (s ^ 2 + c * d) := by
    have h := mul_pos hd (sub_pos.mpr hmd)
    have h₂ : m * s ^ 2 + d ^ 2 = 1 :=
      Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm u
    linarith
  have hN : 0 < 1 - n * (s ^ 2 + c * d) :=
    hD.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right hn (by positivity)) _)
  have ht1 : t ≤ 1 := Real.sin_le_one _
  have hq1 : q ≤ 1 := Real.sin_le_one _
  have hden : s * t * q ≤ s := by
    calc
      s * t * q = s * (t * q) := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul ht1 hq1 hq.le zero_le_one) hs.le
      _ = _ := mul_one _
  have hfrac : characteristicWeight m n u / s ≤ characteristicWeight m n u / (s * t * q) :=
    div_le_div_of_nonneg_left hsw.le hstq hden
  apply lt_of_lt_of_le (b := (1 - n * (s ^ 2 + c * d)) / s) (div_pos hN hs)
  rw [show (1 - n * (s ^ 2 + c * d)) / s =
    characteristicWeight m n u / s - n * c * d / s by unfold characteristicWeight; ring]
  exact sub_le_sub_right hfrac _

/-- The derivative of the incomplete third-kind integral in Jacobi time. -/
private lemma hasDerivAt_incompleteEllipticPiOfParameter_comp_am {m n : ℝ} (hm : m < 1)
    (hn : n < 1) (u : ℝ) :
    HasDerivAt (fun u => Real.incompleteEllipticPiOfParameter (Real.jacobiAmOfParameter u m) n m)
      (characteristicWeight m n u)⁻¹ u := by
  have h := (Real.hasDerivAt_incompleteEllipticPiOfParameter hn hm
    (Real.jacobiAmOfParameter u m)).comp u (Real.hasDerivAt_jacobiAmOfParameter hm u)
  refine h.congr_deriv ?_
  simp only [piIntegrand, characteristicWeight, Real.jacobiSnOfParameter]
  have hpos := TauCeti.one_sub_mul_sin_sq_pos hm (Real.jacobiAmOfParameter u m)
  rw [Real.rpow_neg hpos.le, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', mul_one]

/-- The slope of the correction endpoint follows from the derivative of the two Jacobi sines. -/
private lemma hasDerivAt_correctionEndpoint {m n u v : ℝ} (hm : m < 1)
    (hden : Real.jacobiSnOfParameter u m * Real.jacobiSnOfParameter v m *
        Real.jacobiSnOfParameter (u + v) m ≠ 0) :
    HasDerivAt (correctionEndpoint m n u)
      (-(characteristicWeight m n u) *
        (Real.jacobiSnOfParameter (u + v) m ^ 2 - Real.jacobiSnOfParameter v m ^ 2) /
        (Real.jacobiSnOfParameter u m * Real.jacobiSnOfParameter v m *
          Real.jacobiSnOfParameter (u + v) m) ^ 2) v := by
  have hv := Real.hasDerivAt_jacobiSnOfParameter hm v
  have hsum := (Real.hasDerivAt_jacobiSnOfParameter hm (u + v)).comp v
    ((hasDerivAt_id v).const_add u)
  have h := ((hasDerivAt_const v (Real.jacobiSnOfParameter u m)).mul hv).mul hsum
  have hD : HasDerivAt (fun v => Real.jacobiSnOfParameter u m *
        Real.jacobiSnOfParameter v m * Real.jacobiSnOfParameter (u + v) m)
      (Real.jacobiSnOfParameter (u + v) m ^ 2 - Real.jacobiSnOfParameter v m ^ 2) v := by
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_def, mul_one, zero_mul, zero_add]
    linear_combination jacobiSn_mul_additionSlope hm u v
  refine (((hasDerivAt_const v (characteristicWeight m n u)).div hD hden).sub_const
    (n * Real.jacobiCnOfParameter u m * Real.jacobiDnOfParameter u m /
      Real.jacobiSnOfParameter u m)).congr_deriv ?_
  simp only [zero_mul, zero_sub, neg_mul]

/-- A positive constant in the quadratic kernel also allows a negative integration endpoint. -/
private lemma hasDerivAt_quadraticTail_of_pos_constant {a δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun b => ∫ u in Ioi b, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹)
      (-((a ^ 2 + δ : ℝ) : ℂ)⁻¹) a := by
  let f : ℝ → ℂ := fun u => ((u ^ 2 + δ : ℝ) : ℂ)⁻¹
  let b := min a 0 - 1
  have hb : b < a := by
    dsimp only [b]
    linarith [min_le_left a 0]
  have hb₀ : b ≤ 0 := by
    dsimp only [b]
    linarith [min_le_right a 0]
  have hc : Continuous f := by
    dsimp only [f]
    exact (show Continuous (fun u : ℝ => ((u ^ 2 + δ : ℝ) : ℂ)) by fun_prop).inv₀
      (fun u => ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hδ).ne')
  have hi₀ : IntegrableOn f (Ioi 0) := by
    simpa only [f, Real.sqrt_zero, sub_zero] using
      (symmetricEllipticRC_eq_integral_quadratic_tail (x := 0) le_rfl hδ).1
  have hi₁ : IntegrableOn f (Ioc b 0) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi := hi₁.union hi₀
  rw [Ioc_union_Ioi_eq_Ioi hb₀] at hi
  exact hi.hasDerivAt_integral_Ioi hc.continuousAt hb

/-- The characteristic factor and three cosecants give the positive quadratic denominator. -/
private lemma symmetricCharacteristicProduct_eq {m n u v : ℝ}
    (hs : Real.jacobiSnOfParameter u m ≠ 0) (ht : Real.jacobiSnOfParameter v m ≠ 0)
    (hq : Real.jacobiSnOfParameter (u + v) m ≠ 0) :
    (1 / Real.jacobiSnOfParameter u m ^ 2 - n) *
        (1 / Real.jacobiSnOfParameter v m ^ 2 - n) *
        (1 / Real.jacobiSnOfParameter (u + v) m ^ 2 - n) =
      characteristicWeight m n u * characteristicWeight m n v * characteristicWeight m n (u + v) /
        (Real.jacobiSnOfParameter u m * Real.jacobiSnOfParameter v m *
          Real.jacobiSnOfParameter (u + v) m) ^ 2 := by
  rw [one_div_sn_sq_sub_eq_div_weight (n := n) hs,
    one_div_sn_sq_sub_eq_div_weight (n := n) ht,
    one_div_sn_sq_sub_eq_div_weight (n := n) hq,
    div_mul_div_comm, div_mul_div_comm, mul_pow, mul_pow]

/-- The correction endpoint tends to infinity as the variable Jacobi argument tends to zero. -/
private lemma tendsto_correctionEndpoint_zero {m n u : ℝ} (hm : m < 1) (hn : n < 1)
    (hu : u ∈ Ioo 0 (Real.completeEllipticKOfParameter m)) :
    Tendsto (correctionEndpoint m n u) (𝓝[>] 0) atTop := by
  let K := Real.completeEllipticKOfParameter m
  let s := Real.jacobiSnOfParameter u m
  let B := fun v => s * Real.jacobiSnOfParameter v m * Real.jacobiSnOfParameter (u + v) m
  have hK : 0 < K := hu.1.trans hu.2
  have hsn : Continuous (fun v => Real.jacobiSnOfParameter v m) :=
    Real.continuous_sin.comp (Real.continuous_jacobiAmOfParameter hm)
  have hB : Continuous B := (continuous_const.mul hsn).mul
    (hsn.comp (continuous_const.add continuous_id))
  have hB₀ : B 0 = 0 := by simp only [B, (jacobi_zero hm).1, mul_zero, zero_mul]
  have hlim : Tendsto B (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hB₀] using (hB.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hK)]
        with v hv hvK
      have hKu : u < K := hu.2
      have hKv : v < K := hvK
      have hs : 0 < s := jacobiSnOfParameter_pos_of_mem_Ioo hm ⟨hu.1, by
        change u < 2 * K; linarith⟩
      have ht : 0 < Real.jacobiSnOfParameter v m :=
        jacobiSnOfParameter_pos_of_mem_Ioo hm ⟨hv, by change v < 2 * K; linarith⟩
      have hq : 0 < Real.jacobiSnOfParameter (u + v) m :=
        jacobiSnOfParameter_pos_of_mem_Ioo hm
          ⟨add_pos hu.1 hv, by change u + v < 2 * K; linarith⟩
      exact mul_pos (mul_pos hs ht) hq
  have ha := characteristicWeight_pos (m := m) hn u
  have hh := tendsto_atTop_add_const_right _ (- (n * Real.jacobiCnOfParameter u m *
      Real.jacobiDnOfParameter u m / s))
      (Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hlim))
  refine hh.congr fun x => ?_
  simp only [B, s, Function.comp_def, correctionEndpoint, div_eq_mul_inv, sub_eq_add_neg]

end LegendreThirdKindAddition

open LegendreThirdKindAddition in
/-- The third-kind addition law for Jacobi arguments between zero and their first quarter-period.
The branch condition keeps the endpoint of the `R_C` correction positive. -/
theorem incompleteEllipticPiOfParameter_comp_jacobiAmOfParameter_add {m n u v : ℝ}
    (hm0 : 0 ≤ m) (hm : m < 1) (hn : n < 1)
    (hu : u ∈ Ioo 0 (Real.completeEllipticKOfParameter m))
    (hv : v ∈ Ioo 0 (Real.completeEllipticKOfParameter m))
    (hb : 0 < 1 - n * (1 - Real.jacobiCnOfParameter u m * Real.jacobiCnOfParameter v m *
      Real.jacobiCnOfParameter (u + v) m)) :
    let s := Real.jacobiSnOfParameter u m
    let t := Real.jacobiSnOfParameter v m
    let q := Real.jacobiSnOfParameter (u + v) m
    let γ := (1 / s ^ 2 - n) * (1 / t ^ 2 - n) * (1 / q ^ 2 - n)
    let δ := n * (1 - n) * (n - m)
    ((Real.incompleteEllipticPiOfParameter (Real.jacobiAmOfParameter u m) n m : ℝ) : ℂ) +
        ((Real.incompleteEllipticPiOfParameter (Real.jacobiAmOfParameter v m) n m : ℝ) : ℂ) =
      ((Real.incompleteEllipticPiOfParameter (Real.jacobiAmOfParameter (u + v) m) n m : ℝ) : ℂ) -
        (n : ℂ) * symmetricEllipticRC (γ - δ : ℝ) γ := by
  let K := Real.completeEllipticKOfParameter m
  let s := Real.jacobiSnOfParameter u m
  let S := fun x => Real.jacobiSnOfParameter x m
  let A := characteristicWeight m n
  let W := correctionEndpoint m n u
  let δ := n * (1 - n) * (n - m)
  let G := fun x => (1 / s ^ 2 - n) * (1 / S x ^ 2 - n) * (1 / S (u + x) ^ 2 - n)
  let C := fun x => ∫ y in Ioi x, ((y ^ 2 + δ : ℝ) : ℂ)⁻¹
  let P := fun x => (Real.incompleteEllipticPiOfParameter (Real.jacobiAmOfParameter x m) n m : ℂ)
  let F := fun x => P (u + x) - P x - (n : ℂ) * C (W x)
  have huK : 0 < K := hu.1.trans hu.2
  have hs : 0 < s :=
    jacobiSnOfParameter_pos_of_mem_Ioo hm ⟨hu.1, by linarith [hu.2]⟩
  have hS (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < S x :=
    jacobiSnOfParameter_pos_of_mem_Ioo hm ⟨hx.1, by have := hx.2; linarith⟩
  have hsum (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < S (u + x) :=
    jacobiSnOfParameter_pos_of_mem_Ioo hm ⟨add_pos hu.1 hx.1, by linarith [hu.2, hx.2]⟩
  have hG_product (x : ℝ) (hx : x ∈ Ioo 0 K) :
      G x = A u * A x * A (u + x) / (s * S x * S (u + x)) ^ 2 :=
    symmetricCharacteristicProduct_eq hs.ne' (hS x hx).ne' (hsum x hx).ne'
  have hG (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < G x := by
    rw [hG_product x hx]
    exact div_pos
      (mul_pos (mul_pos (characteristicWeight_pos hn u) (characteristicWeight_pos hn x))
        (characteristicWeight_pos hn (u + x)))
      (sq_pos_of_pos (mul_pos (mul_pos hs (hS x hx)) (hsum x hx)))
  have hW (x : ℝ) (hx : x ∈ Ioo 0 K) :
      G x - δ = W x ^ 2 ∧
        W x = (1 - n * (1 - Real.jacobiCnOfParameter u m * Real.jacobiCnOfParameter x m *
          Real.jacobiCnOfParameter (u + x) m)) / (s * S x * S (u + x)) :=
    correctionEndpoint_relations hm hs.ne' (hS x hx).ne' (hsum x hx).ne'
  have hP (x : ℝ) : HasDerivAt P (((A x)⁻¹ : ℝ) : ℂ) x :=
    (hasDerivAt_incompleteEllipticPiOfParameter_comp_am hm hn x).ofReal_comp
  have hF (x : ℝ) (hx : x ∈ Ioo 0 K) : HasDerivAt F 0 x := by
    have hSx := hS x hx
    have hsumx := hsum x hx
    have hb : 0 < s * S x * S (u + x) := mul_pos (mul_pos hs hSx) hsumx
    have hδ : W x ^ 2 + δ = G x := by linear_combination -(hW x hx).1
    have hC : HasDerivAt C (-((W x ^ 2 + δ : ℝ) : ℂ)⁻¹) (W x) := by
      rcases lt_or_ge m n with hlt | hle
      · exact hasDerivAt_quadraticTail_of_pos_constant
          (mul_pos (mul_pos (hm0.trans_lt hlt) (sub_pos.mpr hn)) (sub_pos.mpr hlt))
      · exact ThirdKindAddition.hasDerivAt_quadraticTail
          (correctionEndpoint_pos_of_le hm0 hm hle hu hs hSx hsumx)
          (by rw [hδ]; exact hG x hx)
    have hA := ((hP (u + x)).scomp x ((hasDerivAt_id x).const_add u)).sub (hP x)
    have hB := (hC.scomp x (hasDerivAt_correctionEndpoint hm hb.ne')).const_mul (n : ℂ)
    refine (hA.sub hB).congr_deriv ?_
    simp only [one_smul, Complex.real_smul, hδ]
    have hcalc : (A (u + x))⁻¹ - (A x)⁻¹ -
        n * ((-(A u) * (S (u + x) ^ 2 - S x ^ 2) / (s * S x * S (u + x)) ^ 2) *
          (-(G x)⁻¹)) = 0 := by
      rw [hG_product x hx]
      have ha₁ : A u ≠ 0 := (characteristicWeight_pos hn u).ne'
      have ha₂ : A x ≠ 0 := (characteristicWeight_pos hn x).ne'
      have ha₃ : A (u + x) ≠ 0 := (characteristicWeight_pos hn (u + x)).ne'
      field_simp [ha₁, ha₂, ha₃, hb.ne']
      dsimp only [A, characteristicWeight, S]
      ring
    exact_mod_cast hcalc
  have hconst (x : ℝ) (hx : x ∈ Ioo 0 K) : F x = F v :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) K).isPreconnected
      (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hF t ht).deriv) hx hv
  have hlimV : Tendsto F (𝓝[>] 0) (𝓝 (F v)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huK)] with x hx hK
    exact (hconst x ⟨hx, hK⟩).symm
  have hlimP : Tendsto F (𝓝[>] 0) (𝓝 (P u)) := by
    have h₁ : Tendsto (fun x => P (u + x)) (𝓝[>] 0) (𝓝 (P u)) := by
      have h : ContinuousAt (fun x : ℝ => u + x) 0 := continuousAt_const.add continuousAt_id
      simpa only [Function.comp_def, add_zero] using
        ((hP (u + 0)).continuousAt.tendsto.comp h.tendsto).mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto P (𝓝[>] 0) (𝓝 0) := by
      have h₀ : P 0 = 0 := by
        simp only [P, Real.jacobiAmOfParameter_zero hm,
          Real.incompleteEllipticPiOfParameter, intervalIntegral.integral_same, ofReal_zero]
      simpa only [h₀] using (hP 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h₃ := tendsto_integral_Ioi_zero (μ := volume)
      (f := fun y => ((y ^ 2 + δ : ℝ) : ℂ)⁻¹) (tendsto_correctionEndpoint_zero hm hn hu)
    simpa only [F, C, W, mul_zero, sub_zero] using (h₁.sub h₂).sub (h₃.const_mul (n : ℂ))
  have H := tendsto_nhds_unique hlimV hlimP
  have hw : 0 < W v := by
    rw [(hW v hv).2]
    exact div_pos hb (mul_pos (mul_pos hs (hS v hv)) (hsum v hv))
  have hRC := (symmetricEllipticRC_eq_integral_quadratic_tail
    (show 0 ≤ G v - δ by rw [(hW v hv).1]; positivity) (hG v hv)).2
  rw [(hW v hv).1, Real.sqrt_sq hw.le] at hRC
  have hcorrect : symmetricEllipticRC (G v - δ : ℝ) (G v) = C (W v) := by
    rw [(hW v hv).1, hRC]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    congr 2
    linear_combination (hW v hv).1
  change P u + P v = P (u + v) - (n : ℂ) * symmetricEllipticRC (G v - δ : ℝ) (G v)
  rw [hcorrect]
  change P (u + v) - P v - (n : ℂ) * C (W v) = P u at H
  linear_combination -H

end DLMF.EllipticIntegrals
