/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Lommel
public import DLMF.Struve.Basic.AngerWeber
public import DLMF.Struve.Basic.Functions
public import DLMF.ErrorFunctions.Basic.Functions
import DLMF.Struve.AngerWeber.IntegralAndSeries
import Carlson.Elliptic.Addition
import DLMF.Struve.Lommel
import DLMF.Struve.SeriesAndEquations
import DLMF.Bessel.ProductIntegral
import DLMF.Bessel.BesselIntegral
import DLMF.ErrorFunctions.Basic.Properties

/-!
# Anger and Weber functions: Lommel connections and half-integer orders (DLMF §11.10)

The Lommel functions at the orders needed for the Anger and Weber functions, the connections of
`𝐉_ν` and `𝐄_ν` with the Lommel functions, and the half-integer cases.

## Main definitions

* `angerFresnelPlus`, `angerFresnelMinus`: the sum and difference of the complex Fresnel
  integrals of DLMF 11.10.21.
* `weberM1`, `weberM2`: the numbers of terms in DLMF 11.10.24.

## Main results

* `angerJ_lommel`, `weberE_lommel`: DLMF 11.10.17–11.10.18.
* `angerJ_neg_one_half_eq_fresnel`, `angerJ_one_half_eq_fresnel`, `anger_weber_half`: the
  half-integer cases DLMF 11.10.19–11.10.20.
* `weberE_nat_even`: DLMF 11.10.22 for even order `2m`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Struve

open DLMF.Bessel DLMF.Confluent

/-- `(0, ν)` is a regular Lommel pair off the integers. -/
theorem lommelRegular_zero_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : LommelRegular 0 ν :=
  fun n => ⟨fun h => hν (2 * n + 1) (by push_cast; linear_combination -h),
    fun h => hν (-(2 * n + 1)) (by push_cast; linear_combination h)⟩

/-- `(-1, ν)` is a regular Lommel pair off the integers. -/
theorem lommelRegular_neg_one_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : LommelRegular (-1) ν :=
  fun n => ⟨fun h => hν (2 * n) (by push_cast; linear_combination -h),
    fun h => hν (-(2 * n)) (by push_cast; linear_combination h)⟩

/-- The Gamma factors of `s_{0,ν}` and `s_{-1,ν}` off the integers. -/
theorem lommel_Gamma_factors {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) :
    Gamma ((0 - ν + 1) / 2) * Gamma ((0 + ν + 1) / 2) = π / cos (π * ν / 2) ∧
    Gamma ((-1 - ν + 1) / 2) * Gamma ((-1 + ν + 1) / 2) = -2 * π / (ν * sin (π * ν / 2)) := by
  constructor
  · have h := Complex.Gamma_mul_Gamma_one_sub ((1 + ν) / 2)
    rw [show π * ((1 + ν) / 2) = π * ν / 2 + π / 2 by ring, Complex.sin_add_pi_div_two,
      show 1-(1+ν)/2 = (0-ν+1)/2 by ring, show (1+ν)/2 = (0+ν+1)/2 by ring] at h
    rw [mul_comm, h]
  · have hν0 : ν ≠ 0 := by simpa using hν 0
    have h2 : -ν / 2 ≠ 0 := by
      intro h; apply hν0; linear_combination -2 * h
    have h := Complex.Gamma_mul_Gamma_one_sub (ν / 2)
    have ha := Complex.Gamma_add_one (-ν / 2) h2
    have hs := sin_pi_mul_ne_zero_of_not_int (not_int_half hν)
    rw [show -ν / 2 + 1 = 1 - ν / 2 by ring] at ha
    rw [show (-1 - ν + 1) / 2 = -ν / 2 by ring, show (-1 + ν + 1) / 2 = ν / 2 by ring]
    rw [ha] at h
    have h' := (eq_div_iff hs).1 h
    rw [show π * ν / 2 = π * (ν / 2) by ring, eq_div_iff (mul_ne_zero hν0 hs)]
    linear_combination (-2:ℂ) * h'

/-- `s_{0,ν}` and `s_{-1,ν}` as regularized `₁F₂` functions off the integers. -/
theorem lommel_zero_neg_one_regularized {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    lommelS 0 ν z = z / 2 * (π / (2 * cos (π * ν / 2)))*
      regularizedHGFun {1} {ν / 2 + 3 / 2, -ν / 2 + 3 / 2} (-z ^ 2 / 4) ∧
    lommelS (-1) ν z = -π / (2 * ν * sin (π * ν / 2))*
      regularizedHGFun {1} {ν / 2 + 1, -ν / 2 + 1} (-z ^ 2 / 4) := by
  obtain ⟨hG0, hG1⟩ := lommel_Gamma_factors hν
  constructor
  · rw [lommelS_eq_regularized (lommelRegular_zero_of_not_int hν), hG0, zero_add, cpow_one,
      show (0 - ν + 3) / 2 = -ν / 2 + 3 / 2 by ring, show (0 + ν + 3) / 2 = ν / 2 + 3 / 2 by ring,
      Multiset.pair_comm]
    ring
  · rw [lommelS_eq_regularized (lommelRegular_neg_one_of_not_int hν), hG1, neg_add_cancel,
      cpow_zero, show (-1-ν+3)/2 = -ν/2+1 by ring, show (-1+ν+3)/2 = ν/2+1 by ring,
      Multiset.pair_comm]
    ring

/-- For non-integer `ν`, `𝐉_ν(z) = (sin πν/π) (S_{0,ν}(z) - ν S_{-1,ν}(z))` (DLMF 11.10.17). -/
@[dlmf 11.10.E17]
theorem angerJ_lommel {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {z : ℂ} :
    angerJ ν z = sin (π * ν) / π * (lommelS 0 ν z - ν * lommelS (-1) ν z) := by
  obtain ⟨h0, h1⟩ := lommel_zero_neg_one_regularized hν z
  have hν0 : ν ≠ 0 := by simpa using hν 0
  have hs := sin_pi_mul_ne_zero_of_not_int (not_int_half hν)
  have hc : cos (π * ν / 2) ≠ 0 := by
    have := sin_pi_mul_ne_zero_of_not_int (not_int_half_add hν)
    rwa [show π * ((1 + ν) / 2) = π * ν / 2 + π / 2 by ring, Complex.sin_add_pi_div_two] at this
  rw [show π * (ν / 2) = π * ν / 2 by ring] at hs
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [angerJ_series, angerS1_eq_regularized, angerS2_eq_regularized, h0, h1,
    show π * ν = 2 * (π * ν / 2) by ring, Complex.sin_two_mul]
  field_simp
  ring

/-- For non-integer `ν`, `𝐄_ν(z) = -((1 + cos πν)/π) S_{0,ν}(z) - (ν/π)(1 - cos πν) S_{-1,ν}(z)`
(DLMF 11.10.18). -/
@[dlmf 11.10.E18]
theorem weberE_lommel {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {z : ℂ} :
    weberE ν z = -(1+cos (π*ν))/π*lommelS 0 ν z-ν/π*(1-cos (π*ν))*lommelS (-1) ν z := by
  obtain ⟨h0, h1⟩ := lommel_zero_neg_one_regularized hν z
  have hν0 : ν ≠ 0 := by simpa using hν 0
  have hs := sin_pi_mul_ne_zero_of_not_int (not_int_half hν)
  have hc : cos (π * ν / 2) ≠ 0 := by
    have := sin_pi_mul_ne_zero_of_not_int (not_int_half_add hν)
    rwa [show π * ((1 + ν) / 2) = π * ν / 2 + π / 2 by ring, Complex.sin_add_pi_div_two] at this
  rw [show π * (ν / 2) = π * ν / 2 by ring] at hs
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsc := Complex.sin_sq_add_cos_sq (π * ν / 2)
  rw [weberE_series, angerS1_eq_regularized, angerS2_eq_regularized, h0, h1,
    show π * ν = 2 * (π * ν / 2) by ring, Complex.cos_two_mul]
  field_simp
  linear_combination (4 * cos (π * ν / 2) *
    regularizedHGFun {1} {(ν + 2) / 2, (-ν + 2) / 2} (-(z ^ 2 / 4))) * hsc

/-- The sum of the complex Fresnel cosine and sine integrals used in half-integer Anger formulas. -/
@[expose,
  dlmf 11.10.E21]
def angerFresnelPlus (z : ℂ) : ℂ :=
  fresnelC z + fresnelS z

/-- The difference of the complex Fresnel cosine and sine integrals used in half-integer Anger
formulas. -/
@[expose,
  dlmf 11.10.E21]
def angerFresnelMinus (z : ℂ) : ℂ :=
  fresnelC z - fresnelS z

/-- Weighted derivative identity `z 𝐉_ν' + ν 𝐉_ν = z 𝐉_{ν-1} + sin(πν)/π` away from the origin. -/
theorem angerHalf_weighted_add (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z*deriv (angerJ ν) z+(1:ℂ)*ν*angerJ ν z = (1:ℂ)*z*angerJ (ν-1) z+(1:ℂ)*(sin (π*ν))/π := by
  rw [(hasDerivAt_angerJ_shift ν z).deriv]
  have := angerJ_recurrence ν hz
  rw [show angerJ (ν+1) z = 2*ν/z*angerJ ν z-2/(π*z)*(sin (π*ν))-angerJ (ν-1) z by
    linear_combination this]
  field_simp
  ring

/-- Weighted derivative identity `z 𝐉_ν' - ν 𝐉_ν = -z 𝐉_{ν+1} - sin(πν)/π` away from the
origin. -/
theorem angerHalf_weighted_sub (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (angerJ ν) z + (-1:ℂ) * ν * angerJ ν z =
      (-1:ℂ) * z * angerJ (ν - (-1)) z + (-1:ℂ) * (sin (π * ν)) / π := by
  rw [(hasDerivAt_angerJ_shift ν z).deriv, sub_neg_eq_add]
  have := angerJ_recurrence ν hz
  rw [show angerJ (ν-1) z = 2*ν/z*angerJ ν z-2/(π*z)*(sin (π*ν))-angerJ (ν+1) z by
    linear_combination this]
  field_simp
  ring

/-- Defect of DLMF 11.10.20, scaled by `√(πx/2)`, on the real line. -/
@[expose]
noncomputable def angerHalfDefectF (x : ℝ) : ℂ :=
  (Real.sqrt (π * x / 2) : ℂ) * angerJ (1 / 2) x -
    (angerFresnelPlus (Real.sqrt (2 * x / π)) * sin x +
      angerFresnelMinus (Real.sqrt (2 * x / π)) * cos x)

/-- Defect of DLMF 11.10.19, scaled by `√(πx/2)`, on the real line. -/
@[expose]
noncomputable def angerHalfDefectG (x : ℝ) : ℂ :=
  (Real.sqrt (π * x / 2) : ℂ) * angerJ (-1 / 2) x -
    (angerFresnelPlus (Real.sqrt (2 * x / π)) * cos x -
      angerFresnelMinus (Real.sqrt (2 * x / π)) * sin x)

/-- `d/dx √(cx) = √(cx)/(2x)` for `c, x > 0`, as a complex-valued function. -/
theorem hasDerivAt_sqrt_mul (c : ℝ) (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (Real.sqrt (c * x) : ℂ))
      ((Real.sqrt (c * x) : ℂ) / (2 * x)) x := by
  have h := ((Real.hasDerivAt_sqrt (by positivity : c * x ≠ 0)).comp x
    ((hasDerivAt_id x).const_mul c)).ofReal_comp
  refine h.congr_deriv ?_
  have hs : Real.sqrt (c * x) ^ 2 = c * x := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (c * x) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h0 : ((Real.sqrt (c * x)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have : ((Real.sqrt (c * x)) : ℂ) ^ 2 = c * x := by exact_mod_cast hs
  push_cast
  field_simp
  linear_combination -this

/-- Derivatives of `C(√(2x/π))` and `S(√(2x/π))`. -/
theorem hasDerivAt_fresnel_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => fresnelC (Real.sqrt (2 * x / π)))
        (cos x * ((Real.sqrt (2 * x / π) : ℂ) / (2 * x))) x ∧
      HasDerivAt (fun x : ℝ => fresnelS (Real.sqrt (2 * x / π)))
        (sin x * ((Real.sqrt (2 * x / π) : ℂ) / (2 * x))) x := by
  have hw := hasDerivAt_sqrt_mul (2 / π) (by positivity) hx
  simp only [show ∀ y : ℝ, 2 / π * y = 2 * y / π from fun y => by ring] at hw
  have hw2 : π * ((Real.sqrt (2 * x / π) : ℝ) : ℂ) ^ 2 / 2 = x := by
    have : Real.sqrt (2 * x / π) ^ 2 = 2 * x / π := Real.sq_sqrt (by positivity)
    have h' : ((Real.sqrt (2 * x / π) : ℝ) : ℂ) ^ 2 = 2 * x / π := by exact_mod_cast this
    rw [h']
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  constructor
  · have := (hasDerivAt_fresnelC _).comp x hw
    rwa [hw2] at this
  · have := (hasDerivAt_fresnelS _).comp x hw
    rwa [hw2] at this

/-- `sin(π/2) = 1` in complex form. -/
theorem sin_pi_mul_half_complex : sin (π * (1 / 2 : ℂ)) = 1 := by
  rw [show π * (1 / 2 : ℂ) = (π / 2 : ℝ) by push_cast; ring, ← ofReal_sin, Real.sin_pi_div_two]
  simp

/-- `2√(πx/2) = π√(2x/π)`. -/
theorem two_mul_sqrt_eq_pi_mul_sqrt (x : ℝ) :
    2 * (Real.sqrt (π * x / 2) : ℂ) = π * Real.sqrt (2 * x / π) := by
  have h : 2 * Real.sqrt (π * x / 2) = π * Real.sqrt (2 * x / π) := by
    rw [← Real.sqrt_sq (zero_le_two : (0:ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two,
      Real.sqrt_sq Real.pi_pos.le]
    congr 1
    have := Real.pi_pos
    field_simp
  exact_mod_cast h

/-- The scaled defects satisfy `F' = G`. -/
theorem hasDerivAt_angerHalfDefectF {x : ℝ} (hx : 0 < x) :
    HasDerivAt angerHalfDefectF (angerHalfDefectG x) x := by
  have hs := hasDerivAt_sqrt_mul (π / 2) (by positivity) hx
  simp only [show ∀ y : ℝ, π / 2 * y = π * y / 2 from fun y => by ring] at hs
  have ha := (differentiable_angerJ (1 / 2) (x : ℂ)).hasDerivAt.comp_ofReal
  obtain ⟨hC, hS⟩ := hasDerivAt_fresnel_sqrt hx
  have hsin := (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal
  have hcos := (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal
  have h := (hs.mul ha).sub (((hC.add hS).mul hsin).add ((hC.sub hS).mul hcos))
  unfold angerHalfDefectF
  refine h.congr_deriv ?_
  have hw := angerHalf_weighted_add (1 / 2) (ofReal_ne_zero.2 hx.ne')
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, sin_pi_mul_half_complex] at hw
  have hsw := two_mul_sqrt_eq_pi_mul_sqrt x
  have htrig := sin_sq_add_cos_sq (x : ℂ)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  unfold angerHalfDefectG angerFresnelPlus angerFresnelMinus
  simp only [Pi.add_apply, Pi.sub_apply]
  set s : ℂ := (Real.sqrt (π * x / 2) : ℂ)
  set w : ℂ := (Real.sqrt (2 * x / π) : ℂ)
  set D := deriv (angerJ (1 / 2)) (x : ℂ)
  have hD : D = (x * angerJ (-1 / 2) x + 1 / π - angerJ (1 / 2) x / 2) / x := by
    rw [eq_div_iff hx0]; linear_combination hw
  rw [hD]
  field_simp
  linear_combination hsw - π * w * htrig

/-- The scaled defects satisfy `G' = -F`. -/
theorem hasDerivAt_angerHalfDefectG {x : ℝ} (hx : 0 < x) :
    HasDerivAt angerHalfDefectG (-angerHalfDefectF x) x := by
  have hs := hasDerivAt_sqrt_mul (π / 2) (by positivity) hx
  simp only [show ∀ y : ℝ, π / 2 * y = π * y / 2 from fun y => by ring] at hs
  have ha := (differentiable_angerJ (-1 / 2) (x : ℂ)).hasDerivAt.comp_ofReal
  obtain ⟨hC, hS⟩ := hasDerivAt_fresnel_sqrt hx
  have hsin := (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal
  have hcos := (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal
  have h := (hs.mul ha).sub (((hC.add hS).mul hcos).sub ((hC.sub hS).mul hsin))
  unfold angerHalfDefectG
  refine h.congr_deriv ?_
  have hw := angerHalf_weighted_sub (-1 / 2) (ofReal_ne_zero.2 hx.ne')
  have hsn : sin (π * (-1 / 2 : ℂ)) = -1 := by
    rw [show π * (-1 / 2 : ℂ) = -(π * (1 / 2 : ℂ)) by ring, sin_neg, sin_pi_mul_half_complex]
  rw [show (-1 / 2 : ℂ) - (-1) = 1 / 2 by norm_num, hsn] at hw
  have hsw := two_mul_sqrt_eq_pi_mul_sqrt x
  have htrig := sin_sq_add_cos_sq (x : ℂ)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  unfold angerHalfDefectF angerFresnelPlus angerFresnelMinus
  simp only [Pi.add_apply, Pi.sub_apply]
  set s : ℂ := (Real.sqrt (π * x / 2) : ℂ)
  set w : ℂ := (Real.sqrt (2 * x / π) : ℂ)
  set D := deriv (angerJ (-1 / 2)) (x : ℂ)
  have hD : D = (-(x * angerJ (1 / 2) x) + 1 / π - angerJ (-1 / 2) x / 2) / x := by
    rw [eq_div_iff hx0]; linear_combination hw
  rw [hD]
  field_simp
  linear_combination hsw - π * w * htrig

/-- Continuity of the defect `F`. -/
theorem continuous_angerHalfDefectF : Continuous angerHalfDefectF := by
  have h1 : Continuous fun x : ℝ => angerJ (1 / 2) x :=
      (differentiable_angerJ _).continuous.comp continuous_ofReal
  have hw : Continuous fun x : ℝ => ((Real.sqrt (2 * x / π) : ℝ) : ℂ) :=
    continuous_ofReal.comp (by fun_prop)
  have hC := differentiable_fresnelC.continuous.comp hw
  have hS := differentiable_fresnelS.continuous.comp hw
  unfold angerHalfDefectF angerFresnelPlus angerFresnelMinus
  exact ((continuous_ofReal.comp (by fun_prop)).mul h1).sub
    (((hC.add hS).mul (by fun_prop)).add ((hC.sub hS).mul (by fun_prop)))

/-- Continuity of the defect `G`. -/
theorem continuous_angerHalfDefectG : Continuous angerHalfDefectG := by
  have h1 : Continuous fun x : ℝ => angerJ (-1 / 2) x :=
    (differentiable_angerJ _).continuous.comp continuous_ofReal
  have hw : Continuous fun x : ℝ => ((Real.sqrt (2 * x / π) : ℝ) : ℂ) :=
    continuous_ofReal.comp (by fun_prop)
  have hC := differentiable_fresnelC.continuous.comp hw
  have hS := differentiable_fresnelS.continuous.comp hw
  unfold angerHalfDefectG angerFresnelPlus angerFresnelMinus
  exact ((continuous_ofReal.comp (by fun_prop)).mul h1).sub
    (((hC.add hS).mul (by fun_prop)).sub ((hC.sub hS).mul (by fun_prop)))

/-- Both defects vanish at the origin. -/
theorem angerHalfDefect_zero : angerHalfDefectF 0 = 0 ∧ angerHalfDefectG 0 = 0 := by
  simp [angerHalfDefectF, angerHalfDefectG, angerFresnelPlus, angerFresnelMinus,
    fresnelC, fresnelS]

/-- A function on `[0, ∞)` with zero derivative on `(0, ∞)` and continuous at `0` is constant. -/
theorem angerHalf_eq_of_hasDerivAt_zero {u : ℝ → ℂ} (hu : Continuous u)
    (hd : ∀ x, 0 < x → HasDerivAt u 0 x) {x : ℝ} (hx : 0 < x) : u x = u 0 := by
  have hconst : ∀ y, 0 < y → u y = u x := fun y hy =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  have ht : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht' : Tendsto u (𝓝[>] 0) (𝓝 (u x)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique ht' ht

/-- Both defects vanish on `(0, ∞)`: `F cos - G sin` and `F sin + G cos` are constant. -/
theorem angerHalfDefect_eq_zero {x : ℝ} (hx : 0 < x) :
    angerHalfDefectF x = 0 ∧ angerHalfDefectG x = 0 := by
  set u : ℝ → ℂ := fun y => angerHalfDefectF y * cos y - angerHalfDefectG y * sin y
  set v' : ℝ → ℂ := fun y => angerHalfDefectF y * sin y + angerHalfDefectG y * cos y
  have hsin (y : ℝ) := (Complex.hasDerivAt_sin (y : ℂ)).comp_ofReal
  have hcos (y : ℝ) := (Complex.hasDerivAt_cos (y : ℂ)).comp_ofReal
  have hu : ∀ y, 0 < y → HasDerivAt u 0 y := fun y hy => by
    have := ((hasDerivAt_angerHalfDefectF hy).mul (hcos y)).sub
      ((hasDerivAt_angerHalfDefectG hy).mul (hsin y))
    refine this.congr_deriv ?_
    ring
  have hv : ∀ y, 0 < y → HasDerivAt v' 0 y := fun y hy => by
    have := ((hasDerivAt_angerHalfDefectF hy).mul (hsin y)).add
      ((hasDerivAt_angerHalfDefectG hy).mul (hcos y))
    refine this.congr_deriv ?_
    ring
  have hcu : Continuous u := by
    exact (continuous_angerHalfDefectF.mul (by fun_prop)).sub
      (continuous_angerHalfDefectG.mul (by fun_prop))
  have hcv : Continuous v' := by
    exact (continuous_angerHalfDefectF.mul (by fun_prop)).add
      (continuous_angerHalfDefectG.mul (by fun_prop))
  have hu0 := angerHalf_eq_of_hasDerivAt_zero hcu hu hx
  have hv0 := angerHalf_eq_of_hasDerivAt_zero hcv hv hx
  obtain ⟨hF0, hG0⟩ := angerHalfDefect_zero
  simp only [u, v', hF0, hG0, zero_mul, sub_zero, add_zero] at hu0 hv0
  have htrig := sin_sq_add_cos_sq (x : ℂ)
  constructor
  · linear_combination cos (x : ℂ) * hu0 + sin (x : ℂ) * hv0 +
      -angerHalfDefectF x * htrig
  · linear_combination -sin (x : ℂ) * hu0 + cos (x : ℂ) * hv0 +
      -angerHalfDefectG x * htrig

/-- `r^{-1/2} = (√r)⁻¹` for `r ≥ 0`. -/
theorem ofReal_cpow_neg_half {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt r : ℂ))⁻¹ := by
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg, Carlson.ofReal_cpow_half hr]

/-- Positive reals accumulate at `1` in the punctured complex neighbourhood. -/
theorem frequently_ofReal_pos {P : ℂ → Prop} (hP : ∀ x : ℝ, 0 < x → P x) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), P z := by
  have hu : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
      rw [add_zero] at this
      have h2 := (continuous_ofReal.tendsto _).comp this
      simpa [Function.comp_def] using h2
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  exact hu.frequently (Frequently.of_forall fun n => hP _ (by positivity))

/-- The Fresnel right-hand sides of DLMF 11.10.19–20 are holomorphic on the slit plane. -/
theorem differentiableOn_angerHalf_rhs (A B : ℂ → ℂ) (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) :
    DifferentiableOn ℂ (fun z : ℂ => (π * z / 2) ^ (-1 / 2:ℂ) *
      (angerFresnelPlus ((2*z/π)^(1/2:ℂ)) * A z - angerFresnelMinus ((2*z/π)^(1/2:ℂ)) * B z))
      slitPlane := by
  intro z hz
  have h1 : π * z / 2 ∈ slitPlane := by
    have := TauCeti.ofReal_mul_mem_slitPlane (by positivity : (0:ℝ) < π / 2) hz
    convert this using 1; push_cast; ring
  have h2 : 2 * z / π ∈ slitPlane := by
    have := TauCeti.ofReal_mul_mem_slitPlane (by positivity : (0:ℝ) < 2 / π) hz
    convert this using 1; push_cast; ring
  have hc1 : DifferentiableAt ℂ (fun z : ℂ => (π * z / 2) ^ (-1 / 2:ℂ)) z :=
    DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) h1
  have hc2 : DifferentiableAt ℂ (fun z : ℂ => (2 * z / π) ^ (1 / 2:ℂ)) z :=
    DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) h2
  have hP : DifferentiableAt ℂ (fun z : ℂ => angerFresnelPlus ((2 * z / π) ^ (1 / 2:ℂ))) z := by
    unfold angerFresnelPlus
    exact ((differentiable_fresnelC _).comp z hc2).add ((differentiable_fresnelS _).comp z hc2)
  have hM : DifferentiableAt ℂ (fun z : ℂ => angerFresnelMinus ((2 * z / π) ^ (1 / 2:ℂ))) z := by
    unfold angerFresnelMinus
    exact ((differentiable_fresnelC _).comp z hc2).sub ((differentiable_fresnelS _).comp z hc2)
  exact (hc1.mul ((hP.mul (hA z)).sub (hM.mul (hB z)))).differentiableWithinAt

/-- The slit plane is preconnected. -/
theorem isPreconnected_slitPlane' : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- `J_{-1/2}(z) = (πz/2)^{-1/2} (C⁺(√(2z/π)) cos z - C⁻(√(2z/π)) sin z)` on
the slit plane, with the Fresnel-type integrals `angerFresnelPlus`, `angerFresnelMinus`
(DLMF 11.10.19). -/
@[dlmf 11.10.E19]
theorem angerJ_neg_one_half_eq_fresnel {z : ℂ} (hz : z ∈ slitPlane) :
    angerJ (-1/2) z = (π*z/2)^(-1/2:ℂ)*(angerFresnelPlus ((2*z/π)^(1/2:ℂ))*cos z-angerFresnelMinus
        ((2 * z / π) ^ (1 / 2:ℂ)) * sin z) := by
  have hf : AnalyticOnNhd ℂ (angerJ (-1 / 2)) slitPlane :=
    (analyticOnNhd_univ_iff_differentiable.2 (differentiable_angerJ _)).mono (subset_univ _)
  have hg := (differentiableOn_angerHalf_rhs cos sin differentiable_cos
      differentiable_sin).analyticOnNhd
    isOpen_slitPlane
  refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_slitPlane' one_mem_slitPlane
    (frequently_ofReal_pos fun x hx => ?_) hz
  have h := (angerHalfDefect_eq_zero hx).2
  unfold angerHalfDefectG at h
  have hs0 : (Real.sqrt (π * x / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [show π * (x : ℂ) / 2 = ((π * x / 2 : ℝ) : ℂ) by push_cast; ring,
    show 2 * (x : ℂ) / π = ((2 * x / π : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_neg_half (by positivity), Carlson.ofReal_cpow_half (by positivity),
    eq_inv_mul_iff_mul_eq₀ hs0]
  linear_combination h

/-- `J_{1/2}(z) = (πz/2)^{-1/2} (C⁺(√(2z/π)) sin z + C⁻(√(2z/π)) cos z)` on the
slit plane, with the Fresnel-type integrals `angerFresnelPlus`, `angerFresnelMinus`
(DLMF 11.10.20). -/
@[dlmf 11.10.E20]
theorem angerJ_one_half_eq_fresnel {z : ℂ} (hz : z ∈ slitPlane) :
    angerJ (1/2) z = (π*z/2)^(-1/2:ℂ)*(angerFresnelPlus ((2*z/π)^(1/2:ℂ))*sin z+angerFresnelMinus
        ((2 * z / π) ^ (1 / 2:ℂ)) * cos z) := by
  have hf : AnalyticOnNhd ℂ (angerJ (1 / 2)) slitPlane :=
    (analyticOnNhd_univ_iff_differentiable.2 (differentiable_angerJ _)).mono (subset_univ _)
  have hg := (differentiableOn_angerHalf_rhs sin (fun z => -cos z) differentiable_sin
    differentiable_cos.neg).analyticOnNhd isOpen_slitPlane
  have key := hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_slitPlane'
    one_mem_slitPlane (frequently_ofReal_pos fun x hx => ?_) hz
  · rw [key]; ring
  have h := (angerHalfDefect_eq_zero hx).1
  unfold angerHalfDefectF at h
  have hs0 : (Real.sqrt (π * x / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [show π * (x : ℂ) / 2 = ((π * x / 2 : ℝ) : ℂ) by push_cast; ring,
    show 2 * (x : ℂ) / π = ((2 * x / π : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_neg_half (by positivity), Carlson.ofReal_cpow_half (by positivity),
    eq_inv_mul_iff_mul_eq₀ hs0]
  linear_combination h

/-- `𝐉_{-1/2}(z) = 𝐄_{1/2}(z)` and `𝐉_{1/2}(z) = -𝐄_{-1/2}(z)` (DLMF 11.10.19–11.10.20, the
first equalities). -/
@[dlmf 11.10.E19, dlmf 11.10.E20]
theorem anger_weber_half (z : ℂ) :
    angerJ (-1 / 2) z = weberE (1 / 2) z ∧ angerJ (1 / 2) z = -weberE (-1 / 2) z := by
  have hc : cos (π * (1 / 2:ℂ)) = 0 := by
    rw [show π * (1 / 2:ℂ) = (π / 2:ℝ) by push_cast; ring, ← ofReal_cos, Real.cos_pi_div_two]; simp
  have hs : sin (π * (1 / 2:ℂ)) = 1 := by
    rw [show π * (1 / 2:ℂ) = (π / 2:ℝ) by push_cast; ring, ← ofReal_sin, Real.sin_pi_div_two]; simp
  have h1 := weber_anger (1 / 2) z
  have h2 := anger_weber (1 / 2) z
  rw [hc, hs] at h1 h2
  rw [show (-1 / 2:ℂ) = -(1 / 2) by ring]
  constructor
  · linear_combination -h1
  · linear_combination h2

/-- The number of terms is `floor((n-1)/2) + 1` for positive `n`, and zero for `n = 0`.
These cases are combined by `(n + 1) / 2` in natural-number division. -/
@[expose,
  dlmf 11.10.E24]
def weberM1 (n : ℕ) : ℕ :=
  (n + 1) / 2

/-- Number of terms ceil((n-3)/2)+1 for n positive. -/
@[expose,
  dlmf 11.10.E24]
def weberM2 (n : ℕ) : ℕ :=
  n / 2

/-- `cos(nπ) = (-1)ⁿ` in `ℂ`. -/
theorem cos_nat_mul_pi_complex (n : ℕ) : cos ((n:ℂ) * π) = (-1) ^ n := by
  rw [show (n:ℂ) * π = ((n * π:ℝ):ℂ) by push_cast; ring, ← ofReal_cos, Real.cos_nat_mul_pi]
  push_cast; ring

/-- `Γ(1/2 + j) Γ(1/2 - j) = (-1)^j π`. -/
theorem Gamma_half_add_mul_Gamma_half_sub (j : ℕ) :
    Gamma (1 / 2 + j) * Gamma (1 / 2 - j) = (-1) ^ j * π := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + j)
  rw [show 1-(1/2+(j:ℂ)) = 1/2-j by ring, show (π:ℂ)*(1/2+j) = j*π + π/2 by ring,
    Complex.sin_add_pi_div_two, cos_nat_mul_pi_complex] at h
  rw [h]
  rcases neg_one_pow_eq_or ℂ j with h1 | h1 <;> rw [h1] <;> ring

/-- DLMF 11.10.22 for even order `2m`. -/
theorem weberE_nat_even (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE ((2 * m:ℕ):ℂ) z = -struveH ((2 * m:ℕ):ℂ) z + 1 / π*∑ k ∈ Finset.range m,
      Gamma (k+1/2)/Gamma (((2*m:ℕ):ℂ)+1/2-k)*(z/2)^(((2*m:ℕ):ℤ)-2*k-1) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_series]
  have hs : sin (π * ((2 * m:ℕ):ℂ) / 2) = 0 := by
    rw [show π * ((2 * m:ℕ):ℂ) / 2 = (m:ℂ) * π by push_cast; ring, Complex.sin_nat_mul_pi]
  have hc : cos (π * ((2 * m:ℕ):ℂ) / 2) = (-1) ^ m := by
    rw [show π * ((2 * m:ℕ):ℂ) / 2 = (m:ℂ) * π by push_cast; ring, cos_nat_mul_pi_complex]
  rw [hs, hc, zero_mul, zero_sub]
  set f : ℕ → ℂ := fun k => (-1)^k*(z/2)^(2*k+1)/(Gamma (k+((2*m:ℕ):ℂ)/2+3/2)*
    Gamma (k - ((2 * m:ℕ):ℂ) / 2 + 3 / 2))
  have h := hasSum_angerS2 ((2 * m:ℕ):ℂ) z
  rw [← hasSum_nat_add_iff' m] at h
  have hH : HasSum (fun k => f (k + m)) ((-1) ^ m * struveH ((2 * m:ℕ):ℂ) z) := by
    rw [struveH, show ((2 * m:ℕ):ℂ) + 1 = ((2 * m + 1:ℕ):ℂ) by push_cast; ring, cpow_natCast,
      ← mul_assoc]
    refine ((hasSum_struveHCore _ z).mul_left ((-1)^m*(z/2)^(2*m+1))).congr_fun fun k => ?_
    simp only [f, struveCoeff]
    rw [show ((k+m:ℕ):ℂ)+((2*m:ℕ):ℂ)/2+3/2 = (k:ℂ)+((2*m:ℕ):ℂ)+3/2 by push_cast; ring,
      show ((k + m:ℕ):ℂ) - ((2 * m:ℕ):ℂ) / 2 + 3 / 2 = (k:ℂ) + 3 / 2 by push_cast; ring]
    rw [show 2 * (k + m) + 1 = (2 * m + 1) + 2 * k by ring, pow_add, pow_add, pow_mul]
    ring
  have hu := h.unique hH
  have hsum : (-1) ^ m * ∑ i ∈ Finset.range m, f i = -(1 / π*∑ k ∈ Finset.range m,
      Gamma (k+1/2)/Gamma (((2*m:ℕ):ℂ)+1/2-k)*(z/2)^(((2*m:ℕ):ℤ)-2*k-1)) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + j + 1 := ⟨m - j - 1, by simp at hj; omega⟩
    rw [show k + j + 1 - 1 - j = k by omega]
    simp only [f]
    have hG := Gamma_half_add_mul_Gamma_half_sub j
    rw [show (k:ℂ)+((2*(k+j+1):ℕ):ℂ)/2+3/2 = ((2*(k+j+1):ℕ):ℂ)+1/2-j by push_cast; ring,
      show (k:ℂ) - ((2 * (k + j + 1):ℕ):ℂ) / 2 + 3 / 2 = 1 / 2 - j by push_cast; ring,
      show ((2*(k+j+1):ℕ):ℤ)-2*(j:ℤ)-1 = ((2*k+1:ℕ):ℤ) by push_cast; ring, zpow_natCast]
    have hG2 : Gamma (1 / 2 - (j:ℂ)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hG
      exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπ) hG.symm
    rw [show (j:ℂ) + 1 / 2 = 1 / 2 + j by ring]
    have hGi : (Gamma (1 / 2 - (j:ℂ)))⁻¹ = Gamma (1 / 2 + j) * ((-1:ℂ) ^ j * (π:ℂ))⁻¹ := by
      have hG1 : Gamma (1 / 2 + (j:ℂ)) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hG
        exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπ) hG.symm
      rw [← hG, mul_inv, ← mul_assoc, mul_inv_cancel₀ hG1, one_mul]
    rw [div_eq_mul_inv _ (_ * Gamma (1 / 2 - (j:ℂ))), mul_inv, hGi]
    rw [pow_add, pow_add, pow_one]
    have e : ((-1:ℂ)) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have e2 : ((-1:ℂ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    rw [sq, e, one_mul]
  have e : ((-1:ℂ)) ^ m * (-1) ^ m - 1 = 0 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination -(-1:ℂ) ^ m * hu - hsum - struveH ((2 * m:ℕ):ℂ) z * e

end DLMF.Struve

end
