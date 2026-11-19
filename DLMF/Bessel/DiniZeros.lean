/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Zeros
public import DLMF.Bessel.Basic.RegularizedSeries
public import DLMF.Bessel.Basic.SecondKind
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import DLMFMathlib.Analysis.ODE.Wronskian
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.WronskianZeros

/-!
# Reality, simplicity and orthogonality of Dini zeros

Temme, *Special Functions* (1996), Theorem 9.2 and Exercise 9.5(3),
pp. 241–242, 250, synopses TEM-09-11 and TEM-09-20. Removing the elementary
power gives an entire even function whose nonzero zeros can be studied
without a branch convention at the origin.
The derivative bridge follows from the first-order recurrence. Reality of the normalized
`J` zeros uses the proved Sturm identity, and Robin orthogonality follows from Lommel's
integral and the common boundary condition.
-/

public noncomputable section
open Complex MeasureTheory Filter Set
open scoped Real Topology Nat ComplexConjugate ContDiff
namespace DLMF.Bessel

/-- The normalized Dini function `(z/2)^(-ν)(A J_ν(z)+z J_ν'(z))`,
Temme Exercise 9.5(3), synopsis TEM-09-20. The explicit series extends to zero. -/
@[expose]
def diniNormalized (ν A : ℝ) (z : ℂ) : ℂ :=
  (A + ν : ℂ) * regularizedHGFun ∅ {(ν : ℂ) + 1} (-((z / 2) ^ 2)) -
    z ^ 2 / 2 * regularizedHGFun ∅ {(ν : ℂ) + 2} (-((z / 2) ^ 2))

/-- The defining even-series expression for Dini zeros, Temme Exercise 9.5(3). -/
theorem diniNormalized_def (ν A : ℝ) (z : ℂ) : diniNormalized ν A z =
    (A + ν : ℂ) * regularizedHGFun ∅ {(ν : ℂ) + 1} (-((z / 2) ^ 2)) -
      z ^ 2 / 2 * regularizedHGFun ∅ {(ν : ℂ) + 2} (-((z / 2) ^ 2)) := rfl

/-- The Dini combination away from the origin, Temme Exercise 9.5(3), TEM-09-20. -/
theorem cpow_mul_diniNormalized {ν A : ℝ} {z : ℂ} (hz : z ∈ slitPlane) :
    (z / 2) ^ (ν : ℂ) * diniNormalized ν A z =
      A * besselJ ν z + z * deriv (besselJ ν) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [(hasDerivAt_besselJ (ν := (ν : ℂ)) hz).deriv]
  simp only [diniNormalized, besselJ_eq_regularized,
    show -(z ^ 2 / 4) = -((z / 2) ^ 2) by ring,
    show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring]
  rw [cpow_add _ _ (div_ne_zero hz0 two_ne_zero), cpow_one]
  field_simp [hz0]
  ring

/-- On the principal analytic branch, a normalized Dini zero with Robin coefficient
zero is exactly a zero of the complex derivative of `J`, for every real order. -/
theorem diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero_of_mem_slitPlane
    (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    diniNormalized ν 0 z = 0 ↔ deriv (besselJ ν) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have heq := cpow_mul_diniNormalized (ν := ν) (A := 0) hz
  simp only [ofReal_zero, zero_mul, zero_add] at heq
  have hpref : (z / 2) ^ (ν : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz0 two_ne_zero))
  constructor
  · intro hD
    rw [hD, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hz0
  · intro hd
    rw [hd, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hpref

/-- With Robin coefficient zero, a positive normalized Dini zero is
exactly a zero of the complex derivative of `J_ν`. -/
theorem diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    diniNormalized ν 0 x = 0 ↔ deriv (besselJ ν) x = 0 := by
  exact diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero_of_mem_slitPlane ν (Or.inl hx)


/-- Nonzero zeros of the entire normalized `J` series are real,
Temme Theorem 9.2, pp. 241–242, synopsis TEM-09-11. -/
theorem im_eq_zero_of_normalized_besselJ_eq_zero {ν : ℝ} (hν : -1 < ν)
    {z : ℂ} (hz : z ≠ 0)
    (hJ : regularizedHGFun ∅ {(ν : ℂ) + 1} (-((z / 2) ^ 2)) = 0) : z.im = 0 := by
  have hp : (z / 2) ^ (ν : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz two_ne_zero))
  apply besselJ_im_eq_zero_of_eq_zero hν
  rw [besselJ_eq_regularized, show -(z ^ 2 / 4) = -((z / 2) ^ 2) by ring]
  exact (mul_eq_zero_iff_left hp).mpr hJ

/-- Reality of nonzero `J_ν` zeros on every power branch,
Temme Theorem 9.2, synopsis TEM-09-11. -/
theorem im_eq_zero_of_besselJ_eq_zero {ν : ℝ} (hν : -1 < ν)
    {z : ℂ} (hz : z ≠ 0) (hJ : besselJ ν z = 0) : z.im = 0 := by
  apply im_eq_zero_of_normalized_besselJ_eq_zero hν hz
  rw [besselJ_eq_regularized, show -(z ^ 2 / 4) = -((z / 2) ^ 2) by ring] at hJ
  exact (mul_eq_zero_iff_left (cpow_ne_zero_iff.mpr
    (Or.inl (div_ne_zero hz two_ne_zero)))).mp hJ

/-- For real order greater than `-1` and every real Robin coefficient, every complex
normalized Dini zero lies on the real or imaginary axis. -/
theorem re_eq_zero_or_im_eq_zero_of_diniNormalized_eq_zero {ν A : ℝ} (hν : -1 < ν) {z : ℂ}
    (hD : diniNormalized ν A z = 0) : z.re = 0 ∨ z.im = 0 := by
  let c : ℝ := ν + 1
  let P : ℂ := -((z / 2) ^ 2)
  have hc : 0 < c := by dsimp only [c]; linarith
  have hD' : ((A + ν : ℝ) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} P +
      2 * P * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} P = 0 := by
    have h := hD
    simp only [diniNormalized] at h
    dsimp only [c, P]
    push_cast
    rw [show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring]
    convert h using 1; ring
  have hconj0 : conj (regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} P) =
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (conj P) := (regularized0F1_conj c P).symm
  have hconj1 : conj (regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} P) =
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} (conj P) := by
    simpa only [ofReal_add, ofReal_one] using (regularized0F1_conj (c + 1) P).symm
  have hDc : ((A + ν : ℝ) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (conj P) +
      2 * conj P * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} (conj P) = 0 := by
    simpa only [map_add, map_mul, map_ofNat, conj_ofReal, hconj0, hconj1, map_zero] using
      congrArg (starRingEnd ℂ) hD'
  have hP : conj P = P := by
    apply conj_eq_of_regularized0F1_lommel_boundary_eq_zero (A := P) hc
    linear_combination (regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} P * hDc -
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (conj P) * hD') / 2
  have hParg : P = -(z ^ 2 / 4) := by dsimp only [P]; ring
  have hprod : z.re * z.im = 0 := by
    rw [hParg] at hP
    have h := congrArg Complex.im hP
    simp only [conj_im, neg_im, div_im, pow_two, mul_im] at h
    norm_num at h
    nlinarith
  exact mul_eq_zero.mp hprod

/-- Nonzero normalized Dini zeros are real under the sharp sign condition,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem im_eq_zero_of_diniNormalized_eq_zero {ν A : ℝ} (hν : -1 < ν)
    (hA : 0 ≤ A + ν) {z : ℂ} (hz : z ≠ 0) (hD : diniNormalized ν A z = 0) : z.im = 0 := by
  let c : ℝ := ν + 1
  let P : ℂ := -((z / 2) ^ 2)
  have hc : 0 < c := by dsimp only [c]; linarith
  have hD' : ((A + ν : ℝ) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} P +
      2 * P * regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} P = 0 := by
    have h := hD
    simp only [diniNormalized] at h
    dsimp only [c, P]
    push_cast
    rw [show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring]
    convert h using 1; ring
  have hParg : P = -(z ^ 2 / 4) := by dsimp only [P]; ring
  rcases re_eq_zero_or_im_eq_zero_of_diniNormalized_eq_zero hν hD with hre | him
  · have him : z.im ≠ 0 := by
      intro hi
      apply hz
      exact Complex.ext (by simpa using hre) (by simpa using hi)
    let y : ℝ := z.im ^ 2 / 4
    have hy : 0 < y := by dsimp only [y]; positivity
    have hzI : z = (z.im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
    have hyP : P = (y : ℂ) := by
      calc
        P = -(z ^ 2 / 4) := hParg
        _ = (z.im : ℂ) ^ 2 / 4 := by
          conv_lhs => rw [hzI, mul_pow, I_sq]
          ring
        _ = (y : ℂ) := by dsimp only [y]; push_cast; rfl
    obtain ⟨r, hr, hgr⟩ := regularized0F1_ofReal_pos (c := c) (x := y) hc hy.le
    obtain ⟨s, hs, hgs⟩ := regularized0F1_ofReal_pos (c := c + 1) (x := y)
      (by linarith : 0 < c + 1) hy.le
    rw [hyP, hgr, show (c : ℂ) + 1 = ((c + 1 : ℝ) : ℂ) by push_cast; rfl, hgs] at hD'
    have heq : (A + ν) * r + 2 * y * s = 0 := by exact_mod_cast hD'
    have hpos : 0 < (A + ν) * r + 2 * y * s :=
      add_pos_of_nonneg_of_pos (mul_nonneg hA hr.le) (by positivity)
    linarith
  · exact him

/-- The exact weighted squared norm of a positive Dini mode is strictly positive
for real `ν > -1` and every real Robin coefficient. -/
theorem integral_norm_besselJ_sq_of_diniZero' {ν A a : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hDa : diniNormalized ν A a = 0) :
    (∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (a * t)‖ ^ 2) =
      (1 + (A ^ 2 - ν ^ 2) / a ^ 2) * ‖besselJ ν a‖ ^ 2 / 2 ∧
      0 < ∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (a * t)‖ ^ 2 := by
  constructor
  · have hreal (x : ℝ) (hx : 0 < x) :
        besselJ ν x = (((besselJ ν x).re : ℝ) : ℂ) := besselJ_ofReal_eq_re ν x hx
    have hnorm (x : ℝ) (hx : 0 < x) :
        besselJ ν x ^ 2 = ((‖besselJ ν x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hreal x hx, norm_real, Real.norm_eq_abs, sq_abs, ofReal_pow]
    have hint := (integral_mul_besselJ_sq_eq_ofReal_integral_mul_norm_sq ν ha).symm
    have hs : (a : ℂ) ∈ slitPlane := Or.inl ha
    have hb := cpow_mul_diniNormalized (ν := ν) (A := A) hs
    rw [hDa, mul_zero, (hasDerivAt_besselJ (ν := (ν : ℂ)) hs).deriv] at hb
    have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hnext : besselJ ((ν : ℂ) + 1) a =
        ((A : ℂ) + ν) / a * besselJ ν a := by
      field_simp [ha0] at hb ⊢
      linear_combination hb
    have heq := integral_mul_besselJ_sq_eq_besselNormPrimitive (ν := (ν : ℂ)) (by simpa using hν) ha
    rw [← hint] at heq
    simp only [besselNormPrimitive, one_pow, ofReal_one, one_mul, mul_one] at heq
    rw [hnext] at heq
    have heq' : ((∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (a * t)‖ ^ 2 : ℝ) : ℂ) =
        (1 + ((A : ℂ) ^ 2 - (ν : ℂ) ^ 2) / (a : ℂ) ^ 2) * besselJ ν a ^ 2 / 2 := by
      rw [heq]
      field_simp [ha0]
      ring
    rw [hnorm a ha] at heq'
    exact_mod_cast heq'
  · exact integral_mul_norm_besselJ_sq_pos hν ha

/-- Multiplying the derivative of the normalized Dini function by its argument
gives a contiguous-relation identity valid also at zero and at exceptional orders. -/
theorem mul_deriv_diniNormalized (ν A : ℝ) (z : ℂ) :
    z * deriv (diniNormalized ν A) z =
      ((ν : ℂ) ^ 2 - (A : ℂ) ^ 2 - z ^ 2) *
        regularizedHGFun ∅ {(ν : ℂ) + 1} (-((z / 2) ^ 2)) +
        ((A : ℂ) - ν) * diniNormalized ν A z := by
  have hp : HasDerivAt (fun w : ℂ => -((w / 2) ^ 2)) (-(z / 2)) z := by
    convert (((hasDerivAt_id z).div_const (2 : ℂ)).pow 2).neg using 1
    · funext w
      rfl
    · norm_num
      ring
  have h0 := (hasDerivAt_regularized0F1 ((ν : ℂ) + 1) (-((z / 2) ^ 2))).comp_of_eq z hp rfl
  rw [show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring] at h0
  have h1 := (hasDerivAt_regularized0F1 ((ν : ℂ) + 2) (-((z / 2) ^ 2))).comp_of_eq z hp rfl
  have hd := (h0.const_mul ((A : ℂ) + ν)).sub
    ((((hasDerivAt_id z).pow 2).div_const 2).mul h1)
  have hd' : HasDerivAt (diniNormalized ν A)
      (((A : ℂ) + ν) * regularizedHGFun ∅ {(ν : ℂ) + 2} (-((z / 2) ^ 2)) * (-(z / 2)) -
        (z * regularizedHGFun ∅ {(ν : ℂ) + 2} (-((z / 2) ^ 2)) +
          z ^ 2 / 2 * regularizedHGFun ∅ {(ν : ℂ) + 2 + 1} (-((z / 2) ^ 2)) * (-(z / 2)))) z := by
    convert hd using 1
    · funext w
      rfl
    · simp only [id_eq, Function.comp_apply, Pi.pow_apply]
      norm_num
      ring
  rw [hd'.deriv, diniNormalized]
  have hc := regularized0F1_contiguous ((ν : ℂ) + 1) (-((z / 2) ^ 2))
  rw [show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring] at hc
  linear_combination z ^ 2 * hc

/-- Every positive normalized Dini zero is simple for real `ν > -1` and any
real Robin coefficient. -/
theorem deriv_diniNormalized_ne_zero_of_pos {ν A a : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hDa : diniNormalized ν A a = 0) :
    deriv (diniNormalized ν A) a ≠ 0 := by
  obtain ⟨hnorm, hpos⟩ := integral_norm_besselJ_sq_of_diniZero' hν ha hDa
  have hturn : ν ^ 2 - A ^ 2 - a ^ 2 ≠ 0 := by
    intro ht
    have hcoefficient : 1 + (A ^ 2 - ν ^ 2) / a ^ 2 = 0 := by
      field_simp
      nlinarith
    rw [hcoefficient, zero_mul, zero_div] at hnorm
    linarith
  intro hd
  have heq := mul_deriv_diniNormalized ν A (a : ℂ)
  rw [hd, hDa, mul_zero, mul_zero, add_zero] at heq
  have hF : regularizedHGFun ∅ {(ν : ℂ) + 1} (-(((a : ℂ) / 2) ^ 2)) = 0 := by
    exact (mul_eq_zero.mp heq.symm).resolve_left (by exact_mod_cast hturn)
  have hJ : besselJ ν a = 0 := by
    rw [besselJ_eq_regularized, show -((a : ℂ) ^ 2 / 4) = -(((a : ℂ) / 2) ^ 2) by ring,
      hF, mul_zero]
  rw [hJ, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div] at hnorm
  linarith

/-- Nonzero normalized Dini zeros are simple,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem deriv_diniNormalized_ne_zero {ν A : ℝ} (hν : -1 < ν)
    (hA : 0 ≤ A + ν) {z : ℂ} (hz : z ≠ 0) (hD : diniNormalized ν A z = 0) :
    deriv (diniNormalized ν A) z ≠ 0 := by
  have him := im_eq_zero_of_diniNormalized_eq_zero hν hA hz hD
  have hreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hre : z.re ≠ 0 := by
    intro hzero
    apply hz
    rw [hreal, hzero, ofReal_zero]
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have heven : (fun w : ℂ => diniNormalized ν A (-w)) = diniNormalized ν A := by
      funext w
      simp only [diniNormalized, neg_div, neg_sq]
    have hDneg : diniNormalized ν A ((-z.re : ℝ) : ℂ) = 0 := by
      rw [ofReal_neg, ← hreal]
      exact (congrFun heven z).trans hD
    have hsimple := deriv_diniNormalized_ne_zero_of_pos hν (neg_pos.mpr hneg) hDneg
    intro hd
    have he := congrArg (fun f : ℂ → ℂ => deriv f z) heven
    rw [deriv_comp_neg, hd] at he
    apply hsimple
    rw [ofReal_neg, ← hreal]
    exact neg_eq_zero.mp he
  · have hDpos : diniNormalized ν A (z.re : ℂ) = 0 := by rwa [← hreal]
    simpa only [← hreal] using deriv_diniNormalized_ne_zero_of_pos hν hpos hDpos

/-- The Wronskian of `J_ν` and its real Robin combination is minus twice
the positive argument times the weighted squared norm; it is independent of the Robin
coefficient. -/
theorem Real.wronskian_besselJ_diniCombination {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) (A : ℝ) :
    ODE.wronskian (fun t : ℝ => (besselJ ν t).re)
      (fun t : ℝ => A * (besselJ ν t).re + t * (deriv (besselJ ν) t).re) x =
      -2 * x * (∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (x * t)‖ ^ 2) := by
  obtain ⟨hu, hdu, hode⟩ := isRealBesselSolution_besselJ ν x hx
  have hv := (hu.const_mul A).add ((hasDerivAt_id x).mul hdu)
  simp only [Pi.add_def, Pi.mul_def, id_eq] at hv
  rw [ODE.wronskian, hu.deriv, hv.deriv]
  rw [integral_mul_norm_besselJ_sq hν hx]
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hrec : (deriv (besselJ ν) x).re =
      ν / x * (besselJ ν x).re - (besselJ ((ν : ℂ) + 1) x).re := by
    rw [(hasDerivAt_besselJ (ν := (ν : ℂ)) hs).deriv, ← ofReal_div]
    simp only [sub_re, re_ofReal_mul]
  have hnext : (besselJ ((ν : ℂ) + 1) x).re =
      ν / x * (besselJ ν x).re - (deriv (besselJ ν) x).re := by
    linear_combination hrec
  rw [hnext]
  linear_combination (norm := (field_simp [hx.ne']; ring))
    ((besselJ ν x).re / x) * hode

/-- The Wronskian of `J_ν` and any real Robin combination is strictly
negative for real `ν > -1` on the positive real axis. -/
theorem Real.wronskian_besselJ_diniCombination_neg {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) (A : ℝ) :
    ODE.wronskian (fun t : ℝ => (besselJ ν t).re)
      (fun t : ℝ => A * (besselJ ν t).re + t * (deriv (besselJ ν) t).re) x < 0 := by
  rw [Real.wronskian_besselJ_diniCombination hν hx A]
  have hi := integral_mul_norm_besselJ_sq_pos hν hx
  nlinarith [mul_pos hx hi]

/-- At a positive real argument, the normalized Dini function vanishes
exactly when the real Robin combination of `J_ν` and its derivative vanishes. -/
theorem diniNormalized_eq_zero_iff_real_combination (ν A : ℝ) {x : ℝ} (hx : 0 < x) :
    diniNormalized ν A x = 0 ↔
      A * (besselJ ν x).re + x * (deriv (besselJ ν) x).re = 0 := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ := besselJ_ofReal_eq_re ν x hx
  have hJd := deriv_besselJ_ofReal_eq_re ν x hx
  have heq := cpow_mul_diniNormalized (ν := ν) (A := A) hs
  rw [hJ, hJd, ← ofReal_mul, ← ofReal_mul, ← ofReal_add] at heq
  have hpref : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero))
  constructor
  · intro hzero
    rw [hzero, mul_zero] at heq
    exact ofReal_eq_zero.mp heq.symm
  · intro hzero
    rw [hzero, ofReal_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hpref

/-- Consecutive positive Dini zeros enclose exactly one `J_ν` zero for real
`ν > -1` and every real Robin coefficient. -/
theorem existsUnique_besselJ_zero_between_diniZeros' {ν A a b : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hab : a < b)
    (hDa : diniNormalized ν A a = 0) (hDb : diniNormalized ν A b = 0)
    (hnext : ∀ x ∈ Set.Ioo a b, diniNormalized ν A x ≠ 0) :
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧ besselJ ν x = 0 := by
  have hd (x : ℝ) (hx : 0 < x) := isRealBesselSolution_besselJ ν x hx
  have hdini (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ
      (fun t : ℝ => A * (besselJ ν t).re + t * (deriv (besselJ ν) t).re) x := by
    exact (((hd x hx).1.const_mul A).add
      ((hasDerivAt_id x).mul (hd x hx).2.1)).differentiableAt
  have hW (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ODE.wronskian
        (fun t : ℝ => A * (besselJ ν t).re + t * (deriv (besselJ ν) t).re)
        (fun t : ℝ => (besselJ ν t).re) x ≠ 0 := by
    intro hzero
    apply (Real.wronskian_besselJ_diniCombination_neg hν (ha.trans_le hx.1) A).ne
    dsimp only [ODE.wronskian] at hzero ⊢
    linear_combination -hzero
  obtain ⟨x, hx, huniq⟩ := ODE.existsUnique_zero_Ioo_of_wronskian_ne_zero hab
    (fun x hx => hdini x (ha.trans_le hx.1))
    (fun x hx => (hd x (ha.trans_le hx.1)).1.differentiableAt) hW
    ((diniNormalized_eq_zero_iff_real_combination ν A ha).mp hDa)
    ((diniNormalized_eq_zero_iff_real_combination ν A (ha.trans hab)).mp hDb)
    (fun x hx hzero => hnext x hx
      ((diniNormalized_eq_zero_iff_real_combination ν A (ha.trans hx.1)).mpr hzero))
  refine ⟨x, ⟨hx.1, (besselJ_eq_zero_iff_re (ha.trans hx.1.1)).mpr hx.2⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, (besselJ_eq_zero_iff_re (ha.trans hy.1.1)).mp hy.2⟩

-- The sign condition is retained as part of the Dini-zero API.
set_option linter.unusedVariables false in
/-- Between consecutive positive Dini zeros lies exactly one `J` zero,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem existsUnique_besselJ_zero_between_diniZeros {ν A a b : ℝ}
    (hν : -1 < ν) (hA : 0 ≤ A + ν) (ha : 0 < a) (hab : a < b)
    (hDa : diniNormalized ν A a = 0) (hDb : diniNormalized ν A b = 0)
    (hnext : ∀ x ∈ Set.Ioo a b, diniNormalized ν A x ≠ 0) :
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧ besselJ ν x = 0 := by
  exact existsUnique_besselJ_zero_between_diniZeros' hν ha hab hDa hDb hnext

/-- Consecutive positive `J_ν` zeros enclose exactly one Dini zero for real
`ν > -1` and every real Robin coefficient. -/
theorem existsUnique_diniZero_between_besselJ_zeros' {ν A a b : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hab : a < b)
    (hJa : besselJ ν a = 0) (hJb : besselJ ν b = 0)
    (hnext : ∀ x ∈ Set.Ioo a b, besselJ ν x ≠ 0) :
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧ diniNormalized ν A x = 0 := by
  have hd (x : ℝ) (hx : 0 < x) := isRealBesselSolution_besselJ ν x hx
  have hdini (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ
      (fun t : ℝ => A * (besselJ ν t).re + t * (deriv (besselJ ν) t).re) x := by
    exact (((hd x hx).1.const_mul A).add
      ((hasDerivAt_id x).mul (hd x hx).2.1)).differentiableAt
  obtain ⟨x, hx, huniq⟩ := ODE.existsUnique_zero_Ioo_of_wronskian_ne_zero hab
    (fun x hx => (hd x (ha.trans_le hx.1)).1.differentiableAt)
    (fun x hx => hdini x (ha.trans_le hx.1))
    (fun x hx => (Real.wronskian_besselJ_diniCombination_neg hν (ha.trans_le hx.1) A).ne)
    ((besselJ_eq_zero_iff_re ha).mp hJa)
    ((besselJ_eq_zero_iff_re (ha.trans hab)).mp hJb)
    (fun x hx hzero => hnext x hx ((besselJ_eq_zero_iff_re (ha.trans hx.1)).mpr hzero))
  refine ⟨x, ⟨hx.1,
    (diniNormalized_eq_zero_iff_real_combination ν A (ha.trans hx.1.1)).mpr hx.2⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1,
    (diniNormalized_eq_zero_iff_real_combination ν A (ha.trans hy.1.1)).mp hy.2⟩

-- The sign condition is retained as part of the Dini-zero API.
set_option linter.unusedVariables false in
/-- Between consecutive positive `J` zeros lies exactly one Dini zero,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem existsUnique_diniZero_between_besselJ_zeros {ν A a b : ℝ}
    (hν : -1 < ν) (hA : 0 ≤ A + ν) (ha : 0 < a) (hab : a < b)
    (hJa : besselJ ν a = 0) (hJb : besselJ ν b = 0)
    (hnext : ∀ x ∈ Set.Ioo a b, besselJ ν x ≠ 0) :
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧ diniNormalized ν A x = 0 := by
  exact existsUnique_diniZero_between_besselJ_zeros' hν ha hab hJa hJb hnext

-- The sign condition belongs to the Dini-zero API; orthogonality uses the Robin condition.
set_option linter.unusedVariables false in
/-- Robin modes belonging to different Dini zeros are orthogonal, Temme Exercise 9.5(3), synopsis
TEM-09-20.
No separate assumptions `0 ≤ A + ν` are required. -/
theorem integral_besselJ_mul_eq_zero_of_diniZeros' {ν A a b : ℝ}
    (hν : -1 < ν)  (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hDa : diniNormalized ν A a = 0) (hDb : diniNormalized ν A b = 0) :
    (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t)) = 0 := by
  have hboundary (x : ℝ) (hx : 0 < x) (hD : diniNormalized ν A x = 0) :
      (x : ℂ) * besselJ ((ν : ℂ) - 1) x =
        ((ν : ℂ) - A) * besselJ ν x := by
    have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
    have h := cpow_mul_diniNormalized (ν := ν) (A := A) hs
    rw [hD, mul_zero, (hasDerivAt_besselJ' (ν := (ν : ℂ)) hs).deriv] at h
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp [hx0] at h
    linear_combination -h
  rw [integral_mul_besselJ_mul_besselJ (ν := (ν : ℂ)) (by simpa using hν) ha hb hab]
  apply div_eq_zero_iff.mpr
  left
  linear_combination besselJ (ν : ℂ) a * hboundary b hb hDb -
    besselJ (ν : ℂ) b * hboundary a ha hDa

set_option linter.unusedVariables false in
/-- Robin modes belonging to different Dini zeros are orthogonal,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem integral_besselJ_mul_eq_zero_of_diniZeros {ν A a b : ℝ}
    (hν : -1 < ν) (hA : 0 ≤ A + ν) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hDa : diniNormalized ν A a = 0) (hDb : diniNormalized ν A b = 0) :
    (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * besselJ ν (a * t) * besselJ ν (b * t)) = 0 := by
  exact integral_besselJ_mul_eq_zero_of_diniZeros' (ν := ν) (A := A) (a := a) (b := b) (hν := hν)
    (ha := ha) (hb := hb) (hab := hab) (hDa := hDa) (hDb := hDb)

-- The sign condition is retained as part of the Dini-zero API.
set_option linter.unusedVariables false in
/-- The positive squared norm of a Dini mode,
Temme Exercise 9.5(3), synopsis TEM-09-20. -/
theorem integral_norm_besselJ_sq_of_diniZero {ν A a : ℝ}
    (hν : -1 < ν) (hA : 0 ≤ A + ν) (ha : 0 < a) (hDa : diniNormalized ν A a = 0) :
    (∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (a * t)‖ ^ 2) =
      (1 + (A ^ 2 - ν ^ 2) / a ^ 2) * ‖besselJ ν a‖ ^ 2 / 2 ∧
      0 < ∫ t : ℝ in (0 : ℝ)..1, t * ‖besselJ ν (a * t)‖ ^ 2 := by
  exact integral_norm_besselJ_sq_of_diniZero' hν ha hDa

/-- The normalized Dini function is entire in its complex argument, for every real
order and Robin coefficient. -/
theorem analyticAt_diniNormalized (ν A : ℝ) (z : ℂ) : AnalyticAt ℂ (diniNormalized ν A) z := by
  have hmap : AnalyticAt ℂ (fun w : ℂ => -((w / 2) ^ 2)) z :=
    ((analyticAt_id.div_const).fun_pow 2).fun_neg
  have hF := (analyticAt_regularized0F1 ((ν : ℂ) + 1) (-((z / 2) ^ 2))).comp_of_eq hmap rfl
  have hF₁ := (analyticAt_regularized0F1 ((ν : ℂ) + 2) (-((z / 2) ^ 2))).comp_of_eq hmap rfl
  have hcoef : AnalyticAt ℂ (fun _ : ℂ => (A + ν : ℂ)) z := analyticAt_const
  have hpre : AnalyticAt ℂ (fun w : ℂ => w ^ 2 / 2) z := (analyticAt_id.fun_pow 2).div_const
  apply ((hcoef.fun_mul hF).fun_sub (hpre.fun_mul hF₁)).congr
  exact Filter.Eventually.of_forall fun w => (diniNormalized_def ν A w).symm

/-- For positive order, the normalized derivative kernel does not vanish at the origin. -/
theorem diniNormalized_zero_ne_zero_of_pos {ν : ℝ} (hν : 0 < ν) : diniNormalized ν 0 0 ≠ 0 := by
  have hval : diniNormalized ν 0 0 = (ν : ℂ) * (Gamma ((ν : ℂ) + 1))⁻¹ := by
    simp [diniNormalized, regularizedHGFun_zero, -Multiset.empty_eq_zero,
      regularizedHGFunCoeff_empty]
  rw [hval]
  have hνp : 0 < ν + 1 := by linarith
  exact mul_ne_zero (ofReal_ne_zero.mpr hν.ne') (inv_ne_zero
    (Gamma_ne_zero_of_re_pos (by simpa only [add_re, ofReal_re, one_re] using hνp)))

/-- The normalized Dini function takes real values on the real axis, for all real
orders and Robin coefficients. -/
theorem diniNormalized_ofReal_eq_re (ν A x : ℝ) :
    diniNormalized ν A x = (((diniNormalized ν A x).re : ℝ) : ℂ) := by
  have hF : regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (-(((x : ℂ) / 2) ^ 2)) =
      (((regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (-(((x : ℂ) / 2) ^ 2))).re : ℝ) : ℂ) := by
    have harg : ((-((x / 2) ^ (2 : ℕ)) : ℝ) : ℂ) = -(((x : ℂ) / 2) ^ 2) := by
      push_cast
      rfl
    have hparam : ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 := by push_cast; rfl
    have hf := regularized0F1_ofReal_eq_re (ν + 1) (-((x / 2) ^ (2 : ℕ)))
    rw [harg, hparam] at hf
    exact hf
  have hF₁ : regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} (-(((x : ℂ) / 2) ^ 2)) =
      (((regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} (-(((x : ℂ) / 2) ^ 2))).re : ℝ) : ℂ) := by
    have harg : ((-((x / 2) ^ (2 : ℕ)) : ℝ) : ℂ) = -(((x : ℂ) / 2) ^ 2) := by
      push_cast
      rfl
    have hparam : ((ν + 2 : ℝ) : ℂ) = (ν : ℂ) + 2 := by push_cast; rfl
    have hf := regularized0F1_ofReal_eq_re (ν + 2) (-((x / 2) ^ (2 : ℕ)))
    rw [harg, hparam] at hf
    exact hf
  have hcoef : (A + ν : ℂ) = ((A + ν : ℝ) : ℂ) := by push_cast; rfl
  have hpre : (x : ℂ) ^ 2 / 2 = ((x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have him : (diniNormalized ν A x).im = 0 := by
    rw [diniNormalized_def, hcoef, hpre, hF, hF₁]
    simp only [sub_im, mul_im, ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
  exact Complex.ext (by simp) (by simpa using him)

/-- The real normalized Dini family is jointly `Cᵐ` in its real order and argument,
for every smoothness index and every real Robin coefficient. -/
theorem Real.contDiff_diniNormalized (A : ℝ) (m : ℕ∞ω) :
    ContDiff ℝ m (fun p : ℝ × ℝ => (diniNormalized p.1 A p.2).re) := by
  let G : ℂ × ℂ → ℂ := fun p => ((A : ℂ) + p.1) *
    regularizedHGFun (∅ : Multiset ℂ) {p.1 + 1} (-((p.2 / 2) ^ 2)) -
      p.2 ^ 2 / 2 * regularizedHGFun (∅ : Multiset ℂ) {p.1 + 2} (-((p.2 / 2) ^ 2))
  have hG (p : ℂ × ℂ) : AnalyticAt ℂ G p := by
    have harg : AnalyticAt ℂ (fun q : ℂ × ℂ => -((q.2 / 2) ^ 2)) p :=
      ((analyticAt_snd.div_const).fun_pow 2).fun_neg
    have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 + 1, -((q.2 / 2) ^ 2))) p :=
      (analyticAt_fst.fun_add analyticAt_const).prod harg
    have hmap₁ : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 + 2, -((q.2 / 2) ^ 2))) p :=
      (analyticAt_fst.fun_add analyticAt_const).prod harg
    have hF := (analyticOnNhd_regularized0F1 (p.1 + 1, -((p.2 / 2) ^ 2))
      (mem_univ _)).comp_of_eq hmap rfl
    have hF₁ := (analyticOnNhd_regularized0F1 (p.1 + 2, -((p.2 / 2) ^ 2))
      (mem_univ _)).comp_of_eq hmap₁ rfl
    have hcoef : AnalyticAt ℂ (fun q : ℂ × ℂ => (A : ℂ) + q.1) p :=
      analyticAt_const.fun_add analyticAt_fst
    have hpre : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2 / 2) p :=
      (analyticAt_snd.fun_pow 2).div_const
    exact (hcoef.fun_mul hF).fun_sub (hpre.fun_mul hF₁)
  have hGc : ContDiff ℂ m G := contDiff_iff_contDiffAt.mpr fun p => (hG p).contDiffAt
  have hmap : ContDiff ℝ m (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) :=
    (ofRealCLM.contDiff.comp contDiff_fst).prodMk (ofRealCLM.contDiff.comp contDiff_snd)
  have hreal : ContDiff ℝ m (fun p : ℝ × ℝ => (G ((p.1 : ℂ), (p.2 : ℂ))).re) :=
    reCLM.contDiff.comp ((hGc.restrict_scalars ℝ).comp hmap)
  have heq : (fun p : ℝ × ℝ => (diniNormalized p.1 A p.2).re) =
      (fun p : ℝ × ℝ => (G ((p.1 : ℂ), (p.2 : ℂ))).re) := by
    funext p
    exact congrArg Complex.re (diniNormalized_def p.1 A (p.2 : ℂ))
  rw [heq]
  exact hreal


/-- Every nonzero real zero of the real normalized Dini function is simple when
`ν > -1` and `A + ν ≥ 0`. -/
theorem Real.deriv_re_diniNormalized_ne_zero {ν A x : ℝ} (hν : -1 < ν) (hA : 0 ≤ A + ν)
    (hx : x ≠ 0) (hzero : diniNormalized ν A x = 0) :
    deriv (fun t : ℝ => (diniNormalized ν A t).re) x ≠ 0 := by
  have hd := (analyticAt_diniNormalized ν A (x : ℂ)).differentiableAt.hasDerivAt
  have him : (deriv (diniNormalized ν A) x).im = 0 := by
    apply hd.im_eq_zero_of_eventually_im_eq_zero
    exact Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [diniNormalized_ofReal_eq_re ν A t, ofReal_im]
      rfl
  rw [hd.real_of_complex.deriv]
  intro hre
  apply deriv_diniNormalized_ne_zero hν hA (ofReal_ne_zero.mpr hx) hzero
  exact Complex.ext (by simpa only [zero_re] using hre) (by simpa only [zero_im] using him)

/-- The imaginary-axis normalized derivative kernel is a real-argument `₀F₁`
combination in `y²/4`, with its inherited entire normalization. -/
theorem diniNormalized_mul_I (ν y : ℝ) :
    diniNormalized ν 0 ((y : ℂ) * I) =
      (ν : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (y ^ 2 / 4 : ℝ) +
        2 * (y ^ 2 / 4 : ℝ) *
          regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} (y ^ 2 / 4 : ℝ) := by
  have harg : -((((y : ℂ) * I) / 2) ^ 2) = ((y ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    rw [div_pow, mul_pow, I_sq]
    ring
  rw [diniNormalized_def, harg]
  simp only [ofReal_zero, zero_add, ofReal_div, ofReal_pow, ofReal_ofNat]
  rw [mul_pow, I_sq]
  ring

/-- For `-1 < ν < 0`, the normalized imaginary-axis derivative boundary expression
has exactly one positive root. Its derivative has a positive constant lower bound,
so monotonicity, mean-value growth and the intermediate value theorem apply. -/
theorem ImaginaryDerivativeZeros.existsUnique_positive_boundary_root
    {ν : ℝ} (hν : -1 < ν) (hν' : ν < 0) :
    ∃! s : ℝ, 0 < s ∧
      (ν : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} s +
        2 * s * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} s = 0 := by
  let H : ℂ → ℂ := fun z => (ν : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} z +
    2 * z * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} z
  let D : ℝ → ℝ := fun s => (H s).re
  have hreal (s : ℝ) : H s = (D s : ℂ) := by
    have hF := regularized0F1_ofReal_eq_re (ν + 1) s
    have hF1 := regularized0F1_ofReal_eq_re (ν + 2) s
    simp only [ofReal_add, ofReal_one, ofReal_ofNat] at hF hF1
    apply Complex.ext
    · simp only [ofReal_re, D]
    · dsimp only [H, D]
      rw [hF, hF1]
      norm_num [mul_im]
  have hd (s : ℝ) : HasDerivAt D
      ((ν + 2) * (regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 2} s).re +
        2 * s * (regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 3} s).re) s := by
    have hF := (hasDerivAt_regularized0F1 ((ν : ℂ) + 1) s).const_mul (ν : ℂ)
    have hF1 := ((hasDerivAt_id (s : ℂ)).const_mul (2 : ℂ)).mul
      (hasDerivAt_regularized0F1 ((ν : ℂ) + 2) s)
    have h := (hF.add hF1).real_of_complex
    convert h using 1
    · funext t
      dsimp only [H, D]
      congr 1
    · simp only [id_eq, add_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, zero_mul, sub_zero]
      norm_num [mul_im]
      rw [show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring,
        show (ν : ℂ) + 2 + 1 = (ν : ℂ) + 3 by ring]
      ring
  have hdiff : Differentiable ℝ D := fun s => (hd s).differentiableAt
  let C : ℝ := (ν + 2) * (Real.Gamma (ν + 2))⁻¹
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (by linarith) (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  have hlower (s : ℝ) (hs : 0 ≤ s) : C ≤ deriv D s := by
    rw [(hd s).deriv]
    have hF := Real.inv_Gamma_le_re_regularized0F1 (by linarith : 0 < ν + 2) hs
    have hF1 := Real.inv_Gamma_le_re_regularized0F1 (by linarith : 0 < ν + 3) hs
    simp only [ofReal_add, ofReal_ofNat] at hF hF1
    have hp : 0 ≤ (regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 3} s).re :=
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < ν + 3)).le).trans hF1
    exact (mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ ν + 2)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2 * s) hp))
  have hmono : StrictMonoOn D (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn
      (fun s hs => hC.trans_le (hlower s (mem_Ici.mp (interior_subset hs))))
  have hD0 : D 0 < 0 := by
    obtain ⟨r, hr, heq⟩ := regularized0F1_ofReal_pos (by linarith : 0 < ν + 1)
      (le_refl (0 : ℝ))
    simp only [ofReal_add, ofReal_one, ofReal_zero] at heq
    dsimp only [D, H]
    rw [ofReal_zero, heq]
    simpa only [mul_zero, zero_mul, zero_add, add_zero, ← ofReal_mul, ofReal_re] using
      mul_neg_of_neg_of_pos hν' hr
  let S : ℝ := (|D 0| + 1) / C
  have hS : 0 < S := by dsimp only [S]; positivity
  have hgrowth := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun s hs => hlower s (mem_Ici.mp (interior_subset hs)))
    0 (mem_Ici.mpr le_rfl) S (mem_Ici.mpr hS.le) hS.le
  have hcS : C * S = |D 0| + 1 := by dsimp only [S]; field_simp
  have hDS : 0 < D S := by
    rw [sub_zero, hcS, abs_of_neg hD0] at hgrowth
    linarith
  obtain ⟨s, hs, hDs⟩ := (intermediate_value_Icc hS.le hdiff.continuous.continuousOn)
    ⟨hD0.le, hDS.le⟩
  have hsp : 0 < s := by
    by_contra! hnot
    have hz : s = 0 := le_antisymm hnot hs.1
    rw [hz] at hDs
    exact hD0.ne hDs
  refine ⟨s, ⟨hsp, ?_⟩, ?_⟩
  · have hz : H s = 0 := by rw [hreal s, hDs, ofReal_zero]
    exact hz
  · intro t ht
    apply hmono.injOn (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hsp.le)
    exact (congrArg Complex.re ht.2).trans hDs.symm

end DLMF.Bessel
