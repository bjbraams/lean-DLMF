/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.DiniZeros
import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness
import DLMFMathlib.Analysis.ODE.WronskianZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Order.Northcott.Enumeration
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Positive Bessel zeros at arbitrary real orders

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 7, Theorem 7.7,
asserts simplicity and a complete increasing unbounded sequence of positive zeros
for every real order, including orders at or below negative one.
At ordinary points, simplicity follows from analytic orders of vanishing and uniqueness
for homogeneous second-order equations.
Second-kind zeros satisfy the same complete enumeration at every real order. Wronskian
separation excludes accumulation at zero, while analytic isolated zeros give finiteness
away from the origin. Compact finiteness uses the analytic isolated-zero theorem in
`TauCeti.Analysis.Analytic.IsolatedZeros`. The Northcott enumeration in
`TauCeti.Order.Northcott.Enumeration` orders all zeros and proves divergence.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Bessel

/-- Zeros of a nontrivial analytic Bessel solution away from the singular point are simple.
Temme, *Special Functions*, Chapter 9, Theorem 9.1; Duverney Chapter 7,
Theorem 7.7. -/
theorem deriv_ne_zero_of_bessel_solution_eq_zero {ν : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U) (hU0 : ∀ z ∈ U, z ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U, z ^ 2 * iteratedDeriv 2 f z + z * deriv f z +
      (z ^ 2 - ν ^ 2) * f z = 0) (hnontrivial : ∃ z ∈ U, f z ≠ 0)
    {z : ℂ} (hz : z ∈ U) (hzero : f z = 0) : deriv f z ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  let p : ℂ → ℂ := fun w => -(w⁻¹)
  let q : ℂ → ℂ := fun w => (ν ^ 2 - w ^ 2) / w ^ 2
  have hp : AnalyticAt ℂ p z := (analyticAt_id.inv (hU0 z hz)).fun_neg
  have hq : AnalyticAt ℂ q z :=
    (analyticAt_const.fun_sub (analyticAt_id.fun_pow 2)).fun_div
      (analyticAt_id.fun_pow 2) (pow_ne_zero 2 (hU0 z hz))
  have hgerm : ∀ᶠ w in 𝓝 z, deriv (deriv f) w = p w * deriv f w + q w * f w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have he := hode w hw
    rw [iteratedDeriv_succ, iteratedDeriv_one] at he
    dsimp only [p, q]
    field_simp [hU0 w hw]
    linear_combination he
  exact ha.deriv_ne_zero_of_eq_zero_of_deriv_deriv_eq hconnected hnontrivial hz
    hp hq hgerm hzero

/-- Zeros of the derivative of a nontrivial analytic Bessel solution are simple away
from `0` and the turning points `z²=ν²`.
Temme, *Special Functions*, Chapter 9, Theorem 9.1. -/
theorem iteratedDeriv_two_ne_zero_of_bessel_solution_deriv_eq_zero {ν : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U) (hU0 : ∀ z ∈ U, z ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U, z ^ 2 * iteratedDeriv 2 f z + z * deriv f z +
      (z ^ 2 - ν ^ 2) * f z = 0) (hnontrivial : ∃ z ∈ U, f z ≠ 0)
    {z : ℂ} (hz : z ∈ U) (hturning : z ^ 2 ≠ ν ^ 2) (hzero : deriv f z = 0) :
    iteratedDeriv 2 f z ≠ 0 := by
  intro hsecond
  have he := hode z hz
  rw [hsecond, hzero, mul_zero, mul_zero, zero_add, zero_add] at he
  have hfzero : f z = 0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hturning)
  exact (deriv_ne_zero_of_bessel_solution_eq_zero hU hconnected hU0 hf hode
    hnontrivial hz hfzero) hzero

/-- Every positive zero of `J_ν` is simple for arbitrary real order.
Duverney Chapter 7, Theorem 7.7. -/
theorem deriv_re_besselJ_ne_zero_of_eq_zero (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (hzero : Complex.besselJ ν x = 0) :
    deriv (fun t : ℝ => (Complex.besselJ ν t).re) x ≠ 0 := by
  have hs : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx
  have hd := (hasDerivAt_besselJ (ν := (ν : ℂ)) hs).real_of_complex
  rw [hd.deriv]
  intro h
  have hnextRe : (Complex.besselJ ((ν : ℂ) + 1) x).re = 0 := by
    simpa only [hzero, mul_zero, zero_sub, Complex.neg_re, neg_eq_zero] using h
  have hnextReal : Complex.besselJ ((ν : ℂ) + 1) x =
      (((Complex.besselJ ((ν : ℂ) + 1) x).re : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using besselJ_ofReal_eq_re (ν + 1) x hx
  have hnext : Complex.besselJ ((ν : ℂ) + 1) x = 0 := by
    rw [hnextReal, hnextRe, Complex.ofReal_zero]
  have hd0 : deriv (Complex.besselJ ν) x = 0 := by
    rw [(hasDerivAt_besselJ (ν := (ν : ℂ)) hs).deriv, hzero, hnext]
    simp
  have hw := wronskian_besselJ_besselY (ν : ℂ) hs
  rw [hzero, hd0, zero_mul, zero_mul, sub_self] at hw
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact (div_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hx0)) hw.symm

/-- For every real order, only finitely many positive Bessel zeros lie below
any given real upper bound. -/
theorem finite_setOf_besselJ_eq_zero_of_pos_le (ν R : ℝ) :
    {x : ℝ | 0 < x ∧ besselJ ν x = 0 ∧ x ≤ R}.Finite := by
  let F : ℂ → ℂ := regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1}
  have hnontrivial : ∃ w : ℂ, F w ≠ 0 := by
    by_contra! hall
    exact regularized0F1_ne_zero_fun ((ν : ℂ) + 1) (funext hall)
  obtain ⟨w, hw⟩ := hnontrivial
  have ha : AnalyticOnNhd ℂ F univ := fun z _ =>
    analyticAt_regularized0F1 ((ν : ℂ) + 1) z
  -- TauCeti bounds the zero set of an analytic function on a compact subset.
  have hfinite : {z ∈ Metric.closedBall (0 : ℂ) (R ^ 2 / 4) | F z = 0}.Finite :=
    ha.finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ w) hw (isCompact_closedBall _ _) (subset_univ _)
  let argument : ℝ → ℂ := fun x => -((x : ℂ) ^ 2 / 4)
  have hargument (x : ℝ) : argument x = ((-(x ^ 2 / 4) : ℝ) : ℂ) := by
    dsimp only [argument]
    push_cast
    rfl
  apply Set.Finite.of_finite_image (f := argument) (hfinite.subset ?_) ?_
  · rintro z ⟨x, hx, rfl⟩
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, hargument, norm_real, Real.norm_eq_abs,
        abs_of_nonpos (neg_nonpos.mpr (by positivity)), neg_neg]
      have hR : 0 < R := hx.1.trans_le hx.2.2
      exact div_le_div_of_nonneg_right ((sq_le_sq₀ hx.1.le hR.le).mpr hx.2.2) (by norm_num)
    · dsimp only [F, argument]
      have hJ := hx.2.1
      rw [besselJ_eq_regularized] at hJ
      exact (mul_eq_zero.mp hJ).resolve_left (cpow_ne_zero_iff.mpr
        (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.1.ne') two_ne_zero)))
  · intro x hx y hy heq
    rw [hargument, hargument] at heq
    have heq' : -(x ^ 2 / 4) = -(y ^ 2 / 4) := ofReal_injective heq
    exact (sq_eq_sq₀ hx.1.le hy.1.le).mp (by linarith)

/-- The positive zeros of a Bessel function of arbitrary real order admit a complete,
strictly increasing enumeration tending to infinity.
Duverney Chapter 7, Theorem 7.7. -/
theorem exists_strictMono_besselJ_positive_zeros (ν : ℝ) :
    ∃ z : ℕ → ℝ, StrictMono z ∧ Tendsto z atTop atTop ∧
      (∀ n : ℕ, 0 < z n ∧ Complex.besselJ ν (z n) = 0) ∧
      ∀ x : ℝ, (0 < x ∧ Complex.besselJ ν x = 0) ↔ ∃ n : ℕ, z n = x := by
  let Z : Set ℝ := {x | 0 < x ∧ besselJ ν x = 0}
  have : Infinite Z := (besselJ_infinite_zeros_of_real ν).to_subtype
  have hfinite (R : ℝ) : {i : Z | (i : ℝ) ≤ R}.Finite := by
    have hpre : ((Subtype.val : Z → ℝ) ⁻¹'
        {x : ℝ | 0 < x ∧ besselJ ν x = 0 ∧ x ≤ R}).Finite :=
      (finite_setOf_besselJ_eq_zero_of_pos_le ν R).preimage Subtype.val_injective.injOn
    exact hpre.subset fun i hi => ⟨i.property.1, i.property.2, hi⟩
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun i : Z => (i : ℝ)) hfinite
  have hinj : Function.Injective (fun n : ℕ => (e n : ℝ)) :=
    Subtype.val_injective.comp e.injective
  have hstrict : StrictMono (fun n : ℕ => (e n : ℝ)) := he.strictMono_of_injective hinj
  have hlim := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfinite e.injective
  refine ⟨fun n => (e n : ℝ), hstrict, hlim, fun n => (e n).property, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := e.surjective ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · rintro ⟨n, rfl⟩
    exact (e n).property

/-- Positive derivative zeros of `J` of positive order form a finite set below
any fixed real upper bound. Compact finiteness uses TauCeti's isolated-zero theorem. -/
theorem finite_setOf_deriv_besselJ_eq_zero_of_pos_le {ν : ℝ} (hν : 0 < ν) (R : ℝ) :
    {x : ℝ | 0 < x ∧ deriv (besselJ ν) x = 0 ∧ x ≤ R}.Finite := by
  have ha : AnalyticOnNhd ℂ (diniNormalized ν 0) univ := fun z _ => analyticAt_diniNormalized ν 0 z
  have hfin := ha.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ (0 : ℂ)) (diniNormalized_zero_ne_zero_of_pos hν)
    (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
  have hpre := hfin.preimage (f := fun x : ℝ => (x : ℂ)) ofReal_injective.injOn
  refine hpre.subset ?_
  intro x hx
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2.2
  · exact (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν hx.1).mpr hx.2.1

/-- For every positive order, the derivative of `J` has infinitely many positive zeros. -/
theorem infinite_setOf_deriv_besselJ_eq_zero_of_pos {ν : ℝ} (hν : 0 < ν) :
    Set.Infinite {x : ℝ | 0 < x ∧ deriv (besselJ ν) x = 0} := by
  obtain ⟨j, hj, hjlim, hjzero, hjrange⟩ := exists_strictMono_besselJ_positive_zeros ν
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨n, hn⟩ := (hjlim.eventually (eventually_gt_atTop M)).exists
  have hgap (x : ℝ) (hx : x ∈ Ioo (j n) (j (n + 1))) : besselJ ν x ≠ 0 := by
    intro hzero
    obtain ⟨k, hk⟩ := (hjrange x).mp ⟨(hjzero n).1.trans hx.1, hzero⟩
    have hnk : n < k := hj.lt_iff_lt.mp (by rw [hk]; exact hx.1)
    have hkn : k < n + 1 := hj.lt_iff_lt.mp (by rw [hk]; exact hx.2)
    omega
  obtain ⟨x, hx, hzero⟩ := (existsUnique_diniZero_between_besselJ_zeros (A := 0)
    (by linarith : -1 < ν) (hjzero n).1 (hj (Nat.lt_succ_self n))
    (hjzero n).2 (hjzero (n + 1)).2 hgap).exists
  exact ⟨x, ⟨(hjzero n).1.trans hx.1,
    (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν ((hjzero n).1.trans hx.1)).mp hzero⟩,
    hn.trans hx.1⟩

/-- The positive derivative zeros of `J` of positive order form an infinite set. -/
@[deprecated infinite_setOf_deriv_besselJ_eq_zero_of_pos (since := "2026-11-16")]
theorem infinite_setOf_deriv_besselJ_eq_zero_of_pos_le {ν : ℝ} (hν : 0 < ν) :
    Set.Infinite {x : ℝ | 0 < x ∧ deriv (besselJ ν) x = 0} :=
  infinite_setOf_deriv_besselJ_eq_zero_of_pos hν

/-- Every positive derivative zero of `J` of positive order exceeds the order. -/
theorem order_lt_of_deriv_besselJ_eq_zero {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hzero : deriv (besselJ ν) x = 0) : ν < x := by
  have hD := (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν hx).mpr hzero
  obtain ⟨heq, hpos⟩ := integral_norm_besselJ_sq_of_diniZero (by linarith : -1 < ν) hx hD
  rw [heq] at hpos
  by_contra hnot
  have hle : x ≤ ν := le_of_not_gt hnot
  have hsq : x ^ 2 ≤ ν ^ 2 := (sq_le_sq₀ hx.le hν.le).mpr hle
  have hcoef : 1 + ((0 : ℝ) ^ 2 - ν ^ 2) / x ^ 2 ≤ 0 := by
    rw [show 1 + ((0 : ℝ) ^ 2 - ν ^ 2) / x ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by
      field_simp [hx.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg x)
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2))) hpos

/-- For positive order, all positive derivative zeros admit a strictly increasing
complete enumeration tending to infinity, whose first term exceeds the order.
The enumeration uses TauCeti's Northcott ordering API. -/
theorem exists_strictMono_deriv_besselJ_positive_zeros {ν : ℝ} (hν : 0 < ν) :
    ∃ z : ℕ → ℝ, StrictMono z ∧ Tendsto z atTop atTop ∧
      (∀ n : ℕ, 0 < z n ∧ deriv (besselJ ν) (z n) = 0) ∧ ν < z 0 ∧
      ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, z n = x := by
  let Z : Set ℝ := {x | 0 < x ∧ deriv (besselJ ν) x = 0}
  have : Infinite Z := (infinite_setOf_deriv_besselJ_eq_zero_of_pos hν).to_subtype
  have hfinite (R : ℝ) : {i : Z | (i : ℝ) ≤ R}.Finite := by
    have hpre : ((Subtype.val : Z → ℝ) ⁻¹'
        {x : ℝ | 0 < x ∧ deriv (besselJ ν) x = 0 ∧ x ≤ R}).Finite :=
      (finite_setOf_deriv_besselJ_eq_zero_of_pos_le hν R).preimage Subtype.val_injective.injOn
    exact hpre.subset fun i hi => ⟨i.property.1, i.property.2, hi⟩
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun i : Z => (i : ℝ)) hfinite
  have hinj : Function.Injective (fun n : ℕ => (e n : ℝ)) :=
    Subtype.val_injective.comp e.injective
  refine ⟨fun n => (e n : ℝ), he.strictMono_of_injective hinj,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfinite e.injective,
    fun n => (e n).property,
    order_lt_of_deriv_besselJ_eq_zero hν (e 0).property.1 (e 0).property.2, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := e.surjective ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · rintro ⟨n, rfl⟩
    exact (e n).property


/-- Two distinct positive zeros of `J_ν` enclose a zero of `Y_ν`, for every real order. -/
theorem exists_besselY_zero_between_besselJ_zeros (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hua : besselJ ν a = 0) (hub : besselJ ν b = 0) :
    ∃ x ∈ Ioo a b, besselY ν x = 0 := by
  have hW (x : ℝ) (hx : 0 < x) :
      ODE.wronskian (fun t : ℝ => (besselJ ν t).re) (fun t : ℝ => (besselY ν t).re) x ≠ 0 := by
    have hw := Real.wronskian_cylinder_combination ν 1 0 0 1 hx
    simp only [one_mul,zero_mul,add_zero,zero_add,mul_one,sub_zero] at hw
    rw [hw]
    exact div_ne_zero (by norm_num) (mul_ne_zero Real.pi_ne_zero hx.ne')
  obtain ⟨x,hx,hzero⟩ := ODE.exists_zero_Ioo_of_wronskian_ne_zero hab
    (fun x hx => ((hasDerivAt_besselJ (ν := (ν : ℂ))
      (Or.inl (ha.trans_le hx.1))).real_of_complex).differentiableAt)
    (fun x hx => ((hasDerivAt_besselY (ν : ℂ)
      (Or.inl (ha.trans_le hx.1))).real_of_complex).differentiableAt)
    (fun x hx => hW x (ha.trans_le hx.1))
    (by rw [hua,zero_re]) (by rw [hub,zero_re])
  refine ⟨x,hx,?_⟩
  rw [besselY_ofReal_eq_re ν x (ha.trans hx.1),hzero,ofReal_zero]

/-- At every real order, only finitely many positive zeros of `Y_ν` lie below
a given real upper bound. Separation excludes accumulation at the singular endpoint. -/
theorem finite_setOf_besselY_eq_zero_of_pos_le (ν R : ℝ) :
    {x : ℝ | 0 < x ∧ besselY ν x = 0 ∧ x ≤ R}.Finite := by
  obtain ⟨j,hj,_,hjzero,hjrange⟩ := exists_strictMono_besselJ_positive_zeros ν
  have hJ0 : 0 < j 0 := (hjzero 0).1
  have hY0 : besselY ν (j 0) ≠ 0 := by
    intro hy
    have hw := wronskian_besselJ_besselY (ν : ℂ) (z := (j 0 : ℂ)) (Or.inl hJ0)
    rw [(hjzero 0).2,hy,zero_mul,mul_zero,sub_self] at hw
    exact (div_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ofReal_ne_zero.mpr hJ0.ne'))) hw.symm
  have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ (fun t : ℝ => (besselY ν t).re) x :=
    (hasDerivAt_besselY (ν : ℂ) (Or.inl hx)).real_of_complex.differentiableAt
  have hdJ (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ (fun t : ℝ => (besselJ ν t).re) x :=
    (hasDerivAt_besselJ (ν := (ν : ℂ)) (Or.inl hx)).real_of_complex.differentiableAt
  have hW (t : ℝ) (ht : 0 < t) :
      ODE.wronskian (fun s : ℝ => (besselY ν s).re) (fun s : ℝ => (besselJ ν s).re) t ≠ 0 := by
    have hw := Real.wronskian_cylinder_combination ν 0 1 1 0 ht
    simp only [zero_mul,one_mul,zero_add,add_zero,zero_sub,neg_mul] at hw
    rw [hw]
    exact div_ne_zero (by norm_num) (mul_ne_zero Real.pi_ne_zero ht.ne')
  have hordered (a b : ℝ) (ha : 0 < a ∧ besselY ν a = 0 ∧ a < j 0)
      (hb : 0 < b ∧ besselY ν b = 0 ∧ b < j 0) (hab : a < b) : False := by
    obtain ⟨c,hc,hzero⟩ := ODE.exists_zero_Ioo_of_wronskian_ne_zero hab
      (fun t ht => hd t (ha.1.trans_le ht.1))
      (fun t ht => hdJ t (ha.1.trans_le ht.1)) (fun t ht => hW t (ha.1.trans_le ht.1))
      (by rw [ha.2.1,zero_re]) (by rw [hb.2.1,zero_re])
    have hcpos := ha.1.trans hc.1
    have hJc : besselJ ν c = 0 := by rw [besselJ_ofReal_eq_re ν c hcpos,hzero,ofReal_zero]
    obtain ⟨n,hn⟩ := (hjrange c).mp ⟨hcpos,hJc⟩
    have hn0 := hj.monotone (Nat.zero_le n)
    rw [hn] at hn0
    linarith [hb.2.2,hc.2]
  have hsmall : {x : ℝ | 0 < x ∧ besselY ν x = 0 ∧ x < j 0}.Subsingleton := by
    intro a ha b hb
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hab | hba
    · exact hordered a b ha hb hab
    · exact hordered b a hb ha hba
  let K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (j 0) R
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have ha : AnalyticOnNhd ℂ (besselY (ν : ℂ)) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro z hz
    exact (hasDerivAt_besselY (ν : ℂ) (Or.inl hz)).differentiableAt.differentiableWithinAt
  have hKsub : K ⊆ {z : ℂ | 0 < z.re} := by
    rintro z ⟨x,hx,rfl⟩
    exact hJ0.trans_le hx.1
  -- TauCeti supplies compact finiteness for zeros of a nontrivial analytic function.
  have hfin := ha.finite_setOf_mem_and_eq_zero_of_isCompact
    (convex_halfSpace_re_gt 0).isPreconnected
    hJ0 hY0 hK hKsub
  have hpre := hfin.preimage (f := fun x : ℝ => (x : ℂ)) ofReal_injective.injOn
  refine (hsmall.finite.union hpre).subset ?_
  intro x hx
  rcases lt_or_ge x (j 0) with hlt | hle
  · exact Or.inl ⟨hx.1,hx.2.1,hlt⟩
  · exact Or.inr ⟨⟨x,⟨hle,hx.2.2⟩,rfl⟩,hx.2.1⟩

/-- For every real order, the second-kind Bessel function has infinitely many positive zeros. -/
theorem infinite_setOf_besselY_eq_zero_of_pos (ν : ℝ) :
    Set.Infinite {x : ℝ | 0 < x ∧ besselY ν x = 0} := by
  obtain ⟨j,hj,hjlim,hjzero,_⟩ := exists_strictMono_besselJ_positive_zeros ν
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n,hn⟩ := (hjlim.eventually (eventually_gt_atTop M)).exists
  obtain ⟨x,hx,hzero⟩ := exists_besselY_zero_between_besselJ_zeros ν (hjzero n).1
    (hj (Nat.lt_succ_self n))
    (hjzero n).2 (hjzero (n + 1)).2
  exact ⟨x,⟨(hjzero n).1.trans hx.1,hzero⟩,hn.trans hx.1⟩

/-- The second-kind positive zeros also have a complete increasing enumeration,
Temme Exercise 9.5, p. 250. -/
theorem Real.exists_strictMono_besselY_positive_zeros (ν : ℝ) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧ StrictMono y ∧ Tendsto y atTop atTop ∧
      ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x) := by
  let Z : Set ℝ := {x | 0 < x ∧ besselY ν x = 0}
  have : Infinite Z := (infinite_setOf_besselY_eq_zero_of_pos ν).to_subtype
  have hfinite (R : ℝ) : {i : Z | (i : ℝ) ≤ R}.Finite := by
    have hpre := (finite_setOf_besselY_eq_zero_of_pos_le ν R).preimage
      (f := (Subtype.val : Z → ℝ)) Subtype.val_injective.injOn
    exact hpre.subset fun i hi => ⟨i.property.1,i.property.2,hi⟩
  -- TauCeti enumerates all zeros from the finite-sublevel property.
  obtain ⟨e,he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun i : Z => (i : ℝ)) hfinite
  have hinj : Function.Injective (fun n : ℕ => (e n : ℝ)) :=
    Subtype.val_injective.comp e.injective
  have hstrict : StrictMono (fun n : ℕ => (e n : ℝ)) := he.strictMono_of_injective hinj
  have hlim := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfinite e.injective
  refine ⟨fun n => (e n : ℝ),fun n => (e n).property.1,hstrict,hlim,?_⟩
  intro x hx
  constructor
  · intro hzero
    obtain ⟨n,hn⟩ := e.surjective ⟨x,hx,hzero⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  · rintro ⟨n,rfl⟩
    exact (e n).property.2

end DLMF.Bessel
