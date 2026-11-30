/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Lommel
public import DLMF.Struve.Basic.Functions
public import DLMF.Core.Basic
import DLMF.Bessel.NeumannSeries
import DLMF.Hypergeometric.GeneralizedContinuity
import DLMF.Struve.SeriesAndEquations
import DLMFMathlib.Analysis.Complex.ParameterLimits
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Pochhammer.Gamma
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Basic.GeneralizedCalculus
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.Struve.LommelSeries

/-!
# Lommel functions and parameter continuation (DLMF §11.9)

This file continues the capital Lommel function `S_{μ,ν}(z)` to exceptional parameters and
proves its differential equation, the shift `μ ↦ μ + 2` and the termination of its asymptotic
expansion. The series, the small-Lommel equation and the asymptotic expansion live in
`DLMF.Struve.LommelSeries`.

## Main definitions

* `lommelNumerator`: the entire numerator of the regular capital Lommel function.

## Main results

* `lommelCapital_ode`: the inhomogeneous Bessel equation DLMF 11.9.1 at all parameters.
* `lommelCapital_terminates`: the asymptotic expansion DLMF 11.9.9 terminates when `μ ± ν` is a
  positive odd integer.
* `lommelCapital_parameter_limit`: the parameter limit defining `lommelCapital` at exceptional
  parameters.
* `lommelCapital_add_two`: the shift `μ ↦ μ + 2`.

## Implementation notes

The definitions `lommelA`, `LommelRegular`, `lommelS` and `lommelCapitalRegular`, with
DLMF 11.9.4 and the evenness in `ν`, are in `DLMF.Struve.Basic.Lommel`.
The capital-Lommel
 parameter limit
is proved by cancelling the Gamma poles against a jointly entire regularized numerator; at
intersections of polar hyperplanes, its two vanishing partial derivatives supply the double
cancellation. The finite-shift identity for reciprocal Gamma comes from lean-codes'
`Pochhammer.Gamma`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Struve

open DLMF.Bessel

/-- Degree recurrence for capital Lommel on the regular parameter domain;
it is independent of the outstanding exceptional-parameter limit theorem. -/
theorem lommelCapital_add_two_of_regular {μ ν : ℂ} (h : LommelRegular μ ν)
    {z : ℂ} (hz : z ∈ slitPlane) :
    lommelCapital (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapital μ ν z := by
  rw [lommelCapital_regular h.add_two hz, lommelCapital_regular h hz]
  exact lommelCapitalRegular_add_two h hz

end DLMF.Struve

/-! ## Holomorphic lower-parameter support for exceptional continuation

The local uniform reciprocal-Gamma factorial bound and the general series-holomorphy
API establish joint holomorphy. Exceptional 1F2 tails reduce exactly to 0F1.
These support lemmas feed the pole-cancellation proof of the capital-Lommel parameter limit.
-/

open Complex Filter Set
open scoped Topology Nat Real
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
noncomputable section
namespace DLMF.Struve
open DLMF.Hypergeometric DLMF.Bessel

/-- The regularized 1F2 numerator is jointly entire in both lower parameters. -/
theorem differentiable_regularized1F2_params (q : ℂ) :
    Differentiable ℂ (fun p : ℂ × ℂ => regularizedHGFun {1} {p.1,p.2} q) := by
  have heq : (fun p : ℂ × ℂ => regularizedHGFun {1} {p.1,p.2} q) =
      fun p => ∑' n : ℕ, q ^ n * (Gamma (p.1 + n))⁻¹ * (Gamma (p.2 + n))⁻¹ := by
    funext p
    rw [(hasSum_regularized1F2 1 p.1 p.2 q).tsum_eq.symm]
    congr 1
    funext n
    rw [regularized1F2_one_coeff]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, ← differentiableOn_univ]
  refine Complex.differentiableOn_tsum_of_eventually_dominated isOpen_univ
    (fun n => ?_) (fun p hp => ?_)
  · exact ((differentiable_const _).mul
      (differentiable_one_div_Gamma.comp (differentiable_fst.add_const _))).mul
      (differentiable_one_div_Gamma.comp (differentiable_snd.add_const _)) |>.differentiableOn
  · set K : Set ℂ := Metric.closedBall p.1 1 ∪ Metric.closedBall p.2 1
    have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
    obtain ⟨m,C,hC,hbound⟩ := Complex.exists_uniform_norm_inv_Gamma_add_nat hK
    set u : ℕ → ℝ := fun n => C ^ 2 * ‖q‖^n / ((n - m)!)
    have hu : Summable u := by
      rw [← summable_nat_add_iff m]
      have hh := (Real.summable_pow_div_factorial ‖q‖).mul_left (C ^ 2*‖q‖^m)
      convert hh using 1
      funext n
      simp only [u, Nat.add_sub_cancel, pow_add]
      ring
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p (by norm_num), m,u,hu,?_⟩
    intro n hn w hw
    have hw1 : w.1 ∈ K := by
      apply Or.inl
      change dist w.1 p.1 ≤ 1
      exact (le_max_left _ _).trans (le_of_lt hw)
    have hw2 : w.2 ∈ K := by
      apply Or.inr
      change dist w.2 p.2 ≤ 1
      exact (le_max_right _ _).trans (le_of_lt hw)
    have h1 := hbound w.1 hw1 (n - m)
    have h2 := hbound w.2 hw2 (n - m)
    rw [← Nat.cast_add, Nat.sub_add_cancel hn] at h1 h2
    have hf : (1:ℝ) ≤ ((n-m)! : ℕ) := by
                                        exact_mod_cast Nat.one_le_iff_ne_zero.2
                                          (Nat.factorial_ne_zero (n - m))
    have hc : C / (((n - m)! : ℕ):ℝ) ≤ C := div_le_self hC hf
    simp only [norm_mul, norm_pow]
    calc ‖q‖^n * ‖(Gamma (w.1 + n))⁻¹‖ * ‖(Gamma (w.2 + n))⁻¹‖ ≤
        ‖q‖^n * C * (C / (((n - m)! : ℕ):ℝ)) := by gcongr; exact h1.trans hc
      _ = u n := by simp only [u]; ring

/-- The Weber continuation makes the second-kind Bessel function entire in its order. -/
theorem differentiable_besselY_order {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun ν : ℂ => besselY ν z) := by
  intro ν
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n,rfl⟩ := hν
    have hD := ((differentiable_besselD (slitPlane_ne_zero hz)).analyticAt n).dslope (n:ℂ)
    have hS := ((show Differentiable ℂ (fun ν : ℂ => sin (ν * π)) by fun_prop).analyticAt
        n).dslope (n:ℂ)
    refine (hD.differentiableAt.div hS.differentiableAt
      (dslope_sin_ne_zero n (Metric.mem_ball_self (by norm_num)))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (n:ℂ) (by norm_num : (0:ℝ)<1 / 2)] with μ hμ
    exact besselY_eq_dslope n hμ hz
  · push Not at hν
    have hS : sin (ν * π) ≠ 0 := sin_mul_pi_ne_zero hν
    have hopen : IsOpen {μ : ℂ | sin (μ * π) ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    refine ((differentiable_besselD (slitPlane_ne_zero hz) ν).div
        (show DifferentiableAt ℂ (fun μ : ℂ => sin (μ * π)) ν by fun_prop)
        hS).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hS] with μ hμ
    exact besselY_eq_of_not_int (fun k hk => hμ (by rw [hk, Complex.sin_int_mul_pi])) z

/-- The entire numerator of the regular capital Lommel function in its two half-parameters. -/
@[expose]
def lommelNumerator (a b z : ℂ) : ℂ :=
  z ^ (a + b) / 4 * regularizedHGFun {1} {a + 1,b + 1} (-(z ^ 2 / 4)) -
    2 ^ (a + b - 2) * (cos (b * π) * besselJ (a - b) z + sin (b * π) * besselY (a - b) z)

/-- When a lower half-parameter is a nonpositive integer, the 1F2 tail is a 0F1. -/
lemma regularized1F2_one_neg_nat (n : ℕ) (b q : ℂ) :
    regularizedHGFun {1} {1 - (n:ℂ),b + 1} q =
      q ^ n * regularizedHGFun (∅ : Multiset ℂ) {b + n + 1} q := by
  have h := (hasSum_regularized1F2 1 (1 - (n:ℂ)) (b + 1) q).summable
  rw [(hasSum_regularized1F2 1 (1 - (n:ℂ)) (b + 1) q).tsum_eq.symm, ← h.sum_add_tsum_nat_add n]
  have hh : ∑ k ∈ Finset.range n, regularizedHGFunCoeff {1} {1 - (n:ℂ),b + 1} k * q ^ k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [regularized1F2_one_coeff, show 1 - (n:ℂ) + k = -((n - k - 1:ℕ):ℂ) by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring,
      Gamma_neg_nat_eq_zero]
    simp
  rw [hh, zero_add, regularized0F1_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [regularized1F2_one_coeff,
    show 1 - (n:ℂ) + (k + n:ℕ) = (k:ℂ) + 1 by push_cast; ring,
    show b + 1 + (k + n:ℕ) = b + n + 1 + k by push_cast; ring,
    Gamma_nat_eq_factorial]
  simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The capital-Lommel cancellation numerator is symmetric in its half-parameters. -/
theorem lommelNumerator_symm (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelNumerator a b z = lommelNumerator b a z := by
  unfold lommelNumerator
  rw [show ({b+1, a+1}:Multiset ℂ)={a+1, b+1} by simp only [Multiset.insert_eq_cons];
                                                 exact Multiset.cons_swap _ _ _, add_comm b a]
  have he : b - a = -(a - b) := by ring
  rw [he, besselJ_neg_eq (a - b) hz, besselY_neg (a - b) hz]
  have hc := cos_sub (a * π) (b * π)
  have hs := sin_sub (a * π) (b * π)
  rw [show a * π - b * π=(a - b) * π by ring] at hc hs
  have hca := sin_sq_add_cos_sq (a * π)
  have hcb := sin_sq_add_cos_sq (b * π)
  rw [hc,hs]
  linear_combination (2 ^ (a + b - 2) * cos (b * π) * besselJ (a - b) z) * hca +
    (2 ^ (a + b - 2) * sin (b * π) * besselY (a - b) z) * hca

/-- The regular capital Lommel function is a product of Gamma factors and its entire numerator. -/
private lemma lommelRegular_eq_numerator {μ ν z : ℂ} (h : LommelRegular μ ν) :
    lommelCapitalRegular μ ν z=Gamma ((μ + ν + 1) / 2) * Gamma ((μ - ν + 1) / 2)*
      lommelNumerator ((μ + ν + 1) / 2) ((μ - ν + 1) / 2) z := by
  rw [lommelCapitalRegular,lommelS_eq_regularized h]
  simp only [lommelNumerator]
  have hp : ((μ + ν + 1) / 2 + (μ - ν + 1) / 2)=μ + 1 := by ring
  have ha : (μ + ν + 1) / 2 - (μ - ν + 1) / 2=ν := by ring
  rw [hp,ha,show μ + 1 - 2=μ - 1 by ring,
    show (μ + ν + 1) / 2 + 1=(μ + ν + 3) / 2 by ring,
    show (μ - ν + 1) / 2 + 1=(μ - ν + 3) / 2 by ring,
    show ({(μ + ν + 3) / 2,(μ - ν + 3) / 2}:Multiset ℂ) = {(μ - ν + 3) / 2,(μ + ν + 3) / 2} by
      simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _]
  have hs : sin ((μ - ν) * π / 2) = -cos (((μ - ν + 1) / 2) * π) := by
    rw [show (μ - ν + 1) / 2 * π=(μ - ν) * π / 2 + π / 2 by ring,cos_add_pi_div_two]
    ring
  have hc : cos ((μ - ν) * π / 2)=sin (((μ - ν + 1) / 2) * π) := by
    rw [show (μ - ν + 1) / 2 * π=(μ - ν) * π / 2 + π / 2 by ring,sin_add_pi_div_two]
  rw [hs,hc]
  ring

/-- The first half-parameter hyperplane cancels a Gamma pole in the capital Lommel function. -/
private lemma lommelNumerator_neg_nat_left (n : ℕ) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelNumerator (-(n:ℂ)) b z=0 := by
  have hz0 := slitPlane_ne_zero hz
  have hcn : cos ((n:ℂ) * π)=(-1:ℂ) ^ n := by
    simpa using cos_int_mul_pi_complex (n:ℤ)
  have hsn : sin ((n:ℂ) * π)=0 := Complex.sin_nat_mul_pi n
  have hc : cos ((b + n) * π)=(-1:ℂ) ^ n * cos (b * π) := by
    rw [add_mul,cos_add,hcn,hsn];ring
  have hs : sin ((b + n) * π)=(-1:ℂ) ^ n * sin (b * π) := by
    rw [add_mul,sin_add,hcn,hsn];ring
  have hB : cos (b * π) * besselJ (-(n:ℂ) - b) z + sin (b * π) * besselY (-(n:ℂ) - b) z=
      (-1:ℂ) ^ n * besselJ (b + n) z := by
    rw [show -(n:ℂ) - b= -(b + n) by ring,besselJ_neg_eq _ hz,besselY_neg _ hz,hc,hs]
    linear_combination ((-1:ℂ) ^ n * besselJ (b + n) z) * sin_sq_add_cos_sq (b * π)
  have hp : z ^ (b - n) / 4 * (-z ^ 2 / 4) ^ n =
      2 ^ (b - n - 2) * (-1:ℂ) ^ n * (z / 2) ^ (b + n) := by
    rw [div_two_cpow hz0]
    have hzp : z ^ (b + n)=z ^ (b - n) * z ^ (2 * n) := by
      rw [← cpow_natCast,← cpow_add _ _ hz0]
      congr 1
      push_cast
      ring
    have h2p : (2:ℂ) ^ (b + n)=(2:ℂ) ^ (b - n - 2) * (2:ℂ) ^ (2 * n + 2:ℕ) := by
      rw [← cpow_natCast,← cpow_add _ _ two_ne_zero]
      congr 1
      push_cast
      ring
    rw [hzp,h2p,neg_div,neg_pow,div_pow,pow_mul]
    have he : (2:ℂ) ^ (b - n - 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hn : (2:ℂ) ^ (2 * n + 2)=(4:ℂ) ^ n * 4 := by
      rw [pow_add,pow_mul]
      norm_num
    rw [hn]
    field_simp
  rw [lommelNumerator,show -(n:ℂ) + b=b - n by ring,
    show -(n:ℂ) + 1=1 - (n:ℂ) by ring,regularized1F2_one_neg_nat,hB,
    besselJ_eq_regularized]
  rw [neg_div] at hp
  linear_combination (regularizedHGFun (∅ : Multiset ℂ) {b + n + 1} (-(z ^ 2 / 4))) * hp

/-- The second half-parameter hyperplane cancels a Gamma pole as well. -/
private lemma lommelNumerator_neg_nat_right (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelNumerator a (-(n:ℂ)) z=0 := by
  rw [lommelNumerator_symm a _ hz,lommelNumerator_neg_nat_left n a hz]

/-- The numerator is jointly entire in its two half-parameters. -/
private lemma lommelNumerator_differentiable {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun p : ℂ × ℂ => lommelNumerator p.1 p.2 z) := by
  have hJ := differentiable_besselJ_order (slitPlane_ne_zero hz)
  have hY := differentiable_besselY_order hz
  have hmap : Differentiable ℂ (fun p : ℂ × ℂ => (p.1 + 1,p.2 + 1)) := by fun_prop
  have hF := (differentiable_regularized1F2_params (-(z ^ 2 / 4))).comp hmap
  have hsum : Differentiable ℂ (fun p : ℂ × ℂ => p.1 + p.2) := by fun_prop
  have hp : Differentiable ℂ (fun p : ℂ × ℂ => z ^ (p.1 + p.2)) :=
    hsum.const_cpow (Or.inl (slitPlane_ne_zero hz))
  have hp2 : Differentiable ℂ (fun p : ℂ × ℂ => (2:ℂ) ^ (p.1 + p.2 - 2)) :=
    (hsum.sub_const 2).const_cpow (Or.inl two_ne_zero)
  have hc : Differentiable ℂ (fun p : ℂ × ℂ => cos (p.2 * π)) := by fun_prop
  have hs : Differentiable ℂ (fun p : ℂ × ℂ => sin (p.2 * π)) := by fun_prop
  simpa only [lommelNumerator, div_eq_mul_inv, Function.comp_def, Pi.mul_def, Pi.sub_def,
      Pi.add_def] using
    (((hp.mul_const ((4:ℂ)⁻¹)).mul hF).sub (hp2.mul
      ((hc.mul (hJ.comp (differentiable_fst.sub differentiable_snd))).add
        (hs.mul (hY.comp (differentiable_fst.sub differentiable_snd))))))

/-- The pole-free reciprocal-Gamma shift also gives a totalized backward shift. -/
private lemma lommel_gamma_backward (s : ℂ) (n : ℕ) :
    Gamma s=Gamma (s + n + 1) / (∏ j ∈ Finset.range (n + 1), (s + j)) := by
  have h := one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat s (n + 1)
  have hi := congrArg Inv.inv h
  have hp : (ascPochhammer ℂ (n + 1)).eval s=∏ j ∈ Finset.range (n + 1), (s + j) := by
    simpa [pochhammer] using pochhammer_mul_pow s (1:ℂ) (n + 1)
  simp only [inv_inv,mul_inv,hp,Nat.cast_add,Nat.cast_one] at hi
  rw [hi]
  simp only [div_eq_mul_inv]
  ring

/-- A Gamma pole in an affine half-parameter has one explicit linear denominator. -/
private lemma lommel_gamma_affine_pole (c μ : ℂ) (n : ℕ) (ha : (μ + c) / 2= -(n:ℂ)) :
    ∃ U : ℂ → ℂ, ContinuousAt U μ ∧ ∀ᶠ w in 𝓝[≠] μ,
      Gamma ((w + c) / 2)=U w / (w - μ) := by
  let A : ℂ → ℂ := fun w => (w + c) / 2
  let P : ℂ → ℂ := fun w => ∏ j ∈ Finset.range n, (A w + j)
  let U : ℂ → ℂ := fun w => 2 * Gamma (A w + n + 1) / P w
  have hP0 : P μ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [show A μ= -(n:ℂ) from ha]
    intro he
    have hjn : j=n := by exact_mod_cast (show (j:ℂ)=n by linear_combination he)
    have hj' := Finset.mem_range.mp hj
    omega
  have hP : Continuous P := by dsimp only [P,A]; fun_prop
  have hG : ContinuousAt (fun w => Gamma (A w + n + 1)) μ := by
    have he : A μ + n + 1=1 := by rw [show A μ= -(n:ℂ) from ha]; ring
    have hg : ContinuousAt Gamma (A μ + n + 1) := by rw [he]; exact continuousAt_Gamma_one
    have hA : Continuous A := by dsimp only [A]; fun_prop
    have hi : ContinuousAt (Gamma ∘ (fun w : ℂ => A w + n + 1)) μ :=
      ContinuousAt.comp (f:=fun w : ℂ => A w + n + 1) (x:=μ) hg
        ((hA.continuousAt.add_const (n:ℂ)).add_const 1)
    simpa only [Function.comp_def] using hi
  refine ⟨U,(hG.const_mul 2).div hP.continuousAt hP0,?_⟩
  have hPn : ∀ᶠ w in 𝓝 μ, P w ≠ 0 :=
    (isOpen_ne_fun hP continuous_const).mem_nhds hP0
  filter_upwards [hPn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwμ
  have hwm : w - μ ≠ 0 := sub_ne_zero.mpr hwμ
  have he : A w + n=(w - μ) / 2 := by dsimp [A] at *; linear_combination ha
  change Gamma (A w)=(2 * Gamma (A w + n + 1) / P w) / (w - μ)
  rw [lommel_gamma_backward _ n,Finset.prod_range_succ]
  change Gamma (A w + n + 1) / (P w * (A w + n))=(2 * Gamma (A w + n + 1) / P w) / (w - μ)
  rw [he]
  field_simp

/-- Every punctured affine half-parameter neighborhood consists eventually of Gamma-regular
 points, including when the center itself is a pole. -/
private lemma lommel_eventually_affine_regular (c μ : ℂ) :
    ∀ᶠ w in 𝓝[≠] μ, ∀ n : ℕ, (w + c) / 2 ≠ -(n:ℂ) := by
  have ht : Tendsto (fun w : ℂ => (w + c) / 2) (𝓝[≠] μ) (𝓝[≠] ((μ + c) / 2)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(by fun_prop : ContinuousAt (fun w : ℂ => (w + c) / 2) μ).tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    change (w + c) / 2 ≠ (μ + c) / 2
    intro he
    have hw' : w ≠ μ := hw
    exact hw' (by linear_combination 2 * he)
  by_cases h : ∃ n : ℕ, (μ + c) / 2= -(n:ℂ)
  · obtain ⟨n,hn⟩ := h
    rw [hn] at ht
    exact ht.eventually (eventually_nhdsWithin_ne_neg_nat n)
  · push Not at h
    exact ((by fun_prop : ContinuousAt (fun w : ℂ => (w + c) / 2) μ).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (isOpen_not_neg_nat.mem_nhds h)

/-- At an intersection of the polar hyperplanes, the numerator vanishes to second order along
 the degree parameter. The two partial derivatives vanish separately. -/
private lemma lommelNumerator_diagonal_deriv_zero (μ ν : ℂ) (n k : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) (ha : (μ + ν + 1) / 2= -(n:ℂ)) (hb : (μ - ν + 1) / 2= -(k:ℂ)) :
    deriv (fun w : ℂ => lommelNumerator ((w + ν + 1) / 2) ((w - ν + 1) / 2) z) μ=0 := by
  let A : ℂ → ℂ := fun w => (w + ν + 1) / 2
  let B : ℂ → ℂ := fun w => (w - ν + 1) / 2
  let F : ℂ × ℂ → ℂ := fun p => lommelNumerator p.1 p.2 z
  let L := fderiv ℂ F (A μ,B μ)
  have hd : HasFDerivAt F L (A μ,B μ) := (lommelNumerator_differentiable hz (A μ,B μ)).hasFDerivAt
  have hA : HasDerivAt A (1 / 2) μ := (((hasDerivAt_id' μ).add_const ν).add_const 1).div_const 2
  have hB : HasDerivAt B (1 / 2) μ := (((hasDerivAt_id' μ).sub_const ν).add_const 1).div_const 2
  have hleft := hd.comp_hasDerivAt μ (HasDerivAt.prodMk hA (hasDerivAt_const μ (B μ)))
  have hright := hd.comp_hasDerivAt μ (HasDerivAt.prodMk (hasDerivAt_const μ (A μ)) hB)
  have hfull := hd.comp_hasDerivAt μ (HasDerivAt.prodMk hA hB)
  have hl : (fun w => F (A w,B μ))=fun _ : ℂ => 0 := by
    funext w
    change lommelNumerator (A w) ((μ - ν + 1) / 2) z=0
    rw [hb]
    exact lommelNumerator_neg_nat_right (A w) k hz
  have hr : (fun w => F (A μ,B w))=fun _ : ℂ => 0 := by
    funext w
    change lommelNumerator ((μ + ν + 1) / 2) (B w) z=0
    rw [ha]
    exact lommelNumerator_neg_nat_left n (B w) hz
  simp only [Function.comp_def] at hleft hright hfull
  rw [hl] at hleft
  rw [hr] at hright
  have hl0 : L (1 / 2,0)=0 := hleft.unique (hasDerivAt_const μ 0)
  have hr0 : L (0,1 / 2)=0 := hright.unique (hasDerivAt_const μ 0)
  have hL : L (1 / 2,1 / 2)=0 := by
    rw [show ((1 / 2:ℂ),(1 / 2:ℂ))=(1 / 2,0) + (0,1 / 2) by ext <;> simp,map_add,hl0,hr0,add_zero]
  exact hfull.deriv.trans hL

/-- A simple zero cancels one linear denominator in a punctured limit. -/
private lemma lommel_tendsto_div_sub {F : ℂ → ℂ} (hF : Differentiable ℂ F) (μ : ℂ)
    (h0 : F μ=0) :
    Tendsto (fun w => F w / (w - μ)) (𝓝[≠] μ) (𝓝 (deriv F μ)) := by
  have hD : Differentiable ℂ (dslope F μ) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact hF.differentiableOn
  have ht : Tendsto (dslope F μ) (𝓝[≠] μ) (𝓝 (dslope F μ μ)) :=
    (hD.continuous.continuousAt.tendsto (x:=μ)).mono_left nhdsWithin_le_nhds
  rw [dslope_same] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp [dslope_of_ne _ (show w ≠ μ from hw),slope_def_field,h0]

/-- A double zero cancels two linear denominators; the second divided difference supplies the
 finite limiting value. -/
private lemma lommel_exists_tendsto_div_sub_sq {F : ℂ → ℂ} (hF : Differentiable ℂ F) (μ : ℂ)
    (h0 : F μ=0) (h1 : deriv F μ=0) :
    ∃ c : ℂ, Tendsto (fun w => F w / (w - μ) ^ 2) (𝓝[≠] μ) (𝓝 c) := by
  have hD : Differentiable ℂ (dslope F μ) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact hF.differentiableOn
  refine ⟨deriv (dslope F μ) μ,?_⟩
  have ht := lommel_tendsto_div_sub hD μ (by simpa only [dslope_same] using h1)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [dslope_of_ne _ (show w ≠ μ from hw),slope_def_field,h0,sub_zero,div_div,pow_two]

/-- The one- or two-pole numerator cancellations give a finite parameter limit for every
 capital Lommel function on the slit plane. -/
private lemma lommelCapital_exists_parameter_limit (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ∃ c : ℂ, Tendsto (fun w => lommelCapitalRegular w ν z) (𝓝[≠] μ) (𝓝 c) := by
  let A : ℂ → ℂ := fun w => (w + ν + 1) / 2
  let B : ℂ → ℂ := fun w => (w - ν + 1) / 2
  let F : ℂ → ℂ := fun w => lommelNumerator (A w) (B w) z
  have hAcont : Continuous A := by dsimp only [A]; fun_prop
  have hBcont : Continuous B := by dsimp only [B]; fun_prop
  have hAB : Differentiable ℂ (fun w => (A w,B w)) := by dsimp only [A,B]; fun_prop
  have hF : Differentiable ℂ F := by
    change Differentiable ℂ ((fun p : ℂ × ℂ => lommelNumerator p.1 p.2 z) ∘
      (fun w : ℂ => (A w,B w)))
    exact (lommelNumerator_differentiable hz).comp hAB
  have hevent : ∀ᶠ w in 𝓝[≠] μ,
      lommelCapitalRegular w ν z=Gamma (A w) * Gamma (B w) * F w := by
    filter_upwards [lommel_eventually_affine_regular (ν + 1) μ,
      lommel_eventually_affine_regular (-ν + 1) μ] with w hwa hwb
    have hreg : LommelRegular w ν := by
      intro n
      constructor
      · intro he
        exact hwb n (by linear_combination he / 2)
      · intro he
        exact hwa n (by linear_combination he / 2)
    exact lommelRegular_eq_numerator hreg
  by_cases hApole : ∃ n : ℕ, A μ= -(n:ℂ)
  · obtain ⟨n,hn⟩ := hApole
    obtain ⟨U,hU,hUeq⟩ := lommel_gamma_affine_pole (ν+1) μ n (by simpa only [A,add_assoc] using hn)
    have hUeq' : ∀ᶠ w in 𝓝[≠] μ, Gamma (A w)=U w / (w - μ) := by
      simpa only [A,add_assoc] using hUeq
    have hF0 : F μ=0 := by
      change lommelNumerator (A μ) (B μ) z=0
      rw [hn]
      exact lommelNumerator_neg_nat_left n (B μ) hz
    by_cases hBpole : ∃ k : ℕ, B μ= -(k:ℂ)
    · obtain ⟨k,hk⟩ := hBpole
      obtain ⟨V,hV,hVeq⟩ := lommel_gamma_affine_pole (-ν + 1) μ k
        (by simpa only [B,sub_eq_add_neg,add_assoc] using hk)
      have hVeq' : ∀ᶠ w in 𝓝[≠] μ, Gamma (B w)=V w / (w - μ) := by
        simpa only [B,sub_eq_add_neg,add_assoc] using hVeq
      have hF1 : deriv F μ=0 := lommelNumerator_diagonal_deriv_zero μ ν n k hz hn hk
      obtain ⟨c,hc⟩ := lommel_exists_tendsto_div_sub_sq hF μ hF0 hF1
      have ht : Tendsto (fun w => U w * V w * (F w / (w - μ) ^ 2)) (𝓝[≠] μ) (𝓝 (U μ * V μ * c)) :=
        ((hU.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hV.tendsto.mono_left nhdsWithin_le_nhds)).mul hc
      refine ⟨_,ht.congr' ?_⟩
      filter_upwards [hevent,hUeq',hVeq'] with w hw hu hv
      rw [hw,hu,hv]
      simp only [div_eq_mul_inv,← inv_pow]
      ring
    · push Not at hBpole
      have hG : ContinuousAt (Gamma ∘ B) μ :=
        (continuousAt_Gamma (B μ) hBpole).comp hBcont.continuousAt
      have ht : Tendsto (fun w => U w * Gamma (B w) * (F w / (w - μ))) (𝓝[≠] μ)
          (𝓝 (U μ * Gamma (B μ) * deriv F μ)) :=
        ((hU.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hG.tendsto.mono_left nhdsWithin_le_nhds)).mul (lommel_tendsto_div_sub hF μ hF0)
      refine ⟨_,ht.congr' ?_⟩
      filter_upwards [hevent,hUeq'] with w hw hu
      rw [hw,hu]
      simp only [div_eq_mul_inv]
      ring
  · push Not at hApole
    have hG : ContinuousAt (Gamma ∘ A) μ :=
      (continuousAt_Gamma (A μ) hApole).comp hAcont.continuousAt
    by_cases hBpole : ∃ k : ℕ, B μ= -(k:ℂ)
    · obtain ⟨k,hk⟩ := hBpole
      obtain ⟨V,hV,hVeq⟩ := lommel_gamma_affine_pole (-ν + 1) μ k
        (by simpa only [B,sub_eq_add_neg,add_assoc] using hk)
      have hVeq' : ∀ᶠ w in 𝓝[≠] μ, Gamma (B w)=V w / (w - μ) := by
        simpa only [B,sub_eq_add_neg,add_assoc] using hVeq
      have hF0 : F μ=0 := by
        change lommelNumerator (A μ) (B μ) z=0
        rw [hk]
        exact lommelNumerator_neg_nat_right (A μ) k hz
      have ht : Tendsto (fun w => Gamma (A w) * V w * (F w / (w - μ))) (𝓝[≠] μ)
          (𝓝 (Gamma (A μ) * V μ * deriv F μ)) :=
        ((hG.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hV.tendsto.mono_left nhdsWithin_le_nhds)).mul (lommel_tendsto_div_sub hF μ hF0)
      refine ⟨_,ht.congr' ?_⟩
      filter_upwards [hevent,hVeq'] with w hw hv
      rw [hw,hv]
      simp only [div_eq_mul_inv]
      ring
    · push Not at hBpole
      have hG' : ContinuousAt (Gamma ∘ B) μ :=
        (continuousAt_Gamma (B μ) hBpole).comp hBcont.continuousAt
      have ht : Tendsto (fun w => Gamma (A w) * Gamma (B w) * F w) (𝓝[≠] μ)
          (𝓝 (Gamma (A μ) * Gamma (B μ) * F μ)) :=
        ((hG.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hG'.tendsto.mono_left nhdsWithin_le_nhds)).mul
          (hF.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine ⟨_,ht.congr' ?_⟩
      filter_upwards [hevent] with w hw
      exact hw.symm

/-- Existence of the limiting definition at exceptional parameters. -/
theorem lommelCapital_parameter_limit (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun m => lommelCapitalRegular m ν z) (𝓝[≠] μ) (𝓝 (lommelCapital μ ν z)) := by
  obtain ⟨c,hc⟩ := lommelCapital_exists_parameter_limit μ ν hz
  simpa only [lommelCapital,hc.limUnder_eq] using hc

/-- The Lommel cancellation numerator is jointly continuous in degree and argument on the
 slit plane. -/
private lemma lommelNumerator_joint_continuous (ν : ℂ) {μ z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ => lommelNumerator ((p.1+ν+1)/2) ((p.1-ν+1)/2) p.2) (μ,z) := by
  have hF := continuous_regularized1F2_one.comp
    (show Continuous (fun p : ℂ × ℂ => (((p.1+ν+1)/2)+1,((p.1-ν+1)/2)+1,-(p.2^2/4))) by fun_prop)
  have hJ : ContinuousAt (fun p : ℂ × ℂ => besselJ ν p.2) (μ,z) := by
    have hJ0 : ContinuousAt (fun p : ℂ × ℂ => besselJ p.1 p.2) (ν,z) :=
      continuousOn_besselJ.continuousAt (prod_mem_nhds univ_mem (isOpen_slitPlane.mem_nhds hz))
    exact hJ0.comp (f:=fun p : ℂ × ℂ => (ν,p.2)) (x:=(μ,z)) (by fun_prop)
  have hY : ContinuousAt (fun p : ℂ × ℂ => besselY ν p.2) (μ,z) :=
    (continuousAt_besselY ν hz).comp (f:=fun p : ℂ × ℂ => (ν,p.2)) (x:=(μ,z)) (by fun_prop)
  have hp : ContinuousAt (fun p : ℂ × ℂ => p.2^(((p.1+ν+1)/2)+((p.1-ν+1)/2))) (μ,z) :=
    ContinuousAt.cpow (by fun_prop) (by fun_prop) hz
  have hp2 : Continuous (fun p : ℂ × ℂ => (2:ℂ)^(((p.1+ν+1)/2)+((p.1-ν+1)/2)-2)) :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => ((p.1+ν+1)/2)+((p.1-ν+1)/2)-2).const_cpow
        (Or.inl two_ne_zero)
  have he : ∀ w : ℂ, (w + ν + 1) / 2 - (w - ν + 1) / 2=ν := by intro w;ring
  have hc : ContinuousAt (fun p : ℂ × ℂ => cos (((p.1 - ν + 1) / 2) * π)) (μ,z) := by fun_prop
  have hs : ContinuousAt (fun p : ℂ × ℂ => sin (((p.1 - ν + 1) / 2) * π)) (μ,z) := by fun_prop
  simp only [lommelNumerator,he]
  exact ((hp.div_const 4).mul hF.continuousAt).sub (hp2.continuousAt.mul
    ((hc.mul hJ).add (hs.mul hY)))

/-- All sufficiently close punctured degree parameters are regular. -/
private lemma lommel_eventually_regular (μ ν : ℂ) :
    ∀ᶠ m in 𝓝[≠] μ, LommelRegular m ν := by
  filter_upwards [lommel_eventually_affine_regular (ν + 1) μ,
    lommel_eventually_affine_regular (-ν + 1) μ] with m ha hb
  intro n
  constructor
  · intro he
    exact hb n (by linear_combination he / 2)
  · intro he
    exact ha n (by linear_combination he / 2)

/-- Pole cancellation is continuous jointly in degree and argument, hence the parameter limit
 is locally uniform on the slit plane. -/
private lemma lommelCapital_parameter_locallyUniform (μ ν : ℂ) :
    TendstoLocallyUniformlyOn (fun m => lommelCapitalRegular m ν) (lommelCapital μ ν)
      (𝓝[≠] μ) slitPlane := by
  let A : ℂ → ℂ := fun m => (m + ν + 1) / 2
  let B : ℂ → ℂ := fun m => (m - ν + 1) / 2
  let H : ℂ → ℂ → ℂ := fun z m => lommelNumerator (A m) (B m) z
  let D₁ : ℂ → ℂ → ℂ := fun m z => dslope (H z) μ m
  let D₂ : ℂ → ℂ → ℂ := fun m z => dslope (fun t => D₁ t z) μ m
  have hAcont : Continuous A := by dsimp only [A]; fun_prop
  have hBcont : Continuous B := by dsimp only [B]; fun_prop
  have hHd : ∀ z ∈ slitPlane, Differentiable ℂ (H z) := by
    intro z hz
    change Differentiable ℂ ((fun p : ℂ × ℂ => lommelNumerator p.1 p.2 z) ∘
      (fun m : ℂ => (A m,B m)))
    exact (lommelNumerator_differentiable hz).comp (by dsimp only [A,B]; fun_prop)
  have hHc : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (slitPlane ×ˢ univ) := by
    intro p hp
    exact ((lommelNumerator_joint_continuous ν (μ:=p.2) hp.1).comp
      (f:=Prod.swap) (x:=p) continuous_swap.continuousAt).continuousWithinAt
  have hD₁c := continuousOn_dslope_param isOpen_slitPlane hHc hHd μ
  have hD₁d : ∀ z ∈ slitPlane, Differentiable ℂ (fun t => D₁ t z) := by
    intro z hz
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact (hHd z hz).differentiableOn
  have hD₂c := continuousOn_dslope_param isOpen_slitPlane hD₁c hD₁d μ
  have hDcont : ∀ z ∈ slitPlane, ContinuousAt (fun p : ℂ × ℂ => D₁ p.1 p.2) (μ,z) ∧
      ContinuousAt (fun p : ℂ × ℂ => D₂ p.1 p.2) (μ,z) := by
    intro z hz
    have hmem : slitPlane ×ˢ (univ:Set ℂ) ∈ 𝓝 (z,μ) :=
      prod_mem_nhds (isOpen_slitPlane.mem_nhds hz) univ_mem
    exact ⟨(hD₁c.continuousAt hmem).comp (f:=Prod.swap) (x:=(μ,z)) continuous_swap.continuousAt,
      (hD₂c.continuousAt hmem).comp (f:=Prod.swap) (x:=(μ,z)) continuous_swap.continuousAt⟩
  have hrepr : ∀ᶠ m in 𝓝[≠] μ, ∀ z,
      lommelCapitalRegular m ν z=Gamma (A m) * Gamma (B m) * H z m := by
    filter_upwards [lommel_eventually_regular μ ν] with m hm
    intro z
    exact lommelRegular_eq_numerator hm
  have hpoint : ∀ z ∈ slitPlane,
      Tendsto (fun m => lommelCapitalRegular m ν z) (𝓝[≠] μ) (𝓝 (lommelCapital μ ν z)) :=
    fun z hz => lommelCapital_parameter_limit μ ν hz
  by_cases hApole : ∃ n : ℕ, A μ= -(n:ℂ)
  · obtain ⟨n,hn⟩ := hApole
    obtain ⟨U,hU,hUeq⟩ := lommel_gamma_affine_pole (ν+1) μ n (by simpa only [A,add_assoc] using hn)
    have hUeq' : ∀ᶠ m in 𝓝[≠] μ, Gamma (A m)=U m / (m - μ) := by
      simpa only [A,add_assoc] using hUeq
    have hH0 : ∀ z ∈ slitPlane, H z μ=0 := by
      intro z hz
      change lommelNumerator (A μ) (B μ) z=0
      rw [hn]
      exact lommelNumerator_neg_nat_left n (B μ) hz
    by_cases hBpole : ∃ k : ℕ, B μ= -(k:ℂ)
    · obtain ⟨k,hk⟩ := hBpole
      obtain ⟨V,hV,hVeq⟩ := lommel_gamma_affine_pole (-ν + 1) μ k
        (by simpa only [B,sub_eq_add_neg,add_assoc] using hk)
      have hVeq' : ∀ᶠ m in 𝓝[≠] μ, Gamma (B m)=V m / (m - μ) := by
        simpa only [B,sub_eq_add_neg,add_assoc] using hVeq
      have hH1 : ∀ z ∈ slitPlane, deriv (H z) μ=0 :=
        fun z hz => lommelNumerator_diagonal_deriv_zero μ ν n k hz hn hk
      apply tendstoLocallyUniformlyOn_of_local_extension (E:=fun m z => U m * V m * D₂ m z)
        nhdsWithin_le_nhds isOpen_slitPlane ?_ ?_ hpoint
      · intro z hz
        exact ((hU.comp (x:=(μ,z)) continuousAt_fst).mul
          (hV.comp (x:=(μ,z)) continuousAt_fst)).mul (hDcont z hz).2
      · filter_upwards [hrepr,hUeq',hVeq',self_mem_nhdsWithin] with m hm hu hv hmμ
        intro z hz
        rw [hm z,hu,hv]
        simp only [D₂,D₁,dslope_of_ne _ (show m ≠ μ from hmμ),slope_def_field,
          dslope_same,hH0 z hz,hH1 z hz,sub_zero,div_eq_mul_inv]
        ring
    · push Not at hBpole
      have hG : ContinuousAt (Gamma ∘ B) μ :=
        (continuousAt_Gamma (B μ) hBpole).comp hBcont.continuousAt
      apply tendstoLocallyUniformlyOn_of_local_extension (E:=fun m z => U m * Gamma (B m) * D₁ m z)
        nhdsWithin_le_nhds isOpen_slitPlane ?_ ?_ hpoint
      · intro z hz
        exact ((hU.comp (x:=(μ,z)) continuousAt_fst).mul
          (hG.comp (x:=(μ,z)) continuousAt_fst)).mul (hDcont z hz).1
      · filter_upwards [hrepr,hUeq',self_mem_nhdsWithin] with m hm hu hmμ
        intro z hz
        rw [hm z,hu]
        simp only [D₁,dslope_of_ne _ (show m ≠ μ from hmμ),slope_def_field,hH0 z hz,
          sub_zero,div_eq_mul_inv]
        ring
  · push Not at hApole
    have hG : ContinuousAt (Gamma ∘ A) μ :=
      (continuousAt_Gamma (A μ) hApole).comp hAcont.continuousAt
    by_cases hBpole : ∃ k : ℕ, B μ= -(k:ℂ)
    · obtain ⟨k,hk⟩ := hBpole
      obtain ⟨V,hV,hVeq⟩ := lommel_gamma_affine_pole (-ν + 1) μ k
        (by simpa only [B,sub_eq_add_neg,add_assoc] using hk)
      have hVeq' : ∀ᶠ m in 𝓝[≠] μ, Gamma (B m)=V m / (m - μ) := by
        simpa only [B,sub_eq_add_neg,add_assoc] using hVeq
      have hH0 : ∀ z ∈ slitPlane, H z μ=0 := by
        intro z hz
        change lommelNumerator (A μ) (B μ) z=0
        rw [hk]
        exact lommelNumerator_neg_nat_right (A μ) k hz
      apply tendstoLocallyUniformlyOn_of_local_extension (E:=fun m z => Gamma (A m) * V m * D₁ m z)
        nhdsWithin_le_nhds isOpen_slitPlane ?_ ?_ hpoint
      · intro z hz
        exact ((hG.comp (x:=(μ,z)) continuousAt_fst).mul
          (hV.comp (x:=(μ,z)) continuousAt_fst)).mul (hDcont z hz).1
      · filter_upwards [hrepr,hVeq',self_mem_nhdsWithin] with m hm hv hmμ
        intro z hz
        rw [hm z,hv]
        simp only [D₁,dslope_of_ne _ (show m ≠ μ from hmμ),slope_def_field,hH0 z hz,
          sub_zero,div_eq_mul_inv]
        ring
    · push Not at hBpole
      have hG' : ContinuousAt (Gamma ∘ B) μ :=
        (continuousAt_Gamma (B μ) hBpole).comp hBcont.continuousAt
      apply tendstoLocallyUniformlyOn_of_local_extension
          (E:=fun m z => Gamma (A m) * Gamma (B m) * H z m)
        nhdsWithin_le_nhds isOpen_slitPlane ?_ ?_ hpoint
      · intro z hz
        exact ((hG.comp (x:=(μ,z)) continuousAt_fst).mul
          (hG'.comp (x:=(μ,z)) continuousAt_fst)).mul (lommelNumerator_joint_continuous ν hz)
      · filter_upwards [hrepr] with m hm
        intro z hz
        exact (hm z).symm

/-- The capital Lommel function solves the inhomogeneous Bessel equation throughout the slit
plane, including exceptional parameters filled in by the parameter limit. -/
@[dlmf 11.9.E1]
theorem lommelCapital_ode (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv 2 (lommelCapital μ ν) z + deriv (lommelCapital μ ν) z / z+
      (1 - ν ^ 2 / z ^ 2) * lommelCapital μ ν z=z ^ (μ - 1) := by
  let F : ℂ → ℂ → ℂ := fun m => lommelCapitalRegular m ν
  have hconv := lommelCapital_parameter_locallyUniform μ ν
  have hreg := lommel_eventually_regular μ ν
  have hhol : ∀ᶠ m in 𝓝[≠] μ, AnalyticOnNhd ℂ (F m) slitPlane := by
    filter_upwards [hreg] with m hm
    exact AnalyticOnNhd.congr isOpen_slitPlane (lommelCapital_analytic_ode_of_regular hm).1
      (fun w hw => lommelCapital_regular hm hw)
  have hdiff : ∀ᶠ m in 𝓝[≠] μ, DifferentiableOn ℂ (F m) slitPlane :=
    hhol.mono fun _ h => h.differentiableOn
  have hdiff' : ∀ᶠ m in 𝓝[≠] μ, DifferentiableOn ℂ (deriv (F m)) slitPlane :=
    hhol.mono fun _ h => h.deriv.differentiableOn
  have hconv' := hconv.deriv hdiff isOpen_slitPlane
  have hconv'' := hconv'.deriv hdiff' isOpen_slitPlane
  have hode : ∀ᶠ m in 𝓝[≠] μ,
      deriv (deriv (F m)) z + deriv (F m) z / z + (1 - ν ^ 2 / z ^ 2) * F m z=z ^ (m - 1) := by
    filter_upwards [hreg] with m hm
    have he := (lommelCapital_analytic_ode_of_regular hm).2 z hz
    have heq : lommelCapital m ν =ᶠ[𝓝 z] F m := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact lommelCapital_regular hm hw
    rw [heq.deriv_eq,(heq.iteratedDeriv 2).self_of_nhds,heq.self_of_nhds] at he
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he
  have hl : Tendsto (fun m => deriv (deriv (F m)) z + deriv (F m) z / z+
      (1 - ν ^ 2 / z ^ 2) * F m z) (𝓝[≠] μ)
      (𝓝 (deriv (deriv (lommelCapital μ ν)) z + deriv (lommelCapital μ ν) z / z+
        (1 - ν ^ 2 / z ^ 2) * lommelCapital μ ν z)) :=
    ((hconv''.tendsto_at hz).add ((hconv'.tendsto_at hz).div_const z)).add
      (tendsto_const_nhds.mul (hconv.tendsto_at hz))
  have hr : Tendsto (fun m : ℂ => z ^ (m - 1)) (𝓝[≠] μ) (𝓝 (z ^ (μ - 1))) :=
    ((continuousAt_const_cpow (slitPlane_ne_zero hz)).comp
      (f:=fun m : ℂ => m - 1) (x:=μ) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using tendsto_nhds_unique (hl.congr' hode) hr

/-- The two-step degree recurrence extends across all removable parameter singularities. -/
theorem lommelCapital_add_two (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelCapital (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapital μ ν z := by
  have hshift : Tendsto (fun m : ℂ => m + 2) (𝓝[≠] μ) (𝓝[≠] (μ + 2)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, add_left_inj] using hm
  have hl := (lommelCapital_parameter_limit (μ + 2) ν hz).comp hshift
  have hp : Tendsto (fun m : ℂ => z ^ (m + 1)) (𝓝[≠] μ) (𝓝 (z ^ (μ + 1))) :=
    ((continuousAt_const_cpow (slitPlane_ne_zero hz)).comp
      (f := fun m : ℂ => m + 1) (x := μ) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun m : ℂ => (m + 1) ^ 2 - ν ^ 2) (𝓝[≠] μ)
      (𝓝 ((μ + 1) ^ 2 - ν ^ 2)) := by
    exact (by fun_prop : ContinuousAt (fun m : ℂ => (m + 1) ^ 2 - ν ^ 2) μ).tendsto.mono_left
        nhdsWithin_le_nhds
  have hr := hp.sub (hc.mul (lommelCapital_parameter_limit μ ν hz))
  apply tendsto_nhds_unique hl
  apply hr.congr'
  filter_upwards [lommel_eventually_regular μ ν] with m hm
  exact (lommelCapitalRegular_add_two hm hz).symm
/-- The finite Lommel polynomials satisfy the same degree-two recurrence as `S`. -/
private lemma lommelFinite_add_two (μ ν : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (μ + 1) * ∑ k ∈ Finset.range (n + 2),
      (-1) ^ k * lommelA (-(μ + 2)) ν k * z ^ (-(2 * k : ℤ)) =
    z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * z ^ (μ - 1) *
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ)) := by
  have hpow : z ^ (μ + 1) * z ^ (-2 : ℤ) = z ^ (μ - 1) := by
    rw [← cpow_intCast, ← cpow_add _ _ hz]
    congr 1
    norm_num
    ring
  have hA (k : ℕ) : lommelA (-(μ + 2)) ν (k + 1) =
      ((μ + 1) ^ 2 - ν ^ 2) * lommelA (-μ) ν k := by
    rw [lommelA_add_two]
    congr 2 <;> ring
  have hterm (k : ℕ) : z ^ (μ + 1) * ((-1) ^ (k + 1) *
      lommelA (-(μ + 2)) ν (k + 1) * z ^ (-(2 * (k + 1) : ℤ))) =
      -((μ + 1) ^ 2 - ν ^ 2) * z ^ (μ - 1) *
        ((-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))) := by
    rw [hA, pow_succ, show -(2 * (k + 1) : ℤ) = -2 + -(2 * k : ℤ) by ring,
      zpow_add₀ hz]
    calc _ = -((μ + 1) ^ 2 - ν ^ 2) * (z ^ (μ + 1) * z ^ (-2 : ℤ)) *
        ((-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))) := by ring
      _ = _ := by rw [hpow]
  rw [show n + 2 = n + 1 + 1 by omega, Finset.sum_range_succ', mul_add,
    Finset.mul_sum]
  push_cast
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  simp [lommelA]
  ring

/-- DLMF 11.9.9: when `μ + ν` or `μ - ν` is a positive odd integer, the capital Lommel
function is its finite inverse-power expansion, including removable exceptional parameters. -/
@[dlmf 11.9.E9]
theorem lommelCapital_terminates {μ ν : ℂ} (n : ℕ)
    (h : μ + ν = 2 * n + 1 ∨ μ - ν = 2 * n + 1) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelCapital μ ν z = z ^ (μ - 1) * ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ)) := by
  have H (v : ℂ) (N : ℕ) : lommelCapital (v + 2 * N + 1) v z =
      z ^ (v + 2 * N) * ∑ k ∈ Finset.range (N + 1),
        (-1) ^ k * lommelA (-(v + 2 * N + 1)) v k * z ^ (-(2 * k : ℤ)) := by
    induction N with
    | zero =>
      have hr := lommelCapital_add_two (v - 1) v hz
      convert hr using 1 <;> simp [lommelA]; ring
    | succ N ih =>
      have hr := lommelCapital_add_two (v + 2 * N + 1) v hz
      have hp := lommelFinite_add_two (v + 2 * N + 1) v N (slitPlane_ne_zero hz)
      have harg : v + 2 * ((N + 1 : ℕ) : ℂ) + 1 = (v + 2 * N + 1) + 2 := by push_cast; ring
      rw [harg, hr, ih]
      convert hp.symm using 1 <;> congr 1 <;> push_cast <;> ring
  rcases h with h | h
  · have hμ : μ = -ν + 2 * n + 1 := by linear_combination h
    rw [← lommelCapital_neg_order μ ν hz, hμ]
    have hA (k : ℕ) : lommelA (-(-ν + 2 * n + 1)) (-ν) k =
        lommelA (-(-ν + 2 * n + 1)) ν k := by simp [lommelA]
    have HH := H (-ν) n
    simp_rw [hA] at HH
    convert HH using 1; congr 1; ring
  · have hμ : μ = ν + 2 * n + 1 := by linear_combination h
    rw [hμ]
    convert H ν n using 1; congr 1; ring
end DLMF.Struve
