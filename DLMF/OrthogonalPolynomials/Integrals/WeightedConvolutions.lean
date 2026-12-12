/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Integrals.LaguerreAndHermite
import DLMF.OrthogonalPolynomials.Integrals.GegenbauerAndLegendre
import DLMF.OrthogonalPolynomials.Associated
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Gamma.Pochhammer
import DLMF.Bessel.RegularizedSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Weighted integrals and convolutions of classical polynomials

Jacobi weighted integrals, Laguerre convolutions and ultraspherical product integrals.

## Main results

* `jacobi_weighted_integral`: DLMF 18.17.1, on intervals contained in `(-1, 1)`.
* `laguerrePolynomialL_unweighted_convolution`: DLMF 18.17.2, for arbitrary real endpoints.
* `ultrasphericalPolynomial_product_integral`: Gegenbauer's product formula DLMF 18.17.5.

## Implementation notes

Gegenbauer's product formula is proved by induction on the degree for all `λ > 0` at once:
one integration by parts in the angle lowers `cos φ` times the integrand to the derivative at
parameter `λ + 1`, and the three-term recurrence with DLMF 18.9.8 closes the induction.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Bessel

open DLMF.Hypergeometric (Gamma_add_nat_eq_pochhammer_mul_Gamma)

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The weighted Jacobi antiderivative on an interval contained in `(-1,1)`. -/
@[dlmf 18.17.E1]
theorem jacobi_weighted_integral {α β : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    2 * (n + 1 : ℂ) * (∫ y : ℝ in (0 : ℝ)..x, (1 - (y : ℂ)) ^ (α : ℂ) *
      (1 + (y : ℂ)) ^ (β : ℂ) * jacobiPolynomialP α β (n + 1) y) =
      jacobiPolynomialP (α + 1) (β + 1) n 0 - (1 - (x : ℂ)) ^ (α + 1 : ℂ) *
        (1 + (x : ℂ)) ^ (β + 1 : ℂ) * jacobiPolynomialP (α + 1) (β + 1) n x := by
  have hreg (a b : ℝ) (m : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) :
      DifferentiableAt ℝ (fun y : ℝ => (1 - (y : ℂ)) ^ (a : ℂ) *
        (1 + (y : ℂ)) ^ (b : ℂ) * jacobiPolynomialP a b m y) t := by
    have h1 : (1 - (t : ℂ)) ∈ slitPlane := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.2])
    have h2 : (1 + (t : ℂ)) ∈ slitPlane := by
      rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1])
    exact (((((hasDerivAt_id' (t : ℂ)).const_sub 1).cpow_const h1).comp_ofReal).mul
      ((((hasDerivAt_id' (t : ℂ)).const_add 1).cpow_const h2).comp_ofReal)).differentiableAt.mul
      (((analyticOnNhd_jacobiPolynomialP a b m) t
          (Set.mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal).differentiableAt
  have hmem (t : ℝ) (ht : t ∈ Set.uIcc 0 x) : t ∈ Set.Ioo (-1) 1 := by
    rcases Set.mem_uIcc.mp ht with ht | ht <;> constructor <;>
      linarith [ht.1, ht.2, hx.1, hx.2]
  let g : ℝ → ℂ := fun y => (1 - (y : ℂ)) ^ (α + 1 : ℂ) *
    (1 + (y : ℂ)) ^ (β + 1 : ℂ) * jacobiPolynomialP (α + 1) (β + 1) n y
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 x) : HasDerivAt (fun y => -g y)
      (2 * (n + 1 : ℂ) * ((1 - (t : ℂ)) ^ (α : ℂ) *
        (1 + (t : ℂ)) ^ (β : ℂ) * jacobiPolynomialP α β (n + 1) t)) t := by
    have hg : DifferentiableAt ℝ g t := by
      simpa only [g, ofReal_add, ofReal_one] using hreg (α + 1) (β + 1) n t (hmem t ht)
    have hh := hg.hasDerivAt.neg
    have he := jacobi_weighted_derivative (α := α + 1) (β := β + 1)
      (by linarith) n (hmem t ht)
    simp only [ofReal_add, ofReal_one, add_sub_cancel_right] at he
    change deriv g t = _ at he
    rw [he] at hh
    convert hh using 1; ring
  have hi : IntervalIntegrable (fun y : ℝ => 2 * (n + 1 : ℂ) *
      ((1 - (y : ℂ)) ^ (α : ℂ) * (1 + (y : ℂ)) ^ (β : ℂ) *
        jacobiPolynomialP α β (n + 1) y)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (continuousAt_const.mul (hreg α β (n + 1) t (hmem t ht)).continuousAt).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at hh
  simpa [g, sub_eq_add_neg, add_comm] using hh

/-- The convolution of two Laguerre polynomials with `α = 0` (DLMF 18.17.2): `∫ y : ℝ in (0 : ℝ)..x,
laguerrePolynomialL 0 m y * laguerrePolynomialL 0 n (x - y) = laguerrePolynomialL 0 (m + n) x -
laguerrePolynomialL 0 (m + n + 1) x`. -/
@[dlmf 18.17.E2]
theorem laguerrePolynomialL_unweighted_convolution (m n : ℕ) (x : ℝ) :
    ∫ y : ℝ in (0 : ℝ)..x, laguerrePolynomialL 0 m y * laguerrePolynomialL 0 n (x - y) =
      laguerrePolynomialL 0 (m + n) x - laguerrePolynomialL 0 (m + n + 1) x := by
  let A : ℕ → ℝ → ℂ := fun j y => laguerrePolynomialL 0 j y - laguerrePolynomialL 0 (j + 1) y
  let D : ℕ → ℝ → ℂ := fun j y => -deriv (laguerrePolynomialL 0 j) ((x : ℂ) - y)
  let C : ℕ → ℕ → ℂ := fun i j => ∫ y : ℝ in (0 : ℝ)..x,
    laguerrePolynomialL 0 i y * laguerrePolynomialL 0 j ((x : ℂ) - y)
  have hL (a : ℂ) (ha : -1 < a.re) (j : ℕ) : Continuous (laguerrePolynomialL a j) :=
    continuous_iff_continuousAt.mpr fun y => (analyticAt_laguerrePolynomialL ha j y).continuousAt
  have hdL (j : ℕ) (y : ℝ) : HasDerivAt (fun t : ℝ => laguerrePolynomialL 0 j t)
      (deriv (laguerrePolynomialL 0 j) y) y :=
    ((analyticAt_laguerrePolynomialL (by norm_num) j
        (y : ℂ)).differentiableAt.hasDerivAt).comp_ofReal
  have hA (j : ℕ) (y : ℝ) : HasDerivAt (A j) (laguerrePolynomialL 0 j y) y := by
    have h := (hdL j y).sub (hdL (j + 1) y)
    convert h using 1
    linear_combination (laguerrePolynomialL_deriv_succ_sub (α := 0) (by norm_num) j y)
  have hAcont (j : ℕ) : Continuous (A j) :=
    ((hL 0 (by norm_num) j).comp continuous_ofReal).sub
      ((hL 0 (by norm_num) (j + 1)).comp continuous_ofReal)
  have hDcont (j : ℕ) : Continuous (D j) := by
    cases j with
    | zero =>
      have h0 : laguerrePolynomialL 0 0 = fun _ => 1 := funext fun y => laguerrePolynomialL_zero 0 y
      simp only [D, h0, deriv_const, neg_zero]
      exact continuous_const
    | succ j =>
      have hder : deriv (laguerrePolynomialL 0 (j + 1)) = fun y => -laguerrePolynomialL 1 j y :=
        funext fun y => by simpa using laguerrePolynomialL_derivative (α := 0) (by norm_num) j y
      simp only [D, hder, neg_neg]
      exact (hL 1 (by norm_num) j).comp (continuous_const.sub continuous_ofReal)
  have hzero (j : ℕ) : laguerrePolynomialL 0 j 0 = 1 := by
    simp [laguerrePolynomialL_at_zero, pochhammer, ascPochhammer_eval_one, Nat.factorial_ne_zero]
  have hIBP (i j : ℕ) : C i j = A i x - ∫ y : ℝ in (0 : ℝ)..x, D j y * A i y := by
    have hu (y : ℝ) : HasDerivAt (fun t : ℝ => laguerrePolynomialL 0 j ((x : ℂ) - t))
        (D j y) y := by
      have h := (analyticAt_laguerrePolynomialL (α := 0) (by norm_num) j
          ((x : ℂ) - y)).differentiableAt.hasDerivAt
      have hc := (h.comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_sub (x : ℂ))).comp_ofReal
      simpa only [D, Function.comp_apply, mul_neg, mul_one] using hc
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := x) (fun y _ => hu y) (fun y _ => hA i y)
      ((hDcont j).intervalIntegrable _ _)
      (((hL 0 (by norm_num) i).comp continuous_ofReal).intervalIntegrable _ _)
    have hleft : (∫ y : ℝ in (0 : ℝ)..x, laguerrePolynomialL 0 j ((x : ℂ) - y) *
        laguerrePolynomialL 0 i y)
        = C i j := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [C]
      ring
    rw [hleft] at h
    simpa [A, hzero] using h
  have hstep (i j : ℕ) : C i (j + 1) = C (i + 1) j := by
    have hD (y : ℝ) : D (j + 1) y = D j y + laguerrePolynomialL 0 j ((x : ℂ) - y) := by
      dsimp [D]
      linear_combination -(laguerrePolynomialL_deriv_succ_sub (α := 0) (by norm_num)
          j ((x : ℂ) - y))
    have hsplit : (∫ y : ℝ in (0 : ℝ)..x, D (j + 1) y * A i y) =
        (∫ y : ℝ in (0 : ℝ)..x, D j y * A i y) + C i j - C (i + 1) j := by
      have heq : (fun y => D (j + 1) y * A i y) = fun y => D j y * A i y +
          laguerrePolynomialL 0 i y * laguerrePolynomialL 0 j ((x : ℂ) - y) -
          laguerrePolynomialL 0 (i + 1) y * laguerrePolynomialL 0 j ((x : ℂ) - y) := by
        funext y
        rw [hD]
        dsimp [A]
        ring
      have hprod (k : ℕ) : Continuous (fun y : ℝ =>
          laguerrePolynomialL 0 k y * laguerrePolynomialL 0 j ((x : ℂ) - y)) :=
        ((hL 0 (by norm_num) k).comp continuous_ofReal).mul
          ((hL 0 (by norm_num) j).comp (continuous_const.sub continuous_ofReal))
      have hDA : Continuous (fun y => D j y * A i y) := (hDcont j).mul (hAcont i)
      rw [heq, intervalIntegral.integral_sub
        (f := fun y => D j y * A i y + laguerrePolynomialL 0 i y *
            laguerrePolynomialL 0 j ((x : ℂ) - y))
        (g := fun y => laguerrePolynomialL 0 (i + 1) y * laguerrePolynomialL 0 j ((x : ℂ) - y))
        ((hDA.add (hprod i)).intervalIntegrable _ _)
        ((hprod (i + 1)).intervalIntegrable _ _),
        intervalIntegral.integral_add
          (f := fun y => D j y * A i y)
          (g := fun y => laguerrePolynomialL 0 i y * laguerrePolynomialL 0 j ((x : ℂ) - y))
          (hDA.intervalIntegrable _ _)
          ((hprod i).intervalIntegrable _ _)]
    rw [hIBP, hsplit, hIBP i j]
    ring
  have hbase (i : ℕ) : C i 0 = A i x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (fun y _ => hA i y) (((hL 0 (by norm_num) i).comp continuous_ofReal).intervalIntegrable _ _)
    simpa [C, A, hzero] using h
  have hconv : ∀ i j : ℕ, C i j = A (i + j) x := by
    intro i j
    induction j generalizing i with
    | zero => simpa using hbase i
    | succ j ih => rw [hstep, ih]; congr 1; omega
  exact hconv m n

open Set in
/-- Integration by parts against the Gegenbauer angular weight. -/
private lemma gegenbauerProduct_integral_by_parts {lam : ℝ} (hlam : 0 < lam) (a v : ℝ)
    {f f' : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : Continuous f') :
    ∫ t : ℝ in (0 : ℝ)..π, (Real.cos t : ℂ) * f ((a + v * Real.cos t : ℝ)) *
        ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) =
      (v : ℂ) / (2 * lam) * ∫ t : ℝ in (0 : ℝ)..π, f' ((a + v * Real.cos t : ℝ)) *
        ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ) := by
  set ρ : ℝ → ℂ := fun t => ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) with hρ
  set w : ℝ → ℂ := fun t => ((a + v * Real.cos t : ℝ) : ℂ) with hw
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf z).continuousAt
  have hρi : IntervalIntegrable ρ volume 0 π := by
    have := (integral_sin_rpow_two_mul_sub_one hlam).1
    exact ⟨this.1.ofReal, this.2.ofReal⟩
  have hU : uIcc (0 : ℝ) π = Icc 0 π := uIcc_of_le Real.pi_pos.le
  have hsplit : ∀ x : ℝ, 0 ≤ x → x ^ (2 * lam) = x * x ^ (2 * lam - 1) := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_one_add' h.le (by linarith)]; ring_nf
  have hsplit2 : ∀ x : ℝ, 0 ≤ x → x ^ (2 * (lam + 1) - 1) = x ^ 2 * x ^ (2 * lam - 1) := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by linarith)]; simp
    · rw [show 2 * (lam + 1) - 1 = 2 + (2 * lam - 1) by ring, Real.rpow_add h]
      norm_cast
  have hwc : Continuous w := by fun_prop
  set g : ℝ → ℂ := fun t => f' (w t) * (-(v : ℂ) * Real.sin t) * Real.sin t +
    f (w t) * (2 * lam * Real.cos t) with hg
  have hgc : Continuous g := by
    simp only [hg]
    have : Continuous fun t => f' (w t) := hf'.comp hwc
    have : Continuous fun t => f (w t) := hfc.comp hwc
    fun_prop
  have hD : ∀ t ∈ Ioo (0 : ℝ) π, HasDerivAt (fun t : ℝ => f (w t) *
      ((Real.sin t ^ (2 * lam) : ℝ) : ℂ)) (ρ t * g t) t := by
    intro t ht
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hwd : HasDerivAt w (-(v : ℂ) * Real.sin t) t := by
      have := (((Real.hasDerivAt_cos t).const_mul v).const_add a).ofReal_comp
      exact this.congr_deriv (by push_cast; ring)
    have hfw : HasDerivAt (fun t => f (w t)) (f' (w t) * (-(v : ℂ) * Real.sin t)) t :=
      (hf (w t)).comp t hwd
    have hr := ((Real.hasDerivAt_sin t).rpow_const (p := 2 * lam) (Or.inl hst.ne')).ofReal_comp
    have := hfw.mul hr
    refine this.congr_deriv ?_
    simp only [hρ, hg]
    rw [hsplit _ hst.le]
    push_cast
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    ((hfc.comp hwc).continuousOn.mul
      (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp
        Real.continuous_sin)).continuousOn) hD (hρi.mul_continuousOn (hU ▸ hgc.continuousOn))
  simp only [Pi.mul_apply, Function.comp_apply, Real.sin_pi, Real.sin_zero,
    Real.zero_rpow (by positivity : 2 * lam ≠ 0), Complex.ofReal_zero, mul_zero, sub_zero] at hFTC
  have h1 : IntervalIntegrable (fun t => ρ t * (f' (w t) * (-(v : ℂ) * Real.sin t) * Real.sin t))
      volume 0 π := hρi.mul_continuousOn (hU ▸ (by
        have : Continuous fun t => f' (w t) := hf'.comp hwc
        fun_prop : Continuous fun t => f' (w t) * (-(v : ℂ) * Real.sin t) *
            Real.sin t).continuousOn)
  have h2 : IntervalIntegrable (fun t => ρ t * (f (w t) * (2 * lam * Real.cos t)))
      volume 0 π := hρi.mul_continuousOn (hU ▸ (by
        have : Continuous fun t => f (w t) := hfc.comp hwc
        fun_prop : Continuous fun t => f (w t) * (2 * lam * Real.cos t)).continuousOn)
  have hsum : ∫ t in (0 : ℝ)..π, ρ t * g t =
      (∫ t in (0 : ℝ)..π, ρ t * (f' (w t) * (-(v : ℂ) * Real.sin t) * Real.sin t)) +
      ∫ t in (0 : ℝ)..π, ρ t * (f (w t) * (2 * lam * Real.cos t)) := by
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun t _ => by simp only [hg]; ring
  have hA : (∫ t in (0 : ℝ)..π, ρ t * (f' (w t) * (-(v : ℂ) * Real.sin t) * Real.sin t)) =
      -(v : ℂ) * ∫ t : ℝ in (0 : ℝ)..π, f' (w t) *
        ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hU] at ht
    have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    simp only [hρ]
    rw [hsplit2 _ hs0]
    push_cast
    ring
  have hB : (∫ t in (0 : ℝ)..π, ρ t * (f (w t) * (2 * lam * Real.cos t))) =
      2 * lam * ∫ t : ℝ in (0 : ℝ)..π, (Real.cos t : ℂ) * f (w t) * ρ t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hsum, hA, hB] at hFTC
  have hlam' : (2 * lam : ℂ) ≠ 0 := by
    have : (2 * lam : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  show (∫ t in (0 : ℝ)..π, (Real.cos t : ℂ) * f (w t) * ρ t) = (v : ℂ) / (2 * lam) *
    ∫ t in (0 : ℝ)..π, f' (w t) * ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ)
  rw [div_mul_eq_mul_div, eq_div_iff hlam']
  linear_combination hFTC
/-- Gegenbauer polynomials are continuous. -/
private lemma continuous_gegenbauerProduct (lam : ℂ) (n : ℕ) :
    Continuous (ultrasphericalPolynomial lam n) :=
  continuousOn_univ.1 (analyticOnNhd_ultrasphericalPolynomial lam n).continuousOn

/-- Continuous functions are integrable against the angular weight `sin^{2λ-1}` on `[0, π]`. -/
private lemma gegenbauerProduct_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℂ}
    (hh : Continuous h) :
    IntervalIntegrable (fun t => h t * ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) volume 0 π := by
  have := (integral_sin_rpow_two_mul_sub_one hlam).1
  have hρi : IntervalIntegrable (fun t => ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) volume 0 π :=
    ⟨this.1.ofReal, this.2.ofReal⟩
  exact hρi.continuousOn_mul hh.continuousOn

/-- The three-term recurrence of the Gegenbauer polynomials, integrated against the angular
weight along `t ↦ a + v cos t`; the middle term is integrated by parts, which raises `λ` by one. -/
private lemma gegenbauerProduct_step {lam : ℝ} (hlam : 0 < lam) (a v : ℝ) (k : ℕ) :
    (k + 2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..π,
        ultrasphericalPolynomial lam (k + 2) ((a + v * Real.cos t : ℝ) : ℂ) *
      ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) =
      2 * (k + lam + 1) * a * (∫ t : ℝ in (0 : ℝ)..π,
        ultrasphericalPolynomial lam (k + 1) ((a + v * Real.cos t : ℝ) : ℂ) *
          ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) +
      2 * (k + lam + 1) * v * (v * ∫ t : ℝ in (0 : ℝ)..π,
        ultrasphericalPolynomial ((lam : ℂ) + 1) k ((a + v * Real.cos t : ℝ) : ℂ) *
          ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ)) -
      (k + 2 * lam) * (∫ t : ℝ in (0 : ℝ)..π,
          ultrasphericalPolynomial lam k ((a + v * Real.cos t : ℝ) : ℂ) *
        ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) := by
  have hlre : -1 / 2 < (lam : ℂ).re := by simp; linarith
  set ρ : ℝ → ℂ := fun t => ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) with hρ
  set ρ' : ℝ → ℂ := fun t => ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ) with hρ'
  set z : ℝ → ℂ := fun t => ((a + v * Real.cos t : ℝ) : ℂ) with hz
  have hzc : Continuous z := by fun_prop
  set I : ℕ → ℂ := fun j => ∫ t : ℝ in (0 : ℝ)..π,
      ultrasphericalPolynomial lam j (z t) * ρ t with hI
  set J : ℂ := ∫ t : ℝ in (0 : ℝ)..π,
      ultrasphericalPolynomial ((lam : ℂ) + 1) k (z t) * ρ' t with hJ
  change (k + 2 : ℂ) * I (k + 2) = 2 * (k + lam + 1) * a * I (k + 1) +
    2 * (k + lam + 1) * v * (v * J) - (k + 2 * lam) * I k
  -- integration by parts
  have hK : (∫ t : ℝ in (0 : ℝ)..π, (Real.cos t : ℂ) *
      ultrasphericalPolynomial lam (k + 1) (z t) * ρ t) =
      v * J := by
    have hd : ∀ w : ℂ, HasDerivAt (ultrasphericalPolynomial lam (k + 1))
        (2 * lam * ultrasphericalPolynomial ((lam : ℂ) + 1) k w) w := by
      intro w
      rw [← ultrasphericalPolynomial_derivative hlre k w]
      exact (analyticAt_ultrasphericalPolynomial _ _ w).differentiableAt.hasDerivAt
    have := gegenbauerProduct_integral_by_parts hlam a v hd
      ((continuous_gegenbauerProduct _ k).const_mul (2 * (lam : ℂ)))
    rw [this, intervalIntegral.integral_congr (g := fun t => (2 * (lam : ℂ)) *
      (ultrasphericalPolynomial ((lam : ℂ) + 1) k (z t) * ρ' t))
          (fun t _ => by simp only [hz, hρ']; ring),
      intervalIntegral.integral_const_mul]
    have hl : (2 * lam : ℂ) ≠ 0 := by
      have : (2 * lam : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [← mul_assoc, div_mul_eq_mul_div, mul_div_assoc, div_self hl, mul_one]
  -- the three-term recurrence under the integral
  have hcj : ∀ j : ℕ, Continuous fun t => ultrasphericalPolynomial lam j (z t) :=
    fun j => (continuous_gegenbauerProduct _ j).comp hzc
  have iA : IntervalIntegrable
      (fun t => ultrasphericalPolynomial lam (k + 1) (z t) * ρ t) volume 0 π :=
    gegenbauerProduct_intervalIntegrable hlam (hcj _)
  have iB : IntervalIntegrable
      (fun t => (Real.cos t : ℂ) * ultrasphericalPolynomial lam (k + 1) (z t) * ρ t)
      volume 0 π :=
    gegenbauerProduct_intervalIntegrable hlam
      ((Complex.continuous_ofReal.comp Real.continuous_cos).mul (hcj (k + 1)))
  have iC : IntervalIntegrable (fun t => ultrasphericalPolynomial lam k (z t) * ρ t) volume 0 π :=
    gegenbauerProduct_intervalIntegrable hlam (hcj _)
  have e : ∀ t : ℝ, (k + 2 : ℂ) * (ultrasphericalPolynomial lam (k + 2) (z t) * ρ t) =
      2 * (k + lam + 1) * a * (ultrasphericalPolynomial lam (k + 1) (z t) * ρ t) +
      2 * (k + lam + 1) * v *
          ((Real.cos t : ℂ) * ultrasphericalPolynomial lam (k + 1) (z t) * ρ t) -
      (k + 2 * lam) * (ultrasphericalPolynomial lam k (z t) * ρ t) := by
    intro t
    have hr := ultrasphericalPolynomial_recurrence hlre k (z t)
    have hzt : z t = a + v * Real.cos t := by simp only [hz]; push_cast; ring
    rw [hzt] at hr ⊢
    push_cast at hr ⊢
    linear_combination ρ t * hr
  rw [← hK]
  simp only [hI]
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr (fun t _ => e t),
    intervalIntegral.integral_sub ((iA.const_mul _).add (iB.const_mul _)) (iC.const_mul _),
    intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- The normalizing constant `√π Γ(λ)/Γ(λ+1/2)` of the angular weight, at `λ + 1`. -/
private lemma gegenbauerProduct_const_succ {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt π * Real.Gamma (lam + 1) / Real.Gamma (lam + 1 + 1 / 2) =
      2 * lam * (Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2)) / (2 * lam + 1) := by
  rw [Real.Gamma_add_one hlam.ne', show lam + 1 + 1 / 2 = (lam + 1 / 2) + 1 by ring,
    Real.Gamma_add_one (by linarith : lam + 1 / 2 ≠ 0)]
  have : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

/-- Degree one of Gegenbauer's product formula: `∫ cos u ρ = 0` leaves the constant term. -/
private lemma gegenbauerProduct_one {lam : ℝ} (hlam : 0 < lam) (θ ψ : ℝ) :
    ultrasphericalPolynomial lam 1 1 * (∫ u : ℝ in (0 : ℝ)..π, ultrasphericalPolynomial lam 1
      ((Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos u : ℝ)) *
        ((Real.sin u ^ (2 * lam - 1) : ℝ) : ℂ)) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam 1 (Real.cos θ) *
            ultrasphericalPolynomial lam 1 (Real.cos ψ) := by
  set a : ℝ := Real.cos θ * Real.cos ψ with ha
  set v : ℝ := Real.sin θ * Real.sin ψ
  have hm := (integral_sin_rpow_two_mul_sub_one hlam).2
  have hlre : -1 / 2 < (lam : ℂ).re := by simp; linarith
  -- `∫ cos u ρ = 0`
  have hcos0 : ∫ t : ℝ in (0 : ℝ)..π, (Real.cos t : ℂ) * ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)
      = 0 := by
    have := gegenbauerProduct_integral_by_parts hlam a v (f := fun _ => (1 : ℂ)) (f' := fun _ => 0)
      (fun z => hasDerivAt_const z 1) continuous_const
    simpa using this
  have hI0 : ∫ t : ℝ in (0 : ℝ)..π, ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, hm]
  simp only [ultrasphericalPolynomial_one_eq hlre]
  have hsplit : ∀ t : ℝ, 2 * (lam : ℂ) * ((a + v * Real.cos t : ℝ) : ℂ) *
      ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) = 2 * lam * a *
          ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)
      + 2 * lam * v * ((Real.cos t : ℂ) * ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) := by
    intro t; push_cast; ring
  have i1 : IntervalIntegrable (fun t : ℝ => 2 * (lam : ℂ) * a *
      ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)) volume 0 π := by
    have := (gegenbauerProduct_intervalIntegrable hlam (h := fun _ => 2 * (lam : ℂ) * a)
      continuous_const)
    simpa using this
  have i2 : IntervalIntegrable (fun t : ℝ => 2 * (lam : ℂ) * v * ((Real.cos t : ℂ) *
      ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ))) volume 0 π :=
    (gegenbauerProduct_intervalIntegrable hlam
      (Complex.continuous_ofReal.comp Real.continuous_cos)).const_mul _
  rw [intervalIntegral.integral_congr (fun t _ => hsplit t),
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos0, hI0]
  simp only [ha]
  push_cast
  ring

/-- The values at `1` of `C^{(λ)}_k`, `C^{(λ)}_{k+1}`, `C^{(λ)}_{k+2}` and `C^{(λ+1)}_k`,
in terms of `(2λ)_k / k!`. -/
private lemma ultrasphericalPolynomial_one_values {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ultrasphericalPolynomial lam k 1 = pochhammer (2 * (lam : ℂ)) k / (k.factorial : ℂ) ∧
    ultrasphericalPolynomial lam (k + 1) 1 =
      pochhammer (2 * (lam : ℂ)) k * (2 * lam + k) / ((k + 1) * (k.factorial : ℂ)) ∧
    ultrasphericalPolynomial lam (k + 2) 1 = pochhammer (2 * (lam : ℂ)) k * (2 * lam + k) *
      (2 * lam + k + 1) / ((k + 2) * (k + 1) * (k.factorial : ℂ)) ∧
    ultrasphericalPolynomial ((lam : ℂ) + 1) k 1 = pochhammer (2 * (lam : ℂ)) k *
      (2 * lam + k) * (2 * lam + k + 1) / (2 * lam * (2 * lam + 1) * (k.factorial : ℂ)) := by
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hl1 : (2 * lam + 1 : ℂ) ≠ 0 := by
    have : (2 * lam + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  set P : ℂ := pochhammer (2 * (lam : ℂ)) k
  set F : ℂ := (k.factorial : ℂ)
  have hF0 : F ≠ 0 := by simp [F, Nat.factorial_ne_zero]
  have hv0 : ultrasphericalPolynomial lam k 1 = P / F := ultrasphericalPolynomial_at_one k
  have hv1 : ultrasphericalPolynomial lam (k + 1) 1 = P * (2 * lam + k) / ((k + 1) * F) := by
    rw [ultrasphericalPolynomial_at_one, pochhammer_succ, Nat.factorial_succ]; push_cast; ring
  have hv2 : ultrasphericalPolynomial lam (k + 2) 1 =
      P * (2 * lam + k) * (2 * lam + k + 1) / ((k + 2) * (k + 1) * F) := by
    rw [ultrasphericalPolynomial_at_one, pochhammer_succ, pochhammer_succ, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast; ring
  have hvb : ultrasphericalPolynomial ((lam : ℂ) + 1) k 1 =
      P * (2 * lam + k) * (2 * lam + k + 1) / (2 * lam * (2 * lam + 1) * F) := by
    have h1 := pochhammer_add (2 * (lam : ℂ)) 2 k
    rw [show 2 + k = (k + 1) + 1 by omega, pochhammer_succ, pochhammer_succ,
      show (2 : ℕ) = 0 + 1 + 1 from rfl, pochhammer_succ, pochhammer_succ, pochhammer_zero] at h1
    push_cast at h1
    rw [ultrasphericalPolynomial_at_one, show 2 * ((lam : ℂ) + 1) = 2 * lam + 2 by ring,
      div_eq_div_iff hF0 (by simp [hl0, hl1, hF0])]
    linear_combination (-F) * h1
  exact ⟨hv0, hv1, hv2, hvb⟩

/-- The three-term recurrence and the raised-parameter identity, solved for
`(1 - x²) C^{(λ+1)}_k(x)` and `C^{(λ)}_{k+2}(x)`. -/
private lemma ultrasphericalPolynomial_raise_identities {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    (x : ℂ) :
    (1 - x ^ 2) * ultrasphericalPolynomial ((lam : ℂ) + 1) k x =
      (-(k + 1) * (2 * (k + lam + 1) * x * ultrasphericalPolynomial lam (k + 1) x -
        (k + 2 * lam) * ultrasphericalPolynomial lam k x) + (k + 2 * lam) * (k + 2 * lam + 1) *
          ultrasphericalPolynomial lam k x) / (4 * lam * (k + lam + 1)) ∧
    ultrasphericalPolynomial lam (k + 2) x = (2 * (k + lam + 1) * x *
      ultrasphericalPolynomial lam (k + 1) x - (k + 2 * lam) * ultrasphericalPolynomial lam k x) /
        (k + 2) := by
  have hlre : -1 / 2 < (lam : ℂ).re := by simp; linarith
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hkl : (k + lam + 1 : ℂ) ≠ 0 := by
    have : (k + lam + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  have recx := ultrasphericalPolynomial_recurrence hlre k x
  have sqx := ultrasphericalPolynomial_raise_parameter_sq hlre k x
  constructor
  · rw [eq_div_iff (by simp [hl0, hkl])]
    linear_combination sqx - (k + 1) * recx
  · rw [eq_div_iff hk2]; linear_combination recx

/-- The algebra of the induction step of Gegenbauer's product formula: the recurrence for the
angular integrals, the induction hypotheses at degrees `k`, `k + 1` and at the raised parameter,
and `a = xy`, `v² = (1 - x²)(1 - y²)` give the formula at degree `k + 2`. -/
private lemma gegenbauerProduct_step_algebra {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {x y : ℂ}
    {a v : ℝ} {I : ℕ → ℂ} {J : ℂ}
    (ih0 : ultrasphericalPolynomial lam k 1 * I k =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam k x * ultrasphericalPolynomial lam k y)
    (ih1 : ultrasphericalPolynomial lam (k + 1) 1 * I (k + 1) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam (k + 1) x * ultrasphericalPolynomial lam (k + 1) y)
    (ihJ : ultrasphericalPolynomial ((lam : ℂ) + 1) k 1 * J =
      ((Real.sqrt π * Real.Gamma (lam + 1) / Real.Gamma (lam + 1 + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial ((lam : ℂ) + 1) k x * ultrasphericalPolynomial ((lam : ℂ) + 1) k y)
    (hstep : (k + 2 : ℂ) * I (k + 2) = 2 * (k + lam + 1) * a * I (k + 1) +
        2 * (k + lam + 1) * v * (v * J) - (k + 2 * lam) * I k)
    (hxy : (a : ℂ) = x * y) (hvv : (v : ℂ) ^ 2 = (1 - x ^ 2) * (1 - y ^ 2)) :
    ultrasphericalPolynomial lam (k + 2) 1 * I (k + 2) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam (k + 2) x * ultrasphericalPolynomial lam (k + 2) y := by
  set mR : ℝ := Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2)
  set m'R : ℝ := Real.sqrt π * Real.Gamma (lam + 1) / Real.Gamma (lam + 1 + 1 / 2)
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hl1 : (2 * lam + 1 : ℂ) ≠ 0 := by
    have : (2 * lam + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hlk : (2 * lam + k : ℂ) ≠ 0 := by
    have : (2 * lam + k : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hlk1 : (2 * lam + k + 1 : ℂ) ≠ 0 := by
    have : (2 * lam + k + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hkl : (k + lam + 1 : ℂ) ≠ 0 := by
    have : (k + lam + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  obtain ⟨hv0, hv1, hv2, hvb⟩ := ultrasphericalPolynomial_one_values hlam k
  set P : ℂ := pochhammer (2 * (lam : ℂ)) k
  set F : ℂ := (k.factorial : ℂ)
  have hP0 : P ≠ 0 := pochhammer_ne_zero_of_re_pos (by simp; linarith) k
  have hF0 : F ≠ 0 := by simp [F, Nat.factorial_ne_zero]
  have hmm : ((m'R : ℝ) : ℂ) = 2 * lam * mR / (2 * lam + 1) := by
    rw [show m'R = 2 * lam * mR / (2 * lam + 1) from gegenbauerProduct_const_succ hlam]
    push_cast; ring
  obtain ⟨hEx, hX2⟩ := ultrasphericalPolynomial_raise_identities hlam k x
  obtain ⟨hEy, hY2⟩ := ultrasphericalPolynomial_raise_identities hlam k y
  set X0 := ultrasphericalPolynomial lam k x
  set X1 := ultrasphericalPolynomial lam (k + 1) x
  set X2 := ultrasphericalPolynomial lam (k + 2) x
  set Y0 := ultrasphericalPolynomial lam k y
  set Y1 := ultrasphericalPolynomial lam (k + 1) y
  set Y2 := ultrasphericalPolynomial lam (k + 2) y
  set Qx := ultrasphericalPolynomial ((lam : ℂ) + 1) k x
  set Qy := ultrasphericalPolynomial ((lam : ℂ) + 1) k y
  have eI0 : I k = mR * X0 * Y0 / (P / F) := by
    rw [eq_div_iff (div_ne_zero hP0 hF0), ← hv0]; linear_combination ih0
  have eI1 : I (k + 1) = mR * X1 * Y1 / (P * (2 * lam + k) / ((k + 1) * F)) := by
    rw [eq_div_iff (by simp [hP0, hF0, hk1, hlk, -one_div]), ← hv1]; linear_combination ih1
  have eJ : J = m'R * Qx * Qy / (P * (2 * lam + k) * (2 * lam + k + 1) /
      (2 * lam * (2 * lam + 1) * F)) := by
    rw [eq_div_iff (by simp [hP0, hF0, hl0, hl1, hlk, hlk1, -one_div]), ← hvb]
    linear_combination ihJ
  have hvJ : (v : ℂ) * ((v : ℂ) * J) = m'R * ((1 - x ^ 2) * Qx) * ((1 - y ^ 2) * Qy) /
      (P * (2 * lam + k) * (2 * lam + k + 1) / (2 * lam * (2 * lam + 1) * F)) := by
    rw [eJ]; linear_combination (m'R * Qx * Qy / (P * (2 * lam + k) * (2 * lam + k + 1) /
      (2 * lam * (2 * lam + 1) * F))) * hvv
  rw [hEx, hEy, hmm] at hvJ
  have eI2 : I (k + 2) = (2 * (k + lam + 1) * a * I (k + 1) +
      2 * (k + lam + 1) * (v * (v * J)) - (k + 2 * lam) * I k) / (k + 2) := by
    rw [eq_div_iff hk2]; linear_combination hstep
  rw [eI2, hvJ, eI1, eI0, hxy, hv2, hX2, hY2]
  field_simp
  ring

/-- Unnormalized form of Gegenbauer's product formula, by induction on the degree. -/
private lemma gegenbauerProduct_main (n : ℕ) : ∀ lam : ℝ, 0 < lam → ∀ θ ψ : ℝ,
    ultrasphericalPolynomial lam n 1 * (∫ u : ℝ in (0 : ℝ)..π, ultrasphericalPolynomial lam n
      ((Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos u : ℝ)) *
        ((Real.sin u ^ (2 * lam - 1) : ℝ) : ℂ)) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam n (Real.cos θ) *
            ultrasphericalPolynomial lam n (Real.cos ψ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lam hlam θ ψ
  set a : ℝ := Real.cos θ * Real.cos ψ with ha
  set v : ℝ := Real.sin θ * Real.sin ψ with hv
  have hm := (integral_sin_rpow_two_mul_sub_one hlam).2
  have hI0 : ∫ t : ℝ in (0 : ℝ)..π, ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, hm]
  rcases n with _ | _ | k
  · -- degree zero
    simp only [ultrasphericalPolynomial_zero, one_mul, mul_one]
    exact hI0
  · -- degree one
    exact gegenbauerProduct_one hlam θ ψ
  · -- degree  from degrees ,  and the raised parameter
    set x : ℂ := (Real.cos θ : ℂ) with hx
    set y : ℂ := (Real.cos ψ : ℂ) with hy
    set mR : ℝ := Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2)
    set m'R : ℝ := Real.sqrt π * Real.Gamma (lam + 1) / Real.Gamma (lam + 1 + 1 / 2)
    set ρ : ℝ → ℂ := fun t => ((Real.sin t ^ (2 * lam - 1) : ℝ) : ℂ)
    set ρ' : ℝ → ℂ := fun t => ((Real.sin t ^ (2 * (lam + 1) - 1) : ℝ) : ℂ)
    set z : ℝ → ℂ := fun t => ((a + v * Real.cos t : ℝ) : ℂ)
    set I : ℕ → ℂ := fun j => ∫ t : ℝ in (0 : ℝ)..π,
        ultrasphericalPolynomial lam j (z t) * ρ t
    set J : ℂ := ∫ t : ℝ in (0 : ℝ)..π,
        ultrasphericalPolynomial ((lam : ℂ) + 1) k (z t) * ρ' t
    have ih0 : ultrasphericalPolynomial lam k 1 * I k = mR * ultrasphericalPolynomial lam k x *
        ultrasphericalPolynomial lam k y :=
      ih k (by omega) lam hlam θ ψ
    have ih1 : ultrasphericalPolynomial lam (k + 1) 1 * I (k + 1) =
        mR * ultrasphericalPolynomial lam (k + 1) x * ultrasphericalPolynomial lam (k + 1) y :=
      ih (k + 1) (by omega) lam hlam θ ψ
    have ihJ : ultrasphericalPolynomial ((lam : ℂ) + 1) k 1 * J =
        m'R * ultrasphericalPolynomial ((lam : ℂ) + 1) k x *
            ultrasphericalPolynomial ((lam : ℂ) + 1) k y := by
      have := ih k (by omega) (lam + 1) (by linarith) θ ψ
      rw [show ((lam + 1 : ℝ) : ℂ) = (lam : ℂ) + 1 by push_cast; ring] at this
      exact this
    have hstep : (k + 2 : ℂ) * I (k + 2) = 2 * (k + lam + 1) * a * I (k + 1) +
        2 * (k + lam + 1) * v * (v * J) - (k + 2 * lam) * I k :=
      gegenbauerProduct_step hlam a v k
    have hxy : (a : ℂ) = x * y := by simp only [ha, hx, hy]; push_cast; ring
    have hvv : (v : ℂ) ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
      have hr : v ^ 2 = (1 - Real.cos θ ^ 2) * (1 - Real.cos ψ ^ 2) := by
        rw [hv, mul_pow, Real.sin_sq, Real.sin_sq]
      simp only [hx, hy]
      exact_mod_cast hr
    exact gegenbauerProduct_step_algebra hlam k (I := I) ih0 ih1 ihJ hstep hxy hvv

/-- The product formula for ultraspherical polynomials, for `0 < lam` (DLMF 18.17.5):
`ultrasphericalPolynomial lam n (Real.cos θ) / ultrasphericalPolynomial lam n 1 *
(ultrasphericalPolynomial lam n (Real.cos ψ) / ultrasphericalPolynomial lam n 1) = Gamma (lam +
1 / 2 : ℂ) / (Real.sqrt Real.pi * Gamma (lam : ℂ)) * ∫ phi : ℝ in (0 : ℝ)..Real.pi,
ultrasphericalPolynomial lam n (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos
phi) / ultrasphericalPolynomial lam n 1 * (Real.rpow (Real.sin phi) (2 * lam - 1) : ℂ)`. -/
@[dlmf 18.17.E5]
theorem ultrasphericalPolynomial_product_integral {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (θ ψ : ℝ) :
    ultrasphericalPolynomial lam n (Real.cos θ) / ultrasphericalPolynomial lam n 1 *
      (ultrasphericalPolynomial lam n (Real.cos ψ) / ultrasphericalPolynomial lam n 1) =
      Gamma (lam + 1 / 2 : ℂ) / (Real.sqrt Real.pi * Gamma (lam : ℂ)) *
      ∫ phi : ℝ in (0 : ℝ)..Real.pi, ultrasphericalPolynomial lam n
        (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi) /
            ultrasphericalPolynomial lam n 1 *
          (Real.rpow (Real.sin phi) (2 * lam - 1) : ℂ) := by
  have hmain := gegenbauerProduct_main n lam hlam θ ψ
  have hlre : -1 / 2 < (lam : ℂ).re := by simp; linarith
  have h1 : ultrasphericalPolynomial lam n 1 ≠ 0 := by
    rw [ultrasphericalPolynomial_at_one]
    exact div_ne_zero (pochhammer_ne_zero_of_re_pos (by simp; linarith) n)
      (by exact_mod_cast n.factorial_ne_zero)
  have hG1 : 0 < Real.Gamma (lam + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hsq : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hGG : Gamma (lam + 1 / 2 : ℂ) / (Real.sqrt Real.pi * Gamma (lam : ℂ)) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ)⁻¹ := by
    rw [show (lam + 1 / 2 : ℂ) = ((lam + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    field_simp
  have hint : (∫ phi : ℝ in (0 : ℝ)..Real.pi, ultrasphericalPolynomial lam n
        (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi) /
            ultrasphericalPolynomial lam n 1 *
          (Real.rpow (Real.sin phi) (2 * lam - 1) : ℂ)) =
      (ultrasphericalPolynomial lam n 1)⁻¹ * ∫ phi : ℝ in (0 : ℝ)..π, ultrasphericalPolynomial lam n
        ((Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi : ℝ)) *
          ((Real.sin phi ^ (2 * lam - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Real.rpow_eq_pow]
    push_cast
    ring
  have hm0 : ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) ≠ 0)
  have hI : (∫ phi : ℝ in (0 : ℝ)..π, ultrasphericalPolynomial lam n
        ((Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi : ℝ)) *
          ((Real.sin phi ^ (2 * lam - 1) : ℝ) : ℂ)) =
      ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) *
        ultrasphericalPolynomial lam n (Real.cos θ) * ultrasphericalPolynomial lam n (Real.cos ψ) /
            ultrasphericalPolynomial lam n 1 := by
    rw [eq_div_iff h1, mul_comm]; exact hmain
  rw [hGG, hint, hI]
  generalize ((Real.sqrt π * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) = M at hm0 ⊢
  field_simp

end DLMF.OrthogonalPolynomials
end
end
