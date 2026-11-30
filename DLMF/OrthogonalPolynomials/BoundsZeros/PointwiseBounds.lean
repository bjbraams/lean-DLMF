/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Algebra.Polynomial.Splits
import DLMF.OrthogonalPolynomials.InequalityTools
import DLMF.OrthogonalPolynomials.SoninePolyaApplications
import DLMF.OrthogonalPolynomials.JacobiDarbouxAsymptotic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.OrthogonalPolynomials.Integrals.BesselAndLaguerreTransforms
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import DLMF.OrthogonalPolynomials.Series.JacobiParameterSeries
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.General
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerProperties

/-!
# Pointwise bounds for Jacobi and Gegenbauer polynomials

Bounds at the endpoints, Bernstein's bound and Sonine–Pólya bounds for Jacobi and Gegenbauer
polynomials (DLMF 18.14.1–18.14.7).

## Main results

* `jacobiRealPolynomial_ode`: the real Jacobi polynomial satisfies the Jacobi differential
  equation.
* `jacobi_bound_at_one`, `jacobi_bound_at_neg_one`: the maximum of `|P_n^{(α, β)}|` on `[-1, 1]`
  is attained at `1` for `α ≥ β > -1`, `α ≥ -1/2`, and at `-1` symmetrically (DLMF 18.14.1,
  18.14.2).
* `jacobi_bernstein_bound`: Bernstein's inequality for Jacobi polynomials, for
  `α, β ∈ [-1/2, 1/2]` and `|x| ≤ 1` (DLMF 18.14.3).
* `ultrasphericalPolynomial_bound_at_one`: the ultraspherical polynomial attains its maximum
  modulus on `[-1, 1]` at `1`, for `λ > 0` (DLMF 18.14.4).
* `ultrasphericalPolynomial_even_bound`, `ultrasphericalPolynomial_odd_bound`: bounds for even-
  and odd-degree ultraspherical polynomials on `[-1, 1]`, for `-1/2 < λ < 0` (DLMF 18.14.5,
  18.14.6).
* `ultrasphericalPolynomial_bernstein_bound`: Bernstein's inequality for ultraspherical
  polynomials (DLMF 18.14.7).

-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The real Jacobi polynomial satisfies the Jacobi differential equation. -/
theorem jacobiRealPolynomial_ode {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (derivative (derivative (jacobiRealPolynomial α β n))).eval x +
      (β - α - (α + β + 2) * x) * (derivative (jacobiRealPolynomial α β n)).eval x +
      n * (n + α + β + 1) * (jacobiRealPolynomial α β n).eval x = 0 := by
  set p := jacobiRealPolynomial α β n
  set q := p.map (algebraMap ℝ ℂ)
  have hfun : jacobiPolynomialP (α : ℂ) β n = fun z => q.eval z :=
    funext fun z => (eval_map_jacobiRealPolynomial hα β n z).symm
  have hd : deriv (fun z => q.eval z) = fun z => (derivative q).eval z :=
    funext fun z => Polynomial.deriv q
  have h := jacobi_differential_equation (α := (α : ℂ)) (β := (β : ℂ)) (by simpa using hα) n x
  rw [hfun, hd, Polynomial.deriv] at h
  simp only [q, derivative_map, eval_map_ofReal] at h
  exact_mod_cast h

/-- Positivity and monotonicity of real Pochhammer symbols. -/
theorem pochhammer_ofReal_le {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (n : ℕ) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ pochhammer (r : ℂ) n = u ∧ pochhammer (s : ℂ) n = v := by
  induction n with
  | zero => exact ⟨1, 1, one_pos, le_rfl, by simp [pochhammer_zero], by simp [pochhammer_zero]⟩
  | succ k ih =>
    obtain ⟨u, v, hu, huv, h1, h2⟩ := ih
    refine ⟨u * (r + k), v * (s + k), by positivity, ?_, ?_, ?_⟩
    · exact mul_le_mul huv (by linarith) (by positivity) (by linarith)
    · rw [pochhammer_succ, h1]; push_cast; ring
    · rw [pochhammer_succ, h2]; push_cast; ring

/-- The maximum of `|P_n^{(α, β)}|` on `[-1, 1]` is attained at `1`, for `α ≥ β > -1` and `α ≥ -1/2`
(DLMF 18.14.1): `‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re / n.factorial`. -/
@[dlmf 18.14.E1]
theorem jacobi_bound_at_one {α β x : ℝ} (hαβ : β ≤ α) (hβ : -1 < β) (hα : -1 / 2 ≤ α) (hx : |x| ≤ 1)
    (n : ℕ) :
    ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re / n.factorial := by
  have hα1 : -1 < α := by linarith
  obtain ⟨u, v, hu, huv, h1, h2⟩ := pochhammer_ofReal_le (r := β + 1) (s := α + 1) (by linarith)
    (by linarith) n
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set p := jacobiRealPolynomial α β n
  have hnorm : ∀ t : ℝ, ‖jacobiPolynomialP α β n t‖ = |p.eval t| := fun t => by
    rw [← eval_jacobiRealPolynomial hα1, Complex.norm_real, Real.norm_eq_abs]
  have hone : |p.eval 1| = (pochhammer (α + 1) n).re / n.factorial := by
    rw [← hnorm, show ((1 : ℝ) : ℂ) = 1 by simp, jacobiPolynomialP_one ]
    have : ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, h2, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg
      (hu.le.trans huv)]
    simp
  have hneg : |p.eval (-1)| ≤ |p.eval 1| := by
    rw [← hnorm, ← hnorm, show ((-1 : ℝ) : ℂ) = -1 by simp,
      jacobi_reflection (by simpa using hα1) (by simpa using hβ),
      show ((1 : ℝ) : ℂ) = 1 by simp, jacobiPolynomialP_one,
      jacobiPolynomialP_one ]
    have e1 : ((β : ℂ) + 1) = ((β + 1 : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, h1, h2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
      norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.le,
      Real.norm_of_nonneg (hu.le.trans huv)]
    exact div_le_div_of_nonneg_right huv (by positivity)
  rw [hnorm, ← hone]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p, jacobiRealPolynomial]
  have hlam : 0 < (n : ℝ) * (n + α + β + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℝ) + α + β + 1 := by linarith
    positivity
  have hy : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun t => p.eval t) ((derivative p).eval t) t :=
    fun t _ => p.hasDerivAt t
  have hy' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun t => (derivative p).eval t)
      ((derivative (derivative p)).eval t) t := fun t _ => (derivative p).hasDerivAt t
  have hode : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (1 - t ^ 2) * (derivative (derivative p)).eval t +
      (β - α - (α + β + 2) * t) * (derivative p).eval t +
        (n * (n + α + β + 1)) * p.eval t = 0 := fun t _ => by
    have := jacobiRealPolynomial_ode hα1 β n t
    linear_combination this
  have hxI : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  rcases lt_or_ge 0 (α + β + 1) with hs | hs
  · exact (jacobi_ode_abs_le_max hlam hs hy hy' hode x hxI).trans (max_le hneg le_rfl)
  · refine jacobi_ode_abs_le_right hlam (fun t ht => ?_) hy hy' hode x hxI
    nlinarith [ht.2]

/-- The maximum of `|P_n^{(α, β)}|` on `[-1, 1]` is attained at `-1`, for `β ≥ α > -1` and `β ≥
-1/2` (DLMF 18.14.2): `‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (β + 1) n).re / n.factorial`. -/
@[dlmf 18.14.E2]
theorem jacobi_bound_at_neg_one {α β x : ℝ} (hαβ : α ≤ β) (hα : -1 < α) (hβ : -1 / 2 ≤ β)
    (hx : |x| ≤ 1) (n : ℕ) :
    ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (β + 1) n).re / n.factorial := by
  rw [show (x : ℂ) = -((-x : ℝ) : ℂ) by push_cast; ring,
    jacobi_reflection (by simpa using hα) (by simpa using hα.trans_le hαβ), norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact jacobi_bound_at_one hαβ hα hβ (by rwa [abs_neg]) n

/-- Bernstein-type inequality for Jacobi polynomials, for `α, β ∈ [-1/2, 1/2]` and `|x| ≤ 1` (DLMF
18.14.3): `((1 - x) / 2) ^ (α / 2 + 1 / 4) * ((1 + x) / 2) ^ (β / 2 + 1 / 4) *
‖jacobiPolynomialP α β n x‖ ≤ Real.Gamma (max α β + n + 1) / (Real.sqrt Real.pi * n.factorial *
(n + (α + β + 1) / 2) ^ (max α β + 1 / 2))`. -/
@[dlmf 18.14.E3]
theorem jacobi_bernstein_bound {α β x : ℝ} (hα : α ∈ Set.Icc (-1 / 2) (1 / 2))
    (hβ : β ∈ Set.Icc (-1 / 2) (1 / 2)) (hx : |x| ≤ 1) (n : ℕ) :
    ((1 - x) / 2) ^ (α / 2 + 1 / 4) * ((1 + x) / 2) ^ (β / 2 + 1 / 4) *
        ‖jacobiPolynomialP α β n x‖ ≤
      Real.Gamma (max α β + n + 1) / (Real.sqrt Real.pi * n.factorial *
        (n + (α + β + 1) / 2) ^ (max α β + 1 / 2)) := by
  sorry

/-- Pochhammer symbols of a positive real are positive reals. -/
theorem exists_pochhammer_ofReal_eq {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ s : ℝ, 0 < s ∧ pochhammer (r : ℂ) k = s := by
  induction k with
  | zero => exact ⟨1, one_pos, by simp [pochhammer_zero]⟩
  | succ k ih =>
    obtain ⟨s, hs, hk⟩ := ih
    refine ⟨s * (r + k), by positivity, ?_⟩
    rw [pochhammer_succ, hk]; push_cast; ring

/-- The ultraspherical polynomial attains its maximum modulus on `[-1, 1]` at `1`, for `λ > 0` (DLMF
18.14.4): `‖ultrasphericalPolynomial lam n x‖ ≤ (pochhammer (2 * lam) n).re / n.factorial`. -/
@[dlmf 18.14.E4]
theorem ultrasphericalPolynomial_bound_at_one {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ 1) (n : ℕ) :
    ‖ultrasphericalPolynomial lam n x‖ ≤ (pochhammer (2 * lam) n).re / n.factorial := by
  have hl : -1 / 2 < (lam : ℂ).re := by simp; linarith
  set θ := Real.arccos x
  have hcx : (x : ℂ) = cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2]
  -- the coefficients of the trigonometric sum are positive reals
  have hc : ∀ k ≤ n, ∃ c : ℝ, 0 < c ∧ pochhammer (lam : ℂ) k * pochhammer (lam : ℂ) (n - k) /
      ((k.factorial : ℂ) * (n - k).factorial) = c := by
    intro k _
    obtain ⟨s, hs, h1⟩ := exists_pochhammer_ofReal_eq hlam k
    obtain ⟨t, ht, h2⟩ := exists_pochhammer_ofReal_eq hlam (n - k)
    refine ⟨s * t / (k.factorial * (n - k).factorial), by positivity, ?_⟩
    rw [h1, h2]; push_cast; ring
  choose! c hcpos hceq using hc
  have hone := ultrasphericalPolynomial_cos_sum hl n 0
  simp only [Complex.cos_zero, mul_zero] at hone
  have hval : ultrasphericalPolynomial (lam : ℂ) n 1 = pochhammer (2 * (lam : ℂ)) n /
      n.factorial := by
    simp [ultrasphericalPolynomial]
  rw [hcx, ultrasphericalPolynomial_cos_sum hl n θ]
  calc ‖∑ k ∈ Finset.range (n + 1), pochhammer (lam : ℂ) k * pochhammer (lam : ℂ) (n - k) /
          ((k.factorial : ℂ) * (n - k).factorial) * cos (((n : ℂ) - 2 * k) * θ)‖
      ≤ ∑ k ∈ Finset.range (n + 1), c k := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hceq k hkn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcpos k hkn).le]
        have : ‖cos (((n : ℂ) - 2 * k) * θ)‖ ≤ 1 := by
          rw [show ((n : ℂ) - 2 * k) * θ = (((n : ℝ) - 2 * k) * θ : ℝ) by push_cast; ring,
            ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        nlinarith [hcpos k hkn]
    _ = (pochhammer (2 * (lam : ℂ)) n).re / n.factorial := by
        have h := congrArg Complex.re (hone.symm.trans hval)
        rw [Finset.sum_congr rfl fun k hk => by
          rw [hceq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_one]] at h
        rw [← Complex.ofReal_sum, Complex.ofReal_re] at h
        rw [h]
        simp

/-! ### Sonine–Pólya bounds for Gegenbauer polynomials with `-1/2 < λ < 0` -/

/-- Gegenbauer polynomials with `-1/2 < λ` as a real multiple of a real Jacobi polynomial. -/
theorem ultrasphericalPolynomial_eq_mul_jacobiRealPolynomial {lam : ℝ} (hlam : -1 / 2 <
    lam) (m : ℕ) :
    ∃ c : ℂ, ∀ z : ℂ, ultrasphericalPolynomial lam m z =
      c * (((jacobiRealPolynomial (lam - 1 / 2) (lam - 1 / 2) m).map (algebraMap ℝ ℂ)).eval z) := by
  obtain ⟨u, -, hu, -, h1, -⟩ := pochhammer_ofReal_le (r := lam + 1 / 2) (s := lam + 1 / 2)
    (by linarith) le_rfl m
  have hp : pochhammer ((lam : ℂ) + 1 / 2) m ≠ 0 := by
    have : ((lam : ℂ) + 1 / 2) = ((lam + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, h1]; exact_mod_cast hu.ne'
  refine ⟨pochhammer (2 * (lam : ℂ)) m / pochhammer ((lam : ℂ) + 1 / 2) m, fun z => ?_⟩
  rw [ultrasphericalPolynomial_eq_jacobiPolynomialP m z hp,
      eval_map_jacobiRealPolynomial (by linarith)]
  push_cast
  ring_nf

/-- An even polynomial has zero derivative at `0`. -/
theorem derivative_eval_zero_of_even {p : ℝ[X]} (h : ∀ t, p.eval (-t) = p.eval t) :
    (derivative p).eval 0 = 0 := by
  have h1 : HasDerivAt (fun t => p.eval (-t)) ((derivative p).eval (-0) * (-1)) 0 :=
    (p.hasDerivAt (-0)).comp 0 (hasDerivAt_neg 0)
  have h2 : (fun t => p.eval (-t)) = fun t => p.eval t := funext h
  rw [h2, neg_zero] at h1
  have := h1.unique (p.hasDerivAt 0)
  linarith

/-- Bound for even-degree ultraspherical polynomials on `[-1, 1]`, for `-1/2 < λ < 0` (DLMF
18.14.5): `‖ultrasphericalPolynomial lam (2 * n) x‖ ≤ ‖pochhammer lam n / (n.factorial : ℂ)‖`. -/
@[dlmf 18.14.E5]
theorem ultrasphericalPolynomial_even_bound {lam x : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam < 0) (hx : |x| ≤ 1)
    (n : ℕ) :
    ‖ultrasphericalPolynomial lam (2 * n) x‖ ≤ ‖pochhammer lam n / (n.factorial : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pochhammer_zero]
  set a := lam - 1 / 2 with ha
  have ha1 : -1 < a := by linarith
  obtain ⟨c, hc⟩ := ultrasphericalPolynomial_eq_mul_jacobiRealPolynomial hlam (2 * n)
  set p := jacobiRealPolynomial a a (2 * n)
  have hz : ‖pochhammer (lam : ℂ) n / (n.factorial : ℂ)‖ =
      ‖ultrasphericalPolynomial lam (2 * n) 0‖ := by
    rw [ultrasphericalPolynomial_even_at_zero (by simpa using hlam), mul_div_assoc,
        norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
  rw [hz, hc, hc, eval_map_ofReal, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, eval_map_ofReal,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have heven : ∀ t, p.eval (-t) = p.eval t := fun t => by
    have h := jacobi_reflection (α := (a : ℂ)) (β := (a : ℂ)) (by simpa using ha1)
      (by simpa using ha1) (2 * n) (t : ℂ)
    rw [← eval_jacobiRealPolynomial ha1, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring,
      ← eval_jacobiRealPolynomial ha1, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact_mod_cast h
  have hd0 := derivative_eval_zero_of_even heven
  have hlamJ : 0 < ((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) + a + a + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have : 0 < 2 * (n : ℝ) + a + a + 1 := by linarith
    positivity
  have key := jacobi_ode_sq_le_zero (a := a) (y := fun t => p.eval t)
    (y' := fun t => (derivative p).eval t)
    (y'' := fun t => (derivative (derivative p)).eval t) hlamJ (by linarith)
    (fun t _ => p.hasDerivAt t) (fun t _ => (derivative p).hasDerivAt t)
    (fun t _ => by linear_combination jacobiRealPolynomial_ode ha1 a (2 * n) t) x (abs_le.mp hx)
  simp only [hd0] at key
  have : p.eval x ^ 2 ≤ p.eval 0 ^ 2 := by
    have h0 : (0 : ℝ) ^ 2 / (((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) + a + a + 1)) = 0 := by simp
    linarith [key, h0]
  exact sq_le_sq.mp this

/-- Strict bound for odd-degree ultraspherical polynomials on `[-1, 1]`, for `-1/2 < λ < 0` (DLMF
18.14.6): `‖ultrasphericalPolynomial lam (2 * n + 1) x‖ < -2 * (pochhammer lam (n + 1)).re /
(Real.sqrt ((2 * n + 1) * (2 * lam + 2 * n + 1)) * n.factorial)`. -/
@[dlmf 18.14.E6]
theorem ultrasphericalPolynomial_odd_bound {lam x : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam < 0) (hx : |x| ≤ 1)
    (n : ℕ) :
    ‖ultrasphericalPolynomial lam (2 * n + 1) x‖ < -2 * (pochhammer lam (n + 1)).re /
      (Real.sqrt ((2 * n + 1) * (2 * lam + 2 * n + 1)) * n.factorial) := by
  set a := lam - 1 / 2 with ha
  have ha1 : -1 < a := by linarith
  obtain ⟨c, hc⟩ := ultrasphericalPolynomial_eq_mul_jacobiRealPolynomial hlam (2 * n + 1)
  set p := jacobiRealPolynomial a a (2 * n + 1)
  have hodd : ∀ t, p.eval (-t) = -p.eval t := fun t => by
    have h := jacobi_reflection (α := (a : ℂ)) (β := (a : ℂ)) (by simpa using ha1)
      (by simpa using ha1) (2 * n + 1) (t : ℂ)
    rw [← eval_jacobiRealPolynomial ha1, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring,
      ← eval_jacobiRealPolynomial ha1, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact_mod_cast (by linear_combination h : (((p.eval (-t)) : ℝ) : ℂ) = -((p.eval t : ℝ) : ℂ))
  have hp0 : p.eval 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  -- the derivative at `0`
  obtain ⟨u, -, hu, -, hu1, -⟩ := pochhammer_ofReal_le (r := lam + 1) (s := lam + 1) (by linarith)
    le_rfl n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set q := p.map (algebraMap ℝ ℂ)
  have hfun : ultrasphericalPolynomial (lam : ℂ) (2 * n + 1) = fun z => c * q.eval z := funext hc
  have hder : deriv (ultrasphericalPolynomial (lam : ℂ) (2 * n + 1)) 0 =
      c * (((derivative p).eval 0 : ℝ) : ℂ) := by
    rw [hfun, ((q.hasDerivAt 0).const_mul c).deriv, derivative_map,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, eval_map_ofReal]
  have hder' := ultrasphericalPolynomial_derivative (lam := (lam : ℂ))
      (by simpa using hlam) (2 * n) 0
  rw [ultrasphericalPolynomial_even_at_zero (by simp; linarith), hder] at hder'
  have hlam1 : ((lam : ℂ) + 1) = ((lam + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hlam1, hu1] at hder'
  set D := (derivative p).eval 0
  have hK : ‖c‖ * |D| = 2 * (-lam) * u / n.factorial := by
    have := congrArg norm hder'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    rw [this, mul_div_assoc, mul_div_assoc, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hu.le, Real.norm_eq_abs, abs_of_neg hlam0]
    norm_num
  have hKpos : 0 < 2 * (-lam) * u / n.factorial := by
    have : 0 < -lam := by linarith
    positivity
  have hD : D ≠ 0 := fun h => by rw [h, abs_zero, mul_zero] at hK; linarith
  have hc0 : 0 < ‖c‖ := by
    rcases (norm_nonneg c).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hK; linarith
  -- the Sonine bound
  set Lm := ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) + a + a + 1) with hLm
  have hLmpos : 0 < Lm := by
    rw [hLm]; push_cast
    have : 0 < 2 * (n : ℝ) + 1 + a + a + 1 := by linarith
    positivity
  have hLmeq : (2 * n + 1) * (2 * lam + 2 * n + 1) = Lm := by rw [hLm, ha]; push_cast; ring
  have hpoch : (pochhammer (lam : ℂ) (n + 1)).re = lam * u := by
    rw [pochhammer_succ_left, hlam1, hu1]; simp
  rw [hpoch, hLmeq]
  have hRHS : -2 * (lam * u) / (Real.sqrt Lm * n.factorial) = ‖c‖ * |D| / Real.sqrt Lm := by
    rw [hK]; field_simp
  rw [hRHS, hc, eval_map_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt : 0 < Real.sqrt Lm := Real.sqrt_pos.mpr hLmpos
  rw [mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ hc0
  have habs : |p.eval x| = |p.eval (|x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hodd, abs_neg]
  rw [habs]
  rcases (abs_nonneg x).lt_or_eq with hx0 | hx0
  · have hnz : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ v ∈ Set.Ioo s t, (derivative p).eval v ≠ 0 := by
      intro s t _ hst _
      by_contra! hall
      have : derivative p = 0 := Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.Ioo_infinite hst).mono fun v hv => hall v hv)
      exact hD (by simp [D, this])
    have key := jacobi_ode_sq_lt_zero (a := a) (y := fun t => p.eval t)
      (y' := fun t => (derivative p).eval t) (y'' := fun t => (derivative (derivative p)).eval t)
      hLmpos (by linarith) (fun t _ => p.hasDerivAt t) (fun t _ => (derivative p).hasDerivAt t)
      (fun t _ => by linear_combination jacobiRealPolynomial_ode ha1 a (2 * n + 1) t) hnz (|x|)
      ⟨hx0, hx⟩
    simp only [hp0] at key
    have h2 : p.eval (|x|) ^ 2 < (|D| / Real.sqrt Lm) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hLmpos.le]; linarith
    exact abs_lt_of_sq_lt_sq' h2 (by positivity) |>.2 |> fun h => by
      rcases le_total 0 (p.eval (|x|)) with h' | h'
      · rw [abs_of_nonneg h']; exact h
      · rw [abs_of_nonpos h']; linarith [(abs_lt_of_sq_lt_sq' h2 (by positivity)).1]
  · rw [← hx0, hp0, abs_zero]
    exact div_pos (abs_pos.mpr hD) hsqrt

/-- The even-degree Gamma estimate behind Lorch's inequality:
`(2m+λ)^{1-λ} Γ(m+λ)/(Γ(λ) m!) < 2^{1-λ}/Γ(λ)` for `0 < λ < 1`. -/
private lemma bernstein_even_bound {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    (2 * m + lam : ℝ) ^ (1 - lam) *
        (Real.Gamma (m + lam) / Real.Gamma lam / Real.Gamma (m + 1)) <
      (2 : ℝ) ^ (1 - lam) / Real.Gamma lam := by
  have hGl : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hG := ClassicalInequalities.Gamma_even hlam hlam1 m
  have hN2 : (2 * m + lam : ℝ) = 2 * (m + lam / 2) := by ring
  have hmpos : 0 < (m : ℝ) + lam / 2 := by positivity
  rw [hN2, Real.mul_rpow (by norm_num) hmpos.le]
  have hpow : ((m : ℝ) + lam / 2) ^ (1 - lam) * ((m : ℝ) + lam / 2) ^ (lam - 1) = 1 := by
    rw [← Real.rpow_add hmpos]; norm_num
  have h2 : (0 : ℝ) < 2 ^ (1 - lam) := by positivity
  have h3 : (0 : ℝ) < ((m : ℝ) + lam / 2) ^ (1 - lam) := by positivity
  rw [div_div, mul_comm (Real.Gamma lam), ← div_div]
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hGl]
  calc 2 ^ (1 - lam) * ((m : ℝ) + lam / 2) ^ (1 - lam) *
        (Real.Gamma (m + lam) / Real.Gamma (m + 1))
      < 2 ^ (1 - lam) * ((m : ℝ) + lam / 2) ^ (1 - lam) * ((m : ℝ) + lam / 2) ^ (lam - 1) := by
        gcongr
    _ = 2 ^ (1 - lam) := by rw [mul_assoc, hpow, mul_one]

/-- The odd-degree Gamma estimate behind Lorch's inequality, with `N = 2m+1+λ` and
`r = Γ(m+1+λ)/m!`: `N^{2-2λ} (2r/Γ(λ))²/(N² + λ(1-λ)) < (2^{1-λ}/Γ(λ))²` for `0 < λ < 1`. -/
private lemma bernstein_odd_bound {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    (2 * m + 1 + lam : ℝ) ^ (2 - 2 * lam) *
      ((2 * (Real.Gamma (m + 1 + lam) / Real.Gamma (m + 1)) / Real.Gamma lam) ^ 2 /
        ((2 * m + 1 + lam : ℝ) ^ 2 + lam * (1 - lam))) <
      ((2 : ℝ) ^ (1 - lam) / Real.Gamma lam) ^ 2 := by
  set N : ℝ := 2 * m + 1 + lam with hNe
  have hNpos : 0 < N := by positivity
  set c := lam * (1 - lam) with hc
  have hc0 : 0 < c := by have : 0 < 1 - lam := by linarith
                         positivity
  set r := Real.Gamma (m + 1 + lam) / Real.Gamma (m + 1) with hr
  have hG := ClassicalInequalities.Gamma_odd hlam hlam1 m
  have hNc : 0 < N ^ 2 + c := by positivity
  have hi2 : (N / 2) ^ (2 * lam) = N ^ (2 * lam) / 2 ^ (2 * lam) :=
    Real.div_rpow hNpos.le (by norm_num) _
  have hi3 : N ^ (2 - 2 * lam) * N ^ (2 * lam) = N ^ 2 := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hi4 : ((2 : ℝ) ^ (1 - lam)) ^ 2 * 2 ^ (2 * lam) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    rw [show (1 - lam) * ((2 : ℕ) : ℝ) + 2 * lam = (2 : ℝ) by push_cast; ring]
    norm_num
  have h2l : (0 : ℝ) < 2 ^ (2 * lam) := by positivity
  have hNl : (0 : ℝ) < N ^ (2 * lam) := by positivity
  rw [hi2] at hG
  -- multiply out
  have key : N ^ (2 - 2 * lam) * (2 * r) ^ 2 * N ^ 2 <
      ((2 : ℝ) ^ (1 - lam)) ^ 2 * (N ^ 2 + c) * N ^ 2 := by
    have e : ((2 : ℝ) ^ (1 - lam)) ^ 2 = 4 / 2 ^ (2 * lam) := by
      rw [← hi4]; field_simp
    rw [e]
    have hpos : 0 < N ^ (2 - 2 * lam) := by positivity
    have := mul_lt_mul_of_pos_left hG (show 0 < 4 * N ^ (2 - 2 * lam) by positivity)
    calc N ^ (2 - 2 * lam) * (2 * r) ^ 2 * N ^ 2
        = 4 * N ^ (2 - 2 * lam) * (r ^ 2 * N ^ 2) := by ring
      _ < 4 * N ^ (2 - 2 * lam) * (N ^ (2 * lam) / 2 ^ (2 * lam) * (N ^ 2 + c)) := this
      _ = 4 / 2 ^ (2 * lam) * (N ^ 2 + c) * (N ^ (2 - 2 * lam) * N ^ (2 * lam)) := by ring
      _ = _ := by rw [hi3]
  have hN2 : 0 < N ^ 2 := by positivity
  have key2 : N ^ (2 - 2 * lam) * (2 * r) ^ 2 < ((2 : ℝ) ^ (1 - lam)) ^ 2 * (N ^ 2 + c) :=
    lt_of_mul_lt_mul_right key hN2.le
  calc N ^ (2 - 2 * lam) * ((2 * r / Real.Gamma lam) ^ 2 / (N ^ 2 + c))
      = N ^ (2 - 2 * lam) * (2 * r) ^ 2 / (N ^ 2 + c) / Real.Gamma lam ^ 2 := by ring
    _ < ((2 : ℝ) ^ (1 - lam)) ^ 2 * (N ^ 2 + c) / (N ^ 2 + c) / Real.Gamma lam ^ 2 := by
      gcongr
    _ = ((2 : ℝ) ^ (1 - lam) / Real.Gamma lam) ^ 2 := by
      field_simp

/-- Lorch's sharpened Bernstein inequality for Gegenbauer polynomials, `0 < λ < 1`.
Proof: the Sonine-type function of `ClassicalInequalities.gegenbauer_sonine` bounds
`(1 - x²)^λ C_n^{(λ)}(x)²` by its value at `x = 0`, and the values `C_n^{(λ)}(0)`,
`C_n^{(λ)}′(0)` are controlled by the sharp Gamma-ratio bounds `ClassicalInequalities.Gamma_even`,
`ClassicalInequalities.Gamma_odd`. -/
@[dlmf 18.14.E7]
theorem ultrasphericalPolynomial_bernstein_bound {lam x : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) (hx : |x| ≤ 1)
    (n : ℕ) :
    (n + lam) ^ (1 - lam) * (1 - x ^ 2) ^ (lam / 2) * ‖ultrasphericalPolynomial lam n x‖ <
      (2 : ℝ) ^ (1 - lam) / Real.Gamma lam := by
  have hlamh : -1 / 2 < lam := by linarith
  have hGl : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hR : 0 < (2 : ℝ) ^ (1 - lam) / Real.Gamma lam := by positivity
  set q := ultrasphericalRealPolynomial lam n with hqdef
  have hq (t : ℝ) : ultrasphericalPolynomial lam n t = ((q.eval t : ℝ) : ℂ) :=
    (eval_ultrasphericalRealPolynomial hlamh n t).symm
  rw [hq, Complex.norm_real, Real.norm_eq_abs]
  -- boundary points
  rcases (abs_le.mp hx).1.lt_or_eq with hxl | hxl
  swap
  · rw [← hxl]; norm_num [Real.zero_rpow (by positivity : lam / 2 ≠ 0)]; exact hR
  rcases (abs_le.mp hx).2.lt_or_eq with hxr | hxr
  swap
  · rw [hxr]; norm_num [Real.zero_rpow (by positivity : lam / 2 ≠ 0)]; exact hR
  have hxa : |x| < 1 := abs_lt.mpr ⟨hxl, hxr⟩
  -- the differential equation for `q`
  have hode : ∀ t : ℝ, (1 - t ^ 2) * (derivative (derivative q)).eval t -
      (2 * lam + 1) * t * (derivative q).eval t + n * (n + 2 * lam) * q.eval t = 0 := by
    intro t
    have h := jacobiRealPolynomial_ode (α := lam - 1 / 2) (by linarith) (lam - 1 / 2) n t
    simp only [hqdef, ultrasphericalRealPolynomial, derivative_C_mul, eval_mul, eval_C]
    linear_combination (ultrasphericalCoeffR lam n) * h
  have hS := ClassicalInequalities.gegenbauer_sonine hlam hlam1 (n := n) (y := fun t => q.eval t)
    (y' := fun t => (derivative q).eval t) (y'' := fun t => (derivative (derivative q)).eval t)
    (fun t => q.hasDerivAt t) (fun t => (derivative q).hasDerivAt t) hode hxa

  set N : ℝ := n + lam with hN
  have hNpos : 0 < N := by positivity
  set c := lam * (1 - lam) with hc
  have hc0 : 0 < c := by have : 0 < 1 - lam := by linarith
                         positivity
  set S := q.eval 0 ^ 2 + (derivative q).eval 0 ^ 2 / (N ^ 2 + c) with hSdef
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hxa]
  set A := (1 - x ^ 2) ^ (lam / 2) * |q.eval x| with hA
  have hA0 : 0 ≤ A := by positivity
  have hA2 : A ^ 2 ≤ S := by
    have : ((1 - x ^ 2) ^ (lam / 2)) ^ 2 = (1 - x ^ 2) ^ lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le]; norm_num
    rw [hA, mul_pow, this, sq_abs]; exact hS
  -- it suffices to bound `N^(1-λ)² S`
  suffices key : (N ^ (1 - lam)) ^ 2 * S < ((2 : ℝ) ^ (1 - lam) / Real.Gamma lam) ^ 2 by
    rw [mul_assoc, ← hA]
    have hNA : 0 ≤ N ^ (1 - lam) * A := by positivity
    have : (N ^ (1 - lam) * A) ^ 2 < ((2 : ℝ) ^ (1 - lam) / Real.Gamma lam) ^ 2 := by
      rw [mul_pow]
      calc _ ≤ (N ^ (1 - lam)) ^ 2 * S := by gcongr
        _ < _ := key
    exact lt_of_pow_lt_pow_left₀ 2 hR.le this
  have hrefl (t : ℝ) : q.eval (-t) = (-1) ^ n * q.eval t := by
    have h := ultrasphericalPolynomial_reflection (lam := (lam : ℂ))
        (by simpa using hlamh) n (t : ℂ)
    rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, hq, hq] at h
    exact_mod_cast h
  have hasc (a : ℝ) (ha : 0 < a) (k : ℕ) :
      (ascPochhammer ℝ k).eval a = Real.Gamma (k + a) / Real.Gamma a := by
    rw [add_comm]
    exact (Real.Gamma_add_nat_div_Gamma_eq a fun j hj => by
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]).symm
  have hNsq : (N ^ (1 - lam)) ^ 2 = N ^ (2 - 2 * lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · -- even degree
    subst hm
    have hev (t : ℝ) : q.eval (-t) = q.eval t := by
      rw [hrefl, pow_mul, neg_one_sq, one_pow, one_mul]
    have hd0 := derivative_eval_zero_of_even hev
    have hq0 : q.eval 0 = (-1) ^ m * ((ascPochhammer ℝ m).eval lam / m !) := by
      have h := ultrasphericalPolynomial_even_at_zero (lam := (lam : ℂ)) (by simpa using hlamh) m
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hq, pochhammer_ofReal] at h
      apply Complex.ofReal_injective
      rw [h]; push_cast; ring
    have hS0 : S = ((ascPochhammer ℝ m).eval lam / m !) ^ 2 := by
      rw [hSdef, hd0, hq0, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
      ring
    rw [hasc lam hlam, ← Real.Gamma_nat_eq_factorial] at hS0
    have hlt : N ^ (1 - lam) * (Real.Gamma (m + lam) / Real.Gamma lam / Real.Gamma (m + 1)) <
        (2 : ℝ) ^ (1 - lam) / Real.Gamma lam := by
      rw [show N = 2 * m + lam by rw [hN]; push_cast; ring]
      exact bernstein_even_bound hlam hlam1 m
    rw [hS0, ← mul_pow]
    have h0 : 0 ≤ N ^ (1 - lam) * (Real.Gamma (m + lam) / Real.Gamma lam /
        Real.Gamma (m + 1)) := by
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + lam by positivity)
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + 1 by positivity)
      positivity
    exact pow_lt_pow_left₀ hlt h0 two_ne_zero
  · -- odd degree
    subst hm
    have hodd (t : ℝ) : q.eval (-t) = -q.eval t := by
      rw [hrefl, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    have hq0 : q.eval 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
    -- the derivative at `0`
    have hfun : ultrasphericalPolynomial (lam : ℂ) (2 * m + 1) = fun z =>
        (q.map (algebraMap ℝ ℂ)).eval z :=
      funext fun z => (eval_map_ultrasphericalRealPolynomial hlamh _ z).symm
    have hder : deriv (ultrasphericalPolynomial (lam : ℂ) (2 * m + 1)) 0 =
        (((derivative q).eval 0 : ℝ) : ℂ) := by
      rw [hfun, ((q.map (algebraMap ℝ ℂ)).hasDerivAt 0).deriv, derivative_map,
        show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, eval_map_ofReal]
    have hder' := ultrasphericalPolynomial_derivative (lam := (lam : ℂ))
        (by simpa using hlamh) (2 * m) 0
    rw [ultrasphericalPolynomial_even_at_zero (by simp; linarith), hder,
      show (lam : ℂ) + 1 = ((lam + 1 : ℝ) : ℂ) by push_cast; ring, pochhammer_ofReal] at hder'
    have hlam1' : (0 : ℝ) < lam + 1 := by linarith
    have hGl1 : Real.Gamma (lam + 1) = lam * Real.Gamma lam := Real.Gamma_add_one hlam.ne'
    set r := Real.Gamma (m + 1 + lam) / Real.Gamma (m + 1) with hr
    have hq'0 : (derivative q).eval 0 = (-1) ^ m * (2 * r / Real.Gamma lam) := by
      apply Complex.ofReal_injective
      have hf : ((m ! : ℕ) : ℂ) = ((Real.Gamma (m + 1) : ℝ) : ℂ) := by
        rw [Real.Gamma_nat_eq_factorial]; push_cast; rfl
      rw [hder', hasc (lam + 1) hlam1', hGl1, hf, hr,
        show (m : ℝ) + (lam + 1) = m + 1 + lam by ring]
      push_cast
      have h1 : (Real.Gamma lam : ℂ) ≠ 0 := by exact_mod_cast hGl.ne'
      have h2 : (Real.Gamma (m + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < m + 1)).ne'
      have h3 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      field_simp
    have hS0 : S = (2 * r / Real.Gamma lam) ^ 2 / (N ^ 2 + c) := by
      rw [hSdef, hq0, hq'0, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
      ring
    rw [hS0, hNsq]
    have hNe : N = 2 * m + 1 + lam := by rw [hN]; push_cast; ring
    rw [hNe]
    exact bernstein_odd_bound hlam hlam1 m

end DLMF.OrthogonalPolynomials
end
end
