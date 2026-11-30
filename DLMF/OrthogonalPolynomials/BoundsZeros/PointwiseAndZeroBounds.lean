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
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds

/-!
# Pointwise bounds and zeros of classical polynomials

Inequalities, positive sums, a Darboux-type asymptotic formula and the location of zeros for
the classical orthogonal polynomials (DLMF §§18.14–18.16). Sonine–Pólya inequalities and
Laguerre's differential inequality bound the values and zeros. The bounds DLMF 18.14.1–18.14.7
for Jacobi and Gegenbauer polynomials live in
`DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds`.

## Main definitions

* `rootDiscriminant`: the discriminant of a polynomial in terms of a complete list of its
  roots (DLMF 18.2.20).

## Main results

* `jacobi_weighted_bound`: the weighted bound for Jacobi polynomials on `[-1, 1]`, for
  `α, β ≥ 0` (DLMF §18.14, after 18.14.3).
* `laguerrePolynomialL_bound`, `hermitePolynomialH_bound`: DLMF 18.14.8 and 18.14.9.
* `jacobi_turan`, `laguerrePolynomialL_turan`, `laguerrePolynomialL_turan'`,
  `hermitePolynomialH_turan`: Turán's inequalities (DLMF 18.14.11–18.14.13).
* `jacobi_positive_weighted_sum`, `jacobi_positive_sum`,
  `laguerrePolynomialL_positive_weighted_sum`: positive sums (DLMF 18.14.25–18.14.27).
* `jacobi_darboux_asymptotic`: the large-`n` asymptotic form of Jacobi polynomials (DLMF §18.15).
* `jacobi_zeros`, `laguerrePolynomialL_zeros`, `hermitePolynomialH_zeros`: the zeros are real,
  simple and in the interval of orthogonality (DLMF §18.16).
* `laguerre_inequality`: Laguerre's inequality for real polynomials with only real zeros.
* `laguerrePolynomialL_zero_lower_bound`, `laguerrePolynomialL_zero_upper_bound`: bounds for the
  zeros of Laguerre polynomials (DLMF 18.16.12–18.16.13).

## Implementation notes

Jacobi and Gegenbauer statements retain regularity hypotheses because the project's
hypergeometric definitions do not implement continuation in singular parameters.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The parameter-zero Laguerre estimate is the norm bound for a positive cosine transform. -/
theorem laguerrePolynomialL_zero_parameter_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x / 2) * ‖laguerrePolynomialL 0 n x‖ ≤ 1 := by
  let y := Real.sqrt x
  let w : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2) * (aeval t (hermite n) : ℝ) ^ 2
  have hw : IntegrableOn w (Set.Ioi 0) := by
    have hi := (TauCeti.integrable_aeval_mul_gaussian ((hermite n) ^ 2)).restrict (s := Set.Ioi 0)
    apply hi.congr
    filter_upwards [] with t
    simp only [w, map_pow]
    rw [show -(t ^ 2 / 2) = -(t ^ 2) / 2 by ring]
    ring
  have hw0 (t : ℝ) : 0 ≤ w t := by dsimp [w]; positivity
  have hcast (t : ℝ) : (aeval (t : ℂ) (hermite n) : ℂ) =
      ((aeval t (hermite n) : ℝ) : ℂ) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) t (hermite n)
  have hF (v t : ℝ) : exp (-(t : ℂ) ^ 2 / 2) * (aeval (t : ℂ) (hermite n) : ℂ) *
      aeval (t : ℂ) (hermite n) * Real.cos (t * v) =
      ((w t : ℝ) : ℂ) * (Real.cos (t * v) : ℂ) := by
    rw [hcast]
    have he : exp (-(t : ℂ) ^ 2 / 2) = (Real.exp (-(t ^ 2) / 2) : ℂ) := by
      rw [ofReal_exp]; congr 1; push_cast; ring
    rw [he]
    simp only [w, ofReal_mul, ofReal_pow]
    ring
  have hT (v : ℝ) := hermite_product_cosine_transform 0 n v
  have hL0 : laguerrePolynomialL 0 n 0 = 1 := by
    rw [laguerrePolynomialL_at_zero]
    simp [Nat.factorial_ne_zero]
  have hzero := hT 0
  norm_num only [Nat.cast_zero, mul_zero, add_zero, zero_add, pow_zero, one_mul,
    Complex.ofReal_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, exp_zero, mul_one, hL0, Real.cos_zero, ofReal_one] at hzero
  have hF0 (t : ℝ) := hF 0 t
  simp only [mul_zero, Real.cos_zero, ofReal_one, mul_one] at hF0
  simp_rw [hF0] at hzero
  have hwval : ∫ t : ℝ in Set.Ioi 0, w t = Real.sqrt (Real.pi / 2) * n.factorial := by
    apply Complex.ofReal_injective
    simpa only [integral_complex_ofReal, ofReal_mul, ofReal_natCast] using hzero
  have hbound : ‖∫ t : ℝ in Set.Ioi 0, ((w t : ℝ) : ℂ) * (Real.cos (t * y) : ℂ)‖ ≤
      ∫ t : ℝ in Set.Ioi 0, w t := by
    apply norm_integral_le_of_norm_le hw
    filter_upwards [] with t
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw0 t),
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hw0 t) (Real.abs_cos_le_one _)
  have hy := hT y
  norm_num only [Nat.cast_zero, mul_zero, add_zero, zero_add, pow_zero, one_mul, mul_one] at hy
  simp_rw [hF] at hy
  rw [hy, hwval] at hbound
  simp only [norm_mul, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx
  rw [← ofReal_pow, hy2, Complex.norm_exp] at hbound
  norm_num only [div_re, neg_re, ofReal_re, re_ofNat, im_ofNat,
    mul_zero, add_zero, Complex.normSq_ofNat] at hbound
  rw [show -x * 2 / 4 = -x / 2 by ring] at hbound
  have hpos : 0 < Real.sqrt (Real.pi / 2) * (n.factorial : ℝ) := by positivity
  nlinarith

/-- Szegő's bound for Laguerre polynomials, for `α ≥ 0` and `x ≥ 0` (DLMF 18.14.8): `Real.exp (-x /
2) * ‖laguerrePolynomialL α n x‖ ≤ (pochhammer (α + 1) n).re / n.factorial`. -/
@[dlmf 18.14.E8]
theorem laguerrePolynomialL_bound {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x / 2) * ‖laguerrePolynomialL α n x‖ ≤ (pochhammer (α + 1) n).re / n.factorial := by
  have hc : ∀ k : ℕ, (α : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k hk
    have h := congrArg Complex.re hk
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz : ∀ k : ℕ, (0 : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k hk
    have h := congrArg Complex.re hk
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let c : ℕ → ℝ := fun k => (ascPochhammer ℝ (n - k)).eval α / (n - k).factorial
  have hc0 (k : ℕ) : 0 ≤ c k := div_nonneg (ascPochhammer_eval_nonneg hα _) (by positivity)
  have hcoeff (k : ℕ) : pochhammer (α : ℂ) (n - k) / ((n - k).factorial : ℂ) = (c k : ℂ) := by
    rw [pochhammer_ofReal]
    simp only [c, ofReal_div, ofReal_natCast]
  have hconn (t : ℂ) : laguerrePolynomialL α n t = ∑ k ∈ Finset.range (n + 1),
      (c k : ℂ) * laguerrePolynomialL 0 k t := by
    have hh := laguerrePolynomialL_connection 0 (α : ℂ) n t
    rw [laguerreExtended_eq hc] at hh
    simpa only [sub_zero, hcoeff, laguerreExtended_eq hz] using hh
  have hsum : ∑ k ∈ Finset.range (n + 1), c k = (pochhammer (α + 1) n).re / n.factorial := by
    have hL0 (k : ℕ) : laguerrePolynomialL 0 k 0 = 1 := by
      rw [laguerrePolynomialL_at_zero]
      simp [Nat.factorial_ne_zero]
    have hh := congrArg Complex.re (hconn 0)
    simp only [hL0, mul_one, Complex.re_sum, ofReal_re] at hh
    rw [laguerrePolynomialL_at_zero] at hh
    simpa only [← ofReal_natCast, Complex.div_ofReal_re] using hh.symm
  rw [hconn]
  calc
    _ ≤ Real.exp (-x / 2) * ∑ k ∈ Finset.range (n + 1), ‖(c k : ℂ) * laguerrePolynomialL 0 k x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ k ∈ Finset.range (n + 1), c k *
        (Real.exp (-x / 2) * ‖laguerrePolynomialL 0 k x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 k)]
      ring
    _ ≤ ∑ k ∈ Finset.range (n + 1), c k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_of_le_one_right (hc0 k) (laguerrePolynomialL_zero_parameter_bound k hx)
    _ = _ := hsum

/-- Cramér-type bound for Hermite functions on `ℝ` (DLMF 18.14.9): `Real.exp (-(x ^ 2) / 2) * |aeval
x (hermitePolynomialH n)| ≤ Real.sqrt (2 ^ n * n.factorial)`. -/
@[dlmf 18.14.E9]
theorem hermitePolynomialH_bound (n : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) * |aeval x (hermitePolynomialH n)| ≤
        Real.sqrt (2 ^ n * n.factorial) := by
  sorry

/-- Turán's inequality for normalized Jacobi polynomials, for `-1 < α ≤ β` and `|x| ≤ 1` (DLMF
18.14.11): `(jacobiPolynomialP α β (n + 1) x / jacobiPolynomialP α β (n + 1) 1).re ^ 2 ≥
(jacobiPolynomialP α β n x / jacobiPolynomialP α β n 1).re * (jacobiPolynomialP α β (n + 2) x /
jacobiPolynomialP α β (n + 2) 1).re`. -/
@[dlmf 18.14.E11]
theorem jacobi_turan {α β x : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (hx : |x| ≤ 1) (n : ℕ) :
    (jacobiPolynomialP α β (n + 1) x / jacobiPolynomialP α β (n + 1) 1).re ^ 2 ≥
      (jacobiPolynomialP α β n x / jacobiPolynomialP α β n 1).re
          * (jacobiPolynomialP α β (n + 2) x / jacobiPolynomialP α β (n + 2) 1).re := by
  sorry

/-- Turán's inequality for Laguerre polynomials, via the identity
`(n+2)Δₙ = (L_{n+1} - Lₙ)² + (n+α)Δ_{n-1}` for `Δₙ = L_{n+1}² - Lₙ L_{n+2}`.
This is stronger than DLMF, which assumes `0 ≤ x`; the inequality holds for all real `x`. -/
@[dlmf 18.14.E12]
theorem laguerrePolynomialL_turan' {α x : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    (laguerrePolynomialL α (n + 1) x).re ^ 2 ≥ (laguerrePolynomialL α n x).re
        * (laguerrePolynomialL α (n + 2) x).re := by
  have hα' : -1 < ((α : ℂ)).re := by simp; linarith
  set L : ℕ → ℝ := fun k => (laguerreRealPolynomial α k).eval x with hL
  have hreal (k : ℕ) : laguerrePolynomialL α k x = (L k : ℂ) :=
      (eval_laguerreRealPolynomial α k x).symm
  have hrec (k : ℕ) : ((k : ℝ) + 2) * L (k + 2) =
      (2 * k + α + 3 - x) * L (k + 1) - (k + α + 1) * L k := by
    have h := laguerrePolynomialL_recurrence hα' k x
    rw [hreal, hreal, hreal] at h
    apply Complex.ofReal_injective
    push_cast
    linear_combination h
  have h0 : L 0 = 1 := by
    apply Complex.ofReal_injective; rw [← hreal]; simp
  have h1 : L 1 = α + 1 - x := by
    apply Complex.ofReal_injective; rw [← hreal]
    unfold laguerrePolynomialL
    rw [DLMF.Confluent.kummerM_eq_sum_neg_nat]
    have : (α : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp [Finset.sum_range_succ, pochhammer_one, pochhammer_zero]
    field_simp
    ring
  have hD (k : ℕ) : ((k : ℝ) + 3) * (L (k + 2) ^ 2 - L (k + 1) * L (k + 3)) =
      (L (k + 2) - L (k + 1)) ^ 2 + (k + α + 1) * (L (k + 1) ^ 2 - L k * L (k + 2)) := by
    have e1 := hrec k
    have e2 := hrec (k + 1)
    push_cast at e2
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at e2
    linear_combination (-(L (k + 1))) * e2 + L (k + 2) * e1
  have key : ∀ k : ℕ, 0 ≤ L (k + 1) ^ 2 - L k * L (k + 2) := by
    intro k
    induction k with
    | zero =>
      have e := hrec 0
      simp only [Nat.cast_zero, zero_add, mul_zero, h0, h1] at e ⊢
      have : L 2 = ((3 + α - x) * (α + 1 - x) - (α + 1)) / 2 := by linarith
      rw [this]; nlinarith [sq_nonneg (α - x)]
    | succ k ih =>
      have h := hD k
      have hk : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have : 0 ≤ ((k : ℝ) + 3) * (L (k + 1 + 1) ^ 2 - L (k + 1) * L (k + 1 + 2)) := by
        rw [show k + 1 + 1 = k + 2 by ring, show k + 1 + 2 = k + 3 by ring, h]
        have : (0 : ℝ) ≤ k + α + 1 := by positivity
        positivity
      exact (mul_nonneg_iff_of_pos_left hk).mp this
  simp only [hreal, Complex.ofReal_re]
  linarith [key n]

/-- Turán's inequality for Laguerre polynomials, via the identity
`(n+2)Δₙ = (L_{n+1} - Lₙ)² + (n+α)Δ_{n-1}` for `Δₙ = L_{n+1}² - Lₙ L_{n+2}`.
This is the form with DLMF's hypothesis `0 ≤ x`; see `laguerrePolynomialL_turan'` for all real `x`.
-/
@[dlmf 18.14.E12]
theorem laguerrePolynomialL_turan {α x : ℝ} (hα : 0 ≤ α) (_hx : 0 ≤ x) (n : ℕ) :
    (laguerrePolynomialL α (n + 1) x).re ^ 2 ≥ (laguerrePolynomialL α n x).re
        * (laguerrePolynomialL α (n + 2) x).re :=
  laguerrePolynomialL_turan' hα n

/-- Turán's inequality for Hermite polynomials on `ℝ` (DLMF 18.14.13): `(aeval x (hermitePolynomialH
(n + 1)) : ℝ) ^ 2 ≥ aeval x (hermitePolynomialH n) * aeval x (hermitePolynomialH (n + 2))`. -/
@[dlmf 18.14.E13]
theorem hermitePolynomialH_turan (n : ℕ) (x : ℝ) :
    (aeval x (hermitePolynomialH (n + 1)) : ℝ) ^ 2 ≥ aeval x (hermitePolynomialH n)
        * aeval x (hermitePolynomialH (n + 2)) := by
  set H : ℕ → ℝ := fun k => (aeval x (hermitePolynomialH k) : ℝ) with hH
  have hrec : ∀ k : ℕ, H (k + 2) = 2 * x * H (k + 1) - 2 * (k + 1) * H k := by
    intro k
    simp only [hH]
    rw [hermitePolynomialH_recurrence k]
    simp only [map_sub, map_mul, map_add, aeval_X, map_ofNat, map_natCast, map_one]
  have hD : ∀ n : ℕ, H (n + 1 + 1) ^ 2 - H (n + 1) * H (n + 1 + 2) =
      2 * (n + 1) * (H (n + 1) ^ 2 - H n * H (n + 2)) + 2 * H (n + 1) ^ 2 := by
    intro n
    have h1 := hrec n
    have h2 := hrec (n + 1)
    push_cast at h2
    rw [show n + 1 + 2 = n + 1 + 1 + 1 by ring] at h2 ⊢
    rw [show n + 2 = n + 1 + 1 by ring] at h1 ⊢
    linear_combination (H (n + 1 + 1)) * h1 - H (n + 1) * h2
  have key : ∀ n : ℕ, 0 ≤ H (n + 1) ^ 2 - H n * H (n + 2) := by
    intro n
    induction n with
    | zero =>
      simp only [hH, Nat.zero_add, hermitePolynomialH_one, hermitePolynomialH_two,
          hermitePolynomialH_zero, map_sub,
        map_mul, map_pow, aeval_X, map_ofNat, map_one]
      nlinarith
    | succ n ih =>
      rw [hD n]
      have h1 : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
      have h2 : (0 : ℝ) ≤ 2 * H (n + 1) ^ 2 := by positivity
      exact add_nonneg (mul_nonneg h1 ih) h2
  have := key n
  change 0 ≤ H (n + 1) ^ 2 - H n * H (n + 2) at this
  show H (n + 1) ^ 2 ≥ H n * H (n + 2)
  linarith

/-- Gasper's positive sum (DLMF 18.14.25): for `x ≥ -1`, `α + β ≥ λ ≥ 0` and `β ≥ -1/2`,
`∑_{m ≤ n} (λ + 1)_{n - m} / (n - m)! · (λ + 1)_m / m! · P_m^{(α, β)}(x) / P_m^{(β, α)}(1) ≥ 0`.
The Jacobi polynomials are the polynomial continuation `jacobiExtended`, because DLMF allows
`α ≤ -1` (for `β ≥ 1`), where the hypergeometric `jacobiPolynomialP` takes junk values. -/
@[dlmf 18.14.E25]
theorem jacobi_positive_weighted_sum {α β lam x : ℝ} (hβ : -1 / 2 ≤ β)
    (hlam : 0 ≤ lam) (hαβ : lam ≤ α + β) (hx : -1 ≤ x) (n : ℕ) :
    0 ≤ (∑ m ∈ Finset.range (n + 1), pochhammer (lam + 1) (n - m) / (n - m).factorial *
      (pochhammer (lam + 1) m / m.factorial) * jacobiExtended α β m x /
          jacobiExtended β α m 1).re := by
  sorry

/-- The Jacobi positive sum (DLMF 18.14.26): for `x ≥ -1`,
`∑_{m ≤ n} P_m^{(α, β)}(x) / P_m^{(β, α)}(1) ≥ 0` when `α + β ≥ 0` and `β ≥ -1/2`, or when
`α + β ≥ -2` and `β ≥ 0`; the case `β = 0` is the Askey–Gasper inequality. The Jacobi
polynomials are the polynomial continuation `jacobiExtended`, because the second range
contains `-2 ≤ α ≤ -1`, where the hypergeometric `jacobiPolynomialP` takes junk values. -/
@[dlmf 18.14.E26]
theorem jacobi_positive_sum {α β x : ℝ}
    (hparams : (0 ≤ α + β ∧ -1 / 2 ≤ β) ∨ (-2 ≤ α + β ∧ 0 ≤ β)) (hx : -1 ≤ x) (n : ℕ) :
    0 ≤ (∑ m ∈ Finset.range (n + 1), jacobiExtended α β m x / jacobiExtended β α m 1).re := by
  sorry

/-- Positivity of a weighted sum of normalized Laguerre polynomials, for `β, λ ≥ -1/2` and `x ≥ 0`
(DLMF 18.14.27): `0 ≤ (∑ m ∈ Finset.range (n + 1), pochhammer (lam + 1) (n - m) / (n -
m).factorial * (pochhammer (lam + 1) m / m.factorial) * (-1 : ℂ) ^ m * laguerrePolynomialL β m x
/ laguerrePolynomialL β m 0).re`. -/
@[dlmf 18.14.E27]
theorem laguerrePolynomialL_positive_weighted_sum {β lam x : ℝ} (hβ : -1 / 2 ≤ β)
    (hlam : -1 / 2 ≤ lam)
    (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (∑ m ∈ Finset.range (n + 1), pochhammer (lam + 1) (n - m) / (n - m).factorial *
      (pochhammer (lam + 1) m / m.factorial) * (-1 : ℂ) ^ m * laguerrePolynomialL β m x
          / laguerrePolynomialL β m 0).re := by
  sorry

/-- For `α, β > -1` the Jacobi polynomial `P_n^{(α, β)}` has `n` simple zeros, all in `(-1, 1)`, for
`-1 < α` and `-1 < β` (DLMF §18.16(i)): `∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Set.Ioo
(-1) 1) ∧ ∀ z : ℂ, jacobiPolynomialP α β n z = 0 ↔ ∃ i, z = (x i : ℂ)`. -/
@[dlmf 18.16.i]
theorem jacobi_zeros {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Set.Ioo (-1) 1) ∧
      ∀ z : ℂ, jacobiPolynomialP α β n z = 0 ↔ ∃ i, z = (x i : ℂ) :=
  jacobiPolynomialP_zeros_Ioo hα hβ n

/-- For `α > -1` the Laguerre polynomial `L_n^{(α)}` has `n` simple zeros, all positive, for `-1 <
α` (DLMF §18.16(iv)): `∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧ ∀ z : ℂ,
laguerrePolynomialL α n z = 0 ↔ ∃ i, z = (x i : ℂ)`. -/
@[dlmf 18.16.iv]
theorem laguerrePolynomialL_zeros {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
      ∀ z : ℂ, laguerrePolynomialL α n z = 0 ↔ ∃ i, z = (x i : ℂ) :=
  laguerrePolynomialL_zeros_pos hα n

/-- The Hermite polynomial `H_n` has `n` simple real zeros, all in `(-√(2n + 1), √(2n + 1))` (DLMF
18.16.16): `∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, |x i| < Real.sqrt (2 * n + 1)) ∧ ∀ z : ℂ,
(aeval z (hermitePolynomialH n) : ℂ) = 0 ↔ ∃ i, z = (x i : ℂ)`. -/
@[dlmf 18.16.E16]
theorem hermitePolynomialH_zeros (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, |x i| < Real.sqrt (2 * n + 1)) ∧
      ∀ z : ℂ, (aeval z (hermitePolynomialH n) : ℂ) = 0 ↔ ∃ i, z = (x i : ℂ) :=
  hermitePolynomialH_zeros_bound n

/-- The map `(fun n : ℕ => Real.sqrt n * (Real.sin (θ / 2)) ^ (α + 1 / 2) * (Real.cos (θ / 2)) ^
(β + 1 / 2) * (jacobiPolynomialP α β n (Real.cos θ)).re - Real.cos ((n + (α + β + 1) / 2) * θ - (α +
1 / 2) * Real.pi / 2) / Real.sqrt Real.pi)` tends to `(𝓝 0)` along `atTop`. -/
@[dlmf 18.15.E4_5]
theorem jacobi_darboux_asymptotic {α β θ : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun n : ℕ => Real.sqrt n * (Real.sin (θ / 2)) ^ (α + 1 / 2) *
      (Real.cos (θ / 2)) ^ (β + 1 / 2) * (jacobiPolynomialP α β n (Real.cos θ)).re -
      Real.cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * Real.pi / 2) / Real.sqrt Real.pi) atTop
          (𝓝 0) := by
  let W : ℝ := Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2)
  let c : ℕ → ℝ := fun n =>
    Real.cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * Real.pi / 2) / Real.sqrt Real.pi
  let E : ℕ → ℂ := fun n => (W : ℂ) * jacobiPolynomialP α β n (Real.cos θ) -
    (((n : ℝ) ^ (-(1 / 2) : ℝ) * c n : ℝ) : ℂ)
  have hN : Tendsto (fun n : ℕ => (n : ℝ) * ‖E n‖) atTop (𝓝 0) := by
    simpa only [E, W, c, mul_div_assoc] using
      JacobiDarboux.tendsto_nat_mul_weighted_jacobiPolynomialP_sub_darboux hα hβ ⟨hθ, hθπ⟩
  refine squeeze_zero_norm' ?_ hN
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : Real.sqrt n * (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnr]
    norm_num
  have he : Real.sqrt n * Real.sin (θ / 2) ^ (α + 1 / 2) *
      Real.cos (θ / 2) ^ (β + 1 / 2) * (jacobiPolynomialP α β n (Real.cos θ)).re - c n =
        Real.sqrt n * (E n).re := by
    simp only [E, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    dsimp only [W]
    linear_combination c n * hscale
  rw [Real.norm_eq_abs]
  calc
    _ = |Real.sqrt n * (E n).re| := by rw [← he]
    _ ≤ Real.sqrt n * ‖E n‖ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (Real.sqrt_nonneg _)
    _ ≤ (n : ℝ) * ‖E n‖ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr hn1)) (norm_nonneg _)

/-- Weighted bound for Jacobi polynomials on `[-1, 1]`, for `α, β ≥ 0` (DLMF §18.14, after
(18.14.3)): `((1 + x) / 2) ^ (β / 2) * ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re /
n.factorial`. -/
@[dlmf 18.14.E3_5]
theorem jacobi_weighted_bound {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : |x| ≤ 1) (n : ℕ) :
    ((1 + x) / 2) ^ (β / 2) * ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re /
        n.factorial := by
  sorry

/-! ### Laguerre's inequality and the Laguerre zero bounds -/

/-- Cauchy–Schwarz for a multiset of reals: `(∑ a)² ≤ #t ∑ a²`. -/
theorem multiset_sq_sum_le_card_mul_sum_sq (t : Multiset ℝ) :
    t.sum ^ 2 ≤ t.card * (t.map (· ^ 2)).sum := by
  have hexp : ∀ c S : ℝ, (t.map fun a => (c * a - S) ^ 2).sum =
      c ^ 2 * (t.map (· ^ 2)).sum - 2 * c * S * t.sum + t.card * S ^ 2 := by
    intro c S
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
      push_cast; ring
  have h0 : 0 ≤ (t.map fun a => ((t.card : ℝ) * a - t.sum) ^ 2).sum :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      positivity
  rw [hexp] at h0
  rcases Nat.eq_zero_or_pos t.card with h | h
  · rw [Multiset.card_eq_zero.mp h]; simp
  · have hc : (0 : ℝ) < t.card := by exact_mod_cast h
    nlinarith

/-- Derivative of `t ↦ ∑_{z ∈ s} 1/(t - z)` away from `s`. -/
theorem hasDerivAt_multiset_sum_recip_sub (s : Multiset ℝ) {x : ℝ} (hx : x ∉ s) :
    HasDerivAt (fun t => (s.map fun z => 1 / (t - z)).sum)
      (-(s.map fun z => 1 / (x - z) ^ 2).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a s ih =>
    have ha : x - a ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ Multiset.mem_cons_self _ _)
    have hs : x ∉ s := fun h => hx (Multiset.mem_cons_of_mem h)
    have h1 : HasDerivAt (fun t => 1 / (t - a)) (-(1 / (x - a) ^ 2)) x := by
      have := ((hasDerivAt_id x).sub_const a).inv ha
      convert this using 1
      · ext t; simp [one_div]
      · simp [neg_div, one_div]
    simp only [Multiset.map_cons, Multiset.sum_cons, neg_add]
    exact h1.add (ih hs)

/-- **Laguerre's inequality** for a real polynomial with only real zeros, at a point where it
does not vanish: `(m - 1) g'² - m g g'' ≥ 0` with `m = deg g`. -/
theorem laguerre_inequality {g : ℝ[X]} (hs : g.Splits) {x : ℝ} (hx : g.eval x ≠ 0) :
    0 ≤ ((g.natDegree : ℝ) - 1) * (derivative g).eval x ^ 2 -
      g.natDegree * g.eval x * (derivative (derivative g)).eval x := by
  set s := g.roots
  set L : ℝ → ℝ := fun t => (s.map fun z => 1 / (t - z)).sum
  set P : ℝ → ℝ := fun t => (s.map fun z => 1 / (t - z) ^ 2).sum
  have hxs : x ∉ s := fun h => hx ((mem_roots'.mp h).2)
  have h1 : (derivative g).eval x = g.eval x * L x := hs.eval_derivative_eq_eval_mul_sum hx
  -- second derivative
  have hev : ∀ᶠ t in 𝓝 x, (derivative g).eval t = g.eval t * L t := by
    filter_upwards [g.continuous.continuousAt.eventually_ne hx] with t ht
    exact hs.eval_derivative_eq_eval_mul_sum ht
  have hd1 : HasDerivAt (fun t => g.eval t * L t)
      ((derivative g).eval x * L x + g.eval x * (-P x)) x :=
    (g.hasDerivAt x).mul (hasDerivAt_multiset_sum_recip_sub s hxs)
  have hd2 : HasDerivAt (fun t => (derivative g).eval t)
      ((derivative (derivative g)).eval x) x := (derivative g).hasDerivAt x
  have h2 : (derivative (derivative g)).eval x =
      (derivative g).eval x * L x + g.eval x * (-P x) :=
    hd2.unique (hd1.congr_of_eventuallyEq hev)
  have hm : (g.natDegree : ℝ) = (s.card : ℝ) := by rw [hs.natDegree_eq_card_roots]
  have hCS : L x ^ 2 ≤ s.card * P x := by
    have := multiset_sq_sum_le_card_mul_sum_sq (s.map fun z => 1 / (x - z))
    simpa [L, P, Multiset.map_map, Function.comp_def, div_pow] using this
  rw [h2, h1, hm]
  have : ((s.card : ℝ) - 1) * (g.eval x * L x) ^ 2 -
      s.card * g.eval x * (g.eval x * L x * L x + g.eval x * -P x) =
        g.eval x ^ 2 * (s.card * P x - L x ^ 2) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- The real Laguerre polynomial satisfies Laguerre's differential equation. -/
theorem laguerreRealPolynomial_ode {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    x * (derivative (derivative (laguerreRealPolynomial α n))).eval x +
      (α + 1 - x) * (derivative (laguerreRealPolynomial α n)).eval x +
      n * (laguerreRealPolynomial α n).eval x = 0 := by
  set p := laguerreRealPolynomial α n
  set q := p.map (algebraMap ℝ ℂ)
  have hfun : laguerrePolynomialL (α : ℂ) n = fun z => q.eval z :=
    funext fun z => (eval_map_laguerreRealPolynomial α n z).symm
  have hd : deriv (fun z => q.eval z) = fun z => (derivative q).eval z :=
    funext fun z => Polynomial.deriv q
  have h := laguerrePolynomialL_differential_equation (α := (α : ℂ)) (by simpa using hα) n x
  rw [hfun, hd, Polynomial.deriv] at h
  simp only [q, derivative_map, eval_map_ofReal] at h
  exact_mod_cast h

/-- The quadratic inequality satisfied by every zero of `L_n^{(α)}`, from Laguerre's
inequality applied to `L_n^{(α)}(t)/(t - x)` and the differential equation. -/
theorem laguerrePolynomialL_zero_quadratic {α : ℝ} (hα : -1 < α) {n : ℕ} {x : ℝ}
    (hx : laguerrePolynomialL α n x = 0) :
    4 * ((n : ℝ) - 1) * ((x - α - 2) * (x - α - 1) + (1 - n) * x) -
      3 * ((n : ℝ) - 2) * (x - α - 1) ^ 2 ≤ 0 := by
  set p := laguerreRealPolynomial α n with hp
  have hpx : p.eval x = 0 := by
    have := eval_laguerreRealPolynomial α n x
    rw [hx] at this
    exact_mod_cast this
  have hODE := laguerreRealPolynomial_ode hα n
  -- the differentiated equation, as a polynomial identity
  have hQ : X * derivative (derivative p) + (C (α + 1) - X) * derivative p + C (n : ℝ) * p = 0 :=
    Polynomial.funext fun t => by
      simp only [eval_add, eval_mul, eval_X, eval_sub, eval_C, eval_zero]
      linear_combination hODE t
  have hQ' := congrArg (fun q => (derivative q).eval x) hQ
  simp only [derivative_add, derivative_mul, derivative_X, derivative_sub, derivative_C,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_neg, eval_zero, derivative_zero,
    zero_mul, one_mul, zero_sub] at hQ'
  have E1 := hODE x
  rw [hpx, mul_zero, add_zero] at E1
  -- the cofactor `g = p / (X - x)`
  set g := p /ₘ (X - C x) with hg
  have hpg : (X - C x) * g = p := mul_divByMonic_eq_iff_isRoot.mpr hpx
  have hp0 : p ≠ 0 := laguerreRealPolynomial_ne_zero hα n
  have hg0 : g ≠ 0 := fun h => hp0 (by rw [← hpg, h, mul_zero])
  have d1 : (derivative p).eval x = g.eval x := by
    rw [← hpg]; simp [derivative_mul]
  have d2 : (derivative (derivative p)).eval x = 2 * (derivative g).eval x := by
    rw [← hpg]; simp [derivative_mul]; ring
  have d3 : (derivative (derivative (derivative p))).eval x =
      3 * (derivative (derivative g)).eval x := by
    rw [← hpg]; simp [derivative_mul]; ring
  obtain ⟨hcard, hnodup⟩ := orthogonal_polynomials_roots (laguerre_isOrthogonalPolynomials hα) n
  have hroots : p.roots = x ::ₘ g.roots := by
    rw [← hpg, roots_mul (by rw [hpg]; exact hp0), roots_X_sub_C, Multiset.singleton_add]
  rw [hroots, Multiset.nodup_cons] at hnodup
  have hgx : g.eval x ≠ 0 := fun h => hnodup.1 ((mem_roots hg0).mpr h)
  have hdeg : p.natDegree = 1 + g.natDegree := by
    rw [← hpg, natDegree_mul (X_sub_C_ne_zero x) hg0, natDegree_X_sub_C]
  have hpdeg : p.natDegree = n := laguerreRealPolynomial_natDegree hα n
  have hgcard : g.roots.card = g.natDegree := by
    have : p.roots.card = n := hcard
    rw [hroots, Multiset.card_cons] at this
    omega
  have hm : (g.natDegree : ℝ) = n - 1 := by
    have : g.natDegree + 1 = n := by omega
    rw [← this]; push_cast; ring
  have hL := laguerre_inequality (splits_iff_card_roots.mpr hgcard) hgx
  rw [hm] at hL
  set G0 := g.eval x
  set G1 := (derivative g).eval x
  set G2 := (derivative (derivative g)).eval x
  rw [d1, d2] at E1
  rw [d1, d2, d3] at hQ'
  have hT : 12 * x ^ 2 * (((n : ℝ) - 1 - 1) * G1 ^ 2 - (n - 1) * G0 * G2) +
      (4 * ((n : ℝ) - 1) * ((x - α - 2) * (x - α - 1) + (1 - n) * x) -
        3 * ((n : ℝ) - 2) * (x - α - 1) ^ 2) * G0 ^ 2 = 0 := by
    linear_combination
      (G0 * (α * n + 2 * α - n * x + 5 * n - 2 * x - 2) + 3 * (2 * G1) * x * (n - 2)) * E1 +
        (-4 * ((n : ℝ) - 1) * x * G0) * hQ'
  have hpos : 0 < G0 ^ 2 := by positivity
  by_contra! hc
  have : 0 ≤ 12 * x ^ 2 * (((n : ℝ) - 1 - 1) * G1 ^ 2 - (n - 1) * G0 * G2) :=
    mul_nonneg (by positivity) hL
  nlinarith [mul_pos hc hpos]

/-- Both Laguerre zero bounds as a two-sided inequality. -/
theorem laguerrePolynomialL_zero_bounds {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : laguerrePolynomialL α n x = 0) :
    ((n : ℝ) - 1 - Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 ≤ (n + 2) * x ∧
      (n + 2) * x ≤ ((n : ℝ) - 1 + Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 := by
  have hq := laguerrePolynomialL_zero_quadratic hα hx
  set r := Real.sqrt (n ^ 2 + (n + 2) * (α + 1))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hα1 : (0 : ℝ) < α + 1 := by linarith
  have hr2 : r ^ 2 = n ^ 2 + (n + 2) * (α + 1) := Real.sq_sqrt (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : ((n + 2) * x + 1 - ((n - 1) ^ 2 + r ^ 2)) ^ 2 ≤ (2 * (n - 1) * r) ^ 2 := by
    have hid : ((n + 2) * x + 1 - ((n - 1) ^ 2 + r ^ 2)) ^ 2 - (2 * (n - 1) * r) ^ 2 =
        (n + 2) * (4 * ((n : ℝ) - 1) * ((x - α - 2) * (x - α - 1) + (1 - n) * x) -
          3 * ((n : ℝ) - 2) * (x - α - 1) ^ 2) := by
      have : (2 * ((n : ℝ) - 1) * r) ^ 2 = 4 * (n - 1) ^ 2 * r ^ 2 := by ring
      rw [this]
      have e : ((n : ℝ) + 2) * x + 1 - ((n - 1) ^ 2 + r ^ 2) =
          (n + 2) * x + 1 - ((n - 1) ^ 2 + (n ^ 2 + (n + 2) * (α + 1))) := by rw [hr2]
      rw [e, hr2]; ring
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hsq (by positivity)
  constructor <;> nlinarith

/-- Lower bound for the zeros of Laguerre polynomials, for `α > -1` and `n > 0` (DLMF 18.16.12):
`((n : ℝ) - 1 - Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 ≤ (n + 2) * x`. -/
@[dlmf 18.16.E12]
theorem laguerrePolynomialL_zero_lower_bound {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : laguerrePolynomialL α n x = 0) :
    ((n : ℝ) - 1 - Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 ≤ (n + 2) * x :=
  (laguerrePolynomialL_zero_bounds hα hn hx).1

/-- Upper bound for the zeros of Laguerre polynomials, for `α > -1` and `n > 0` (DLMF 18.16.13):
`((n : ℝ) - 1 + Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 ≥ (n + 2) * x`. -/
@[dlmf 18.16.E13]
theorem laguerrePolynomialL_zero_upper_bound {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : laguerrePolynomialL α n x = 0) :
    ((n : ℝ) - 1 + Real.sqrt (n ^ 2 + (n + 2) * (α + 1))) ^ 2 - 1 ≥ (n + 2) * x :=
  (laguerrePolynomialL_zero_bounds hα hn hx).2

/-- Discriminant expressed through a complete root list. The identities below
assume positive degree; this avoids conventions for the discriminant of a constant. -/
@[expose,
  dlmf 18.2.E20]
def rootDiscriminant {n : ℕ} (leading : ℝ) (x : Fin n → ℝ) : ℝ :=
  leading ^ (2 * (n : ℤ) - 2) * ∏ i : Fin n, ∏ j : Fin n,
    if i < j then (x i - x j) ^ 2 else 1

/-- `rootDiscriminant` unfolds to its defining formula. -/
theorem rootDiscriminant_def {n : ℕ} (leading : ℝ) (x : Fin n → ℝ) :
    rootDiscriminant leading x =
      leading ^ (2 * (n : ℤ) - 2) * ∏ i : Fin n, ∏ j : Fin n,
          if i < j then (x i - x j) ^ 2 else 1 := rfl

end DLMF.OrthogonalPolynomials
end
end
