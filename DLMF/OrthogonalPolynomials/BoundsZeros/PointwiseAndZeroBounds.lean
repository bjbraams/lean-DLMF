/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.BoundsZeros.HermiteBounds
public import Mathlib.Algebra.Polynomial.Splits
import DLMF.OrthogonalPolynomials.InequalityTools
import DLMF.OrthogonalPolynomials.ConnectionCoefficients
import DLMF.OrthogonalPolynomials.MonotoneWeights
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.SoninePolyaApplications
import DLMF.OrthogonalPolynomials.JacobiDarbouxAsymptotic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.OrthogonalPolynomials.Integrals.BesselAndLaguerreTransforms
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import DLMF.OrthogonalPolynomials.Series.JacobiParameterSeries
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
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
The Jacobi Turán proof uses Gasper’s logarithmic-derivative approach, expressing
the difference through a nonnegative sum over the Jacobi roots.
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

/-- The real Jacobi polynomial splits, with every root in the closed interval. -/
private theorem jacobiRealPolynomial_splits_and_roots {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) : (jacobiRealPolynomial α β n).Splits ∧
      ∀ r ∈ (jacobiRealPolynomial α β n).roots, |r| ≤ 1 := by
  classical
  let p := jacobiRealPolynomial α β n
  obtain ⟨r, hr, hmem, hzero⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
  let s : Finset ℝ := Finset.univ.image r
  have hscard : s.card = n := by
    simp only [s, Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
  have hroots : p.roots = s.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun z hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ofReal_eq_zero.mp ((eval_jacobiRealPolynomial hα β n (r i)).trans
        ((hzero (r i)).mpr ⟨i, rfl⟩)))
    (by rw [hscard, jacobiRealPolynomial_natDegree hα hβ])
    (jacobiRealPolynomial_ne_zero hα hβ n)
  have hps : p.Splits := splits_iff_card_roots.mpr (by
    rw [hroots, Finset.card_val, hscard, jacobiRealPolynomial_natDegree hα hβ])
  refine ⟨hps, ?_⟩
  intro x hx
  change x ∈ p.roots at hx
  rw [hroots] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ s from hx)
  exact abs_le.mpr ⟨(hmem i).1.le, (hmem i).2.le⟩

namespace JacobiTuran

/-- The real Jacobi polynomial normalized to take the value one at `1`. -/
private def normalizedJacobi (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((jacobiRealPolynomial α β n).eval 1)⁻¹ * jacobiRealPolynomial α β n

/-- The value used to normalize the real Jacobi polynomial is nonzero. -/
private theorem eval_one_ne_zero {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (jacobiRealPolynomial α β n).eval 1 ≠ 0 := by
  intro h
  have he := eval_jacobiRealPolynomial hα β n 1
  rw [h, ofReal_zero, ofReal_one] at he
  exact jacobiPolynomialP_one_ne_zero (show -1 < (α : ℂ).re by simpa using hα) n he.symm

/-- The real normalized evaluation equals the real part of the normalized complex value. -/
private theorem eval_normalizedJacobi {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (normalizedJacobi α β n).eval x =
      (jacobiPolynomialP α β n x / jacobiPolynomialP α β n 1).re := by
  have h₁ := eval_jacobiRealPolynomial hα β n 1
  rw [ofReal_one] at h₁
  rw [← h₁, ← eval_jacobiRealPolynomial hα β n x, ← ofReal_div, ofReal_re]
  simp only [normalizedJacobi, eval_C_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- Consecutive endpoint values of the real Jacobi polynomials. -/
private theorem eval_jacobi_succ_one {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * (jacobiRealPolynomial α β (n + 1)).eval 1 =
      (n + α + 1) * (jacobiRealPolynomial α β n).eval 1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [eval_jacobiRealPolynomial hα β (n + 1) 1, eval_jacobiRealPolynomial hα β n 1, ofReal_one,
    jacobiPolynomialP_one, jacobiPolynomialP_one, pochhammer_succ, Nat.factorial_succ]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
  ring

/-- The lowering differentiation identity on the real axis. -/
private theorem lowering_real {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (2 * (n + 1 : ℝ) + α + β) * (1 - x ^ 2) *
        (derivative (jacobiRealPolynomial α β (n + 1))).eval x =
      (n + 1 : ℝ) * (α - β - (2 * (n + 1 : ℝ) + α + β) * x) *
        (jacobiRealPolynomial α β (n + 1)).eval x +
      2 * (n + α + 1) * (n + β + 1) * (jacobiRealPolynomial α β n).eval x := by
  let p := jacobiRealPolynomial α β (n + 1)
  let q := p.map (algebraMap ℝ ℂ)
  have he : jacobiPolynomialP (α : ℂ) β (n + 1) = fun z => q.eval z :=
    funext fun z => (eval_map_jacobiRealPolynomial hα β (n + 1) z).symm
  have H := jacobi_lowering_derivative (α := (α : ℂ)) (β := (β : ℂ)) (by simpa using hα) n x
  rw [he, Polynomial.deriv, ← eval_jacobiRealPolynomial hα β n x] at H
  simp only [q, p, derivative_map, eval_map_ofReal] at H
  have hR : (2 * (n + 1 : ℂ) + α + β) = 2 * n + α + β + 2 := by ring
  rw [← hR] at H
  exact_mod_cast H

/-- The raising differentiation identity on the real axis. -/
private theorem raising_real {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (2 * n + α + β + 2) * (1 - x ^ 2) * (derivative (jacobiRealPolynomial α β n)).eval x =
      (n + α + β + 1) * (α - β + (2 * n + α + β + 2) * x) *
        (jacobiRealPolynomial α β n).eval x -
      2 * (n + 1 : ℝ) * (n + α + β + 1) * (jacobiRealPolynomial α β (n + 1)).eval x := by
  let p := jacobiRealPolynomial α β n
  let q := p.map (algebraMap ℝ ℂ)
  have he : jacobiPolynomialP (α : ℂ) β n = fun z => q.eval z :=
    funext fun z => (eval_map_jacobiRealPolynomial hα β n z).symm
  have H := jacobi_raising_derivative (α := (α : ℂ)) (β := (β : ℂ)) (by simpa using hα) n x
  rw [he, Polynomial.deriv, ← eval_jacobiRealPolynomial hα β (n + 1) x] at H
  simp only [q, p, derivative_map, eval_map_ofReal] at H
  exact_mod_cast H

/-- The normalized Jacobi polynomial splits, with every root in the closed interval. -/
private theorem normalizedJacobi_splits_and_roots {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (normalizedJacobi α β n).Splits ∧
      ∀ r ∈ (normalizedJacobi α β n).roots, |r| ≤ 1 := by
  have hunit := inv_ne_zero (eval_one_ne_zero hα β n)
  obtain ⟨hsplit, hroots⟩ := jacobiRealPolynomial_splits_and_roots hα hβ n
  exact ⟨(Polynomial.Splits.C _).mul hsplit, fun x hx =>
    hroots x (by simpa only [normalizedJacobi, roots_C_mul _ hunit] using hx)⟩

/-- The lowering identity after normalization at `1`. -/
private theorem lowering_normalized {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    let m : ℝ := n + 1
    let L := 2 * m + α + β
    2 * m * (m + β) * (normalizedJacobi α β n).eval x =
      L * (1 - x ^ 2) * (derivative (normalizedJacobi α β (n + 1))).eval x +
        m * (L * x + β - α) * (normalizedJacobi α β (n + 1)).eval x := by
  let P := jacobiRealPolynomial α β
  let d (k : ℕ) := (P k).eval 1
  have hd (k : ℕ) : d k ≠ 0 := eval_one_ne_zero hα β k
  have hn := eval_jacobi_succ_one hα β n
  have hdiv : ((n + 1 : ℝ) * (d n)⁻¹) = (n + α + 1) * (d (n + 1))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (div_eq_div_iff (hd n) (hd (n + 1))).mpr hn
  dsimp only
  simp only [normalizedJacobi, derivative_C_mul, eval_C_mul]
  -- Group each endpoint normalization with its degree factor before using the raw identity.
  change 2 * (n + 1 : ℝ) * (n + 1 + β) * ((d n)⁻¹ * (P n).eval x) = _
  calc
    _ = 2 * (n + 1 + β) * ((n + 1 : ℝ) * (d n)⁻¹) * (P n).eval x := by ring
    _ = _ := by
      rw [hdiv]
      linear_combination -(d (n + 1))⁻¹ * lowering_real hα β n x

/-- The raising identity after normalization at `1`. -/
private theorem raising_normalized {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    let L := 2 * (n : ℝ) + α + β
    2 * (n + α + 1) * (n + α + β + 1) * (normalizedJacobi α β (n + 1)).eval x =
      (n + α + β + 1) * (α - β + (L + 2) * x) * (normalizedJacobi α β n).eval x -
      (L + 2) * (1 - x ^ 2) * (derivative (normalizedJacobi α β n)).eval x := by
  let P := jacobiRealPolynomial α β
  let d (k : ℕ) := (P k).eval 1
  have hd (k : ℕ) : d k ≠ 0 := eval_one_ne_zero hα β k
  have hn := eval_jacobi_succ_one hα β n
  have hdiv : (n + α + 1) * (d (n + 1))⁻¹ = (n + 1 : ℝ) * (d n)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (div_eq_div_iff (hd (n + 1)) (hd n)).mpr hn.symm
  dsimp only
  simp only [normalizedJacobi, derivative_C_mul, eval_C_mul]
  -- Group each endpoint normalization with its degree factor before using the raw identity.
  change 2 * (n + α + 1) * (n + α + β + 1) * ((d (n + 1))⁻¹ * (P (n + 1)).eval x) = _
  calc
    _ = 2 * (n + α + β + 1) * ((n + α + 1) * (d (n + 1))⁻¹) * (P (n + 1)).eval x := by ring
    _ = _ := by
      rw [hdiv]
      linear_combination (d n)⁻¹ * raising_real hα β n x

/-- Endpoint normalization preserves the Jacobi differential equation. -/
private theorem normalizedJacobi_ode {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (derivative (derivative (normalizedJacobi α β n))).eval x +
      (β - α - (α + β + 2) * x) * (derivative (normalizedJacobi α β n)).eval x +
      n * (n + α + β + 1) * (normalizedJacobi α β n).eval x = 0 := by
  simp only [normalizedJacobi, derivative_C_mul, eval_C_mul]
  linear_combination ((jacobiRealPolynomial α β n).eval 1)⁻¹ * jacobiRealPolynomial_ode hα β n x

/-- Each reciprocal term in the Jacobi root sum is nonnegative on the orthogonality interval. -/
private theorem normalizedJacobi_root_sum_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {x K C : ℝ} (hx : |x| ≤ 1) (hC : |C| ≤ K)
    (hxs : x ∉ (normalizedJacobi α β n).roots) :
    0 ≤ ((normalizedJacobi α β n).roots.map (fun r =>
      K * (1 - x ^ 2) * (1 / (x - r) ^ 2) + (K * x + C) * (1 / (x - r)))).sum := by
  obtain ⟨-, hroot⟩ := normalizedJacobi_splits_and_roots hα hβ n
  apply Multiset.sum_nonneg
  intro term hterm
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hterm
  have hrx : x - r ≠ 0 := sub_ne_zero.mpr (fun h => hxs (h ▸ hr))
  have hR := abs_le.mp (hroot r hr)
  have hX := abs_le.mp hx
  have hC' := abs_le.mp hC
  have hplusX : 0 ≤ 1 + x := by linarith [hX.1]
  have hminusX : 0 ≤ 1 - x := by linarith [hX.2]
  have hplusR : 0 ≤ 1 + r := by linarith [hR.1]
  have hminusR : 0 ≤ 1 - r := by linarith [hR.2]
  have hplusC : 0 ≤ K + C := by linarith [hC'.1]
  have hminusC : 0 ≤ K - C := by linarith [hC'.2]
  have hnum : 0 ≤ K * (1 - x * r) + C * (x - r) := by
    calc
      _ = ((K + C) / 2) * ((1 + x) * (1 - r)) +
          ((K - C) / 2) * ((1 - x) * (1 + r)) := by ring
      _ ≥ 0 := by positivity
  convert div_nonneg hnum (sq_nonneg (x - r)) using 1
  field_simp [hrx]
  ring

/-- The Jacobi logarithmic derivative and its derivative express the weighted quadratic
form as a nonnegative sum over the roots. -/
private theorem normalizedJacobi_root_form_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {x K C : ℝ} (hx : |x| ≤ 1) (hC : |C| ≤ K) :
    let p := normalizedJacobi α β n
    0 ≤ K * (1 - x ^ 2) * ((derivative p).eval x ^ 2 - p.eval x *
      (derivative (derivative p)).eval x) + (K * x + C) * p.eval x * (derivative p).eval x := by
  let p := normalizedJacobi α β n
  let s := p.roots
  let rootLog (t : ℝ) := (s.map fun r => 1 / (t - r)).sum
  let rootSquare (t : ℝ) := (s.map fun r => 1 / (t - r) ^ 2).sum
  have hK : 0 ≤ K := (abs_nonneg C).trans hC
  have hσ : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.mp hx]
  change 0 ≤ K * (1 - x ^ 2) * ((derivative p).eval x ^ 2 - p.eval x *
    (derivative (derivative p)).eval x) + (K * x + C) * p.eval x * (derivative p).eval x
  by_cases hzero : p.eval x = 0
  · simp only [hzero, zero_mul, sub_zero, mul_zero, add_zero]
    positivity
  obtain ⟨hsplit, -⟩ := normalizedJacobi_splits_and_roots hα hβ n
  have hxs : x ∉ s := fun hr => hzero ((mem_roots'.mp hr).2)
  have h₁ : (derivative p).eval x = p.eval x * rootLog x :=
    hsplit.eval_derivative_eq_eval_mul_sum hzero
  have he : (derivative p).eval =ᶠ[𝓝 x] fun t => p.eval t * rootLog t := by
    filter_upwards [p.continuous.continuousAt.eventually_ne hzero] with t ht
    exact hsplit.eval_derivative_eq_eval_mul_sum ht
  have hd := (p.hasDerivAt x).mul (hasDerivAt_multiset_sum_recip_sub s hxs)
  have h₂ : (derivative (derivative p)).eval x =
      (derivative p).eval x * rootLog x + p.eval x * (-rootSquare x) :=
    ((derivative p).hasDerivAt x).unique (hd.congr_of_eventuallyEq he)
  have hs : (derivative p).eval x ^ 2 - p.eval x * (derivative (derivative p)).eval x =
      p.eval x ^ 2 * rootSquare x := by
    rw [h₂, h₁]
    ring
  rw [hs, h₁]
  have hm : K * (1 - x ^ 2) * (p.eval x ^ 2 * rootSquare x) +
      (K * x + C) * p.eval x * (p.eval x * rootLog x) =
      p.eval x ^ 2 * (K * (1 - x ^ 2) * rootSquare x + (K * x + C) * rootLog x) := by ring
  rw [hm]
  refine mul_nonneg (sq_nonneg _) ?_
  dsimp only [rootSquare, rootLog]
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  exact normalizedJacobi_root_sum_nonneg hα hβ n hx hC hxs

/-- Eliminating the adjacent degrees and the second derivative in the Turán difference. -/
private theorem turan_expression {m α β x u v w du ddu : ℝ}
    (hleft : 2 * m * (m + β) * v = (2 * m + α + β) * (1 - x ^ 2) * du +
      m * ((2 * m + α + β) * x + β - α) * u)
    (hright : 2 * (m + α + 1) * (m + α + β + 1) * w =
      (m + α + β + 1) * (α - β + (2 * m + α + β + 2) * x) * u -
      (2 * m + α + β + 2) * (1 - x ^ 2) * du)
    (hode : (1 - x ^ 2) * ddu + (β - α - (α + β + 2) * x) * du +
      m * (m + α + β + 1) * u = 0) :
    let L := 2 * m + α + β
    let K := L * (L + 2)
    4 * m * (m + β) * (m + α + 1) * (m + α + β + 1) * (u ^ 2 - v * w) =
      (1 - x ^ 2) * (K * (1 - x ^ 2) * (du ^ 2 - u * ddu) +
        (K * x + (α - β) * (α + β)) * u * du) +
      (1 - x) * (2 * m * (β - α) * (m + α + β + 1)) * u ^ 2 := by
  let D := 4 * m * (m + β) * (m + α + 1) * (m + α + β + 1)
  dsimp only
  calc
    _ = D * u ^ 2 - (2 * m * (m + β) * v) * (2 * (m + α + 1) * (m + α + β + 1) * w) := by
      dsimp only [D]
      ring
    _ = _ := by
      rw [hleft, hright]
      dsimp only [D]
      linear_combination ((2 * m + α + β) * (2 * m + α + β + 2) * (1 - x ^ 2) * u) * hode

end JacobiTuran

open JacobiTuran in
/-- Turán's inequality for normalized Jacobi polynomials, for `-1 < α ≤ β` and `|x| ≤ 1` (DLMF
18.14.11): `(jacobiPolynomialP α β (n + 1) x / jacobiPolynomialP α β (n + 1) 1).re ^ 2 ≥
(jacobiPolynomialP α β n x / jacobiPolynomialP α β n 1).re * (jacobiPolynomialP α β (n + 2) x /
jacobiPolynomialP α β (n + 2) 1).re`. -/
@[dlmf 18.14.E11]
theorem jacobi_turan {α β x : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (hx : |x| ≤ 1) (n : ℕ) :
    (jacobiPolynomialP α β (n + 1) x / jacobiPolynomialP α β (n + 1) 1).re ^ 2 ≥
      (jacobiPolynomialP α β n x / jacobiPolynomialP α β n 1).re
          * (jacobiPolynomialP α β (n + 2) x / jacobiPolynomialP α β (n + 2) 1).re := by
  let m : ℝ := n + 1
  let L : ℝ := 2 * m + α + β
  let K := L * (L + 2)
  have hm : 1 ≤ m := by dsimp only [m]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hβ : -1 < β := hα.trans_le hαβ
  have hL : 0 < L := by dsimp only [L]; linarith
  have hdiff : |α - β| ≤ L := by rw [abs_of_nonpos (sub_nonpos.mpr hαβ)]; dsimp only [L]; linarith
  have hsum : |α + β| ≤ L + 2 := by
    apply abs_le.mpr
    dsimp only [L]
    constructor <;> linarith
  have hcoeff : |(α - β) * (α + β)| ≤ K := by
    rw [abs_mul]
    exact mul_le_mul hdiff hsum (abs_nonneg _) hL.le
  have hform := normalizedJacobi_root_form_nonneg hα hβ (n + 1) hx hcoeff
  dsimp only at hform
  have hLo := lowering_normalized hα β n x
  have hHi := raising_normalized hα β (n + 1) x
  have hO := normalizedJacobi_ode hα β (n + 1) x
  dsimp only at hLo hHi
  simp only [Nat.cast_add, Nat.cast_one] at hHi hO
  have hΔ := turan_expression (m := m) (α := α) (β := β) (x := x) (by exact hLo) hHi hO
  dsimp only at hΔ
  have hσ : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.mp hx]
  have h₁ : 0 ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  have hM : 0 < m + α + β + 1 := by linarith
  have hN : 0 ≤ 2 * m * (β - α) * (m + α + β + 1) := by positivity
  have hD : 0 < 4 * m * (m + β) * (m + α + 1) * (m + α + β + 1) := by
    have hb' : 0 < m + β := by linarith
    have ha' : 0 < m + α + 1 := by linarith
    positivity
  have hfinal := add_nonneg (mul_nonneg hσ hform) (mul_nonneg (mul_nonneg h₁ hN)
    (sq_nonneg ((normalizedJacobi α β (n + 1)).eval x)))
  rw [← hΔ] at hfinal
  have hnormalized : (normalizedJacobi α β n).eval x * (normalizedJacobi α β (n + 2)).eval x ≤
      (normalizedJacobi α β (n + 1)).eval x ^ 2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hfinal hD)
  simpa only [eval_normalizedJacobi hα] using hnormalized

/-- Turán's inequality for Laguerre polynomials, via the identity
`(n+2)Δₙ = (L_{n+1} - Lₙ)² + (n+α)Δ_{n-1}` for `Δₙ = L_{n+1}² - Lₙ L_{n+2}`.
This is stronger than DLMF, which assumes `0 ≤ x`; the inequality holds for all real `x`. -/
@[dlmf 18.14.E12 "stronger than DLMF: all real x"]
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

namespace JacobiWeights

open Set MeasureTheory
open scoped ComplexOrder

/-- The real Jacobi polynomial with first parameter zero takes value one at the right endpoint. -/
private theorem jacobiRealPolynomial_zero_first_eval_one (β : ℝ) (n : ℕ) :
    (jacobiRealPolynomial 0 β n).eval 1 = 1 := by
  have h := eval_jacobiRealPolynomial (by norm_num : (-1 : ℝ) < 0) β n 1
  rw [Complex.ofReal_one, jacobiPolynomialP_one, Complex.ofReal_zero, zero_add,
    DLMF.Hypergeometric.pochhammer_nat_one, div_self (by exact_mod_cast n.factorial_ne_zero)] at h
  exact_mod_cast h

/-- With first parameter zero the Jacobi polynomial is orthogonal to lower-degree polynomials. -/
private theorem integral_jacobi_zero_first_mul_of_degree_lt {β : ℝ} (hβ : -1 < β)
    (n : ℕ) {q : ℝ[X]} (hq : q.degree < (jacobiRealPolynomial 0 β n).degree) :
    ∫ y in (-1 : ℝ)..1, ((1 + y) / 2) ^ β * (jacobiRealPolynomial 0 β n).eval y * q.eval y = 0 := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  let p := jacobiRealPolynomial 0 β n
  have hdeg : q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree (jacobiRealPolynomial_ne_zero h0 hβ n),
      jacobiRealPolynomial_natDegree h0 hβ] at hq
    exact hq
  have ho := (jacobi_isOrthogonalPolynomials h0 hβ).integral_mul_eq_zero_of_degree_lt hdeg
  rw [jacobiMeasure_eq_weightMeasure, integral_weightMeasure measurableSet_Ioo
    (measurable_jacobiWeight _ _) (fun y hy => mul_nonneg
      (Real.rpow_nonneg (by have := hy.2; linarith) _)
      (Real.rpow_nonneg (by have := hy.1; linarith) _))] at ho
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  calc
    _ = ((2 : ℝ) ^ β)⁻¹ *
        (∫ y in Ioo (-1) 1, jacobiWeight 0 β y * (q.eval y * p.eval y)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have h : 0 ≤ 1 + y := by have := hy.1; linarith
      simp only [jacobiWeight, Real.rpow_zero, one_mul,
        Real.div_rpow h (by norm_num : (0 : ℝ) ≤ 2)]
      change _ / (2 : ℝ) ^ β * p.eval y * q.eval y = _
      ring
    _ = 0 := by rw [ho, mul_zero]

set_option maxHeartbeats 1500000 in
/-- For `β ≥ 0` and `|x| ≤ 1` the Jacobi polynomial with parameters `0, β` has norm at most one
after weighting by `((1+x)/2)^(β/2)`. -/
private theorem jacobi_zero_first_weighted_bound {β x : ℝ} (hβ : 0 ≤ β) (hx : |x| ≤ 1) (n : ℕ) :
    ((1 + x) / 2) ^ (β / 2) * ‖jacobiPolynomialP 0 β n x‖ ≤ 1 := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  have hβ1 : -1 < β := by linarith
  obtain rfl | hβpos := eq_or_lt_of_le hβ
  · have hh := jacobi_bound_at_one (α := 0) (β := 0) le_rfl h0 (by norm_num) hx n
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simpa [DLMF.Hypergeometric.pochhammer_nat_one, hn] using hh
  have hx' := abs_le.mp hx
  obtain rfl | hx1 := eq_or_lt_of_le hx'.1
  · have he : (1 + (-1 : ℝ)) / 2 = 0 := by norm_num
    rw [he, Real.zero_rpow (by linarith : β / 2 ≠ 0), zero_mul]
    norm_num
  let p := jacobiRealPolynomial 0 β n
  let w (y : ℝ) := ((1 + y) / 2) ^ β
  let w' (y : ℝ) := β / 2 * ((1 + y) / 2) ^ (β - 1)
  have hc : ContinuousOn w (Icc (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ => Or.inr hβ
  have hc' : ContinuousOn w' (Icc x 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun y hy => Or.inl ?_)
    exact ne_of_gt (by have := hy.1; linarith)
  have hw (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ w y :=
    Real.rpow_nonneg (by have := hy.1; linarith) _
  have hw' (y : ℝ) (hy : y ∈ Ioo x 1) : 0 ≤ w' y :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by have := hy.1; linarith) _)
  have hder (y : ℝ) (hy : y ∈ Ioo x 1) : HasDerivAt w (w' y) y := by
    have hu : HasDerivAt (fun z : ℝ => (1 + z) / 2) (1 / 2) y :=
      ((hasDerivAt_id' y).const_add 1).div_const 2
    have h := (Real.hasDerivAt_rpow_const (x := (1 + y) / 2) (p := β)
      (Or.inl (ne_of_gt (by have := hy.1; linarith)))).comp y hu
    rw [show w' y = β * ((1 + y) / 2) ^ (β - 1) * (1 / 2) by
      unfold w'
      ring]
    exact h
  have h := MonotoneWeights.weighted_sq_eval_le_at_right_of_orthogonal_of_split
    hx'.1 hx'.2 hc hc' hw hw' hder
    (jacobiRealPolynomial_ne_zero h0 hβ1 n) (jacobiRealPolynomial_splits_and_roots h0 hβ1 n).1
    (fun _ hq => integral_jacobi_zero_first_mul_of_degree_lt hβ1 n hq)
  have he : p.eval 1 = 1 := jacobiRealPolynomial_zero_first_eval_one β n
  have hwone : w 1 = 1 := by dsimp only [w]; norm_num
  rw [he, hwone, one_pow, one_mul] at h
  have hval : ((p.eval x : ℝ) : ℂ) = jacobiPolynomialP 0 (β : ℂ) n (x : ℂ) := by
    simpa only [Complex.ofReal_zero] using eval_jacobiRealPolynomial h0 β n x
  rw [← hval, Complex.norm_real, Real.norm_eq_abs]
  change ((1 + x) / 2) ^ (β / 2) * |p.eval x| ≤ 1
  have hb : 0 ≤ (1 + x) / 2 := by linarith
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, ← Real.rpow_mul_natCast hb (β / 2) 2, sq_abs]
  simpa only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), one_pow, w] using h

/-- A nonnegative real initial value gives a nonnegative complex rising factorial. -/
private theorem pochhammer_ofReal_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ pochhammer (a : ℂ) n := by
  induction n with
  | zero => rw [pochhammer_zero]; exact zero_le_one
  | succ n ih =>
    rw [pochhammer_succ]
    apply mul_nonneg ih
    exact_mod_cast (show 0 ≤ a + (n : ℝ) by positivity)

/-- A positive real initial value gives a positive complex rising factorial. -/
private theorem pochhammer_ofReal_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < pochhammer (a : ℂ) n := by
  obtain ⟨r, hr, h⟩ := exists_pochhammer_ofReal_eq ha n
  exact h ▸ (RCLike.ofReal_pos (K := ℂ)).mpr hr

/-- Division preserves nonnegativity in the real cone of the complex numbers. -/
private theorem div_nonneg_complex {a b : ℂ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (RCLike.inv_pos_of_pos hb).le

/-- Jacobi polynomials with `α, β ≥ 0` expand with nonnegative coefficients in the family with
parameters `0, β`. -/
private theorem exists_nonneg_jacobi_zero_first_connection {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (n : ℕ) : ∃ coeff : ℕ → ℂ, (∀ k, 0 ≤ coeff k) ∧ ∀ z : ℂ,
      jacobiPolynomialP α β n z =
        ∑ k ∈ Finset.range (n + 1), coeff k * jacobiPolynomialP 0 β k z := by
  have hα1 : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  have hαc : -1 < (α : ℂ).re := by simpa using hα1
  have h0c : -1 < (0 : ℂ).re := by norm_num
  let scale := pochhammer ((β : ℂ) + 1) n / pochhammer ((β : ℂ) + 2) n
  let coeff (k : ℕ) : ℂ :=
    pochhammer (α : ℂ) (n - k) *
      (if k = 0 then 1 else pochhammer ((β : ℂ) + 2) (k - 1) * ((β : ℂ) + 2 * k + 1)) *
      pochhammer ((β : ℂ) + α + n + 1) k /
      ((n - k).factorial * pochhammer ((β : ℂ) + 1) k * pochhammer ((β : ℂ) + n + 2) k)
  have hc (z : ℂ) : jacobiPolynomialP α β n z =
      scale * ∑ k ∈ Finset.range (n + 1), coeff k * jacobiPolynomialP 0 β k z := by
    simpa only [scale, coeff, Complex.ofReal_zero, zero_add, sub_zero,
      jacobiExtended_eq_jacobiPolynomialP hαc, jacobiExtended_eq_jacobiPolynomialP h0c] using
      jacobiExtended_equal_second_connection (by norm_num : (-1 : ℝ) < 0) hβ1 (α : ℂ) n z
  have hcoeff (k : ℕ) : 0 ≤ coeff k := by
    dsimp only [coeff]
    apply div_nonneg_complex
    · apply mul_nonneg (mul_nonneg (pochhammer_ofReal_nonneg hα _) _) _
      · split_ifs
        · exact zero_le_one
        · exact mul_nonneg (by simpa using (pochhammer_ofReal_pos (show 0 < β + 2 by linarith)
            (k - 1)).le) (by exact_mod_cast (show 0 ≤ β + 2 * (k : ℝ) + 1 by positivity))
      · have hk := (pochhammer_ofReal_pos (show 0 < β + α + (n : ℝ) + 1 by positivity) k).le
        push_cast at hk
        exact hk
    · refine mul_pos (mul_pos ?_ ?_) ?_
      · exact_mod_cast Nat.factorial_pos (n - k)
      · simpa using pochhammer_ofReal_pos (show 0 < β + 1 by positivity) k
      · have hk := pochhammer_ofReal_pos (show 0 < β + (n : ℝ) + 2 by positivity) k
        push_cast at hk
        exact hk
  have hscale : 0 ≤ scale := by
    apply div_nonneg_complex
    · have h := (pochhammer_ofReal_pos (show 0 < β + 1 by positivity) n).le
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using h
    · have h := pochhammer_ofReal_pos (show 0 < β + 2 by positivity) n
      simpa only [Complex.ofReal_add, Complex.ofReal_ofNat] using h
  refine ⟨fun k => scale * coeff k, fun k => mul_nonneg hscale (hcoeff k), fun z => ?_⟩
  rw [hc z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end JacobiWeights

open JacobiWeights in
open scoped ComplexOrder in
/-- Weighted bound for Jacobi polynomials on `[-1, 1]`, for `α, β ≥ 0` (DLMF §18.14, after
(18.14.3)): `((1 + x) / 2) ^ (β / 2) * ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re /
n.factorial`. -/
@[dlmf 18.14.E3_5]
theorem jacobi_weighted_bound {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : |x| ≤ 1) (n : ℕ) :
    ((1 + x) / 2) ^ (β / 2) * ‖jacobiPolynomialP α β n x‖ ≤ (pochhammer (α + 1) n).re /
        n.factorial := by
  obtain ⟨coeff, hcoeff, hc⟩ := exists_nonneg_jacobi_zero_first_connection hα hβ n
  have hsum : ‖∑ k ∈ Finset.range (n + 1), coeff k‖ =
      ∑ k ∈ Finset.range (n + 1), ‖coeff k‖ := by
    apply Complex.ofReal_injective
    rw [Complex.norm_of_nonneg' (Finset.sum_nonneg fun k _ => hcoeff k), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => (Complex.norm_of_nonneg' (hcoeff k)).symm
  have hPone (k : ℕ) : jacobiPolynomialP 0 (β : ℂ) k 1 = 1 := by
    rw [jacobiPolynomialP_one, zero_add, pochhammer_nat_one, div_self
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  have hone : ‖jacobiPolynomialP (α : ℂ) (β : ℂ) n 1‖ = ∑ k ∈ Finset.range (n + 1), ‖coeff k‖ := by
    rw [hc 1]
    simp only [hPone, mul_one, hsum]
  let w : ℝ := ((1 + x) / 2) ^ (β / 2)
  have hw : 0 ≤ w := Real.rpow_nonneg (by have := (abs_le.mp hx).1; linarith) _
  rw [hc (x : ℂ)]
  calc
    w * ‖∑ k ∈ Finset.range (n + 1), coeff k * jacobiPolynomialP 0 β k x‖ ≤
        w * ∑ k ∈ Finset.range (n + 1), ‖coeff k * jacobiPolynomialP 0 β k x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖coeff k‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, mul_left_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (jacobi_zero_first_weighted_bound hβ hx k) (norm_nonneg (coeff k))
    _ = ‖jacobiPolynomialP (α : ℂ) (β : ℂ) n 1‖ := hone.symm
    _ = _ := by
      have ha : (0 : ℝ) < α + 1 := by positivity
      obtain ⟨r, hr, h⟩ := exists_pochhammer_ofReal_eq ha n
      rw [Complex.ofReal_add, Complex.ofReal_one] at h
      rw [jacobiPolynomialP_one, h, norm_div, Complex.norm_real, Complex.ofReal_re,
        Real.norm_of_nonneg hr.le, Complex.norm_natCast]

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
