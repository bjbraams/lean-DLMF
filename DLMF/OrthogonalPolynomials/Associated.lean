/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Associated
public import DLMF.OrthogonalPolynomials.BinomialSeries
import DLMF.OrthogonalPolynomials.Explicit
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Hahn.CharlierAndConnections
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.Confluent.KummerProperties
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.OrthogonalPolynomials.PollaczekAndBessel
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Associated, Bessel, Pollaczek, Freud, and exceptional polynomials

Associated orthogonal polynomials (DLMF §18.30), Freud weights (§18.32), Bessel polynomials
(§18.34), Pollaczek polynomials (§18.35) and exceptional Laguerre and Hermite polynomials
(§18.36). The associated Pollaczek limits and the Bessel polynomial identities live in
`DLMF.OrthogonalPolynomials.PollaczekAndBessel`.

## Main definitions

The families themselves (`associated`, `besselPolynomial`, `pollaczek`, `freudWeight`,
`exceptionalLaguerre`, `exceptionalHermite`, `pollaczekAngularWeight`,
`morsePolynomialFunction`, …) are defined in the foundational file
`DLMF.OrthogonalPolynomials.Basic.Associated`.

## Main results

* `jacobi_limit_besselPolynomial`: the limit from Jacobi polynomials (DLMF 18.34.8).
* `morsePolynomialFunction_ode`, `morsePolynomialFunction_orthogonality`: the Morse functions.
* `pollaczek_finite_sum`, `pollaczek_orthogonality`, `pollaczek_generating_function`: explicit
  sum, orthogonality and generating function of the Pollaczek polynomials (DLMF 18.35.4,
  18.35.5, 18.35.7).
* `pollaczek_eq_ultrasphericalPolynomial`, `pollaczek_eq_meixnerPollaczek`,
  `pollaczek_eq_associatedMeixnerPollaczek`: special cases DLMF 18.35.8–18.35.10.
* `laguerrePolynomialL_negative_integer_parameter`: Laguerre polynomials with negative integer
  parameter (DLMF 18.36.2).
* `exceptionalLaguerre_differential_equation`: DLMF 18.36.7; the exceptional orthogonality
  relations 18.36.6 and 18.36.10 are in `DLMF.OrthogonalPolynomials.ExceptionalOrthogonality`.

## Implementation notes

Mathlib's reciprocal-power and exponential changes of variables
justify the integrals and transfer the Bessel norm to the Morse functions. Jacobi and
Gegenbauer statements retain regularity hypotheses because the project's hypergeometric
definitions do not implement continuation in singular parameters.
-/

public section

open Complex Polynomial MeasureTheory Filter
open scoped Real Nat Topology
open DLMF.Hypergeometric
open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The map `(fun α : ℝ => jacobiPolynomialP α (a - α - 2) n (1 + α * x) / jacobiPolynomialP α (a -
α - 2) n 1)` tends to `(𝓝 (besselPolynomial a n x))` along `atTop`. -/
@[dlmf 18.34.E8]
theorem jacobi_limit_besselPolynomial (a : ℂ) (n : ℕ) (x : ℂ) :
    Tendsto (fun α : ℝ => jacobiPolynomialP α (a - α - 2) n (1 + α * x) /
        jacobiPolynomialP α (a - α - 2) n 1)
        atTop
      (𝓝 (besselPolynomial a n x)) := by
  unfold besselPolynomial terminatingHypergeometric
  have hlim : Tendsto (fun α : ℝ => ∑ k ∈ Finset.range (n + 1),
      pochhammer (-(n : ℂ)) k * pochhammer (n + a - 1) k * (-x / 2) ^ k / k ! *
        (pochhammer (1 + (α : ℂ)) k / (α : ℂ) ^ k)⁻¹) atTop
      (𝓝 (∑ k ∈ Finset.range (n + 1),
        pochhammer (-(n : ℂ)) k * pochhammer (n + a - 1) k * (-x / 2) ^ k / k ! * 1⁻¹)) := by
    apply tendsto_finsetSum
    intro k _
    exact ((tendsto_pochhammer_add_div_pow 1 k).inv₀ one_ne_zero).const_mul _
  simp only [inv_one, mul_one] at hlim
  refine (hlim.congr' ?_).trans ?_
  · filter_upwards [eventually_gt_atTop 0] with α hα
    have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
    have hc : ∀ k : ℕ, (α : ℂ) + 1 ≠ -k := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
    have hp : pochhammer ((α : ℂ) + 1) n / n ! ≠ 0 :=
      div_ne_zero (pochhammer_ne_zero_of_not_neg_nat hc n)
          (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    have h0 : ₂F₁ (-(n : ℂ)) (n + α + (a - α - 2) + 1) (α + 1) (0 : ℂ) = 1 := by
      rw [ordinaryHypergeometric_eq_sum_neg_nat, Finset.sum_range_succ']
      simp [gaussHypergeometricCoeff, pochhammer_zero]
    unfold jacobiPolynomialP
    rw [show ((1 : ℂ) - 1) / 2 = 0 by ring, h0, mul_one, mul_div_cancel_left₀ _ hp,
      ordinaryHypergeometric_eq_sum_neg_nat]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpk : pochhammer ((α : ℂ) + 1) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc k
    unfold gaussHypergeometricCoeff
    rw [show (n : ℂ) + α + (a - α - 2) + 1 = n + a - 1 by ring,
      show (1 - (1 + (α : ℂ) * x)) / 2 = α * (-x / 2) by ring, mul_pow, add_comm (1 : ℂ)]
    field_simp
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
    rfl

/-- Reflection formula of the Pollaczek polynomials (DLMF §18.35, after (18.35.2)): `pollaczek lam a
b c n (-x) = (-1 : ℂ) ^ n * pollaczek lam a (-b) c n x`. -/
@[dlmf 18.35.E2_5]
theorem pollaczek_reflection (lam a b : ℂ) (c : ℝ) (n : ℕ) (x : ℂ) :
    pollaczek lam a b c n (-x) = (-1 : ℂ) ^ n * pollaczek lam a (-b) c n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pollaczek, associated]
  | one => simp [pollaczek, associated]; ring
  | more n ih0 ih1 =>
    change (2 * ((n + 1 + c : ℝ) + lam + a) / ((n + 1 + c : ℝ) + 1) * (-x) +
      2 * b / ((n + 1 + c : ℝ) + 1)) * pollaczek lam a b c (n + 1) (-x) -
      (((n + 1 + c : ℝ) + 2 * lam - 1) / ((n + 1 + c : ℝ) + 1)) * pollaczek lam a b c n (-x) = _
    rw [ih0, ih1]
    simp only [pollaczek, associated, pow_succ]
    ring

/-- Pollaczek polynomials at `cos θ` are the coefficients of
`G_{λ - iΦ}(e^{iθ}X) G_{λ + iΦ}(e^{-iθ}X)`, `Φ = (a cos θ + b)/sin θ`. -/
theorem pollaczek_eq_coeff_binomProductSeries (lam a b : ℂ) {θ : ℂ} (hθ : sin θ ≠ 0) (n : ℕ) :
    pollaczek lam a b 0 n (cos θ) = PowerSeries.coeff n (binomProductSeries
      (lam - I * ((a * cos θ + b) / sin θ)) (lam + I * ((a * cos θ + b) / sin θ))
      (exp (I * θ))) := by
  obtain ⟨hcos, hsin⟩ := exp_I_mul_add_recip θ
  set Φ := (a * cos θ + b) / sin θ with hΦ
  have hΦs : Φ * sin θ = a * cos θ + b := by rw [hΦ]; field_simp
  refine eq_coeff_binomProductSeries (f := fun n => pollaczek lam a b 0 n (cos θ))
    (Complex.exp_ne_zero _) (pollaczek_zero _ _ _ _) ?_ ?_ n
  · rw [pollaczek_one]
    linear_combination (-lam) * hcos + (I * Φ) * hsin + (2 * Φ * sin θ) * I_sq - 2 * hΦs
  · intro n
    rw [pollaczek_recurrence]
    set P := pollaczek lam a b 0 (n + 1) (cos θ)
    linear_combination (-(n + 1 + lam : ℂ) * P) * hcos + (I * Φ * P) * hsin +
      (2 * Φ * sin θ * P) * I_sq - (2 * P) * hΦs

/-- The explicit finite sum for the Pollaczek polynomials with `c = 0` at `x = cos θ`, for `sin θ ≠
0` (DLMF 18.35.4): `pollaczek lam a b 0 n (cos θ) = ∑ k ∈ Finset.range (n + 1), pochhammer (lam
+ I * (a * cos θ + b) / sin θ) k / k.factorial * (pochhammer (lam - I * (a * cos θ + b) / sin θ)
(n - k) / (n - k).factorial) * exp (I * ((n : ℂ) - 2 * k) * θ)`. -/
@[dlmf 18.35.E4]
theorem pollaczek_finite_sum (lam a b : ℂ) (n : ℕ) {θ : ℂ} (hθ : sin θ ≠ 0) :
    pollaczek lam a b 0 n (cos θ) = ∑ k ∈ Finset.range (n + 1),
      pochhammer (lam + I * (a * cos θ + b) / sin θ) k / k.factorial *
      (pochhammer (lam - I * (a * cos θ + b) / sin θ) (n - k) / (n - k).factorial) *
      exp (I * ((n : ℂ) - 2 * k) * θ) := by
  rw [pollaczek_eq_coeff_binomProductSeries lam a b hθ, coeff_binomProductSeries,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, ← Complex.exp_neg,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have he : (((n - k : ℕ) : ℂ) * (I * θ) + (k : ℂ) * -(I * θ)) = I * ((n : ℂ) - 2 * k) * θ := by
    push_cast [Nat.cast_sub hkn]; ring
  rw [he]
  have hd : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd' : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_div_assoc, mul_div_assoc]
  field_simp

/-- The series with terms `(fun n : ℕ => pollaczek lam a b 0 n (Real.cos θ) * z ^ n)` converges to
`((1 - z * exp (I * θ)) ^ (-lam + I * (a * Real.cos θ + b) / Real.sin θ) * (1 - z * exp (-I *
θ)) ^ (-lam - I * (a * Real.cos θ + b) / Real.sin θ))`. -/
@[dlmf 18.35.E7]
theorem pollaczek_generating_function (lam a b : ℂ) (θ : ℝ) (hθ : Real.sin θ ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => pollaczek lam a b 0 n (Real.cos θ) * z ^ n)
      ((1 - z * exp (I * θ)) ^ (-lam + I * (a * Real.cos θ + b) / Real.sin θ) *
       (1 - z * exp (-I * θ)) ^ (-lam - I * (a * Real.cos θ + b) / Real.sin θ)) := by
  have hθ' : sin (θ : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hθ
  set u := exp (I * θ) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖u * z‖ < 1 := by rwa [norm_mul, hu1, one_mul]
  have h2 : ‖u⁻¹ * z‖ < 1 := by rwa [norm_mul, norm_inv, hu1, inv_one, one_mul]
  have h := hasSum_coeff_binomProductSeries_mul_pow (lam - I * ((a * cos θ + b) / sin θ))
    (lam + I * ((a * cos θ + b) / sin θ)) h1 h2
  rw [show u⁻¹ = exp (-I * θ) by rw [hu, ← Complex.exp_neg]; ring_nf] at h
  push_cast
  convert h using 1
  · funext n
    rw [pollaczek_eq_coeff_binomProductSeries lam a b hθ']
  · rw [mul_comm z, mul_comm z]
    congr 2 <;> ring

/-- The Pollaczek polynomials with `a = b = c = 0` are the ultraspherical polynomials, for `-1 / 2 <
lam.re` (DLMF 18.35.8): `pollaczek lam 0 0 0 n x = ultrasphericalPolynomial lam n x`. -/
@[dlmf 18.35.E8]
theorem pollaczek_eq_ultrasphericalPolynomial {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) (x : ℂ) :
    pollaczek lam 0 0 0 n x = ultrasphericalPolynomial lam n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pollaczek, associated]
  | one => simp [pollaczek, associated, ultrasphericalPolynomial_one_eq hlam]
  | more n ih0 ih1 =>
    have hr := ultrasphericalPolynomial_recurrence hlam n x
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    simp only [pollaczek, associated] at ih0 ih1 ⊢
    rw [ih0, ih1]
    push_cast
    simp only [add_zero, mul_zero, zero_div]
    rw [show (n : ℂ) + 1 + 1 = n + 2 by ring]
    field_simp
    linear_combination -hr

/-- Meixner–Pollaczek polynomials as Pollaczek polynomials with `a = 0`, `b = x sin φ`, `c = 0` at
`cos φ`, for `0 < lam.re` (DLMF 18.35.9): `pollaczek lam 0 (x * sin phi) 0 n (cos phi) =
meixnerPollaczek lam phi n x`. -/
@[dlmf 18.35.E9]
theorem pollaczek_eq_meixnerPollaczek {lam : ℂ} (hlam : 0 < lam.re) (phi x : ℂ) (n : ℕ) :
    pollaczek lam 0 (x * sin phi) 0 n (cos phi) = meixnerPollaczek lam phi n x := by
  have hl : lam ≠ 0 := fun h => by simp [h] at hlam
  induction n using Nat.twoStepInduction with
  | zero => simp [pollaczek, associated, meixnerPollaczek, terminatingHypergeometric,
              pochhammer_zero]
  | one =>
    simp [pollaczek, associated, meixnerPollaczek_one hl]
    ring
  | more n ih0 ih1 =>
    have hr := meixnerPollaczek_recurrence hlam phi n x
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    simp only [pollaczek, associated] at ih0 ih1 ⊢
    rw [ih0, ih1]
    push_cast
    simp only [add_zero]
    rw [show (n : ℂ) + 1 + 1 = n + 2 by ring]
    field_simp
    linear_combination -hr

/-- Associated Meixner–Pollaczek polynomials as associated Pollaczek polynomials (DLMF 18.35.10):
`pollaczek lam 0 (x * sin phi) c n (cos phi) = associatedMeixnerPollaczek lam phi c n x`. -/
@[dlmf 18.35.E10]
theorem pollaczek_eq_associatedMeixnerPollaczek (lam phi x : ℂ) (c : ℝ) (n : ℕ) :
    pollaczek lam 0 (x * sin phi) c n (cos phi) = associatedMeixnerPollaczek lam phi c n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [pollaczek, associatedMeixnerPollaczek, associated]; ring
  | more n ih0 ih1 =>
    change (2 * ((n + 1 + c : ℝ) + lam + 0) / ((n + 1 + c : ℝ) + 1) * cos phi +
      2 * (x * sin phi) / ((n + 1 + c : ℝ) + 1)) *
          pollaczek lam 0 (x * sin phi) c (n + 1) (cos phi) -
      (((n + 1 + c : ℝ) + 2 * lam - 1) / ((n + 1 + c : ℝ) + 1)) *
          pollaczek lam 0 (x * sin phi) c n (cos phi) = _
    rw [ih0, ih1]
    simp only [associatedMeixnerPollaczek, associated]
    ring

/-- The Laguerre polynomial at a negative integer parameter `-k`, `k ≤ n`, in terms of
`L_{n-k}^{(k)}`, for `k ≤ n` (DLMF 18.36.2): `laguerreExtended (-(k : ℂ)) n x = (-1 : ℂ) ^ k *
(n - k).factorial / n.factorial * x ^ k * laguerrePolynomialL k (n - k) x`. -/
@[dlmf 18.36.E2]
theorem laguerrePolynomialL_negative_integer_parameter {n k : ℕ} (hk : k ≤ n) (x : ℂ) :
    laguerreExtended (-(k : ℂ)) n x = (-1 : ℂ) ^ k * (n - k).factorial / n.factorial * x ^ k
        * laguerrePolynomialL k (n - k) x := by
  have hα : ∀ j : ℕ, (k : ℂ) + 1 ≠ -(j : ℂ) := by
    intro j h
    have : ((k + 1 + j : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact absurd (by exact_mod_cast this : k + 1 + j = 0) (by omega)
  rw [laguerrePolynomialL_eq_sum hα]
  unfold laguerreExtended
  obtain ⟨N, rfl⟩ : ∃ N, n = k + N := ⟨n - k, by omega⟩
  rw [show k + N + 1 = k + (N + 1) by ring, Finset.sum_range_add, Nat.add_sub_cancel_left]
  have hzero : ∑ j ∈ Finset.range k, pochhammer (-(k : ℂ) + j + 1) (k + N - j) /
      ((j.factorial : ℂ) * (k + N - j).factorial) * (-x) ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk := Finset.mem_range.mp hj
    have : pochhammer (-(k : ℂ) + j + 1) (k + N - j) = 0 := by
      rw [pochhammer, ascPochhammer_eval_eq_zero_iff]
      refine ⟨k - 1 - j, by omega, ?_⟩
      push_cast [show 1 + j ≤ k by omega, Nat.sub_sub]
      ring
    simp [this]
  rw [hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have e1 : k + N - (k + m) = N - m := by omega
  have e2 : -(k : ℂ) + ((k + m : ℕ) : ℂ) + 1 = (m : ℂ) + 1 := by push_cast; ring
  have e3 : (k : ℂ) + 1 + (m : ℂ) = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [e1, e2, e3]
  have p1 := pochhammer_nat_succ_mul_factorial m (N - m)
  have p2 := pochhammer_nat_succ_mul_factorial (k + m) (N - m)
  rw [show m + (N - m) = N by omega] at p1
  rw [show k + m + (N - m) = k + N by omega] at p2
  have f1 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f2 : ((k + m) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f3 : ((N - m) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f4 : ((k + N) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have q1 : pochhammer ((m : ℂ) + 1) (N - m) = (N ! : ℂ) / m ! := by
    field_simp; linear_combination p1
  have q2 : pochhammer (((k + m : ℕ) : ℂ) + 1) (N - m) = ((k + N) ! : ℂ) / (k + m) ! := by
    field_simp; linear_combination p2
  rw [q1, q2, pow_add, show (-x) ^ k = (-1) ^ k * x ^ k by ring]
  field_simp

/-- The Laguerre polynomial `L_n^{(α)}` is analytic at every point. -/
theorem analyticAt_laguerrePolynomialL {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    AnalyticAt ℂ (laguerrePolynomialL α n) x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]; linarith)
  have he : laguerrePolynomialL α n = fun z => pochhammer (α + 1) n / (n.factorial : ℂ) *
      kummerM (-(n : ℂ)) (α + 1) z := rfl
  rw [he]
  exact analyticAt_const.mul ((hasFPowerSeriesOnBall_kummerM (a := -(n : ℂ)) hc).analyticAt_of_mem
    (by simp))

/-- `L'_{m+1} - L'_m + L_m = 0`. -/
theorem laguerrePolynomialL_deriv_succ_sub {α : ℂ} (hα : -1 < α.re) (m : ℕ) (x : ℂ) :
    deriv (laguerrePolynomialL α (m + 1)) x - deriv (laguerrePolynomialL α m) x +
        laguerrePolynomialL α m x = 0 := by
  rcases m with _ | j
  · have h0 : laguerrePolynomialL α 0 = fun _ => 1 := funext fun x => laguerrePolynomialL_zero α x
    rw [laguerrePolynomialL_derivative hα 0, h0, deriv_const, laguerrePolynomialL_zero]
    simp
  · have hα1 : -1 < (α + 1).re := by simp; linarith
    rw [laguerrePolynomialL_derivative hα (j + 1), laguerrePolynomialL_derivative hα j,
        laguerrePolynomialL_raise_parameter hα j]
    ring

/-- The differential equation of the exceptional Laguerre polynomials, for `k > 0` and `x + k ≠ 0`
(DLMF 18.36.7): `-x * deriv (deriv (exceptionalLaguerre k n)) x + (x - k) / (x + k) * ((x + k +
1) * deriv (exceptionalLaguerre k n) x - exceptionalLaguerre k n x) = n * exceptionalLaguerre k
n x`. -/
@[dlmf 18.36.E7]
theorem exceptionalLaguerre_differential_equation {k : ℝ} (hk : 0 < k) (n : ℕ) {x : ℂ}
    (hx : x + k ≠ 0) :
    -x * deriv (deriv (exceptionalLaguerre k n)) x + (x - k) / (x + k) *
      ((x + k + 1) * deriv (exceptionalLaguerre k n) x - exceptionalLaguerre k n x) =
      n * exceptionalLaguerre k n x := by
  have hα : -1 < (k : ℂ).re := by simp; linarith
  have hL : ∀ j y,
      HasDerivAt (laguerrePolynomialL (k : ℂ) j) (deriv (laguerrePolynomialL (k : ℂ) j) y)
          y := fun j y =>
    (analyticAt_laguerrePolynomialL hα j y).differentiableAt.hasDerivAt
  have hL' : ∀ j y,
      HasDerivAt (deriv (laguerrePolynomialL (k : ℂ) j))
          (deriv (deriv (laguerrePolynomialL (k : ℂ) j)) y) y :=
    fun j y => (analyticAt_laguerrePolynomialL hα j y).deriv.differentiableAt.hasDerivAt
  rcases n with _ | m
  · have he : exceptionalLaguerre k 0 = fun y : ℂ => -(y + (k : ℂ) + 1) := by
      funext y; simp [exceptionalLaguerre, laguerrePolynomialL_zero]
    have hd : deriv (exceptionalLaguerre k 0) = fun _ => -1 := by
      rw [he]; funext y
      simp [add_assoc]
    rw [hd, he, deriv_const]
    push_cast; ring
  · have he : exceptionalLaguerre k (m + 1) = fun y => -(y + k + 1)
      * laguerrePolynomialL (k : ℂ) (m + 1) y +
        laguerrePolynomialL (k : ℂ) m y := by
      funext y; simp [exceptionalLaguerre]
    have hd1 : ∀ y, HasDerivAt (exceptionalLaguerre k (m + 1))
        (-laguerrePolynomialL (k : ℂ) (m + 1) y - (y + k + 1) *
            deriv (laguerrePolynomialL (k : ℂ) (m + 1)) y +
          deriv (laguerrePolynomialL (k : ℂ) m) y) y := by
      intro y
      rw [he]
      have := ((((hasDerivAt_id y).add_const ((k : ℂ) + 1)).neg).mul (hL (m + 1) y)).add (hL m y)
      convert this using 1
      · funext z; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id]; ring
      · simp; ring
    have hd : deriv (exceptionalLaguerre k (m + 1)) = fun y =>
        -laguerrePolynomialL (k : ℂ) (m + 1) y - (y + k + 1) *
            deriv (laguerrePolynomialL (k : ℂ) (m + 1)) y +
          deriv (laguerrePolynomialL (k : ℂ) m) y := funext fun y => (hd1 y).deriv
    have hd2 : deriv (deriv (exceptionalLaguerre k (m + 1))) x =
        -2 * deriv (laguerrePolynomialL (k : ℂ) (m + 1)) x -
          (x + k + 1) * deriv (deriv (laguerrePolynomialL (k : ℂ) (m + 1))) x +
          deriv (deriv (laguerrePolynomialL (k : ℂ) m)) x := by
      rw [hd]
      have h2 : HasDerivAt (fun y => -laguerrePolynomialL (k : ℂ) (m + 1) y -
          (y + k + 1) * deriv (laguerrePolynomialL (k : ℂ) (m + 1)) y +
              deriv (laguerrePolynomialL (k : ℂ) m) y)
          (-2 * deriv (laguerrePolynomialL (k : ℂ) (m + 1)) x -
          (x + k + 1) * deriv (deriv (laguerrePolynomialL (k : ℂ) (m + 1))) x +
          deriv (deriv (laguerrePolynomialL (k : ℂ) m)) x) x := by
        have := (((hL (m + 1) x).neg.sub (((hasDerivAt_id x).add_const ((k : ℂ) + 1)).mul
          (hL' (m + 1) x))).add (hL' m x))
        convert this using 1
        · funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id]; ring
        · simp; ring
      exact h2.deriv
    rw [hd2, (hd1 x).deriv, he]
    have E1 := laguerrePolynomialL_differential_equation hα (m + 1) x
    have E2 := laguerrePolynomialL_differential_equation hα m x
    have R2 := laguerrePolynomialL_deriv_succ_sub hα m x
    field_simp
    push_cast at E1 E2 ⊢
    linear_combination (x + k) * (x + k + 1) * E1 - (x + k) * E2 - 2 * x * R2

/-- Orthogonality of the Pollaczek polynomials on `[-1, 1]` in the angular variable, for `λ > 0` and
`|b| ≤ a` (DLMF 18.35.5): `∫ θ : ℝ in (0 : ℝ)..Real.pi, pollaczek lam a b 0 m (Real.cos θ) *
pollaczek lam a b 0 n (Real.cos θ) * pollaczekAngularWeight lam a b θ = if m = n then Gamma (2 *
(lam : ℂ) + n) / (n.factorial * (lam + a + n)) else 0`. -/
@[dlmf 18.35.E5]
theorem pollaczek_orthogonality {lam a b : ℝ} (hlam : 0 < lam) (hab : |b| ≤ a) (m n : ℕ) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, pollaczek lam a b 0 m (Real.cos θ) *
      pollaczek lam a b 0 n (Real.cos θ) * pollaczekAngularWeight lam a b θ =
      if m = n then Gamma (2 * (lam : ℂ) + n) / (n.factorial * (lam + a + n)) else 0 := by
  sorry

/-- The Bessel polynomial is the evaluation of a polynomial. -/
theorem exists_besselPolynomial_eq_eval (a : ℂ) (n : ℕ) :
    ∃ p : ℂ[X], besselPolynomial a n = fun x => p.eval x := by
  refine ⟨∑ k ∈ Finset.range (n + 1), C (pochhammer (-(n : ℂ)) k * pochhammer (n + a - 1) k *
    (-1 / 2) ^ k / (k.factorial : ℂ)) * X ^ k, ?_⟩
  funext x
  unfold besselPolynomial terminatingHypergeometric
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -x / 2 = (-1 / 2) * x by ring, mul_pow]; ring

/-- The Schrödinger equation of the Morse potential satisfied by the Morse functions, for `λ > 0`
(DLMF §18.34, after (18.34.7)): `deriv (deriv (morsePolynomialFunction lam n)) x - (lam ^ 2 *
(Real.exp (-2 * x) - 2 * Real.exp (-x)) + (lam - (n + 1 / 2)) ^ 2 : ℝ) * morsePolynomialFunction
lam n x = 0`. -/
@[dlmf 18.34.E7_2]
theorem morsePolynomialFunction_ode {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    deriv (deriv (morsePolynomialFunction lam n)) x -
      (lam ^ 2 * (Real.exp (-2 * x) - 2 * Real.exp (-x)) + (lam - (n + 1 / 2)) ^ 2 : ℝ) *
        morsePolynomialFunction lam n x = 0 := by
  obtain ⟨p, hp⟩ := exists_besselPolynomial_eq_eval (2 - 2 * lam) n
  have hO := besselPolynomial_differential_equation (2 - 2 * lam) n
  set Y : ℂ → ℂ := besselPolynomial (2 - 2 * lam) n
  set Y' : ℂ → ℂ := fun w => (derivative p).eval w
  set Y'' : ℂ → ℂ := fun w => (derivative (derivative p)).eval w
  have hY : ∀ w, HasDerivAt Y (Y' w) w := fun w => by rw [hp]; exact p.hasDerivAt w
  have hY' : ∀ w, HasDerivAt Y' (Y'' w) w := fun w => (derivative p).hasDerivAt w
  have hdY : deriv Y = Y' := funext fun w => (hY w).deriv
  have hdY' : deriv Y' = Y'' := funext fun w => (hY' w).deriv
  rw [hdY, hdY'] at hO
  -- the real phase and the argument of the polynomial
  set H : ℝ → ℝ := fun t => -lam * Real.exp (-t) - (lam - 1 / 2) * t
  set H' : ℝ → ℝ := fun t => lam * Real.exp (-t) - (lam - 1 / 2)
  set U : ℝ → ℂ := fun t => ((lam⁻¹ * Real.exp t : ℝ) : ℂ)
  set K : ℂ := (((2 * lam) ^ (lam - 1 / 2) : ℝ) : ℂ) / n.factorial
  have hψ : morsePolynomialFunction lam n = fun t => K * Complex.exp (H t) * Y (U t) := by
    funext t
    unfold morsePolynomialFunction
    have hb : (2 * (lam : ℂ) * (Real.exp (-t) : ℂ)) ^ ((lam : ℂ) - 1 / 2) =
        (((2 * lam) ^ (lam - 1 / 2) : ℝ) : ℂ) * Complex.exp (((-(lam - 1 / 2) * t : ℝ)) : ℂ) := by
      rw [show 2 * (lam : ℂ) * (Real.exp (-t) : ℂ) = ((2 * lam * Real.exp (-t) : ℝ) : ℂ) by
          push_cast; ring,
        show (lam : ℂ) - 1 / 2 = ((lam - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        ← Complex.ofReal_exp]
      push_cast; ring_nf
    rw [hb]
    simp only [K, H, U, Y]
    push_cast
    rw [show -(lam : ℂ) * Complex.exp (-(t : ℂ)) - ((lam : ℂ) - 1 / 2) * t =
      -(lam : ℂ) * Complex.exp (-(t : ℂ)) + (-((lam : ℂ) - 1 / 2) * t) by ring, Complex.exp_add]
    ring
  -- derivatives of the pieces
  have hHr : ∀ t, HasDerivAt H (H' t) t := by
    intro t
    have h : HasDerivAt (fun y => -lam * Real.exp (-y) - (lam - 1 / 2) * y)
        (-lam * (Real.exp (-t) * -1) - (lam - 1 / 2) * 1) t :=
      ((hasDerivAt_neg t).exp.const_mul (-lam)).sub ((hasDerivAt_id' t).const_mul _)
    convert h using 1; simp only [H']; ring
  have hH'r : ∀ t, HasDerivAt H' (-lam * Real.exp (-t)) t := by
    intro t
    have h : HasDerivAt (fun y => lam * Real.exp (-y) - (lam - 1 / 2))
        (lam * (Real.exp (-t) * -1)) t :=
      ((hasDerivAt_neg t).exp.const_mul lam).sub_const _
    convert h using 1; ring
  have hUr : ∀ t, HasDerivAt U (U t) t := by
    intro t
    have h := ((Real.hasDerivAt_exp t).const_mul lam⁻¹).ofReal_comp
    simpa [U] using h
  have hE : ∀ t, HasDerivAt (fun t => Complex.exp (H t)) (Complex.exp (H t) * H' t) t :=
    fun t => (hHr t).ofReal_comp.cexp
  have hYU : ∀ t, HasDerivAt (fun t => Y (U t)) (Y' (U t) * U t) t :=
    fun t => (hY (U t)).comp t (hUr t)
  have hY'U : ∀ t, HasDerivAt (fun t => Y' (U t)) (Y'' (U t) * U t) t :=
    fun t => (hY' (U t)).comp t (hUr t)
  set ψ1 : ℝ → ℂ := fun t => K * Complex.exp (H t) * (H' t * Y (U t) + U t * Y' (U t))
  have hd1 : ∀ t, HasDerivAt (fun t => K * Complex.exp (H t) * Y (U t)) (ψ1 t) t := by
    intro t
    convert ((hE t).const_mul K).mul (hYU t) using 1
    simp only [ψ1]; ring
  have hd2 : ∀ t, HasDerivAt ψ1 (K * Complex.exp (H t) * (H' t * (H' t * Y (U t) + U t * Y' (U t))
      + ((-lam * Real.exp (-t) : ℝ) * Y (U t) + H' t * (Y' (U t) * U t) + U t * Y' (U t)
        + U t * (Y'' (U t) * U t)))) t := by
    intro t
    have h := ((hE t).const_mul K).mul ((((hH'r t).ofReal_comp).mul (hYU t)).add
      ((hUr t).mul (hY'U t)))
    convert h using 1
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have hψd : deriv (morsePolynomialFunction lam n) = ψ1 := by
    rw [hψ]; funext t; exact (hd1 t).deriv
  rw [hψd, (hd2 x).deriv, hψ]
  have hO' := hO (U x)
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hex : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  have he2 : Real.exp (-2 * x) = (Real.exp x)⁻¹ ^ 2 := by
    rw [show -2 * x = -x + -x by ring, Real.exp_add, Real.exp_neg]; ring
  simp only [H', U] at hO' ⊢
  rw [he2, Real.exp_neg]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_div] at hO' ⊢
  linear_combination (norm := (field_simp; ring)) (K * Complex.exp (H x)) * hO'

section MorseOrthogonality

open Set

set_option maxHeartbeats 1000000

/-- The product of two Morse functions is a pulled-back finite Bessel weight. -/
theorem morse_product_weight {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) (x : ℝ) :
    morsePolynomialFunction lam m x * morsePolynomialFunction lam n x =
      (2 : ℂ) ^ (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) *
      (Real.exp x / lam : ℝ) *
      (besselPolynomial (2 - 2 * lam : ℂ) m (Real.exp x / lam) *
        besselPolynomial (2 - 2 * lam : ℂ) n (Real.exp x / lam) *
        (Real.rpow (Real.exp x / lam) (-2 * lam) * Real.exp (-2 / (Real.exp x / lam)) : ℝ)) := by
  let u : ℝ := Real.exp x / lam
  have hu : 0 < u := div_pos (Real.exp_pos x) hlam
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hb : (2 * lam * Real.exp (-x) : ℝ) = 2 / u := by
    dsimp only [u]
    rw [Real.exp_neg]
    field_simp
  have he : exp (-lam * Real.exp (-x)) * exp (-lam * Real.exp (-x)) = exp (-2 / (u : ℂ)) := by
    rw [← exp_add]
    congr 1
    have hbc : (2 * lam * Real.exp (-x) : ℂ) = 2 / u := by exact_mod_cast hb
    linear_combination -hbc
  have hp : (2 / (u : ℂ)) ^ (lam - 1 / 2 : ℂ) * (2 / (u : ℂ)) ^ (lam - 1 / 2 : ℂ) =
      (2 : ℂ) ^ (2 * lam - 1 : ℂ) * (u : ℂ) * (u : ℂ) ^ (-2 * lam : ℂ) := by
    rw [← cpow_add _ _ (div_ne_zero two_ne_zero hu0),
      show (lam - 1 / 2 : ℂ) + (lam - 1 / 2 : ℂ) = 2 * lam - 1 by ring,
      show (2 / (u : ℂ)) ^ (2 * lam - 1 : ℂ) =
        (2 : ℂ) ^ (2 * lam - 1 : ℂ) / (u : ℂ) ^ (2 * lam - 1 : ℂ) by
          convert Complex.div_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu.le
              (2 * lam - 1 : ℂ) using 1]
    have hpow : (u : ℂ) * (u : ℂ) ^ (-2 * lam : ℂ) = (u : ℂ) ^ (-(2 * lam - 1 : ℂ)) := by
      conv_lhs => arg 1; rw [← cpow_one (u : ℂ)]
      rw [← cpow_add _ _ hu0]
      congr 1
      ring
    rw [mul_assoc, hpow, cpow_neg]
    ring
  have hbase : (2 * lam * Real.exp (-x) : ℂ) = 2 / (u : ℂ) := by exact_mod_cast hb
  have harg : (((lam⁻¹ : ℝ) : ℂ) * (Real.exp x : ℂ)) = (u : ℂ) := by dsimp only [u]; push_cast; ring
  unfold morsePolynomialFunction
  rw [hbase, harg]
  have hquot : (Real.exp x : ℂ) / (lam : ℂ) = (u : ℂ) := by
    dsimp only [u]
    rw [Complex.ofReal_div]
  rw [hquot]
  change _ = (2 : ℂ) ^ (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) * (u : ℂ) *
    (besselPolynomial (2 - 2 * lam : ℂ) m u * besselPolynomial (2 - 2 * lam : ℂ) n u *
      (Real.rpow u (-2 * lam) * Real.exp (-2 / u) : ℝ))
  rw [ofReal_mul]
  rw [show ((Real.rpow u (-2 * lam) : ℝ) : ℂ) = (u : ℂ) ^ (-2 * lam : ℂ) by
    convert Complex.ofReal_cpow hu.le (-2 * lam) using 1 ; push_cast ; rfl,
    ofReal_exp]
  push_cast
  push_cast at he
  calc
    _ = (exp (-(lam : ℂ) * exp (-(x : ℂ))) * exp (-(lam : ℂ) * exp (-(x : ℂ)))) *
        ((2 / (u : ℂ)) ^ (lam - 1 / 2 : ℂ) * (2 / (u : ℂ)) ^ (lam - 1 / 2 : ℂ)) *
        besselPolynomial (2 - 2 * lam : ℂ) m u * besselPolynomial (2 - 2 * lam : ℂ) n u /
        ((m ! : ℂ) * n !) := by ring
    _ = _ := by rw [he, hp]; ring

/-- Exponential substitution in the product of two Morse functions. -/
theorem morse_product_integral {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) :
    (∫ x : ℝ, morsePolynomialFunction lam m x * morsePolynomialFunction lam n x) =
      (2 : ℂ) ^ (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) *
      ∫ u : ℝ in Ioi 0, besselPolynomial (2 - 2 * lam : ℂ) m u *
        besselPolynomial (2 - 2 * lam : ℂ) n u *
        (Real.rpow u (-2 * lam) * Real.exp (-2 / u) : ℝ) := by
  let H : ℝ → ℂ := fun u => besselPolynomial (2 - 2 * lam : ℂ) m u *
    besselPolynomial (2 - 2 * lam : ℂ) n u *
    (Real.rpow u (-2 * lam) * Real.exp (-2 / u) : ℝ)
  have hscale : (∫ u : ℝ in Ioi 0, H (u / lam)) = (lam : ℂ) * ∫ u : ℝ in Ioi 0, H u := by
    have h := integral_comp_mul_left_Ioi H 0 (inv_pos.mpr hlam)
    simpa [div_eq_mul_inv, mul_comm, Complex.real_smul] using h
  have he : (∫ x : ℝ, (Real.exp x : ℂ) * H (Real.exp x / lam)) =
      (lam : ℂ) * ∫ u : ℝ in Ioi 0, H u := by
    -- Mathlib's exponential substitution transports the unnormalized Bessel weight.
    have h := integral_comp_exp (fun u : ℝ => H (u / lam))
    rw [hscale] at h
    simpa only [Complex.real_smul] using h
  have hf : (fun x : ℝ => morsePolynomialFunction lam m x * morsePolynomialFunction lam n x) =
      fun x : ℝ => ((2 : ℂ) ^ (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) / lam) *
        ((Real.exp x : ℂ) * H (Real.exp x / lam)) := by
    funext x
    rw [morse_product_weight hlam]
    dsimp only [H]
    push_cast
    ring
  rw [hf, integral_const_mul, he]
  have hlam0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  change _ = (2 : ℂ) ^ (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) * ∫ u : ℝ in Ioi 0, H u
  field_simp [hlam0]

/-- Orthogonality of the Morse functions on `ℝ`, for `m, n < λ - 1/2` (DLMF §18.34, after
(18.34.7)): `∫ x : ℝ, morsePolynomialFunction lam m x * morsePolynomialFunction lam n x = if m =
n then Gamma (2 * (lam : ℂ) - n) / ((2 * lam - 2 * n - 1) * n.factorial) else 0`. -/
@[dlmf 18.34.E7_3]
theorem morsePolynomialFunction_orthogonality {lam : ℝ} (m n : ℕ) (hm : (m : ℝ) < lam - 1 / 2)
    (hn : (n : ℝ) < lam - 1 / 2) :
    ∫ x : ℝ, morsePolynomialFunction lam m x * morsePolynomialFunction lam n x =
      if m = n then Gamma (2 * (lam : ℂ) - n) / ((2 * lam - 2 * n - 1) * n.factorial) else 0 := by
  have hlam : 0 < lam := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmax : ((max m n : ℕ) : ℝ) < lam - 1 / 2 := by simpa only [Nat.cast_max] using max_lt hm hn
  have ha : 2 - 2 * lam < 1 - 2 * (max m n : ℕ) := by linarith
  have hB := besselPolynomial_finite_orthogonality (a := 2 - 2 * lam) m n ha
  rw [morse_product_integral hlam]
  have hW : (fun u : ℝ => besselPolynomial (2 - 2 * lam : ℂ) m u *
      besselPolynomial (2 - 2 * lam : ℂ) n u *
      (Real.rpow u (-2 * lam) * Real.exp (-2 / u) : ℝ)) =
    fun u : ℝ => besselPolynomial ((2 - 2 * lam : ℝ) : ℂ) m u *
      besselPolynomial ((2 - 2 * lam : ℝ) : ℂ) n u *
      (Real.rpow u ((2 - 2 * lam) - 2) * Real.exp (-2 / u) : ℝ) := by
    funext u
    push_cast
    rw [show 2 - 2 * lam - 2 = -2 * lam by ring]
  rw [hW]
  have hG : Gamma (2 * lam - 1 : ℂ) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpow : (2 : ℂ) ^ (2 * lam - 1 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have he1 : (1 - ((2 - 2 * lam : ℝ) : ℂ)) = 2 * lam - 1 := by push_cast; ring
  rw [he1] at hB
  have hprod : (2 : ℂ) ^ (2 * lam - 1 : ℂ) /
      ((m ! : ℂ) * n !) *
      (∫ u : ℝ in Ioi 0, besselPolynomial ((2 - 2 * lam : ℝ) : ℂ) m u *
        besselPolynomial ((2 - 2 * lam : ℝ) : ℂ) n u *
        (Real.rpow u ((2 - 2 * lam) - 2) * Real.exp (-2 / u) : ℝ)) =
      Gamma (2 * lam - 1 : ℂ) / ((m ! : ℂ) * n !) *
        (if m = n then (1 - ((2 - 2 * lam : ℝ) : ℂ)) /
          (1 - ((2 - 2 * lam : ℝ) : ℂ) - 2 * n) * n ! /
          pochhammer (2 - ((2 - 2 * lam : ℝ) : ℂ) - n) n else 0) := by
    rw [he1, ← hB]
    field_simp
  rw [hprod]
  split_ifs with hmn
  · subst m
    have hs : 0 < 2 * lam - n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG2 : Gamma (2 * lam - n : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hs)
    have hP : pochhammer (2 * lam - n : ℂ) n ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simpa using hs)) n
    have hΓ : Gamma (2 * lam : ℂ) = pochhammer (2 * lam - n : ℂ) n * Gamma (2 * lam - n : ℂ) := by
      have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (2 * lam - n : ℂ)
        (Complex.ne_neg_natCast_of_re_pos (by simpa using hs))
      rw [div_eq_iff hG2] at h
      convert h using 1 ; congr 1 ; ring
    have hΓ1 : Gamma (2 * lam : ℂ) = (2 * lam - 1 : ℂ) * Gamma (2 * lam - 1 : ℂ) := by
      have h0 : (2 * lam - 1 : ℂ) ≠ 0 :=
          ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
      convert Gamma_add_one (2 * lam - 1 : ℂ) h0 using 1 ; congr 1 ; ring
    push_cast
    rw [show 1 - (2 - 2 * (lam : ℂ)) = 2 * lam - 1 by ring,
      show 2 - (2 - 2 * (lam : ℂ)) - n = 2 * lam - n by ring,
      show (2 * lam - 1 - 2 * n : ℂ) = 2 * lam - 2 * n - 1 by ring]
    have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGammaProduct : (2 * lam - 1 : ℂ) * Gamma (2 * lam - 1 : ℂ) =
        pochhammer (2 * lam - n : ℂ) n * Gamma (2 * lam - n : ℂ) := hΓ1.symm.trans hΓ
    calc
      _ = ((2 * lam - 1 : ℂ) * Gamma (2 * lam - 1 : ℂ)) /
          (pochhammer (2 * lam - n : ℂ) n * ((2 * lam - 2 * n - 1 : ℂ) * n !)) := by
        simp only [div_eq_mul_inv, mul_inv]
        field_simp [hf]

      _ = _ := by
        rw [hGammaProduct]
        exact mul_div_mul_left _ _ hP
  · simp

end MorseOrthogonality

end DLMF.OrthogonalPolynomials
