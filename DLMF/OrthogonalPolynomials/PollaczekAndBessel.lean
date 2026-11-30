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
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Hahn.CharlierAndConnections
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.Confluent.KummerProperties
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Associated Pollaczek and Bessel polynomials

Limits of associated Meixner–Pollaczek polynomials (DLMF §18.30) and the Bessel polynomials
(DLMF §18.34): their Laguerre form, recurrence, differential equation and finite orthogonality.

## Main definitions

* `besselCoeff`: the coefficients of the Bessel polynomial in powers of `-x/2`.

## Main results

* `associatedPollaczek_limit_laguerrePolynomialL`, `associatedPollaczek_limit_hermite`: limits of
  associated Meixner–Pollaczek polynomials (DLMF 18.30.19–18.30.20).
* `besselPolynomial_eq_laguerrePolynomialL`, `besselPolynomial_recurrence`,
  `besselPolynomial_differential_equation`: Bessel polynomials as Laguerre polynomials, their
  recurrence and differential equation (DLMF 18.34.1, 18.34.4, 18.34.7).
* `reverseBesselPolynomial_eq`: the reverse Bessel polynomial is `xⁿ y_n(1/x)` (DLMF 18.34.2).
* `besselPolynomial_finite_orthogonality`: finite orthogonality of the Bessel polynomials.

## Implementation notes

Finite Bessel orthogonality expands into reciprocal Gamma moments and a finite Pochhammer
Vandermonde convolution.
-/

public section

open Complex Polynomial MeasureTheory Filter
open scoped Real Nat Topology
open DLMF.Hypergeometric
open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The map `(fun phi : ℝ => associatedMeixnerPollaczek ((lam + 1) / 2) phi c n (-x / (2 * sin
(phi : ℂ))))` tends to `(𝓝 (associatedLaguerre lam c n x))` along `(𝓝[>] 0)`. -/
@[dlmf 18.30.E19]
theorem associatedPollaczek_limit_laguerrePolynomialL (lam : ℂ) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (x : ℂ) :
    Tendsto (fun phi : ℝ =>
        associatedMeixnerPollaczek ((lam + 1) / 2) phi c n (-x / (2 * sin (phi : ℂ))))
      (𝓝[>] 0) (𝓝 (associatedLaguerre lam c n x)) := by
  have hcos : Tendsto (fun phi : ℝ => cos (phi : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun phi : ℝ => cos (phi : ℂ)) (𝓝 0) (𝓝 (cos ((0 : ℝ) : ℂ))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsin : ∀ᶠ phi : ℝ in 𝓝[>] 0, sin (phi : ℂ) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with phi hphi
    rw [← ofReal_sin]
    exact ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2).ne'
  have ht : ∀ n : ℕ, ((n : ℝ) + 1 + c : ℂ) + 1 ≠ 0 := fun n => by
    have : (0 : ℝ) < n + 1 + c + 1 := by positivity
    exact_mod_cast this.ne'
  refine tendsto_of_three_term
    (f := fun n (phi : ℝ) => associatedMeixnerPollaczek ((lam + 1) / 2) phi c n
      (-x / (2 * sin (phi : ℂ))))
    (g := fun n => associatedLaguerre lam c n x)
    (A := fun n (phi : ℝ) => -x / (((n + 1 + c : ℝ) : ℂ) + 1) +
      2 * (((n + 1 + c : ℝ) : ℂ) + (lam + 1) / 2) * cos (phi : ℂ) / (((n + 1 + c : ℝ) : ℂ) + 1))
    (B := fun n (_ : ℝ) => -((((n + 1 + c : ℝ) : ℂ) + 2 * ((lam + 1) / 2) - 1) /
      (((n + 1 + c : ℝ) : ℂ) + 1)))
    (A' := fun n => -x / (((n + 1 + c : ℝ) : ℂ) + 1) +
      2 * (((n + 1 + c : ℝ) : ℂ) + (lam + 1) / 2) * 1 / (((n + 1 + c : ℝ) : ℂ) + 1))
    (B' := fun n => -((((n + 1 + c : ℝ) : ℂ) + 2 * ((lam + 1) / 2) - 1) /
      (((n + 1 + c : ℝ) : ℂ) + 1))) ?_ ?_ ?_ ?_ ?_ ?_ n
  · simp [associatedMeixnerPollaczek, associatedLaguerre, associated]
  · have hc1 : (c : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < c + 1 := by positivity
      exact_mod_cast this.ne'
    have h := (tendsto_const_nhds (x := -x / ((c : ℂ) + 1))).add
      ((hcos.const_mul (2 * ((c : ℂ) + (lam + 1) / 2))).div_const ((c : ℂ) + 1))
    have hv : -x / ((c : ℂ) + 1) + 2 * ((c : ℂ) + (lam + 1) / 2) * 1 / ((c : ℂ) + 1) =
        associatedLaguerre lam c 1 x := by
      simp only [associatedLaguerre, associated]
      field_simp
      ring
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [hsin] with phi hphi
    simp only [associatedMeixnerPollaczek, associated]
    field_simp
  · intro n
    exact tendsto_const_nhds.add (((hcos.const_mul _).div_const _))
  · intro n; exact tendsto_const_nhds
  · intro n
    filter_upwards [hsin] with phi hphi
    simp only [associatedMeixnerPollaczek, associated]
    push_cast
    field_simp
    ring
  · intro n
    simp only [associatedLaguerre, associated]
    push_cast
    field_simp
    ring

/-- The map `(fun lam : ℝ => pochhammer (c + 1) n * (Real.sqrt lam : ℂ)⁻¹ ^ n *
associatedMeixnerPollaczek lam (Real.pi / 2) c n (x * Real.sqrt lam))` tends to `(𝓝
(associatedHermite c n x))` along `atTop`. -/
@[dlmf 18.30.E20]
theorem associatedPollaczek_limit_hermite {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (x : ℂ) :
    Tendsto (fun lam : ℝ => pochhammer (c + 1) n * (Real.sqrt lam : ℂ)⁻¹ ^ n *
      associatedMeixnerPollaczek lam (Real.pi / 2) c n (x * Real.sqrt lam)) atTop
      (𝓝 (associatedHermite c n x)) := by
  have hsc : sin ((Real.pi : ℂ) / 2) = 1 := Complex.sin_pi_div_two
  have hcc : cos ((Real.pi : ℂ) / 2) = 0 := Complex.cos_pi_div_two
  refine tendsto_of_three_term
      (f := fun n (lam : ℝ) => pochhammer (c + 1) n * (Real.sqrt lam : ℂ)⁻¹ ^ n *
      associatedMeixnerPollaczek lam (Real.pi / 2) c n (x * Real.sqrt lam))
    (g := fun n => associatedHermite c n x)
    (A := fun _ _ => 2 * x)
    (B := fun n (lam : ℝ) => -(((n : ℂ) + c + 1) * (2 + (n + c) / (lam : ℂ))))
    (A' := fun _ => 2 * x) (B' := fun n => -(((n : ℂ) + c + 1) * 2)) ?_ ?_ ?_ ?_ ?_ ?_ n
  · simp [associatedMeixnerPollaczek, associatedHermite, associated, pochhammer_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have hs : (Real.sqrt lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne'
    have hc1 : (c : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < c + 1 := by positivity
      exact_mod_cast this.ne'
    simp only [associatedMeixnerPollaczek, associatedHermite, associated, hsc, hcc, pochhammer_one]
    field_simp
    ring
  · intro n; exact tendsto_const_nhds
  · intro n
    simpa only [add_zero] using
      (((tendsto_const_div_ofReal_atTop ((n : ℂ) + c)).const_add 2).const_mul
        ((n : ℂ) + c + 1)).neg
  · intro n
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have hs : (Real.sqrt lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne'
    have hs2 : (lam : ℂ) = (Real.sqrt lam : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt hl.le]
    have ht : ((n + 1 + c : ℝ) : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < n + 1 + c + 1 := by positivity
      exact_mod_cast this.ne'
    simp only [associatedMeixnerPollaczek, associated, hsc, hcc, pochhammer_succ, inv_pow]
    rw [hs2]
    push_cast at ht ⊢
    field_simp
    ring
  · intro n
    simp only [associatedHermite, associated]
    push_cast
    ring

/-- `(a+1)_b = (a+b)!/a!` for natural `a`, in factorial form. -/
theorem pochhammer_nat_succ_mul_factorial (a b : ℕ) :
    (a ! : ℂ) * pochhammer ((a : ℂ) + 1) b = ((a + b) ! : ℂ) := by
  rw [pochhammer_nat_succ_eq_choose_mul_factorial]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have h' : ((a + b).choose a : ℂ) * a ! * b ! = (a + b)! := by exact_mod_cast h
  linear_combination h'

/-- The Bessel polynomial as a Laguerre polynomial with negative parameter, for `x ≠ 0` (DLMF
18.34.1): `besselPolynomial a n x = (n.factorial : ℂ) * (-x / 2) ^ n * laguerreExtended (1 - a -
2 * n) n (2 / x)`. -/
@[dlmf 18.34.E1]
theorem besselPolynomial_eq_laguerrePolynomialL (a : ℂ) (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    besselPolynomial a n x = (n.factorial : ℂ) * (-x / 2) ^ n *
        laguerreExtended (1 - a - 2 * n) n (2 / x) := by
  unfold besselPolynomial terminatingHypergeometric laguerreExtended
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
  have e : (1 - a - 2 * n + ((n - k : ℕ) : ℂ) + 1) = 1 - (n + a - 1) - k := by
    push_cast [Nat.cast_sub hkn]; ring
  rw [e, pochhammer_reflect]
  have p1 := pochhammer_neg_nat_mul_factorial hkn
  have f1 : ((n - k) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f2 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (-x / 2) ^ n * (-(2 / x)) ^ (n - k) = (-x / 2) ^ k := by
    rw [show n = k + (n - k) by omega, pow_add, show k + (n - k) - k = n - k by omega, mul_assoc,
      ← mul_pow]
    rw [show -x / 2 * -(2 / x) = 1 by field_simp, one_pow, mul_one]
  have q1 : pochhammer (-(n : ℂ)) k = (-1) ^ k * (n ! : ℂ) / (n - k) ! := by
    field_simp; linear_combination p1
  rw [q1]
  linear_combination (-(n ! : ℂ) *
      ((-1) ^ k * pochhammer (n + a - 1) k / ((k ! : ℂ) * (n - k) !))) * hpow

/-- The reverse Bessel polynomial is `xⁿ y_n(1/x)`, for `x ≠ 0` (DLMF 18.34.2):
`reverseBesselPolynomial n x = x ^ n * besselPolynomial 2 n x⁻¹`. -/
@[dlmf 18.34.E2]
theorem reverseBesselPolynomial_eq (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    reverseBesselPolynomial n x = x ^ n * besselPolynomial 2 n x⁻¹ := by
  unfold reverseBesselPolynomial besselPolynomial terminatingHypergeometric
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hp : x ^ n = x ^ (n - k) * x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [show (n : ℂ) + 2 - 1 = n + 1 by ring, hp]
  rw [show -x⁻¹ / 2 = (-1 / 2 : ℂ) * x⁻¹ by ring, mul_pow, inv_pow]
  field_simp

/-- Coefficients of the Bessel polynomial in powers of `-x/2`. -/
@[expose]
def besselCoeff (a : ℂ) (m k : ℕ) : ℂ :=
  pochhammer (-(m : ℂ)) k * pochhammer ((m : ℂ) + a - 1) k / k.factorial

/-- `besselCoeff` unfolds to its defining formula. -/
theorem besselCoeff_def (a : ℂ) (m k : ℕ) :
    besselCoeff a m k =
      pochhammer (-(m : ℂ)) k * pochhammer ((m : ℂ) + a - 1) k / k.factorial := rfl

/-- The termwise form of the Bessel polynomial recurrence. -/
theorem besselCoeff_rec (a : ℂ) (n j : ℕ) :
    2 * (n + a) * (2 * n + a) * besselCoeff a (n + 2) (j + 1) =
      -2 * ((2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a)) * besselCoeff a (n + 1) j +
        2 * (a - 2) * (2 * n + a + 1) * besselCoeff a (n + 1) (j + 1) +
        2 * (n + 1) * (2 * n + a + 2) * besselCoeff a n (j + 1) := by
  set X := pochhammer (-(n : ℂ) - 1) j with hX
  set Y := pochhammer ((n : ℂ) + a) j with hY
  have e1 : pochhammer (-((n + 2 : ℕ) : ℂ)) (j + 1) = (-(n : ℂ) - 2) * X := by
    rw [pochhammer_succ_left, hX]; push_cast; congr 1 <;> ring_nf
  have e2 : pochhammer (-((n + 1 : ℕ) : ℂ)) j = X := by rw [hX]; push_cast; congr 1; ring_nf
  have e3 : pochhammer (-((n + 1 : ℕ) : ℂ)) (j + 1) = X * (-(n : ℂ) - 1 + j) := by
    rw [pochhammer_succ, hX]; push_cast; congr 1 <;> ring_nf
  have e4 : ((n : ℂ) + 1) * pochhammer (-(n : ℂ)) (j + 1) =
      -(X * (-(n : ℂ) - 1 + j) * (-(n : ℂ) + j)) := by
    have h1 := pochhammer_succ_left (-(n : ℂ) - 1) (j + 1)
    have h2 := pochhammer_succ (-(n : ℂ) - 1) j
    have h3 := pochhammer_succ (-(n : ℂ) - 1) (j + 1)
    rw [show -(n : ℂ) - 1 + 1 = -(n : ℂ) by ring] at h1
    rw [← hX] at h2
    push_cast at h3
    linear_combination h1 - h3 - (-(n : ℂ) + j) * h2
  have f1 : ((n : ℂ) + a) * pochhammer (((n + 2 : ℕ) : ℂ) + a - 1) (j + 1) =
      Y * ((n : ℂ) + a + j) * ((n : ℂ) + a + (j + 1)) := by
    have h1 := pochhammer_succ_left ((n : ℂ) + a) (j + 1)
    have h2 := pochhammer_succ ((n : ℂ) + a) (j + 1)
    have h3 := pochhammer_succ ((n : ℂ) + a) j
    rw [← hY] at h3
    push_cast at h2 ⊢
    rw [show (n : ℂ) + 2 + a - 1 = (n : ℂ) + a + 1 by ring, ← h1, h2, h3]
  have f2 : pochhammer (((n + 1 : ℕ) : ℂ) + a - 1) j = Y := by rw [hY]; push_cast; congr 1; ring_nf
  have f3 : pochhammer (((n + 1 : ℕ) : ℂ) + a - 1) (j + 1) = Y * ((n : ℂ) + a + j) := by
    rw [pochhammer_succ, ← f2]; push_cast; ring_nf
  have f4 : pochhammer ((n : ℂ) + a - 1) (j + 1) = ((n : ℂ) + a - 1) * Y := by
    rw [pochhammer_succ_left, hY]; congr 1; ring_nf
  unfold besselCoeff
  rw [e1, e2, e3, f2, f3, f4, Nat.factorial_succ]
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  set P0 := pochhammer (-(n : ℂ)) (j + 1)
  set P1 := pochhammer (((n + 2 : ℕ) : ℂ) + a - 1) (j + 1)
  push_cast
  field_simp
  linear_combination ((2 * (n : ℂ) + a) * (-(n : ℂ) - 2) * X) * f1 -
    ((2 * (n : ℂ) + a + 2) * ((n : ℂ) + a - 1) * Y) * e4

/-- The Bessel polynomial as a sum over any sufficiently long range. -/
theorem besselPolynomial_eq_sum (a : ℂ) {m M : ℕ} (hM : m + 1 ≤ M) (x : ℂ) :
    besselPolynomial a m x = ∑ k ∈ Finset.range M, besselCoeff a m k * (-x / 2) ^ k := by
  unfold besselPolynomial terminatingHypergeometric besselCoeff
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  obtain ⟨d, rfl⟩ : ∃ d, M = m + 1 + d := ⟨M - (m + 1), by omega⟩
  conv_rhs => rw [Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range d) (fun k _ => by
    rw [pochhammer_neg_nat_eq_zero (by omega)]; simp), add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The constant coefficient. -/
theorem besselCoeff_zero (a : ℂ) (m : ℕ) : besselCoeff a m 0 = 1 := by
  simp [besselCoeff, pochhammer_zero]

/-- Coefficients beyond the degree vanish. -/
theorem besselCoeff_eq_zero (a : ℂ) {m k : ℕ} (hk : m < k) : besselCoeff a m k = 0 := by
  simp [besselCoeff, pochhammer_neg_nat_eq_zero hk]

/-- The three-term recurrence of the Bessel polynomials (DLMF 18.34.4): `2 * (n + a) * (2 * n + a) *
besselPolynomial a (n + 2) x = ((2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a) * x + 2 * (a -
2) * (2 * n + a + 1)) * besselPolynomial a (n + 1) x + 2 * (n + 1) * (2 * n + a + 2) *
besselPolynomial a n x`. -/
@[dlmf 18.34.E4]
theorem besselPolynomial_recurrence (a : ℂ) (n : ℕ) (x : ℂ) :
    2 * (n + a) * (2 * n + a) * besselPolynomial a (n + 2) x =
      ((2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a) * x +
        2 * (a - 2) * (2 * n + a + 1)) * besselPolynomial a (n + 1) x +
      2 * (n + 1) * (2 * n + a + 2) * besselPolynomial a n x := by
  set w := -x / 2 with hw
  have hx : x = -2 * w := by rw [hw]; ring
  rw [besselPolynomial_eq_sum a (show n + 2 + 1 ≤ n + 3 by omega),
    besselPolynomial_eq_sum a (show n + 1 + 1 ≤ n + 3 by omega),
    besselPolynomial_eq_sum a (show n + 1 ≤ n + 3 by omega)]
  -- `x` times the middle sum, shifted
  have hshift : x * ∑ k ∈ Finset.range (n + 3), besselCoeff a (n + 1) k * w ^ k =
      -2 * ∑ j ∈ Finset.range (n + 2), besselCoeff a (n + 1) j * w ^ (j + 1) := by
    rw [hx, Finset.sum_range_succ, besselCoeff_eq_zero a (by omega : n + 1 < n + 2), zero_mul,
      add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [show ((2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a) * x + 2 * (a - 2) * (2 * n + a + 1)) *
      ∑ k ∈ Finset.range (n + 3), besselCoeff a (n + 1) k * w ^ k =
      (2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a) *
        (x * ∑ k ∈ Finset.range (n + 3), besselCoeff a (n + 1) k * w ^ k) +
      2 * (a - 2) * (2 * n + a + 1) *
        ∑ k ∈ Finset.range (n + 3), besselCoeff a (n + 1) k * w ^ k by ring, hshift]
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2),
    Finset.sum_range_succ' _ (n + 2)]
  simp only [besselCoeff_zero, pow_zero, mul_one]
  have key : ∀ j ∈ Finset.range (n + 2),
      2 * (n + a) * (2 * n + a) * (besselCoeff a (n + 2) (j + 1) * w ^ (j + 1)) =
        (2 * n + a + 2) * (2 * n + a + 1) * (2 * n + a) *
          (-2 * (besselCoeff a (n + 1) j * w ^ (j + 1))) +
        2 * (a - 2) * (2 * n + a + 1) * (besselCoeff a (n + 1) (j + 1) * w ^ (j + 1)) +
        2 * (n + 1) * (2 * n + a + 2) * (besselCoeff a n (j + 1) * w ^ (j + 1)) := by
    intro j _
    have := besselCoeff_rec a n j
    linear_combination (w ^ (j + 1)) * this
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The differential equation of the Bessel polynomials (DLMF 18.34.7): `x ^ 2 * deriv (deriv
(besselPolynomial a n)) x + (a * x + 2) * deriv (besselPolynomial a n) x - n * (n + a - 1) *
besselPolynomial a n x = 0`. -/
@[dlmf 18.34.E7]
theorem besselPolynomial_differential_equation (a : ℂ) (n : ℕ) (x : ℂ) :
    x ^ 2 * deriv (deriv (besselPolynomial a n)) x + (a * x + 2) * deriv (besselPolynomial a n) x -
      n * (n + a - 1) * besselPolynomial a n x = 0 := by
  set c : ℕ → ℂ := fun k =>
    pochhammer (-(n : ℂ)) k * pochhammer (n + a - 1) k * (-1 / 2) ^ k / (k.factorial : ℂ)
  set p : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k
  have hp : besselPolynomial a n = fun x => p.eval x := by
    funext x
    unfold besselPolynomial terminatingHypergeometric
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -x / 2 = (-1 / 2) * x by ring, mul_pow]; ring
  have hcoeff : ∀ j, p.coeff j = c j := by
    intro j
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simp only [Finset.mem_range, not_lt] at h
      simp [c, pochhammer_neg_nat_eq_zero (by omega : n < j)]
  have hc : ∀ k, 2 * (k + 1) * c (k + 1) = -((k - n) * (k + n + a - 1)) * c k := by
    intro k
    simp only [c, pochhammer_succ, pow_succ, Nat.factorial_succ]
    have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring
  have hQ : X ^ 2 * derivative (derivative p) + (C a * X + 2) * derivative p -
      C ((n : ℂ) * (n + a - 1)) * p = 0 := by
    ext k
    have e2 : (2 : ℂ[X]) = C 2 := rfl
    rw [coeff_zero, e2, show (C a * X + C 2) * derivative p =
      C a * (X ^ 1 * derivative p) + C 2 * derivative p by ring]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
      hcoeff]
    rcases k with _ | _ | k
    · have := hc 0
      simp only [zero_add, Nat.reduceLeDiff, ↓reduceIte]
      push_cast at this ⊢
      linear_combination this
    · have := hc 1
      simp only [zero_add, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self]
      push_cast at this ⊢
      linear_combination this
    · have := hc (k + 2)
      simp only [show 2 ≤ k + 1 + 1 by omega, show 1 ≤ k + 1 + 1 by omega, ↓reduceIte,
        show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
      push_cast at this ⊢
      linear_combination this
  have hd : deriv (besselPolynomial a n) = fun x => (derivative p).eval x := by
    rw [hp]; funext x; exact Polynomial.deriv p
  rw [hd, hp]
  simp only [Polynomial.deriv]
  have := congrArg (eval x) hQ
  simpa [eval_add, eval_sub, eval_mul] using this

section FiniteBesselOrthogonality

open Set

set_option maxHeartbeats 1000000

/-- A reciprocal Gamma moment, with integrability, from the reciprocal substitution. -/
theorem reciprocal_gamma_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1 : ℂ) * exp (-2 / x)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1 : ℂ) * exp (-2 / x)) =
      (2 : ℂ) ^ (-(s : ℂ)) * Gamma (s : ℂ) := by
  let g : ℝ → ℝ := fun u => u ^ (s - 1) * Real.exp (-(2 * u))
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := 2)
        (by linarith) one_pos (by norm_num))
  have he (x : ℝ) (hx : 0 < x) :
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) * g (x ^ (-1 : ℝ)) =
        x ^ (-s - 1) * Real.exp (-2 / x) := by
    dsimp only [g]
    rw [show (-1 : ℝ) - 1 = -2 by ring, abs_neg, abs_one, one_mul,
      Real.rpow_neg_one, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← mul_assoc, ← Real.rpow_add hx]
    congr 2 <;> ring
  -- Mathlib's reciprocal-power substitution transfers integrability as well as the integral.
  have hi := (integrableOn_Ioi_comp_rpow_iff g (p := (-1 : ℝ)) (by norm_num)).mpr hg
  simp only [smul_eq_mul] at hi
  have hi' := hi.congr_fun he measurableSet_Ioi
  have hreal : (∫ x : ℝ in Ioi 0, x ^ (-s - 1) * Real.exp (-2 / x)) =
      (2 : ℝ) ^ (-s) * Real.Gamma s := by
    have h := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [setIntegral_congr_fun measurableSet_Ioi he] at h
    rw [h, Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by norm_num)]
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
  have hc (x : ℝ) (hx : 0 < x) :
      (x : ℂ) ^ (-s - 1 : ℂ) * exp (-2 / x) =
        ((x ^ (-s - 1) * Real.exp (-2 / x) : ℝ) : ℂ) := by
    rw [show (-(s : ℂ) - 1) = ((-s - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le]
    push_cast
    rfl
  refine ⟨hi'.ofReal.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hc x hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_complex_ofReal, hreal,
    ofReal_mul, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Gamma_ofReal]
  norm_cast

/-- A monomial moment of the finite Bessel weight. -/
theorem bessel_weight_moment {a : ℝ} (j : ℕ) (ha : a + j < 1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ j *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ j *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
      (2 : ℂ) ^ (a + j - 1 : ℂ) * Gamma (1 - a - j : ℂ) := by
  have hs : 0 < 1 - a - j := by linarith
  have h := reciprocal_gamma_moment hs
  have he (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ j *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ) =
      (x : ℂ) ^ (-(1 - a - j : ℝ) - 1 : ℂ) * exp (-2 / x) := by
    rw [ofReal_mul]
    rw [show ((Real.rpow x (a - 2) : ℝ) : ℂ) = (x : ℂ) ^ ((a : ℂ) - 2) by
      convert ofReal_cpow hx.le (a - 2) using 1 ; push_cast ; rfl,
      ofReal_exp]
    push_cast
    rw [← cpow_natCast, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
    congr 2
    ring
  refine ⟨h.1.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (he x hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, h.2]
  push_cast
  congr 2 ; ring

/-- Binomial form of the finite Bessel polynomial. -/
theorem bessel_binomial_sum (a : ℂ) (n : ℕ) (x : ℂ) :
    besselPolynomial a n x = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * pochhammer (n + a - 1) k * (x / 2) ^ k := by
  unfold besselPolynomial terminatingHypergeometric
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  apply Finset.sum_congr rfl
  intro k _
  rw [pochhammer_neg_coe_nat, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [neg_div, neg_pow]
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  calc
    _ = ((-1 : ℂ) ^ k * (-1) ^ k) * (n.choose k : ℂ) * pochhammer (n + a - 1) k * (x / 2) ^ k := by
      field_simp
      simp only [one_pow, neg_pow (x / 2 : ℂ) k]
      ring
    _ = _ := by rw [hs]; ring

/-- Orthogonal moments of a Bessel polynomial; Vandermonde supplies the finite cancellation. -/
theorem bessel_monomial_moment {a : ℝ} (m j : ℕ) (ha : a + j + m < 1) :
    IntegrableOn (fun x : ℝ => besselPolynomial a m x * (x : ℂ) ^ j *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, besselPolynomial a m x * (x : ℂ) ^ j *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
      (2 : ℂ) ^ (a + j - 1 : ℂ) * Gamma (1 - a - j - m : ℂ) * pochhammer (-(j : ℂ)) m := by
  let W : ℝ → ℂ := fun x => (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)
  have hpos : 0 < 1 - a - j - m := by linarith
  have heq : (fun x : ℝ => besselPolynomial a m x * (x : ℂ) ^ j * W x) =
      fun x : ℝ => ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℂ) * pochhammer (m + (a : ℂ) - 1) k / 2 ^ k) *
            ((x : ℂ) ^ (j + k) * W x) := by
    funext x
    rw [bessel_binomial_sum]
    simp only [Finset.sum_mul, div_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have hM (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :=
    bessel_weight_moment (a := a) (j + k) (by
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      push_cast
      have hkr : (k : ℝ) ≤ m := by exact_mod_cast hkm
      linarith)
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun x : ℝ => besselPolynomial a m x * (x : ℂ) ^ j * W x) (Ioi 0)
    rw [heq]
    exact integrable_finsetSum _ fun k hk => (hM k hk).1.const_mul _
  · change (∫ x : ℝ in Ioi 0, besselPolynomial a m x * (x : ℂ) ^ j * W x) = _
    rw [heq, integral_finsetSum _ fun k hk => (hM k hk).1.const_mul _]
    simp only [integral_const_mul]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        ((m.choose k : ℂ) * pochhammer (m + (a : ℂ) - 1) k / 2 ^ k) *
          (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (j + k) * W x) =
        ((2 : ℂ) ^ (a + j - 1 : ℂ) * Gamma (1 - a - j - m : ℂ)) *
          ((m.choose k : ℂ) * pochhammer (m + (a : ℂ) - 1) k *
              pochhammer (1 - a - j - m : ℂ) (m - k)) := by
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [(hM k hk).2]
      have hg : Gamma (1 - a - (j + k : ℕ) : ℂ) =
          pochhammer (1 - a - j - m : ℂ) (m - k) * Gamma (1 - a - j - m : ℂ) := by
        have hp : 0 < (1 - (a : ℂ) - j - m).re := by simpa using hpos
        have h := Complex.Gamma_add_nat_div_Gamma_eq (n := m - k) (1 - a - j - m : ℂ)
          (Complex.ne_neg_natCast_of_re_pos hp)
        have hΓ := Gamma_ne_zero_of_re_pos hp
        rw [div_eq_iff hΓ] at h
        convert h using 1 ; push_cast [Nat.cast_sub hkm] ; congr 1 ; ring
      have hp : (2 : ℂ) ^ (a + (j + k : ℕ) - 1 : ℂ) = (2 : ℂ) ^ (a + j - 1 : ℂ) * 2 ^ k := by
        rw [show (a : ℂ) + (j + k : ℕ) - 1 = ((a : ℂ) + j - 1) + k by push_cast; ring,
          cpow_add _ _ two_ne_zero, cpow_natCast]
      rw [hg, hp]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← pochhammer_add_eq_sum]
    rw [show (m : ℂ) + a - 1 + (1 - a - j - m) = -j by ring]

/-- Product moments reduce to the top monomial after finite orthogonality. -/
theorem bessel_product_integral_of_le {a : ℝ} (m n : ℕ) (hnm : n ≤ m) (ha : a + 2 * m < 1) :
    (∫ x : ℝ in Ioi 0, besselPolynomial a m x * besselPolynomial a n x *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
      if m = n then (2 : ℂ) ^ (a - 1 : ℂ) * Gamma (1 - a - 2 * n : ℂ) *
        pochhammer (2 - a - 2 * n : ℂ) n * n ! else 0 := by
  let W : ℝ → ℂ := fun x => (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)
  have heq : (fun x : ℝ => besselPolynomial a m x * besselPolynomial a n x * W x) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * pochhammer (n + (a : ℂ) - 1) k / 2 ^ k) *
          (besselPolynomial a m x * (x : ℂ) ^ k * W x) := by
    funext x
    conv_lhs => arg 1; arg 2; rw [bessel_binomial_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, div_pow]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hM (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :=
    bessel_monomial_moment (a := a) m k (by
      have hkm : (k : ℝ) ≤ m := by
                                  exact_mod_cast (Nat.le_of_lt_succ
                                    (Finset.mem_range.mp hk)).trans hnm
      linarith)
  change (∫ x : ℝ in Ioi 0, besselPolynomial a m x * besselPolynomial a n x * W x) = _
  rw [heq, integral_finsetSum _ fun k hk => (hM k hk).1.const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl (g := fun k =>
    ((n.choose k : ℂ) * pochhammer (n + (a : ℂ) - 1) k / 2 ^ k) *
      ((2 : ℂ) ^ (a + k - 1 : ℂ) * Gamma (1 - a - k - m : ℂ) * pochhammer (-(k : ℂ)) m))
    (fun k hk => by rw [(hM k hk).2])]
  split_ifs with hmn
  · subst m
    rw [Finset.sum_eq_single n]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul]
      rw [pochhammer_neg_coe_nat, Nat.descFactorial_self]
      have hp : (2 : ℂ) ^ (a + n - 1 : ℂ) = (2 : ℂ) ^ (a - 1 : ℂ) * 2 ^ n := by
        rw [show (a : ℂ) + n - 1 = ((a : ℂ) - 1) + n by ring,
          cpow_add _ _ two_ne_zero, cpow_natCast]
      have hpoch : pochhammer (2 - a - 2 * n : ℂ) n = (-1 : ℂ) ^ n *
          pochhammer (n + (a : ℂ) - 1) n := by
        convert pochhammer_reflect ((n : ℂ) + a - 1) n using 1 ; congr 1 ; ring
      rw [hp, hpoch]
      field_simp
      ; ring
    · intro k hk hkn
      have hlt : k < n := by have := Finset.mem_range.mp hk; omega
      rw [pochhammer_neg_nat_eq_zero hlt]
      simp
    · simp
  · apply Finset.sum_eq_zero
    intro k hk
    have hlt : k < m := by have := Finset.mem_range.mp hk; omega
    rw [pochhammer_neg_nat_eq_zero hlt]
    simp

/-- The Pochhammer cancellation in the finite Bessel squared norm. -/
theorem bessel_norm_pochhammer (s : ℂ) (n : ℕ) :
    s * pochhammer (s + 1) n * pochhammer (s + n + 1) n = (s + 2 * n) * pochhammer s (2 * n) := by
  calc
    _ = s * pochhammer (s + 1) (n + n) := by
      rw [pochhammer_add, show s + 1 + (n : ℂ) = s + n + 1 by ring]
      ring
    _ = _ := by
      rw [← two_mul n, ← pochhammer_succ_left, pochhammer_succ]
      push_cast
      ring

/-- Gamma form of the finite Bessel norm cancellation. -/
theorem bessel_norm_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Gamma (s : ℂ) * pochhammer (s + 1 : ℂ) n / Gamma (s + 2 * n : ℂ) =
      (s + 2 * n : ℂ) / ((s : ℂ) * pochhammer (s + n + 1 : ℂ) n) := by
  have hp : 0 < (s : ℂ).re := by simpa using hs
  have hG := Gamma_ne_zero_of_re_pos hp
  have hP : pochhammer (s : ℂ) (2 * n) ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hp) _
  have hQ : pochhammer (s + n + 1 : ℂ) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; positivity)) _
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hg : Gamma (s + 2 * n : ℂ) = pochhammer (s : ℂ) (2 * n) * Gamma (s : ℂ) := by
    have h := Gamma_add_nat_div_Gamma_eq (n := 2 * n) (s : ℂ) (Complex.ne_neg_natCast_of_re_pos hp)
    rw [div_eq_iff hG] at h
    push_cast at h
    exact h
  rw [hg]
  field_simp
  simpa only [mul_comm] using bessel_norm_pochhammer (s : ℂ) n

/-- Finite orthogonality of the Bessel polynomials on `(0, ∞)` with the weight `x^{a-2} e^{-2/x}`,
for `a < 1 - 2 max(m, n)` (DLMF §18.34, after (18.34.5)): `(2 : ℂ) ^ (1 - (a : ℂ)) / Gamma (1 -
(a : ℂ)) * (∫ x : ℝ in Set.Ioi 0, besselPolynomial a m x * besselPolynomial a n x * (Real.rpow x
(a - 2) * Real.exp (-2 / x) : ℝ)) = if m = n then (1 - a) / (1 - a - 2 * (n : ℂ)) * n.factorial
/ pochhammer (2 - a - n) n else 0`. -/
@[dlmf 18.34.E5_5]
theorem besselPolynomial_finite_orthogonality {a : ℝ} (m n : ℕ) (ha : a < 1 - 2 * max m n) :
    (2 : ℂ) ^ (1 - (a : ℂ)) / Gamma (1 - (a : ℂ)) *
      (∫ x : ℝ in Set.Ioi 0, besselPolynomial a m x * besselPolynomial a n x *
        (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
      if m = n then (1 - a) / (1 - a - 2 * (n : ℂ)) * n.factorial /
          pochhammer (2 - a - n) n else 0 := by
  have hm : a + 2 * m < 1 := by
    have hmax : (m : ℝ) ≤ max m n := by exact_mod_cast le_max_left m n
    linarith
  have hn : a + 2 * n < 1 := by
    have hmax : (n : ℝ) ≤ max m n := by exact_mod_cast le_max_right m n
    linarith
  have hi : (∫ x : ℝ in Ioi 0, besselPolynomial a m x * besselPolynomial a n x *
      (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
      if m = n then (2 : ℂ) ^ (a - 1 : ℂ) * Gamma (1 - a - 2 * n : ℂ) *
        pochhammer (2 - a - 2 * n : ℂ) n * n ! else 0 := by
    rcases le_total n m with hnm | hmn
    · exact bessel_product_integral_of_le m n hnm hm
    · have heq : (∫ x : ℝ in Ioi 0, besselPolynomial a m x * besselPolynomial a n x *
          (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ)) =
        ∫ x : ℝ in Ioi 0, besselPolynomial a n x * besselPolynomial a m x *
          (Real.rpow x (a - 2) * Real.exp (-2 / x) : ℝ) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by dsimp only; ring
      rw [heq, bessel_product_integral_of_le n m hmn hn]
      by_cases he : m = n
      · subst n; simp
      · simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]
  rw [hi]
  split_ifs with hmn
  · subst m
    have hs : 0 < 1 - a - 2 * n := by linarith
    have hpow : (2 : ℂ) ^ (1 - (a : ℂ)) * (2 : ℂ) ^ (a - 1 : ℂ) = 1 := by
      rw [← cpow_add _ _ two_ne_zero, sub_add_sub_cancel, sub_self, cpow_zero]
    have hratio := bessel_norm_gamma hs n
    push_cast at hratio
    have h0 : (1 - (a : ℂ) - 2 * n) + 1 = 2 - a - 2 * n := by ring
    have h1 : (1 - (a : ℂ) - 2 * n) + 2 * n = 1 - a := by ring
    have h2 : (1 - (a : ℂ) - 2 * n) + n + 1 = 2 - a - n := by ring
    rw [h0, h1, h2] at hratio
    calc
      _ = ((2 : ℂ) ^ (1 - (a : ℂ)) * (2 : ℂ) ^ (a - 1 : ℂ)) *
          (Gamma (1 - a - 2 * n : ℂ) * pochhammer (2 - a - 2 * n : ℂ) n / Gamma (1 - a : ℂ))
              * n ! := by ring
      _ = _ := by rw [hpow, one_mul, hratio]; simp only [div_eq_mul_inv, mul_inv]; ring
  · simp

end FiniteBesselOrthogonality

end DLMF.OrthogonalPolynomials

end

end
