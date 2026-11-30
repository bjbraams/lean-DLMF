/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.LegendreAddition
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Explicit
import DLMF.Confluent.ProductsAddition
import DLMF.OrthogonalPolynomials.Mehler
import DLMF.OrthogonalPolynomials.ScalarSeries
import DLMF.OrthogonalPolynomials.Classical
import DLMFMathlib.Analysis.Complex.ScalarSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Connection formulas of classical polynomials

Connection formulas and monomial expansions (DLMF 18.18.16–18.18.20), the Legendre addition
theorem (DLMF 18.18.9), linearization of Hermite products (DLMF 18.18.23), Mehler's formula
(DLMF 18.18.28) and the Gegenbauer linearization coefficients.

## Main definitions

* `gegenbauerProductCoeff`: the Gegenbauer linearization coefficient in three gap indices.

## Main results

* `ultrasphericalPolynomial_connection`, `monomial_ultrasphericalPolynomial_expansion`: DLMF
  18.18.16 and 18.18.17.
* `laguerrePolynomialL_connection`, `monomial_laguerrePolynomialL_expansion`: DLMF 18.18.18 and
  18.18.19.
* `monomial_hermitePolynomialH_expansion`: DLMF 18.18.20.
* `legendre_addition`: DLMF 18.18.9.
* `hermitePolynomialH_linearization`: DLMF 18.18.23.
* `mehler_formula`: DLMF 18.18.28.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Bessel

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The expansion of `(2x)ⁿ` in ultraspherical polynomials, for `0 < lam.re` (DLMF 18.18.17): `(2 *
x) ^ n = n.factorial * ∑ k ∈ Finset.range (n / 2 + 1), (lam + n - 2 * k) / lam / (pochhammer
(lam + 1) (n - k) * k.factorial) * ultrasphericalPolynomial lam (n - 2 * k) x`. -/
@[dlmf 18.18.E17]
theorem monomial_ultrasphericalPolynomial_expansion {lam : ℂ} (hlam : 0 < lam.re) (n : ℕ) (x : ℂ) :
    (2 * x) ^ n = n.factorial * ∑ k ∈ Finset.range (n / 2 + 1),
      (lam + n - 2 * k) / lam / (pochhammer (lam + 1) (n - k) * k.factorial)
          * ultrasphericalPolynomial lam (n - 2 * k) x := by
  have hl : lam ≠ 0 := by intro he; simp [he] at hlam
  have hp (r : ℕ) : pochhammer lam r ≠ 0 := pochhammer_ne_zero_of_re_pos hlam r
  have hp1 (r : ℕ) : pochhammer (lam + 1) r ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp; linarith) r
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  let F : ℕ → ℕ → ℂ := fun k j =>
    (lam + n - 2 * k) / lam / (pochhammer (lam + 1) (n - k) * k.factorial) *
      ((-1 : ℂ) ^ j * pochhammer lam (n - 2 * k - j) /
        ((j.factorial : ℂ) * (n - 2 * k - 2 * j).factorial) * (2 * x) ^ (n - 2 * k - 2 * j))
  have hexpand : (∑ k ∈ Finset.range (n / 2 + 1),
      (lam + n - 2 * k) / lam / (pochhammer (lam + 1) (n - k) * k.factorial) *
        ultrasphericalPolynomial lam (n - 2 * k) x) =
      ∑ k ∈ Finset.range (n / 2 + 1), ∑ j ∈ Finset.range (n / 2 - k + 1), F k j := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [ultrasphericalPolynomial_finite_sum (by linarith : -1 / 2 < lam.re), Finset.mul_sum,
      show (n - 2 * k) / 2 = n / 2 - k by omega]
  have hterm {r k : ℕ} (hr : 2 * r ≤ n) (hk : k ≤ r) :
      F (r - k) k = (2 * x) ^ (n - 2 * r) / ((r.factorial : ℂ) * (n - 2 * r).factorial) *
        ((-1 : ℂ) ^ k * (r.choose k : ℂ) * ((lam + (n - 2 * r : ℕ)) + 2 * k) /
          pochhammer ((lam + (n - 2 * r : ℕ)) + k) (r + 1)) := by
    have hidx1 : n - (r - k) = n - r + k := by omega
    have hidx2 : n - 2 * (r - k) - k = n - 2 * r + k := by omega
    have hidx3 : n - 2 * (r - k) - 2 * k = n - 2 * r := by omega
    have hcast : lam + n - 2 * ((r - k : ℕ) : ℂ) = lam + ((n - 2 * r : ℕ) : ℂ) + 2 * k := by
      rw [Nat.cast_sub hk, Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hrel : pochhammer (lam + 1) (n - r + k) =
        pochhammer lam (n - 2 * r + k) * pochhammer (lam + (n - 2 * r : ℕ) + k) (r + 1) / lam := by
      rw [eq_div_iff hl]
      have he := pochhammer_add lam (n - 2 * r + k) (r + 1)
      rw [show n - 2 * r + k + (r + 1) = (n - r + k) + 1 by omega,
        pochhammer_succ_left] at he
      push_cast at he
      simp only [← add_assoc] at he
      linear_combination he
    have hpa : pochhammer (lam + (n - 2 * r : ℕ) + k) (r + 1) ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp only [add_re, natCast_re]; positivity) _
    dsimp only [F]
    rw [hidx1, hidx2, hidx3, hcast, hrel, Nat.cast_choose ℂ hk]
    field_simp [hl, hp, hpa, hf]
  have hs (r : ℕ) (hr : r ∈ Finset.range (n / 2 + 1)) :
      (∑ k ∈ Finset.range (r + 1), F k (r - k)) =
        if r = 0 then (2 * x) ^ n / n.factorial else 0 := by
    have hrn : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    have ha : 0 < (lam + (n - 2 * r : ℕ)).re := by
      simp only [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) (n - 2 * r)]
    conv_lhs => rw [← Finset.sum_range_reflect]
    have hh : (∑ k ∈ Finset.range (r + 1), F (r + 1 - 1 - k) (r - (r + 1 - 1 - k))) =
        (2 * x) ^ (n - 2 * r) / ((r.factorial : ℂ) * (n - 2 * r).factorial) *
          ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ k * (r.choose k : ℂ) *
            ((lam + (n - 2 * r : ℕ)) + 2 * k) /
                pochhammer ((lam + (n - 2 * r : ℕ)) + k) (r + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show r + 1 - 1 - k = r - k by omega, Nat.sub_sub_self hkr]
      exact hterm hrn hkr
    rw [hh, sum_choose_weighted_recip_pochhammer_eq ha]
    split_ifs with he
    · subst r; simp
    · simp
  rw [hexpand, sum_triangle_by_total_degree, Finset.sum_congr rfl hs,
    Finset.sum_eq_single 0]
  · simp only [ite_true]
    field_simp [hf]
  · intro r hr hr0
    simp [hr0]
  · simp

/-- The connection formula between ultraspherical polynomials of parameters `μ` and `λ`, for `0 <
lam.re` and `-1 / 2 < μ.re` (DLMF 18.18.16): `ultrasphericalPolynomial μ n x = ∑ k ∈
Finset.range (n / 2 + 1), (lam + n - 2 * k) / lam * pochhammer μ (n - k) / pochhammer (lam + 1)
(n - k) * (pochhammer (μ - lam) k / k.factorial) * ultrasphericalPolynomial lam (n - 2 * k) x`. -/
@[dlmf 18.18.E16]
theorem ultrasphericalPolynomial_connection {lam μ : ℂ} (hlam : 0 < lam.re)
    (hμ : -1 / 2 < μ.re) (n : ℕ)
    (x : ℂ) :
    ultrasphericalPolynomial μ n x = ∑ k ∈ Finset.range (n / 2 + 1),
      (lam + n - 2 * k) / lam * pochhammer μ (n - k) / pochhammer (lam + 1) (n - k) *
      (pochhammer (μ - lam) k / k.factorial) * ultrasphericalPolynomial lam (n - 2 * k) x := by
  have hl : lam ≠ 0 := by intro he; simp [he] at hlam
  have hp (r : ℕ) : pochhammer (lam + 1) r ≠ 0 := pochhammer_ne_zero_of_re_pos (by simp; linarith) r
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  let G : ℕ → ℕ → ℂ := fun j k =>
    ((-1 : ℂ) ^ j * pochhammer μ (n - j) / ((j.factorial : ℂ) * (n - 2 * j).factorial)) *
      ((n - 2 * j).factorial * ((lam + ((n - 2 * j : ℕ) : ℂ) - 2 * k) / lam /
        (pochhammer (lam + 1) (n - 2 * j - k) * k.factorial)) *
            ultrasphericalPolynomial lam (n - 2 * j - 2 * k) x)
  have he : ultrasphericalPolynomial μ n x = ∑ j ∈ Finset.range (n / 2 + 1),
      ∑ k ∈ Finset.range (n / 2 - j + 1), G j k := by
    rw [ultrasphericalPolynomial_finite_sum hμ]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [monomial_ultrasphericalPolynomial_expansion hlam, Finset.mul_sum, Finset.mul_sum,
      show (n - 2 * j) / 2 = n / 2 - j by omega]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [G]
    ring
  rw [he, sum_triangle_by_total_degree]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
  let C : ℂ := (lam + n - 2 * r) / lam * pochhammer μ (n - r) /
    pochhammer (lam + 1) (n - r) / r.factorial * ultrasphericalPolynomial lam (n - 2 * r) x
  have ht (j : ℕ) (hj : j ∈ Finset.range (r + 1)) : G j (r - j) = C *
      ((r.choose j : ℂ) * pochhammer (-lam - n + r) j * pochhammer (μ + (n - r : ℕ)) (r - j)) := by
    have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjn : j ≤ n - r := by omega
    have hden : pochhammer (lam + 1) (n - r) = pochhammer (lam + 1) (n - r - j) *
        ((-1 : ℂ) ^ j * pochhammer (-lam - n + r) j) := by
      have hh := pochhammer_add (lam + 1) (n - r - j) j
      rw [show n - r - j + j = n - r by omega] at hh
      have href := DLMF.Confluent.pochhammer_sub_nat_self (lam + 1 + (n - r : ℕ)) j
      rw [show lam + 1 + (n - r : ℕ) - j = lam + 1 + (n - r - j : ℕ) by
        rw [Nat.cast_sub hjn]; ring,
        show 1 - (lam + 1 + (n - r : ℕ)) = -lam - n + r by
                                                          rw [Nat.cast_sub (by omega : r ≤
                                                                                 n)]; ring] at href
      rw [href] at hh
      exact hh
    have hnum : pochhammer μ (n - j) = pochhammer μ (n - r) *
        pochhammer (μ + (n - r : ℕ)) (r - j) := by
      rw [← pochhammer_add]
      congr 1
      omega
    have hB : pochhammer (-lam - n + r) j ≠ 0 := by
      have hh := hp (n - r)
      rw [hden] at hh
      exact right_ne_zero_of_mul (right_ne_zero_of_mul hh)
    dsimp [G, C]
    rw [show n - 2 * j - (r - j) = n - r - j by omega,
      show n - 2 * j - 2 * (r - j) = n - 2 * r by omega,
      show (lam + ((n - 2 * j : ℕ) : ℂ) - 2 * ((r - j : ℕ) : ℂ)) = lam + n - 2 * r by
        rw [Nat.cast_sub (by omega : 2 * j ≤ n), Nat.cast_sub hjr, Nat.cast_mul,
            Nat.cast_ofNat]; ring,
      hnum, hden, Nat.cast_choose ℂ hjr]
    have hsgn : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    field_simp [hl, hp, hf, hB]
    rw [hsgn, one_mul]
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  have hv := pochhammer_add_eq_sum (-lam - n + r) (μ + (n - r : ℕ)) r
  rw [show -lam - n + r + (μ + (n - r : ℕ)) = μ - lam by
    rw [Nat.cast_sub (by omega : r ≤ n)]; ring] at hv
  rw [← hv]
  dsimp [C]
  ring

/-- The connection formula between Laguerre polynomials of parameters `β` and `α` (DLMF 18.18.18):
`laguerreExtended β n x = ∑ k ∈ Finset.range (n + 1), pochhammer (β - α) (n - k) / (n -
k).factorial * laguerreExtended α k x`. -/
@[dlmf 18.18.E18]
theorem laguerrePolynomialL_connection (α β : ℂ) (n : ℕ) (x : ℂ) :
    laguerreExtended β n x = ∑ k ∈ Finset.range (n + 1),
      pochhammer (β - α) (n - k) / (n - k).factorial * laguerreExtended α k x := by
  unfold laguerreExtended
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun j => Finset.Ico j (n + 1))
    (by intro k j; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simp at hj; omega
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = (n - j) + 1 by omega]
  have hv := pochhammer_add_eq_sum (α + j + 1) (β - α) (n - j)
  rw [show α + j + 1 + (β - α) = β + j + 1 by ring] at hv
  rw [hv, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ n - j := by simp at hm; omega
  rw [show n - (j + m) = n - j - m by omega, show j + m - j = m by omega,
    Nat.cast_choose ℂ hmN]
  have h1 : ((n - j - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The expansion of `xⁿ` in Laguerre polynomials, for `-1 < α.re` (DLMF 18.18.19): `x ^ n =
pochhammer (α + 1) n * ∑ k ∈ Finset.range (n + 1), pochhammer (-(n : ℂ)) k / pochhammer (α + 1)
k * laguerrePolynomialL α k x`. -/
@[dlmf 18.18.E19]
theorem monomial_laguerrePolynomialL_expansion {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    x ^ n = pochhammer (α + 1) n * ∑ k ∈ Finset.range (n + 1),
      pochhammer (-(n : ℂ)) k / pochhammer (α + 1) k * laguerrePolynomialL α k x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hpk : ∀ k, pochhammer (α + 1) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc
  simp_rw [laguerrePolynomialL_eq_sum hc, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun j => Finset.Ico j (n + 1))
    (by intro k j; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have hterm : ∀ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico j (n + 1),
      pochhammer (α + 1) n * (pochhammer (-(n : ℂ)) k / pochhammer (α + 1) k *
        (pochhammer (α + 1 + j) (k - j) / ((k - j).factorial * j.factorial : ℂ) * (-x) ^ j)) =
      pochhammer (α + 1) n * (-x) ^ j * pochhammer (-(n : ℂ)) j /
          (pochhammer (α + 1) j * j.factorial) *
        0 ^ (n - j) := by
    intro j hj
    have hjn : j ≤ n := by simp at hj; omega
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = (n - j) + 1 by omega]
    have hs := sum_pochhammer_neg_nat_div_factorial_mul_pow (n - j) 1
    rw [sub_self] at hs
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [show j + m - j = m by omega, pochhammer_add (α + 1) j m, pochhammer_add (-(n : ℂ)) j m,
      show -(n : ℂ) + j = -((n - j : ℕ) : ℂ) by push_cast [Nat.cast_sub hjn]; ring]
    have h1 := hpk j
    have h2 : pochhammer (α + 1 + j) m ≠ 0 := by
      have := hpk (j + m); rw [pochhammer_add] at this; exact right_ne_zero_of_mul this
    have h3 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single n]
  · rw [Nat.sub_self, pow_zero, mul_one, pochhammer_neg_coe_nat, Nat.descFactorial_self, neg_pow]
    have h4 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hpk n]
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]
  · intro j hj hjn
    have : 0 < n - j := by simp at hj; omega
    simp [zero_pow this.ne']
  · simp

/-- The expansion of `(2x)ⁿ` in Hermite polynomials (DLMF 18.18.20): `(2 * x) ^ n = ∑ k ∈
Finset.range (n / 2 + 1), pochhammer (-(n : ℂ)) (2 * k) / k.factorial * aeval x
(hermitePolynomialH (n - 2 * k))`. -/
@[dlmf 18.18.E20]
theorem monomial_hermitePolynomialH_expansion (n : ℕ) (x : ℂ) :
    (2 * x) ^ n = ∑ k ∈ Finset.range (n / 2 + 1),
      pochhammer (-(n : ℂ)) (2 * k) / k.factorial * aeval x (hermitePolynomialH (n - 2 * k)) := by
  have hc := Complex.powerSeries_coefficients_unique
    (c := fun j => (2 * x) ^ j / j !)
    (d := fun j => ∑ k ∈ Finset.range (j / 2 + 1),
      (1 : ℂ) ^ k / k ! * ((aeval x (hermitePolynomialH (j - 2 * k)) : ℂ) / (j - 2 * k)! *
        (1 : ℂ) ^ (j - 2 * k)))
    (f := fun z => exp (2 * x * z))
    (fun z _ => by
      convert NormedSpace.expSeries_div_hasSum_exp (2 * x * z) using 1
      · funext j; rw [mul_pow]; ring
      · simp only [Complex.exp_eq_exp_ℂ])
    (fun z _ => by
      convert hasSum_exp_quadratic_mul_hermite 1 1 x z using 1
      congr 1; ring)
  have h := congrArg (fun c : ℕ → ℂ => c n * n !) hc
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.sum_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [← pochhammer_neg_nat_even_mul_factorial hk']
  simp only [one_pow, mul_one, one_div]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * k))]

/-- The linearization formula for products of Hermite polynomials (DLMF 18.18.23): `(aeval x
(hermitePolynomialH m) : ℂ) * aeval x (hermitePolynomialH n) = ∑ k ∈ Finset.range (min m n + 1),
(m.choose k : ℂ) * n.choose k * 2 ^ k * k.factorial * aeval x (hermitePolynomialH (m + n - 2 *
k))`. -/
@[dlmf 18.18.E23]
theorem hermitePolynomialH_linearization (m n : ℕ) (x : ℂ) :
    (aeval x (hermitePolynomialH m) : ℂ) * aeval x (hermitePolynomialH n) =
      ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℂ) * n.choose k * 2 ^ k * k.factorial *
        aeval x (hermitePolynomialH (m + n - 2 * k)) := by
  have hc := Complex.powerSeries_coefficients_unique
    (c := fun j => (aeval x (hermitePolynomialH m) : ℂ) * aeval x (hermitePolynomialH j) / j !)
    (d := fun j => ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℂ) * 2 ^ k *
        (if k ≤ j then (aeval x (hermitePolynomialH (m - k + (j - k))) : ℂ) / (j - k)! else 0))
    (f := fun z => (aeval x (hermitePolynomialH m) : ℂ) * exp (2 * x * z - z ^ 2))
    (fun z _ => ((hasSum_hermitePolynomialH_generating_function x z).mul_left
      (aeval x (hermitePolynomialH m) : ℂ)).congr_fun (by intro j; ring))
    (fun z _ => by
      have hs (k : ℕ) := (hasSum_scalar_shift
        (c := fun j => (aeval x (hermitePolynomialH (m - k + j)) : ℂ) / j !) (z := z)
        ((hasSum_hermitePolynomialH_shifted (m - k) x z).congr_fun (by intro j; ring)) k).mul_left
          ((m.choose k : ℂ) * 2 ^ k)
      have h := hasSum_sum (s := Finset.range (m + 1)) (fun k _ => hs k)
      have hv : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * 2 ^ k *
          (z ^ k * ((aeval (x - z) (hermitePolynomialH (m - k)) : ℂ) * exp (2 * x * z - z ^ 2)))) =
          (aeval x (hermitePolynomialH m) : ℂ) * exp (2 * x * z - z ^ 2) := by
        rw [show (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * 2 ^ k *
            (z ^ k * ((aeval (x - z) (hermitePolynomialH (m - k)) : ℂ) *
                exp (2 * x * z - z ^ 2)))) =
            (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (2 * z) ^ k *
              aeval (x - z) (hermitePolynomialH (m - k))) * exp (2 * x * z - z ^ 2) by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; rw [mul_pow]; ring]
        rw [← hermitePolynomialH_translation, sub_add_cancel]
      rw [hv] at h
      simpa only [Finset.sum_mul, mul_assoc] using h)
  have h := congrArg (fun c : ℕ → ℂ => c n * n !) hc
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.sum_mul] at h
  rw [h]
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub (by
    intro k hk hkn
    have hnk : ¬ k ≤ n := by
      simp only [Finset.mem_range] at hk hkn; omega
    simp [hnk])]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [ite_eq_left hkn, show m - k + (n - k) = m + n - 2 * k by omega]
  have he : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← he]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]

/-- The series with terms `(fun n : ℕ => (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) * aeval (y : ℂ)
(hermitePolynomialH n) / (2 ^ n * (n.factorial : ℂ)) * z ^ n)` converges to `((1 - z ^ 2) ^ (-1 / 2
: ℂ) * exp ((2 * x * y * z - (x ^ 2 + y ^ 2) * z ^ 2) / (1 - z ^ 2)))`. -/
@[dlmf 18.18.E28]
theorem mehler_formula (x y : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) *
        aeval (y : ℂ) (hermitePolynomialH n) /
      (2 ^ n * (n.factorial : ℂ)) * z ^ n)
      ((1 - z ^ 2) ^ (-1 / 2 : ℂ) *
          exp ((2 * x * y * z - (x ^ 2 + y ^ 2) * z ^ 2) / (1 - z ^ 2))) := by
  exact Mehler.hasSum_kernel (x : ℂ) (y : ℂ) hz

/-- The addition theorem of the Legendre polynomials (DLMF 18.18.9): `legendrePolynomialP n
(Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi) = legendrePolynomialP n
(Real.cos θ) * legendrePolynomialP n (Real.cos ψ) + 2 * ∑ k ∈ Finset.Icc 1 n, ((n - k).factorial
: ℂ) * (n + k).factorial / (2 ^ (2 * k) * (n.factorial : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ k *
jacobiPolynomialP k k (n - k) (Real.cos θ) * (Real.sin ψ : ℂ) ^ k * jacobiPolynomialP k k (n -
k) (Real.cos ψ) * Real.cos (k * phi)`. -/
@[dlmf 18.18.E9]
theorem legendre_addition (n : ℕ) (θ ψ phi : ℝ) :
    legendrePolynomialP n (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ * Real.cos phi) =
      legendrePolynomialP n (Real.cos θ) * legendrePolynomialP n (Real.cos ψ) +
      2 * ∑ k ∈ Finset.Icc 1 n, ((n - k).factorial : ℂ) * (n + k).factorial /
        (2 ^ (2 * k) * (n.factorial : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ k *
        jacobiPolynomialP k k (n - k) (Real.cos θ) * (Real.sin ψ : ℂ) ^ k *
        jacobiPolynomialP k k (n - k) (Real.cos ψ) * Real.cos (k * phi) := by
  have hs0 := congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_sq_add_cos_sq θ)
  have ht0 := congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_sq_add_cos_sq ψ)
  push_cast at hs0 ht0 ⊢
  have hs : sin (θ : ℂ)^2 = 1-cos (θ : ℂ)^2 := by linear_combination hs0
  have ht : sin (ψ : ℂ)^2 = 1-cos (ψ : ℂ)^2 := by linear_combination ht0
  rw [LegendreAddition.legendre_eq_kernel n (cos θ) (cos ψ) (sin θ) (sin ψ) phi hs ht,
    LegendreAddition.kernel]
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  rw [LegendreAddition.coeff, LegendreAddition.weight_zero]
  simp only [pow_zero, one_mul, LegendreAddition.jet_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k+1 ≤ n := by simp at hk; omega
  rw [LegendreAddition.coeff_eq_jacobi n (k+1) hk']
  push_cast
  ring

/-- The Gegenbauer product coefficient in the three nonnegative gap indices. -/
@[expose]
noncomputable def gegenbauerProductCoeff (lam : ℂ) (a b k : ℕ) : ℂ :=
  (lam + a + b) / (lam + a + b + k) * (a + b).factorial /
    (k.factorial * a.factorial * b.factorial) *
      (pochhammer lam k * pochhammer lam a * pochhammer lam b * pochhammer (2 * lam) (a + b + k) /
        (pochhammer lam (a + b + k) * pochhammer (2 * lam) (a + b)))

/-- `gegenbauerProductCoeff` unfolds to its defining formula. -/
theorem gegenbauerProductCoeff_def (lam : ℂ) (a b k : ℕ) :
    gegenbauerProductCoeff lam a b k =
      (lam + a + b) / (lam + a + b + k) * (a + b).factorial /
          (k.factorial * a.factorial * b.factorial) *
            (pochhammer lam k * pochhammer lam a * pochhammer lam b *
                pochhammer (2 * lam) (a + b + k) /
              (pochhammer lam (a + b + k) * pochhammer (2 * lam) (a + b))) := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The interior coefficient recurrence follows from factorial and Pochhammer shifts. -/
theorem gegenbauerProductCoeff_recurrence {lam : ℂ} (hlam : 0 < lam.re) (a b k : ℕ) :
    (b + k + 2 : ℂ) * gegenbauerProductCoeff lam a (b + 1) (k + 1) =
      (b + k + 1 + lam) * (a + b + 1) / (lam + a + b) * gegenbauerProductCoeff lam a b (k + 1) +
      (b + k + 1 + lam) * (a + b + 2 * lam + 1) / (lam + a + b + 2) *
        gegenbauerProductCoeff lam (a + 1) (b + 1) k -
      (b + k + 2 * lam) * gegenbauerProductCoeff lam (a + 1) b k := by
  have hp (j : ℕ) : pochhammer lam j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hlam) j
  have hp2 (j : ℕ) : pochhammer (2 * lam) j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) j
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hn (i j q : ℕ) : lam + i + j + q ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j,
      Nat.cast_nonneg (α := ℝ) q]
  have hd01 : a + (b + 1) = (a + b) + 1 := by omega
  have hd11 : (a + 1) + (b + 1) = (a + b) + 1 + 1 := by omega
  have hd10 : (a + 1) + b = (a + b) + 1 := by omega
  have hidx01' : (a + b + 1) + (k + 1) = (a + b + k) + 1 + 1 := by omega
  have hidx11' : (a + b + 1 + 1) + k = (a + b + k) + 1 + 1 := by omega
  have hidx10' : (a + b + 1) + k = (a + b + k) + 1 := by omega
  unfold gegenbauerProductCoeff
  simp only [hd01, hd11, hd10]
  simp only [hidx01', hidx11', hidx10', Nat.add_succ, pochhammer_succ, Nat.factorial_succ]
  push_cast
  have h0 : lam + a + b ≠ 0 := by simpa using hn a b 0
  have h1 : lam + a + b + 1 ≠ 0 := by simpa using hn a b 1
  have h2 : lam + a + b + 2 ≠ 0 := by simpa using hn a b 2
  have hs0 : lam + a + b + k ≠ 0 := hn a b k
  have hs1 : lam + a + b + k + 1 ≠ 0 := by simpa [add_assoc] using hn a b (k + 1)
  have hs2 : lam + a + b + k + 2 ≠ 0 := by simpa [add_assoc] using hn a b (k + 2)
  have h20 : 2 * lam + a + b ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have h21 : 2 * lam + a + b + 1 ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  simp only [add_comm, add_left_comm, add_assoc, one_add_one_eq_two]
      at h0 h1 h2 hs0 hs1 hs2 h20 h21 ⊢
  field_simp [hp, hp2, hf, h0, h1, h2, hs0, hs1, hs2, h20, h21]
  ring

/-- The coefficient of the trivial factor is one. -/
theorem gegenbauerProductCoeff_zero {lam : ℂ} (hlam : 0 < lam.re) (a : ℕ) :
    gegenbauerProductCoeff lam a 0 0 = 1 := by
  have hp (j : ℕ) : pochhammer lam j ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hlam) j
  have hp2 (j : ℕ) : pochhammer (2 * lam) j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) j
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hn : lam + a ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a]
  simp [gegenbauerProductCoeff, pochhammer_zero, hp, hp2, hf, hn]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The upper endpoint of the coefficient recurrence. -/
theorem gegenbauerProductCoeff_top {lam : ℂ} (hlam : 0 < lam.re) (a b : ℕ) :
    (b + 1 : ℂ) * gegenbauerProductCoeff lam a (b + 1) 0 =
      (b + lam) * (a + b + 1) / (lam + a + b) * gegenbauerProductCoeff lam a b 0 := by
  have hp (j : ℕ) : pochhammer lam j ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hlam) j
  have hp2 (j : ℕ) : pochhammer (2 * lam) j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) j
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hn (q : ℕ) : lam + a + b + q ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) q]
  have h0 : lam + a + b ≠ 0 := by simpa using hn 0
  have h1 : lam + a + b + 1 ≠ 0 := by simpa using hn 1
  unfold gegenbauerProductCoeff
  simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    pochhammer_zero, one_mul, show a + (b + 1) = (a + b) + 1 by omega,
    pochhammer_succ, Nat.factorial_succ]
  push_cast
  have h20 : 2 * lam + a + b ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  simp only [mul_comm, add_comm, add_left_comm, add_assoc] at hp2 h0 h1 h20 ⊢
  field_simp [hp, hp2, hf, h0, h1, h20]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The lower endpoint of the coefficient recurrence. -/
theorem gegenbauerProductCoeff_bottom {lam : ℂ} (hlam : 0 < lam.re) (a k : ℕ) :
    (k + 1 : ℂ) * gegenbauerProductCoeff lam a 0 (k + 1) =
      (k + lam) * (a + 2 * lam) / (lam + a + 1) * gegenbauerProductCoeff lam (a + 1) 0 k := by
  have hp (j : ℕ) : pochhammer lam j ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hlam) j
  have hp2 (j : ℕ) : pochhammer (2 * lam) j ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) j
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hn (q : ℕ) : lam + a + q ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) q]
  have h0 : lam + a ≠ 0 := by simpa using hn 0
  have h1 : lam + a + 1 ≠ 0 := by simpa using hn 1
  have hs : lam + a + k + 1 ≠ 0 := by simpa [add_assoc] using hn (k + 1)
  have h2 : 2 * lam + a ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a]
  unfold gegenbauerProductCoeff
  simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    pochhammer_zero, mul_one, show (a + 1) + k = a + k + 1 by omega,
    Nat.add_succ, pochhammer_succ, Nat.factorial_succ]
  push_cast
  have hs0 : lam + a + k ≠ 0 := hn k
  simp only [mul_comm, add_comm, add_left_comm, add_assoc] at hp2 h0 h1 hs hs0 h2 ⊢
  field_simp [hp, hp2, hf, h0, h1, hs, hs0, h2]

end DLMF.OrthogonalPolynomials
end
end
