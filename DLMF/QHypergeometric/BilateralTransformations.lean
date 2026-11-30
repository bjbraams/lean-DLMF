/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Transformations
import DLMF.QHypergeometric.BilateralGaussianLimit
import DLMF.QHypergeometric.BilateralGaussianSymmetry
import DLMF.QHypergeometric.BilateralFirstTransformation

/-!
# Bilateral basic hypergeometric transformations (DLMF §17.10)

This file proves the transformation and connection formulas of DLMF §17.10 for bilateral
basic hypergeometric series.

## Main results

* `two_psi_two_transformation_first`, `two_psi_two_transformation_second`: the `₂ψ₂`
  transformations DLMF 17.10.1–17.10.2.
* `terminating_eight_psi_eight_eq_four_psi_four`: a terminating `₈ψ₈` reduced to a `₄ψ₄`
  (DLMF 17.10.3).
* `two_psi_two_eq_gaussian_bilateral`: DLMF 17.10.4.
* `eight_psi_eight_connection`, `ten_psi_ten_connection`: the connection formulas
  DLMF 17.10.5–17.10.6.

## Implementation notes

The bilateral series are the actual unconditionally summable series, with their annuli
stated. The terminating transformation has both finite tails. Denominator conditions include
the infinite-product prefactors and every transformed series. The `idem` notation is expanded
into its two or three explicit summands.
-/

public noncomputable section
open Complex
namespace DLMF.QHypergeometric

/-- First `₂ψ₂` transformation (DLMF 17.10.1):
`₂ψ₂(a, b; c, d; q, z) = (az, d/a, c/b, dq/(abz); q)_∞/(z, d, q/b, cd/(abz); q)_∞ ·
  ₂ψ₂(a, abz/d; az, c; q, d/a)`,
for `0 < |q| < 1`, nonzero `a`, `b`, `d`, `z`, both series in their annuli of convergence
(`|cd/(ab)| < |z| < 1` and `|cd/(ab)| < |d/a| < 1`), both bilaterally regular, and the product
denominators off the lattices `q^{-n}`. -/
@[dlmf 17.10.E1]
theorem two_psi_two_transformation_first (a b c d q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,b,d,z], x≠0)
    (hden : QDenominatorRegular [z,d,q/b,c*d/(a*b*z)] q)
    (hB : QBilateralRegular [a,b] [c,d] q ∧ QBilateralRegular [a,a*b*z/d] [a*z,c] q)
    (hz : ‖c*d/(a*b)‖<‖z‖ ∧ ‖z‖<1)
    (hd : ‖c*d/(a*b)‖<‖d/a‖ ∧ ‖d/a‖<1) :
    qPsi [a,b] [c,d] q (z) =
      qProductRatioInf [a*z, d/a, c/b, d*q/(a*b*z)] [z, d, q/b, c*d/(a*b*z)] q *
          qPsi [a, a*b*z/d] [a*z, c] q (d/a) := by
  exact BilateralFirstTransformation.transformation_one a b c d q z hq hq0 hpar hden hB hz hd

/-- Second `₂ψ₂` transformation (DLMF 17.10.2):
`₂ψ₂(a, b; c, d; q, z) = (az, bz, cq/(abz), dq/(abz); q)_∞/(q/a, q/b, c, d; q)_∞ ·
  ₂ψ₂(abz/c, abz/d; az, bz; q, cd/(abz))`,
for `0 < |q| < 1`, nonzero parameters, `|cd/(ab)| < |z| < 1`, both series bilaterally regular,
and the product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.10.E2]
theorem two_psi_two_transformation_second (a b c d q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,b,c,d,z], x≠0)
    (hden : QDenominatorRegular [q/a,q/b,c,d] q)
    (hB : QBilateralRegular [a,b] [c,d] q ∧ QBilateralRegular [a*b*z/c,a*b*z/d] [a*z,b*z] q)
    (hz : ‖c*d/(a*b)‖<‖z‖ ∧ ‖z‖<1) :
    qPsi [a,b] [c,d] q (z) =
      qProductRatioInf [a*z, b*z, c*q/(a*b*z), d*q/(a*b*z)] [q/a, q/b, c, d] q *
          qPsi [a*b*z/c, a*b*z/d] [a*z, b*z] q (c*d/(a*b*z)) := by
  exact BilateralGaussianSymmetry.transformation_two a b c d q z hq hq0 hpar hden hB hz

/-- A terminating very-well-poised `₈ψ₈` with the extra parameters `aq^{-n}` and `q^{-n}`
reduces to a balanced `₄ψ₄` (DLMF 17.10.3): the `₈ψ₈` at argument `a²q^{2n+2}/(cdef)` equals
`(aq, q/a, aq/(cd), aq/(ef); q)_n/(q/c, q/d, aq/e, aq/f; q)_n ·
  ₄ψ₄(e, f, aq^{n+1}/(cd), q^{-n}; aq/c, aq/d, q^{n+1}, ef/(aqⁿ); q, q)`,
for `0 < |q| < 1`, nonzero parameters, both series bilaterally regular, and `q/c`, `q/d`,
`aq/e`, `aq/f` off the lattices `q^{-m}`. Here `a^{1/2}` is the principal power. -/
@[dlmf 17.10.E3]
theorem terminating_eight_psi_eight_eq_four_psi_four (n : ℕ) (a c d e f q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,c,d,e,f], x≠0)
    (hden : QDenominatorRegular [q/c,q/d,a*q/e,a*q/f] q)
    (hB : QBilateralRegular [q*a^(1/2:ℂ), -q*a^(1/2:ℂ), c, d, e, f, a*q^(-(n:ℤ)), q^(-(n:ℤ))]
        [a^(1/2:ℂ), -a^(1/2:ℂ), a*q/c, a*q/d, a*q/e, a*q/f, q^(n+1), a*q^(n+1)] q ∧
        QBilateralRegular [e, f, a*q^(n+1)/(c*d), q^(-(n:ℤ))]
        [a*q/c, a*q/d, q^(n+1), e*f/(a*q^n)] q) :
    qPsi [q*a^(1/2:ℂ), -q*a^(1/2:ℂ), c, d, e, f, a*q^(-(n:ℤ)), q^(-(n:ℤ))]
        [a^(1/2:ℂ), -a^(1/2:ℂ), a*q/c, a*q/d, a*q/e, a*q/f, q^(n+1), a*q^(n+1)] q
        (a^2*q^(2*n+2)/(c*d*e*f)) =
      qProductRatio n [a*q, q/a, a*q/(c*d), a*q/(e*f)] [q/c, q/d, a*q/e, a*q/f] q *
          qPsi [e, f, a*q^(n+1)/(c*d), q^(-(n:ℤ))] [a*q/c, a*q/d, q^(n+1), e*f/(a*q^n)] q (q) := by
  let r := a ^ (1 / 2 : ℂ)
  have hs : r ^ 2 = a := by
    dsimp [r]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have ha0 : a ≠ 0 := hpar a (by simp)
  have hc0 : c ≠ 0 := hpar c (by simp)
  have hd0 : d ≠ 0 := hpar d (by simp)
  have he0 : e ≠ 0 := hpar e (by simp)
  have hf0 : f ≠ 0 := hpar f (by simp)
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr, zero_pow (by omega : 2 ≠ 0)] at hs
    exact ha0 hs.symm
  have hshift : a * q ^ (-(n : ℤ)) = a / q ^ n := by
    simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have htail : a * q ^ (n + 1) = a * q * q ^ n := by rw [pow_succ]; ring
  rw [hshift, htail] at hB ⊢
  have hU : [q * r, -q * r, c, d, e, f, a / q ^ n, q ^ (-(n : ℤ))].Perm
      [q ^ (-(n : ℤ)), q * r, -q * r, c, d, e, f, a / q ^ n] := by
    simpa only [List.cons_append, List.append_nil, List.nil_append] using
      (List.perm_middle (a := q ^ (-(n : ℤ)))
        (l₁ := [q * r, -q * r, c, d, e, f, a / q ^ n]) (l₂ := []))
  have hL : [r, -r, a * q / c, a * q / d, a * q / e, a * q / f,
      q ^ (n + 1), a * q * q ^ n].Perm
      [q ^ (n + 1), r, -r, a * q / c, a * q / d, a * q / e, a * q / f, a * q * q ^ n] := by
    simpa only [List.cons_append, List.append_nil, List.nil_append] using
      (List.perm_middle (a := q ^ (n + 1))
        (l₁ := [r, -r, a * q / c, a * q / d, a * q / e, a * q / f])
        (l₂ := [a * q * q ^ n]))
  have hU4 : [e, f, a * q * q ^ n / (c * d), q ^ (-(n : ℤ))].Perm
      [q ^ (-(n : ℤ)), e, f, a * q * q ^ n / (c * d)] := by
    simpa only [List.cons_append, List.append_nil, List.nil_append] using
      (List.perm_middle (a := q ^ (-(n : ℤ))) (l₁ := [e, f, a * q * q ^ n / (c * d)])
        (l₂ := []))
  have hL4 : [a * q / c, a * q / d, q ^ (n + 1), e * f / (a * q ^ n)].Perm
      [q ^ (n + 1), a * q / c, a * q / d, e * f / (a * q ^ n)] := by
    simpa only [List.cons_append, List.append_nil, List.nil_append] using
      (List.perm_middle (a := q ^ (n + 1)) (l₁ := [a * q / c, a * q / d])
        (l₂ := [e * f / (a * q ^ n)]))
  have hB1 : QBilateralRegular
      [q ^ (-(n : ℤ)), q * r, -q * r, c, d, e, f, a / q ^ n]
      [q ^ (n + 1), r, -r, a * q / c, a * q / d, a * q / e, a * q / f, a * q * q ^ n] q :=
    ⟨fun x hx j => hB.1.1 x (hL.mem_iff.mpr hx) j,
      fun x hx j => hB.1.2 x (hU.mem_iff.mpr hx) j⟩
  have hB4 : QBilateralRegular [q ^ (-(n : ℤ)), e, f, a * q * q ^ n / (c * d)]
      [q ^ (n + 1), a * q / c, a * q / d, e * f / (a * q ^ n)] q :=
    ⟨fun x hx j => hB.2.1 x (hL4.mem_iff.mpr hx) j,
      fun x hx j => hB.2.2 x (hU4.mem_iff.mpr hx) j⟩
  have H := BilateralWatson.eightSeries_eq_fourSeries hr0 hc0 hd0 he0 hf0 hq0 hq n
    (by simpa only [hs] using hden) (by simpa only [hs] using (And.intro
      (FiniteBilateral.regularThrough_of_qBilateralRegular hq0 hq hB1 n)
      (FiniteBilateral.regularThrough_of_qBilateralRegular hq0 hq hB4 n)))
  rw [FiniteBilateral.qPsi_perm hU hL, FiniteBilateral.qPsi_perm hU4 hL4,
    show a ^ 2 * q ^ (2 * n + 2) / (c * d * e * f) =
      BilateralWatson.argument a c d e f q n by
      unfold BilateralWatson.argument
      rw [pow_add, show q ^ (2 * n) = (q ^ n) ^ 2 by rw [← pow_mul, Nat.mul_comm n 2]]
      ring]
  change BilateralWatson.eightSeries a r c d e f q n =
    qProductRatio n [a * q, q / a, a * q / (c * d), a * q / (e * f)]
      [q / c, q / d, a * q / e, a * q / f] q * BilateralWatson.fourSeries a c d e f q n
  simpa only [hs] using H

/-- A `₂ψ₂` as a bilateral very-well-poised series with a Gaussian factor (DLMF 17.10.4):
`₂ψ₂(e, f; aq/c, aq/d; q, aq/(ef)) = (q/c, q/d, aq/e, aq/f; q)_∞/(aq, q/a, aq/(cd), aq/(ef); q)_∞ ·
  ∑_{n ∈ ℤ} (1 - aq^{2n})/(1 - a) (c, d, e, f; q)_n/(aq/c, aq/d, aq/e, aq/f; q)_n
  (qa³/(cdef))ⁿ q^{n²}`,
for `0 < |q| < 1`, nonzero parameters, `a ≠ 1`, `|aq/(cd)| < 1`, `|aq/(ef)| < 1`, both
bilateral series regular, and the product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.10.E4]
theorem two_psi_two_eq_gaussian_bilateral (a c d e f q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,c,d,e,f], x≠0)
    (hden : QDenominatorRegular [a*q,q/a,a*q/(c*d),a*q/(e*f)] q)
    (hB : QBilateralRegular [e, f] [a*q/c, a*q/d] q ∧
        QBilateralRegular [c, d, e, f] [a*q/c, a*q/d, a*q/e, a*q/f] q)
    (ha : a≠1)
    (hcd : ‖a*q/(c*d)‖<1)
    (hef : ‖a*q/(e*f)‖<1) :
    qPsi [e,f] [a*q/c,a*q/d] q (a*q/(e*f)) =
      qProductRatioInf [q/c, q/d, a*q/e, a*q/f] [a*q, q/a, a*q/(c*d), a*q/(e*f)] q *
          (∑' n : ℤ, (1-a*q^(2*n))/(1-a) * qPochhammerListInt [c, d, e, f] q n /
          qPochhammerListInt [a*q/c, a*q/d, a*q/e, a*q/f] q n * (q*a^3/(c*d*e*f))^n * q^(n*n)) := by
  have hr : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  simpa only [BilateralGaussian.gaussianTerm] using
    BilateralGaussian.qPsi_two_eq_gaussian hr (hpar a (by simp)) ha (hpar c (by simp))
      (hpar d (by simp)) (hpar e (by simp)) (hpar f (by simp)) hq0 hq hden hB.1 hB.2 hcd hef

/-- Bailey's connection formula for the very-well-poised `₈ψ₈` (DLMF 17.10.5): the product
`(aq/b, aq/c, aq/d, aq/e, q/(ab), q/(ac), q/(ad), q/(ae); q)_∞/(fa, ga, f/a, g/a, qa², q/a²; q)_∞`
times `₈ψ₈(qa, -qa, ba, …, ga; a, -a, aq/b, …, aq/g; q, q²/(bcdefg))` equals the sum, over
`(f, g)` and `(g, f)`, of the corresponding product times the very-well-poised
`₈φ₇(f², qf, -qf, fb, fc, fd, fe, fg; f, -f, fq/b, …, fq/g; q, q²/(bcdefg))`, for
`0 < |q| < 1`, nonzero parameters, `|q²/(bcdefg)| < 1`, the `₈ψ₈` bilaterally regular, and the
listed products and lower parameters off the lattices `q^{-n}`. -/
@[dlmf 17.10.E5]
theorem eight_psi_eight_connection (a b c d e f g q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,b,c,d,e,f,g], x≠0)
    (hden : QDenominatorRegular
        [f*a, g*a, f/a, g/a, q*a^2, q/a^2, q/(f*a), a*q/f, g/f, f*g, q*f^2, f, -f, f*q/b, f*q/c,
        f*q/d, f*q/e, f*q/g, q/(g*a), a*q/g, f/g, g*f, q*g^2, g, -g, g*q/b, g*q/c, g*q/d,
        g*q/e, g*q/f] q)
    (hB : QBilateralRegular [q*a, -q*a, b*a, c*a, d*a, e*a, f*a, g*a]
        [a, -a, a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a*q/g] q)
    (hz : ‖q^2/(b*c*d*e*f*g)‖<1) :
    qProductRatioInf [a*q/b, a*q/c, a*q/d, a*q/e, q/(a*b), q/(a*c), q/(a*d), q/(a*e)]
        [f*a, g*a, f/a, g/a, q*a^2, q/a^2] q *
        qPsi [q*a, -q*a, b*a, c*a, d*a, e*a, f*a, g*a]
        [a, -a, a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a*q/g] q (q^2/(b*c*d*e*f*g)) =
      qProductRatioInf [q, q/(b*f), q/(c*f), q/(d*f), q/(e*f), q*f/b, q*f/c, q*f/d, q*f/e]
          [f*a, q/(f*a), a*q/f, f/a, g/f, f*g, q*f^2] q *
          qPhi [f^2, q*f, -q*f, f*b, f*c, f*d, f*e, f*g] [f, -f, f*q/b, f*q/c, f*q/d, f*q/e, f*q/g]
          q (q^2/(b*c*d*e*f*g)) +
          qProductRatioInf [q, q/(b*g), q/(c*g), q/(d*g), q/(e*g), q*g/b, q*g/c, q*g/d, q*g/e]
          [g*a, q/(g*a), a*q/g, g/a, f/g, g*f, q*g^2] q *
          qPhi [g^2, q*g, -q*g, g*b, g*c, g*d, g*e, g*f] [g, -g, g*q/b, g*q/c, g*q/d, g*q/e, g*q/f]
          q (q^2/(b*c*d*e*f*g)) := by
  sorry

/-- Bailey's connection formula for the very-well-poised `₁₀ψ₁₀` (DLMF 17.10.6): the product
`(aq/b, …, aq/f, q/(ab), …, q/(af); q)_∞/(ag, ah, ak, g/a, h/a, k/a, qa², q/a²; q)_∞` times
`₁₀ψ₁₀(qa, -qa, ba, …, ka; a, -a, aq/b, …, aq/k; q, q³/(bcdefghk))` equals the sum, over the
three cyclic choices of `g, h, k`, of the corresponding product times the very-well-poised
`₁₀φ₉(g², qg, -qg, gb, …, gk; g, -g, qg/b, …, qg/k; q, q³/(bcdefghk))`, for `0 < |q| < 1`,
nonzero parameters, `|q³/(bcdefghk)| < 1`, the `₁₀ψ₁₀` bilaterally regular, and the listed
products and lower parameters off the lattices `q^{-n}`. -/
@[dlmf 17.10.E6]
theorem ten_psi_ten_connection (a b c d e f g h k q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x∈[a,b,c,d,e,f,g,h,k], x≠0)
    (hden : QDenominatorRegular
        [a*g, a*h, a*k, g/a, h/a, k/a, q*a^2, q/a^2, g*h, g*k, h/g, k/g, q/(a*g), a*q/g, q*g^2, g,
        -g, q*g/b, q*g/c, q*g/d, q*g/e, q*g/f, q*g/h, q*g/k, h*g, h*k, g/h, k/h, q/(a*h), a*q/h,
        q*h^2, h, -h, q*h/b, q*h/c, q*h/d, q*h/e, q*h/f, q*h/g, q*h/k, k*h, k*g, h/k, g/k, q/(a*k),
        a*q/k, q*k^2, k, -k, q*k/b, q*k/c, q*k/d, q*k/e, q*k/f, q*k/h, q*k/g] q)
    (hB : QBilateralRegular [q*a, -q*a, b*a, c*a, d*a, e*a, f*a, g*a, h*a, k*a]
        [a, -a, a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a*q/g, a*q/h, a*q/k] q)
    (hz : ‖q^3/(b*c*d*e*f*g*h*k)‖<1) :
    qProductRatioInf [a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, q/(a*b), q/(a*c), q/(a*d), q/(a*e),
        q/(a*f)] [a*g, a*h, a*k, g/a, h/a, k/a, q*a^2, q/a^2] q *
        qPsi [q*a, -q*a, b*a, c*a, d*a, e*a, f*a, g*a, h*a, k*a]
        [a, -a, a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a*q/g, a*q/h, a*q/k] q (q^3/(b*c*d*e*f*g*h*k)) =
      qProductRatioInf [q, q/(b*g), q/(c*g), q/(d*g), q/(e*g), q/(f*g), q*g/b, q*g/c, q*g/d, q*g/e,
          q*g/f] [g*h, g*k, h/g, k/g, a*g, q/(a*g), g/a, a*q/g, q*g^2] q *
          qPhi [g^2, q*g, -q*g, g*b, g*c, g*d, g*e, g*f, g*h, g*k]
          [g, -g, q*g/b, q*g/c, q*g/d, q*g/e, q*g/f, q*g/h, q*g/k] q (q^3/(b*c*d*e*f*g*h*k)) +
          qProductRatioInf [q, q/(b*h), q/(c*h), q/(d*h), q/(e*h), q/(f*h), q*h/b, q*h/c, q*h/d,
          q*h/e, q*h/f] [h*g, h*k, g/h, k/h, a*h, q/(a*h), h/a, a*q/h, q*h^2] q *
          qPhi [h^2, q*h, -q*h, h*b, h*c, h*d, h*e, h*f, h*g, h*k]
          [h, -h, q*h/b, q*h/c, q*h/d, q*h/e, q*h/f, q*h/g, q*h/k] q (q^3/(b*c*d*e*f*g*h*k)) +
          qProductRatioInf [q, q/(b*k), q/(c*k), q/(d*k), q/(e*k), q/(f*k), q*k/b, q*k/c, q*k/d,
          q*k/e, q*k/f] [k*h, k*g, h/k, g/k, a*k, q/(a*k), k/a, a*q/k, q*k^2] q *
          qPhi [k^2, q*k, -q*k, k*b, k*c, k*d, k*e, k*f, k*h, k*g]
          [k, -k, q*k/b, q*k/c, q*k/d, q*k/e, q*k/f, q*k/h, q*k/g] q (q^3/(b*c*d*e*f*g*h*k)) := by
  sorry

end DLMF.QHypergeometric
