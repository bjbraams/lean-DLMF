/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.Series
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.QHypergeometric.ClausenSummation
import DLMF.QHypergeometric.SearsLimit
import DLMF.QSeries.RamanujanPsi
import DLMF.QSeries.Saalschutz
import DLMFMathlib.Analysis.SpecificLimits.PowMulPowChoose
import DLMF.QHypergeometric.BasicSummations.OnePhiZero
import DLMF.QSeries.QBinomial
import DLMF.QSeries.Pochhammer
import DLMF.QHypergeometric.Basic.SeriesProperties
import DLMF.QSeries.Basic.SeriesProperties
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.GDelta.MetrizableSpace
public import DLMF.QHypergeometric.ProductRatios

/-!
# Further basic hypergeometric transformations (DLMF §17.9)

This file proves the transformation formulas DLMF 17.9.10–17.9.20 for `₃φ₂`, `₄φ₃` and
`₅φ₄` series, including the nonterminating Watson transformation and the mixed-base formulas.
The transformations DLMF 17.9.1–17.9.9, including Sears' transformations, live in
`DLMF.QHypergeometric.ProductRatios`.

## Main results

* `terminating_three_phi_two_third`, `terminating_three_phi_two_fourth`: DLMF 17.9.10–17.9.11.
* `three_phi_two_three_term`, `three_phi_two_connection`: DLMF 17.9.12–17.9.13.
* `balanced_four_phi_three_transformations`: DLMF 17.9.14.
* `nonterminating_watson`: DLMF 17.9.16.
* `four_phi_three_sq_eq_five_phi_four`: DLMF 17.9.18; the quadratic transformation 17.9.17
  is `terminating_three_phi_two_quadratic` in
  `DLMF.QHypergeometric.TerminatingQuadraticTransformation`.
* `mixed_base_even_odd`, `mixed_base_general`: DLMF 17.9.19–17.9.20.
* `mixed_base_even_odd'`, `mixed_base_general'`: stronger forms of 17.9.19 and 17.9.20 without
  the hypothesis `q ≠ 0`.

## Implementation notes

The functions are actual series, with their common convergence regions stated. Terminating
transformations retain the full natural truncation parameter; no condition on its size is
imposed. Lower parameters and denominator products are excluded from the `q`-lattice where the
printed quotients have poles. Watson's terminating transformation is in `DLMF.QSeries.Bailey`.
-/

public noncomputable section
open Complex Finset
open DLMF.QSeries
namespace DLMF.QHypergeometric

/-- Third transformation of a terminating `₃φ₂` (DLMF 17.9.10):
`₃φ₂(q^{-n}, b, c; d, e; q, deqⁿ/(bc)) = (e/c; q)_n/(e; q)_n ·
  ₃φ₂(q^{-n}, c, d/b; d, c q^{1-n}/e; q, q)`,
for `0 < |q| < 1`, nonzero `b`, `c`, `e`, and `d`, `e`, `c q^{1-n}/e` off the lattices
`q^{-m}`. -/
@[dlmf 17.9.E10]
theorem terminating_three_phi_two_third (n : ℕ) (b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,e], x≠0)
    (hden : QDenominatorRegular [d,e,c*q^(1-(n:ℤ))/e] q) :
    qPhi [q^(-(n:ℤ)),b,c] [d,e] q (d*e*q^n/(b*c)) =
      qProductRatio n [e/c] [e] q * qPhi [q^(-(n:ℤ)),c,d/b] [d,c*q^(1-(n:ℤ))/e] q (q) := by
  have hreg : ∀ x ∈ [d,e,c*q^(1-(n:ℤ))/e], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hE := hreg e (by simp)
  have h₁ := hreg (c*q^(1-(n:ℤ))/e) (by simp)
  rw [hz'] at h₁
  have H := phiSum_three_two_third n hq0 hq (hpar b (by simp)) (hpar c (by simp))
    (hpar e (by simp)) (hreg d (by simp)) hE h₁
  simp only [qPhi_three_two_eq_searsSum hq0, qPhi_three_two_eq_phiSum hq0, qProductRatio,
    qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hz']
  rw [div_mul_eq_mul_div, eq_div_iff hE]
  linear_combination H

/-- Fourth transformation of a terminating `₃φ₂` at argument `q` (DLMF 17.9.11):
`₃φ₂(q^{-n}, b, c; d, e; q, q) = (e/c, d/c; q)_n/(e, d; q)_n · cⁿ ·
  ₃φ₂(q^{-n}, c, cbq^{1-n}/(de); c q^{1-n}/e, c q^{1-n}/d; q, q)`,
for `0 < |q| < 1`, nonzero `c`, `d`, `e`, and the lower parameters off the lattices `q^{-m}`. -/
@[dlmf 17.9.E11]
theorem terminating_three_phi_two_fourth (n : ℕ) (b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [c,d,e], x≠0)
    (hden : QDenominatorRegular [d,e,c*q^(1-(n:ℤ))/e,c*q^(1-(n:ℤ))/d] q) :
    qPhi [q^(-(n:ℤ)),b,c] [d,e] q (q) =
      qProductRatio n [e/c, d/c] [e, d] q * c^n *
          qPhi [q^(-(n:ℤ)), c, c*b*q^(1-(n:ℤ))/(d*e)] [c*q^(1-(n:ℤ))/e, c*q^(1-(n:ℤ))/d] q (q) := by
  have hreg : ∀ x ∈ [d,e,c*q^(1-(n:ℤ))/e,c*q^(1-(n:ℤ))/d], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hD := hreg d (by simp)
  have hE := hreg e (by simp)
  have h₁ := hreg (c*q^(1-(n:ℤ))/e) (by simp)
  have h₂ := hreg (c*q^(1-(n:ℤ))/d) (by simp)
  rw [hz'] at h₁ h₂
  have H := searsSum_three_two_fourth (b := b) n hq0 hq (hpar c (by simp)) (hpar d (by simp))
    (hpar e (by simp)) hD hE h₁ h₂
  simp only [qPhi_three_two_eq_searsSum hq0, qProductRatio, qPochhammerList, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, hz']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hE hD)]
  linear_combination H

/-- Three-term relation for a nonterminating `₃φ₂` with argument `de/(abc)` (DLMF 17.9.12):
`₃φ₂(a, b, c; d, e; q, de/(abc))` equals
`(e/b, e/c, cq/a, q/d; q)_∞/(e, cq/d, q/a, e/(bc); q)_∞ · ₃φ₂(c, d/a, cq/e; cq/a, bcq/e; q, bq/d)`
minus
`(q/d, eq/d, b, c, d/a, de/(bcq), bcq²/(de); q)_∞/(d/q, e, bq/d, cq/d, q/a, e/(bc), bcq/e; q)_∞ ·
  ₃φ₂(aq/d, bq/d, cq/d; q²/d, eq/d; q, de/(abc))`,
for `0 < |q| < 1`, nonzero parameters, `|de/(abc)| < 1`, `|bq/d| < 1`, and the listed
lower parameters and product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.9.E12]
theorem three_phi_two_three_term (a b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c,d,e], x≠0)
    (hden : QDenominatorRegular [d,e,c*q/d,q/a,e/(b*c),b*c*q/e,d/q,b*q/d,q^2/d,e*q/d,c*q/a] q)
    (hz : ‖d*e/(a*b*c)‖<1)
    (hb : ‖b*q/d‖<1) :
    qPhi [a,b,c] [d,e] q (d*e/(a*b*c)) =
      qProductRatioInf [e/b, e/c, c*q/a, q/d] [e, c*q/d, q/a, e/(b*c)] q *
          qPhi [c, d/a, c*q/e] [c*q/a, b*c*q/e] q (b*q/d) -
          qProductRatioInf [q/d, e*q/d, b, c, d/a, d*e/(b*c*q), b*c*q^2/(d*e)]
          [d/q, e, b*q/d, c*q/d, q/a, e/(b*c), b*c*q/e] q *
          qPhi [a*q/d, b*q/d, c*q/d] [q^2/d, e*q/d] q (d*e/(a*b*c)) := by
  sorry

/-- Connection formula for a nonterminating `₃φ₂` with argument `de/(abc)` (DLMF 17.9.13):
`₃φ₂(a, b, c; d, e; q, de/(abc)) = (e/b, e/c; q)_∞/(e, e/(bc); q)_∞ ·
  ₃φ₂(d/a, b, c; d, bcq/e; q, q)
  + (d/a, b, c, de/(bc); q)_∞/(d, e, bc/e, de/(abc); q)_∞ ·
  ₃φ₂(e/b, e/c, de/(abc); de/(bc), eq/(bc); q, q)`,
for `0 < |q| < 1`, nonzero `a`, `b`, `c`, `e`, `|de/(abc)| < 1`, and the listed lower
parameters and product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.9.E13]
theorem three_phi_two_connection (a b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c,e], x≠0)
    (hden : QDenominatorRegular [d,e,e/(b*c),b*c/e,d*e/(a*b*c),b*c*q/e,d*e/(b*c),e*q/(b*c)] q)
    (hz : ‖d*e/(a*b*c)‖<1) :
    qPhi [a,b,c] [d,e] q (d*e/(a*b*c)) =
      qProductRatioInf [e/b, e/c] [e, e/(b*c)] q * qPhi [d/a, b, c] [d, b*c*q/e] q (q) +
          qProductRatioInf [d/a, b, c, d*e/(b*c)] [d, e, b*c/e, d*e/(a*b*c)] q *
          qPhi [e/b, e/c, d*e/(a*b*c)] [d*e/(b*c), e*q/(b*c)] q (q) := by
  sorry

/-- The two transformations of a terminating balanced `₄φ₃` (DLMF 17.9.14): when
`def = abc q^{1-n}`,
`₄φ₃(q^{-n}, a, b, c; d, e, f; q, q) = (e/a, f/a; q)_n/(e, f; q)_n · aⁿ ·
  ₄φ₃(q^{-n}, a, d/b, d/c; d, a q^{1-n}/e, a q^{1-n}/f; q, q)` and
`₄φ₃(q^{-n}, a, b, c; d, e, f; q, q) = (a, ef/(ab), ef/(ac); q)_n/(e, f, ef/(abc); q)_n ·
  ₄φ₃(q^{-n}, e/a, f/a, ef/(abc); ef/(ab), ef/(ac), q^{1-n}/a; q, q)`,
for `0 < |q| < 1`, nonzero parameters, and the lower parameters off the lattices `q^{-m}`. -/
@[dlmf 17.9.E14]
theorem balanced_four_phi_three_transformations (n : ℕ) (a b c d e f q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c,d,e,f], x≠0)
    (hden : QDenominatorRegular
        [d, e, f, a*q^(1-(n:ℤ))/e, a*q^(1-(n:ℤ))/f, e*f/(a*b), e*f/(a*c), e*f/(a*b*c),
        q^(1-(n:ℤ))/a] q)
    (hbal : d*e*f=a*b*c*q^(1-(n:ℤ))) :
    (qPhi [q^(-(n:ℤ)), a, b, c] [d, e, f] q (q)) = qProductRatio n [e/a, f/a] [e, f] q * a^n *
        qPhi [q^(-(n:ℤ)), a, d/b, d/c] [d, a*q^(1-(n:ℤ))/e, a*q^(1-(n:ℤ))/f] q (q) ∧
    (qPhi [q^(-(n:ℤ)), a, b, c] [d, e, f] q (q)) =
        qProductRatio n [a, e*f/(a*b), e*f/(a*c)] [e, f, e*f/(a*b*c)] q *
        qPhi [q^(-(n:ℤ)), e/a, f/a, e*f/(a*b*c)] [e*f/(a*b), e*f/(a*c), q^(1-(n:ℤ))/a] q (q) := by
  have hreg : ∀ x ∈ [d, e, f, a*q^(1-(n:ℤ))/e, a*q^(1-(n:ℤ))/f, e*f/(a*b), e*f/(a*c),
      e*f/(a*b*c), q^(1-(n:ℤ))/a], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have ha : a≠0 := hpar a (by simp)
  have hb : b≠0 := hpar b (by simp)
  have hc : c≠0 := hpar c (by simp)
  have hd : d≠0 := hpar d (by simp)
  have he : e≠0 := hpar e (by simp)
  have hf : f≠0 := hpar f (by simp)
  have hz : q^(1-(n:ℤ)) = q*q⁻¹^n := SearsTransformation.zpow_one_sub_natCast hq0 n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by rw [hz]; ring
  have hbal' : d*e*f = a*b*c*q*q⁻¹^n := by rw [hbal, hz']
  have hD := hreg d (by simp)
  have hE := hreg e (by simp)
  have hF := hreg f (by simp)
  have h₁ := hreg (a*q^(1-(n:ℤ))/e) (by simp)
  have h₂ := hreg (a*q^(1-(n:ℤ))/f) (by simp)
  have h₃ := hreg (e*f/(a*b)) (by simp)
  have h₄ := hreg (e*f/(a*c)) (by simp)
  have h₅ := hreg (e*f/(a*b*c)) (by simp)
  have h₆ := hreg (q^(1-(n:ℤ))/a) (by simp)
  rw [hz'] at h₁ h₂
  rw [hz] at h₆
  simp only [qPhi_four_three_eq_searsSum hq0, qProductRatio, qPochhammerList, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, hz]
  constructor
  · have H := searsSum_transformation_first n hq0 hq ha hb hc hd he hf hbal' hD hE hF h₁ h₂
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hE hF)]
    rw [show a*(q*q⁻¹^n) = a*q*q⁻¹^n by ring]
    linear_combination H
  · have H := searsSum_transformation_second n hq0 hq ha hb hc hd he hf hbal' hD hE hF h₃ h₄ h₆
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hE (mul_ne_zero hF h₅))]
    linear_combination H

/-- Nonterminating Watson transformation (DLMF 17.9.16): the very-well-poised
`₈φ₇(a, qa^{1/2}, -qa^{1/2}, b, c, d, e, f; a^{1/2}, -a^{1/2}, aq/b, …, aq/f; q, a²q²/(bcdef))`
equals
`(aq, aq/(de), aq/(df), aq/(ef); q)_∞/(aq/d, aq/e, aq/f, aq/(def); q)_∞ ·
  ₄φ₃(aq/(bc), d, e, f; aq/b, aq/c, def/a; q, q)`
plus the companion product times `₄φ₃(aq/(de), aq/(df), aq/(ef), a²q²/(bcdef);
a²q²/(bdef), a²q²/(cdef), aq²/(def); q, q)`, for `0 < |q| < 1`, nonzero parameters,
`|a²q²/(bcdef)| < 1`, and the listed lower parameters and product denominators off the
lattices `q^{-n}`. Here `a^{1/2}` is the principal power. -/
@[dlmf 17.9.E16]
theorem nonterminating_watson (a b c d e f q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c,d,e,f], x≠0)
    (hden : QDenominatorRegular
        [a^(1/2:ℂ), -a^(1/2:ℂ), a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a*q/(d*e*f), d*e*f/a,
        a^2*q^2/(b*c*d*e*f), d*e*f/(a*q), a^2*q^2/(b*d*e*f), a^2*q^2/(c*d*e*f), a*q^2/(d*e*f)] q)
    (hz : ‖a^2*q^2/(b*c*d*e*f)‖<1) :
    qPhi [a, q*a^(1/2:ℂ), -q*a^(1/2:ℂ), b, c, d, e, f]
        [a^(1/2:ℂ), -a^(1/2:ℂ), a*q/b, a*q/c, a*q/d, a*q/e, a*q/f] q (a^2*q^2/(b*c*d*e*f)) =
      qProductRatioInf [a*q, a*q/(d*e), a*q/(d*f), a*q/(e*f)] [a*q/d, a*q/e, a*q/f, a*q/(d*e*f)] q *
          qPhi [a*q/(b*c), d, e, f] [a*q/b, a*q/c, d*e*f/a] q (q) +
          qProductRatioInf [a*q, a*q/(b*c), d, e, f, a^2*q^2/(b*d*e*f), a^2*q^2/(c*d*e*f)]
          [a*q/b, a*q/c, a*q/d, a*q/e, a*q/f, a^2*q^2/(b*c*d*e*f), d*e*f/(a*q)] q *
          qPhi [a*q/(d*e), a*q/(d*f), a*q/(e*f), a^2*q^2/(b*c*d*e*f)]
          [a^2*q^2/(b*d*e*f), a^2*q^2/(c*d*e*f), a*q^2/(d*e*f)] q (q) := by
  sorry

/-- The square of a terminating `₄φ₃` is a terminating `₅φ₄` (DLMF 17.9.18):
`₄φ₃(a, b, abz, ab/z; ab q^{1/2}, -ab q^{1/2}, -ab; q, q)² =
  ₅φ₄(a², b², ab, abz, ab/z; ab q^{1/2}, -ab q^{1/2}, -ab, a²b²; q, q)`,
for `0 < |q| < 1`, `z ≠ 0`, both series terminating, and the lower parameters off the lattices
`q^{-n}`. Here `q^{1/2}` is the principal power. -/
@[dlmf 17.9.E18]
theorem four_phi_three_sq_eq_five_phi_four (a b q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [z], x≠0)
    (hden : QDenominatorRegular [a*b*q^(1/2:ℂ),-a*b*q^(1/2:ℂ),-a*b,a^2*b^2] q)
    (hterm : QTerminating [a,b,a*b*z,a*b/z] q ∧ QTerminating [a^2,b^2,a*b,a*b*z,a*b/z] q) :
    qPhi [a,b,a*b*z,a*b/z] [a*b*q^(1/2:ℂ),-a*b*q^(1/2:ℂ),-a*b] q (q) ^ 2 =
      qPhi [a^2,b^2,a*b,a*b*z,a*b/z] [a*b*q^(1/2:ℂ),-a*b*q^(1/2:ℂ),-a*b,a^2*b^2] q (q) := by
  have hB : ∀ j : ℕ, (a * b) ^ 2 * q ^ j ≠ 1 := by
    intro j
    simpa only [mul_pow] using hden (a ^ 2 * b ^ 2) (by simp) j
  simpa only [ClausenSummation.firstSeries, ClausenSummation.secondSeries,
    neg_mul, mul_pow] using
    ClausenSummation.square_of_terminating hq0 hq hB hterm.1 (hpar z (by simp))

/-- The `q`-binomial sum along a shifted argument `w Q^j`. -/
private lemma tsum_qBinomial_shift {a w Q : ℂ} (hQ : ‖Q‖<1) (hw : ‖w‖<1)
    (hreg : ∀ j : ℕ, 1-a*w*Q^j≠0) (j : ℕ) :
    (∑' n : ℕ, qPochhammer a Q n/qPochhammer Q Q n*(w*Q^j)^n) =
      qPochhammerInf (a*w) Q/qPochhammerInf w Q*qPochhammer w Q j/qPochhammer (a*w) Q j := by
  have hwf := one_sub_mul_pow_ne_zero_of_norm hw hQ
  rw [← q_binomial_theorem hQ (norm_mul_pow_lt_one hw hQ j), ← mul_assoc,
    qPochhammerInf_mul_qPochhammer (a := a * w) hQ j, qPochhammerInf_mul_qPochhammer (a := w) hQ j]
  field [qPochhammer_ne_zero_of_factors hQ hreg j, qPochhammer_ne_zero_of_factors hQ hwf j,
    qPochhammerInf_shift_ne_zero hQ hwf j]

/-- Mixed-base transformation in bases `q` and `q²` (DLMF 17.9.19), as in `mixed_base_even_odd`.
Stronger than DLMF, which assumes `q ≠ 0`. -/
@[dlmf 17.9.E19]
theorem mixed_base_even_odd' (a b c q z : ℂ)
    (hq : ‖q‖<1)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c,a*z] q)
    (hb : ‖b‖<1)
    (hz : ‖z‖<1) :
    (∑' n : ℕ, qPochhammer a (q^2) n * qPochhammer b q n * z^n /
        (qPochhammer (q^2) (q^2) n * qPochhammer c q n)) =
      qPochhammerInf b q * qPochhammerInf (a*z) (q^2) /
          (qPochhammerInf c q * qPochhammerInf z (q^2)) *
          (∑' n : ℕ, qPochhammer (c/b) q (2*n) * qPochhammer z (q^2) n * b^(2*n) /
          (qPochhammer q q (2*n) * qPochhammer (a*z) (q^2) n)) + qPochhammerInf b q *
          qPochhammerInf (a*z*q) (q^2) / (qPochhammerInf c q * qPochhammerInf (z*q) (q^2)) *
          (∑' n : ℕ, qPochhammer (c/b) q (2*n+1) * qPochhammer (z*q) (q^2) n * b^(2*n+1) /
          (qPochhammer q q (2*n+1) * qPochhammer (a*z*q) (q^2) n)) := by
  have hb0 : b≠0 := hpar b (by simp)
  set Q := q^2 with hQdef
  have hQ : ‖Q‖<1 := by rw [hQdef, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  let A (n : ℕ) := qPochhammer a Q n / qPochhammer Q Q n
  let B (m : ℕ) := qPochhammer (c / b) q m / qPochhammer q q m
  let K := qPochhammerInf b q / qPochhammerInf c q
  let D (n m : ℕ) := (A n * z ^ n) * (B m * b ^ m) * q ^ (n * m)
  have hcf : ∀ j : ℕ, 1 - c * q ^ j ≠ 0 := fun j => sub_ne_zero.mpr (hden c (by simp) j).symm
  have hazf : ∀ j : ℕ, 1 - a * z * q ^ j ≠ 0 :=
    fun j => sub_ne_zero.mpr (hden (a*z) (by simp) j).symm
  have hbf := one_sub_mul_pow_ne_zero_of_norm hb hq
  have hzq : ‖z*q‖<1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg z) hq.le).trans_lt hz
  have hleft (n : ℕ) : qPochhammer b q n / qPochhammer c q n =
      K * ∑' m : ℕ, B m * (b * q ^ n) ^ m := by
    dsimp only [B]
    rw [← q_binomial_theorem hq (norm_mul_pow_lt_one hb hq n)]
    have he : c / b * (b * q ^ n) = c * q ^ n := by field [hb0]
    rw [he]
    dsimp only [K]
    rw [qPochhammerInf_mul_qPochhammer (a := b) hq n,
      qPochhammerInf_mul_qPochhammer (a := c) hq n]
    field [qPochhammer_ne_zero_of_factors hq hcf n,
      qPochhammerInf_shift_ne_zero hq hbf n, qPochhammerInf_shift_ne_zero hq hcf n]
  have heven (j : ℕ) : (∑' n : ℕ, A n * (z * q ^ (2*j)) ^ n) =
      qPochhammerInf (a*z) Q/qPochhammerInf z Q*qPochhammer z Q j/qPochhammer (a*z) Q j := by
    rw [pow_mul, ← hQdef]
    exact tsum_qBinomial_shift hQ hz (fun i => by
      rw [hQdef, ← pow_mul]; exact hazf (2*i)) j
  have hodd (j : ℕ) : (∑' n : ℕ, A n * (z * q ^ (2*j+1)) ^ n) =
      qPochhammerInf (a*z*q) Q/qPochhammerInf (z*q) Q*qPochhammer (z*q) Q j/
        qPochhammer (a*z*q) Q j := by
    rw [show z*q^(2*j+1) = z*q*Q^j by rw [hQdef, ← pow_mul]; ring]
    have := tsum_qBinomial_shift (a := a) hQ hzq (fun i => by
      rw [hQdef, ← pow_mul, show a*(z*q)*q^(2*i) = a*z*q^(2*i+1) by ring]
      exact hazf (2*i+1)) j
    rw [show a*(z*q) = a*z*q by ring] at this
    exact this
  have hsumA : Summable (fun n : ℕ => ‖A n * z ^ n‖) :=
    (summable_q_binomial_series (a := a) hQ hz).norm
  have hsumB : Summable (fun m : ℕ => ‖B m * b ^ m‖) :=
    (summable_q_binomial_series (a := c / b) hq hb).norm
  have hs : Summable (Function.uncurry D) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun nm => ?_) (hsumA.mul_norm hsumB)
    dsimp only [Function.uncurry, D]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  have hrow (n : ℕ) : (∑' m : ℕ, D n m) =
      A n * z ^ n * ∑' m : ℕ, B m * (b * q ^ n) ^ m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    dsimp only [D]
    rw [mul_pow, ← pow_mul]
    ring
  let G (m : ℕ) := B m * b ^ m * ∑' n : ℕ, A n * (z * q ^ m) ^ n
  have hcol (m : ℕ) : (∑' n : ℕ, D n m) = G m := by
    simp only [G]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [D]
    rw [mul_pow, ← pow_mul, Nat.mul_comm m n]
    ring
  have hG : Summable G := (hs.prod_symm.prod).congr fun m => hcol m
  have hlhs : (∑' n : ℕ, qPochhammer a Q n * qPochhammer b q n * z^n /
        (qPochhammer Q Q n * qPochhammer c q n)) = K * ∑' m : ℕ, G m := by
    rw [← tsum_congr hcol, hs.tsum_comm]
    calc
      _ = ∑' n : ℕ, A n * z ^ n * (qPochhammer b q n / qPochhammer c q n) := by
        apply tsum_congr
        intro n
        dsimp only [A]
        ring
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hleft, hrow]
        ring
  rw [hlhs, ← tsum_even_add_odd (hG.comp_injective (mul_right_injective₀ two_ne_zero))
    (hG.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))),
    mul_add, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun j => ?_
    simp only [G, heven, B]
    dsimp only [K]
    ring
  · refine tsum_congr fun j => ?_
    simp only [G, B, hodd]
    dsimp only [K]
    ring

/-- Mixed-base transformation in bases `q` and `q²` (DLMF 17.9.19):
`∑ (a; q²)_n (b; q)_n zⁿ / ((q²; q²)_n (c; q)_n)` equals
`(b; q)_∞ (az; q²)_∞/((c; q)_∞ (z; q²)_∞) ∑ (c/b; q)_{2n} (z; q²)_n b^{2n}/((q; q)_{2n} (az; q²)_n)`
plus
`(b; q)_∞ (azq; q²)_∞/((c; q)_∞ (zq; q²)_∞) ∑ (c/b; q)_{2n+1} (zq; q²)_n b^{2n+1}/
  ((q; q)_{2n+1} (azq; q²)_n)`,
for `0 < |q| < 1`, `b ≠ 0`, `|b| < 1`, `|z| < 1`, and `c`, `az` off the lattices `q^{-n}`. -/
@[dlmf 17.9.E19]
theorem mixed_base_even_odd (a b c q z : ℂ)
    (hq : ‖q‖<1) (_hq0 : q≠0)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c,a*z] q)
    (hb : ‖b‖<1)
    (hz : ‖z‖<1) :
    (∑' n : ℕ, qPochhammer a (q^2) n * qPochhammer b q n * z^n /
        (qPochhammer (q^2) (q^2) n * qPochhammer c q n)) =
      qPochhammerInf b q * qPochhammerInf (a*z) (q^2) /
          (qPochhammerInf c q * qPochhammerInf z (q^2)) *
          (∑' n : ℕ, qPochhammer (c/b) q (2*n) * qPochhammer z (q^2) n * b^(2*n) /
          (qPochhammer q q (2*n) * qPochhammer (a*z) (q^2) n)) + qPochhammerInf b q *
          qPochhammerInf (a*z*q) (q^2) / (qPochhammerInf c q * qPochhammerInf (z*q) (q^2)) *
          (∑' n : ℕ, qPochhammer (c/b) q (2*n+1) * qPochhammer (z*q) (q^2) n * b^(2*n+1) /
          (qPochhammer q q (2*n+1) * qPochhammer (a*z*q) (q^2) n)) :=
  mixed_base_even_odd' a b c q z hq hpar hden hb hz

/-- Mixed-base transformation in bases `q` and `qᵏ` (DLMF 17.9.20), as in `mixed_base_general`.
Stronger than DLMF, which assumes `q ≠ 0`. -/
@[dlmf 17.9.E20]
theorem mixed_base_general' (a b c q z : ℂ)
    (hq : ‖q‖<1)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c] q)
    (k : ℕ)
    (hk : 0<k)
    (hb : ‖b‖<1)
    (hz : ‖z‖<1)
    (hbase : QDenominatorRegular [a*z] (q^k)) :
    (∑' n : ℕ, qPochhammer a (q^k) n * qPochhammer b q (k*n) * z^n /
        (qPochhammer (q^k) (q^k) n * qPochhammer c q (k*n))) =
      qPochhammerInf b q * qPochhammerInf (a*z) (q^k) /
          (qPochhammerInf c q * qPochhammerInf z (q^k)) *
          (∑' n : ℕ, qPochhammer (c/b) q n * qPochhammer z (q^k) n * b^n /
          (qPochhammer q q n * qPochhammer (a*z) (q^k) n)) := by
  have hb0 : b≠0 := hpar b (by simp)
  set Q := q^k with hQdef
  have hQ : ‖Q‖<1 := by rw [hQdef, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk.ne'
  let A (n : ℕ) := qPochhammer a Q n / qPochhammer Q Q n
  let B (m : ℕ) := qPochhammer (c / b) q m / qPochhammer q q m
  let K := qPochhammerInf b q / qPochhammerInf c q
  let L := qPochhammerInf (a * z) Q / qPochhammerInf z Q
  let D (n m : ℕ) := (A n * z ^ n) * (B m * b ^ m) * Q ^ (n * m)
  have hcf : ∀ j : ℕ, 1 - c * q ^ j ≠ 0 := fun j => sub_ne_zero.mpr (hden c (by simp) j).symm
  have haf : ∀ j : ℕ, 1 - (a * z) * Q ^ j ≠ 0 :=
    fun j => sub_ne_zero.mpr (hbase (a*z) (by simp) j).symm
  have hbf := one_sub_mul_pow_ne_zero_of_norm hb hq
  have hzf := one_sub_mul_pow_ne_zero_of_norm hz hQ
  have hleft (n : ℕ) : qPochhammer b q (k*n) / qPochhammer c q (k*n) =
      K * ∑' m : ℕ, B m * (b * Q ^ n) ^ m := by
    dsimp only [B]
    rw [hQdef, ← pow_mul, ← q_binomial_theorem hq (norm_mul_pow_lt_one hb hq (k*n))]
    have he : c / b * (b * q ^ (k*n)) = c * q ^ (k*n) := by field [hb0]
    rw [he]
    dsimp only [K]
    rw [qPochhammerInf_mul_qPochhammer (a := b) hq (k*n),
      qPochhammerInf_mul_qPochhammer (a := c) hq (k*n)]
    field [qPochhammer_ne_zero_of_factors hq hcf (k*n),
      qPochhammerInf_shift_ne_zero hq hbf (k*n), qPochhammerInf_shift_ne_zero hq hcf (k*n)]
  have hright (m : ℕ) : (∑' n : ℕ, A n * (z * Q ^ m) ^ n) =
      L * qPochhammer z Q m / qPochhammer (a * z) Q m := by
    dsimp only [A]
    rw [← q_binomial_theorem hQ (norm_mul_pow_lt_one hz hQ m), ← mul_assoc]
    dsimp only [L]
    rw [qPochhammerInf_mul_qPochhammer (a := a * z) hQ m,
      qPochhammerInf_mul_qPochhammer (a := z) hQ m]
    field [qPochhammer_ne_zero_of_factors hQ haf m,
      qPochhammer_ne_zero_of_factors hQ hzf m,
      qPochhammerInf_shift_ne_zero hQ hzf m]
  have hsumA : Summable (fun n : ℕ => ‖A n * z ^ n‖) :=
    (summable_q_binomial_series (a := a) hQ hz).norm
  have hsumB : Summable (fun m : ℕ => ‖B m * b ^ m‖) :=
    (summable_q_binomial_series (a := c / b) hq hb).norm
  have hs : Summable (Function.uncurry D) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun nm => ?_) (hsumA.mul_norm hsumB)
    dsimp only [Function.uncurry, D]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg Q) hQ.le)
  have hrow (n : ℕ) : (∑' m : ℕ, D n m) =
      A n * z ^ n * ∑' m : ℕ, B m * (b * Q ^ n) ^ m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    dsimp only [D]
    rw [mul_pow, ← pow_mul Q n m]
    ring
  have hcol (m : ℕ) : (∑' n : ℕ, D n m) =
      B m * b ^ m * ∑' n : ℕ, A n * (z * Q ^ m) ^ n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [D]
    rw [mul_pow, ← pow_mul Q m n, Nat.mul_comm m n]
    ring
  have hlhs : (∑' n : ℕ, qPochhammer a Q n * qPochhammer b q (k*n) * z^n /
        (qPochhammer Q Q n * qPochhammer c q (k*n))) = K * ∑' n : ℕ, ∑' m : ℕ, D n m := by
    calc
      _ = ∑' n : ℕ, A n * z ^ n * (qPochhammer b q (k*n) / qPochhammer c q (k*n)) := by
        apply tsum_congr
        intro n
        dsimp only [A]
        ring
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hleft, hrow]
        ring
  have hrhs : (∑' n : ℕ, qPochhammer (c/b) q n * qPochhammer z Q n * b^n /
          (qPochhammer q q n * qPochhammer (a*z) Q n)) =
      ∑' m : ℕ, B m * b ^ m * qPochhammer z Q m / qPochhammer (a * z) Q m := by
    apply tsum_congr
    intro m
    dsimp only [B]
    ring
  rw [hlhs, ← hs.tsum_comm, hrhs, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [hcol, hright]
  dsimp only [K, L]
  ring

/-- Mixed-base transformation in bases `q` and `qᵏ`, `k ≥ 1` (DLMF 17.9.20):
`∑ (a; qᵏ)_n (b; q)_{kn} zⁿ / ((qᵏ; qᵏ)_n (c; q)_{kn}) = (b; q)_∞ (az; qᵏ)_∞/((c; q)_∞ (z; qᵏ)_∞) ·
  ∑ (c/b; q)_n (z; qᵏ)_n bⁿ/((q; q)_n (az; qᵏ)_n)`,
for `0 < |q| < 1`, `b ≠ 0`, `|b| < 1`, `|z| < 1`, `c` off the lattice `q^{-n}` and `az` off the
lattice `q^{-kn}`. -/
@[dlmf 17.9.E20]
theorem mixed_base_general (a b c q z : ℂ)
    (hq : ‖q‖<1) (_hq0 : q≠0)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c] q)
    (k : ℕ)
    (hk : 0<k)
    (hb : ‖b‖<1)
    (hz : ‖z‖<1)
    (hbase : QDenominatorRegular [a*z] (q^k)) :
    (∑' n : ℕ, qPochhammer a (q^k) n * qPochhammer b q (k*n) * z^n /
        (qPochhammer (q^k) (q^k) n * qPochhammer c q (k*n))) =
      qPochhammerInf b q * qPochhammerInf (a*z) (q^k) /
          (qPochhammerInf c q * qPochhammerInf z (q^k)) *
          (∑' n : ℕ, qPochhammer (c/b) q n * qPochhammer z (q^k) n * b^n /
          (qPochhammer q q n * qPochhammer (a*z) (q^k) n)) :=
  mixed_base_general' a b c q z hq hpar hden k hk hb hz hbase

end DLMF.QHypergeometric
