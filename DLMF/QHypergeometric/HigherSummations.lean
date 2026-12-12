/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.BaileyIdentities
public import DLMF.QHypergeometric.Basic.Series
import DLMF.QHypergeometric.WhippleSummation
import DLMF.QHypergeometric.QuadraticSummation
import DLMF.QHypergeometric.QuadraticCompanion
import DLMF.QHypergeometric.PfaffSaalschutz
import DLMF.QHypergeometric.ParitySummation
import DLMF.QSeries.QExponential
import DLMF.QSeries.Saalschutz
import DLMF.QHypergeometric.Basic.ShiftedFactorials
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Higher basic summations (DLMF §17.7)

This file proves the summation formulas of DLMF §17.7 (the `₂φ₂` sums 17.7.1–17.7.3 are in
`DLMF.QHypergeometric.TwoPhiTwoSums`): the `q`-Pfaff–Saalschütz
and `q`-Dixon sums and the very-well-poised `₄φ₃`, `₆φ₅` and `₈φ₇` sums. The
`q`-Karlsson–Minton formulas and the bibasic sums 17.7.18–17.7.23 are in
`DLMF.QHypergeometric.HigherSummations.KarlssonMintonAndBibasic`.

## Main definitions

* `qMintonUpper`, `qMintonLower`, `qMintonWeight`: the parameters of the `q`-Karlsson–Minton
  formulas.
* `sixTerm`: the terms of the terminating very-well-poised `₆φ₅` sum.

## Main results

* `q_pfaff_saalschutz`, `nonterminating_saalschutz`: DLMF 17.7.4–17.7.5.
* `q_dixon_terminating`: the terminating `q`-Dixon sum (DLMF 17.7.6), collected in
  `DLMF.QHypergeometric.Dixon` with its cancelled-product extension.
* `eight_phi_seven_quadratic_sum`, `four_phi_three_parity`, `eight_phi_seven_even_sum`,
  `four_phi_three_infinite_product`: DLMF 17.7.8–17.7.11 (the `₄φ₃` sum 17.7.7 is
  `four_phi_three_sum` in `DLMF.QHypergeometric.VeryWellPoisedSums`).
* `four_phi_three_base_square_first`, `four_phi_three_base_square_second`:
  DLMF 17.7.12–17.7.13.
* `jackson_eight_phi_seven`: Jackson's `₈φ₇` summation (DLMF 17.7.14).
* `six_phi_five_terminating`, `nonterminating_eight_phi_seven`: DLMF 17.7.16–17.7.17; the
  nonterminating `₆φ₅` sum 17.7.15 is `six_phi_five_sum` in
  `DLMF.QHypergeometric.VeryWellPoisedSums`.

## Implementation notes

Finite sums retain parameter poles occurring only after the final retained term. Infinite
sums retain their actual convergence disks. Cleared products handle regular zero upper
parameters without evaluating `0` times an infinite product quotient.
-/

public noncomputable section
open Complex Filter Finset Set DLMF.QSeries
open scoped Real Topology
namespace DLMF.QHypergeometric

/-- Shifted upper parameters for the q-Karlsson–Minton formulas. -/
@[expose]
def qMintonUpper (p : List (ℂ × ℕ)) (q : ℂ) : List ℂ := p.map fun x => x.1*q^x.2

/-- The defining formula of `qMintonUpper`. -/
theorem qMintonUpper_def (p : List (ℂ × ℕ)) (q : ℂ) :
    qMintonUpper p q = p.map fun x => x.1*q^x.2 := rfl

/-- The corresponding unshifted lower parameters. -/
@[expose]
def qMintonLower (p : List (ℂ × ℕ)) : List ℂ := p.map Prod.fst

/-- The defining formula of `qMintonLower`. -/
theorem qMintonLower_def (p : List (ℂ × ℕ)) :
    qMintonLower p = p.map Prod.fst := rfl

/-- Total nonnegative parameter displacement. -/
@[expose]
def qMintonWeight (p : List (ℂ × ℕ)) : ℕ := (p.map Prod.snd).sum

/-- The defining formula of `qMintonWeight`. -/
theorem qMintonWeight_def (p : List (ℂ × ℕ)) :
    qMintonWeight p = (p.map Prod.snd).sum := rfl

/-- The square-root-product cancellation in the four-phi-three sum. -/
@[expose]
def qFourPhiThreeValue (a b c q : ℂ) : ℂ :=
  let r := Complex.sqrt a
  let t := Complex.sqrt q
  qPochhammerListInf [r*t,-r*t,-r*q,q*r/b,q*r/c,a*q/(b*c)] q/
    qPochhammerListInf [a*q/b,a*q/c,q*r/(b*c)] q

/-- The defining formula of `qFourPhiThreeValue`. -/
theorem qFourPhiThreeValue_def (a b c q : ℂ) :
    qFourPhiThreeValue a b c q = let r := Complex.sqrt a
      let t := Complex.sqrt q
      qPochhammerListInf [r*t,-r*t,-r*q,q*r/b,q*r/c,a*q/(b*c)] q/
        qPochhammerListInf [a*q/b,a*q/c,q*r/(b*c)] q := rfl

/-- Pointwise definedness of integer shifted factorials before taking ratios. -/
@[expose]
def QIntPochhammerListDefined (p : List ℂ) (q : ℂ) (k : ℤ) : Prop :=
  0≤k ∨ ∀ a∈p, qPochhammer (a*q^k) q (-k).toNat≠0

/-- The defining condition of `QIntPochhammerListDefined`. -/
theorem qIntPochhammerListDefined_iff (p : List ℂ) (q : ℂ) (k : ℤ) :
    QIntPochhammerListDefined p q k ↔ 0≤k ∨ ∀ a∈p, qPochhammer (a*q^k) q (-k).toNat≠0 := Iff.rfl

attribute [local fun_prop] continuous_qPochhammer

/-- The nonterminating q-Saalschütz sum, combining two balanced `3φ2` series at argument `q` (DLMF
17.7.E5). -/
@[dlmf 17.7.E5]
theorem nonterminating_saalschutz {a b c e f q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (he : e≠0) (hf : f≠0) (hbal : e*f=a*b*c*q)
    (hd : QDenominatorRegular [e,f,q^2/e,q*f/e,e/q,a*q/e,b*q/e,c*q/e] q) :
    qPhi [a,b,c] [e,f] q q+
      qPochhammerListInf [q/e,a,b,c,q*f/e] q/qPochhammerListInf [e/q,a*q/e,b*q/e,c*q/e,f] q*
        qPhi [a*q/e,b*q/e,c*q/e] [q^2/e,q*f/e] q q=
      qPochhammerListInf [q/e,f/a,f/b,f/c] q/qPochhammerListInf [a*q/e,b*q/e,c*q/e,f] q := by
  sorry

/-- A quadratic very-well-poised `8φ7` summation with `ℓ = -c√(ab/q)` (DLMF 17.7.E8). -/
@[dlmf 17.7.E8]
theorem eight_phi_seven_quadratic_sum {a b c q ell : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hc : c≠0)
    (hell : ell= -c*Complex.sqrt (a*b/q)) (hz : ‖ell*q‖<‖a*b‖)
    (hd : QDenominatorRegular
        [Complex.sqrt ell, -Complex.sqrt ell, ell*q/a, ell*q/b, ell*q/c, -ell*q/c, c^2] q) :
    qPhi [ell,q*Complex.sqrt ell,-q*Complex.sqrt ell,a,b,c,-c,ell*q/c^2]
      [Complex.sqrt ell,-Complex.sqrt ell,ell*q/a,ell*q/b,ell*q/c,-ell*q/c,c^2] q (-ell*q/(a*b))=
      qPochhammerListInf [ell*q,c^2/ell] q*qPochhammerListInf [a*q,b*q,c^2*q/a,c^2*q/b] (q^2)/
        (qPochhammerListInf [ell*q/a, ell*q/b] q*qPochhammerListInf
            [q, a*b*q, c^2*q, c^2*q/(a*b)] (q^2)) := by
  sorry

/-- A terminating `4φ3` summation at argument `q` whose value depends on the parity of `n` (DLMF
17.7.E9). -/
@[dlmf 17.7.E9]
theorem four_phi_three_parity {a c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hd : QDenominatorRegularThrough [Complex.sqrt (a*q),-Complex.sqrt (a*q),c^2] q n) :
    qPhi [q^(-(n:ℤ)),a*q^n,c,-c] [Complex.sqrt (a*q),-Complex.sqrt (a*q),c^2] q q=
      if Odd n then 0 else qPochhammer q (q^2) (n/2)*
        ((range (n/2)).prod (fun j => c^2-a*q^(2*j+1)))/
        qPochhammerList [a*q,c^2*q] (q^2) (n/2) := by
  exact ParitySummation.four_phi_three_parity hq0 hq n hd

/-- A very-well-poised `8φ7` summation with parameters built from `-c` (DLMF 17.7.E10). -/
@[dlmf 17.7.E10]
theorem eight_phi_seven_even_sum {a c d q : ℂ} (ha : a≠0) (hd0 : d≠0) (hq : ‖q‖<1) (hc : ‖c‖<1)
    (hd : QDenominatorRegular [Complex.sqrt (-c),-Complex.sqrt (-c),-c*q/a,-a*c,-q,c*q/d,c*d] q) :
    qPhi [-c,q*Complex.sqrt (-c),-q*Complex.sqrt (-c),a,q/a,c,-d,-q/d]
      [Complex.sqrt (-c),-Complex.sqrt (-c),-c*q/a,-a*c,-q,c*q/d,c*d] q c=
      qPochhammerListInf [-c,-c*q] q*qPochhammerListInf [a*c*d,a*c*q/d,c*d*q/a,c*q^2/(a*d)] (q^2)/
        qPochhammerListInf [c*d,c*q/d,-a*c,-c*q/a] q := by
  sorry

/-- A terminating balanced `4φ3` with parameters `q^(-n), q^(n+1), c, -c` summed by infinite
products (DLMF 17.7.E11). -/
@[dlmf 17.7.E11]
theorem four_phi_three_infinite_product {c e q : ℂ} (he : e≠0) (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hd : QDenominatorRegular [e,c^2*q/e,-q] q) :
    qPhi [q^(-(n:ℤ)),q^(n+1),c,-c] [e,c^2*q/e,-q] q q=
      q^((n+1).choose 2)*qPochhammerListInf
          [e*q^(-(n:ℤ)), e*q^(n+1), c^2*q^(1-(n:ℤ))/e, c^2*q^(n+2)/e] (q^2)/
        qPochhammerListInf [e,c^2*q/e] q := by
  exact WhippleSummation.four_phi_three_infinite_product he hq0 hq n hd

/-- The cleared product retains the regular upper parameter a=0. -/
@[dlmf 17.7.E12]
theorem four_phi_three_base_square_first {a b q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hd : QDenominatorRegularThrough [b,b*q,a^2*q^2] (q^2) n) :
    qPhi [a,a*q,b^2*q^(2*n),q^(-(2*n:ℤ))] [b,b*q,a^2*q^2] (q^2) (q^2)=
      qPochhammer (-q) q n*((range n).prod (fun j => a-b*q^j))/qPochhammerList [-a*q,b] q n := by
  exact QuadraticSummation.first_quadratic_sum hq0 hq n hd

/-- The n=0 removable quotient is 1, and the cleared product retains a=0. -/
@[dlmf 17.7.E13]
theorem four_phi_three_base_square_second {a b q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hd : QDenominatorRegularThrough [b,b*q,a^2] (q^2) n) :
    qPhi [a,a*q,b^2*q^(2*(n:ℤ)-2),q^(-(2*n:ℤ))] [b,b*q,a^2] (q^2) (q^2)=
      if n=0 then 1 else qPochhammer (-q) q n*((range n).prod (fun j => a-b*q^j))*(1-b*q^((n:ℤ)-1))/
        (qPochhammerList [-a,b] q n*(1-b*q^(2*(n:ℤ)-1))) := by
  exact QuadraticCompanion.second_quadratic_sum hq0 hq n hd

/-- The very-well-poised factor of an `₈φ₇` term as the unit-Bailey numerator. -/
theorem veryWellPoised_factor_eq_unitD {a q : ℂ} (k : ℕ) (hk : k = 0 ∨ (a ≠ 1 ∧
    qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k ≠ 0)) :
    qPochhammer a q k * qPochhammer (q*Complex.sqrt a) q k * qPochhammer (-q*Complex.sqrt a) q k /
      (qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k) =
    DLMF.QSeries.Bailey.unitD a q k := by
  rcases hk with rfl | ⟨ha, hk⟩
  · simp [DLMF.QSeries.Bailey.unitD]
  have hs : (Complex.sqrt a)^2 = a := by
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]; norm_num
  have h1 := DLMF.QSeries.Bailey.qPochhammer_sqrt_factor (q := q) hs k
  have h2 := DLMF.QSeries.Bailey.qPochhammer_mul_one_sub_pow a q k
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  rw [div_eq_iff hk]
  apply mul_left_cancel₀ h1a
  linear_combination qPochhammer a q k * h1 + qPochhammer (Complex.sqrt a) q k *
    qPochhammer (-Complex.sqrt a) q k * h2

/-- Jackson's `₈φ₇` terms are the rational terms of Watson's transformation. -/
private lemma qPhiTerm_jackson_eq_watsonR8 {a b c d e q : ℂ} (hq0 : q≠0) (n : ℕ)
    (hbcde : b*c*d*e≠0) (hbal : a^2*q=b*c*d*e*q^(-(n:ℤ))) (k : ℕ)
    (hk : k = 0 ∨ (a ≠ 1 ∧
      qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k ≠ 0)) :
    qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q^(n+1)] q q k =
    DLMF.QSeries.Bailey.watsonR8 a b c d e q n k := by
  have hz : a^2*q^2*q^n/(b*c*d*e) = q := by
    rw [div_eq_iff hbcde]
    have : a^2*q = b*c*d*e*q^(-(n:ℤ)) := hbal
    rw [zpow_neg, zpow_natCast] at this
    field_simp at this
    linear_combination q*this
  have hu := veryWellPoised_factor_eq_unitD k hk
  set R := qPochhammer b q k * qPochhammer c q k * qPochhammer d q k * qPochhammer e q k *
      qPochhammer (q^(-(n:ℤ))) q k / (qPochhammer (a*q/b) q k * qPochhammer (a*q/c) q k *
      qPochhammer (a*q/d) q k * qPochhammer (a*q/e) q k * qPochhammer (a*q^(n+1)) q k *
      qPochhammer q q k) * q^k with hR
  calc _ = qPochhammer a q k * qPochhammer (q*Complex.sqrt a) q k *
        qPochhammer (-q*Complex.sqrt a) q k /
        (qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k) * R := by
        simp only [qPhiTerm, qPhiExponent, qPochhammerList, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil, hR]
        norm_num
        ring
    _ = _ := by
        rw [hu, hR, DLMF.QSeries.Bailey.watsonR8, hz, zpow_neg, zpow_natCast, inv_pow,
          show a*q^(n+1) = a*q*q^n by ring]
        ring

/-- Jackson's sum when Watson's balanced `₄φ₃` has a regular cancelled parameter. -/
private lemma jackson_sum_of_regular {a b c d e q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hb : b≠0) (hc : c≠0) (hd : d≠0) (he : e≠0) (hbal : a^2*q=b*c*d*e*q^(-(n:ℤ)))
    (hS : qPochhammer (Complex.sqrt a) q n * qPochhammer (-Complex.sqrt a) q n ≠ 0)
    (hB : qPochhammer (a*q/b) q n ≠ 0) (hC : qPochhammer (a*q/c) q n ≠ 0)
    (hD : qPochhammer (a*q/d) q n ≠ 0) (hE : qPochhammer (a*q/e) q n ≠ 0)
    (hN : qPochhammer (a*q^(n+1)) q n ≠ 0) (hY : qPochhammer (a*q/(b*c)) q n ≠ 0) :
    ∑ k ∈ range (n+1), qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q^(n+1)] q q k =
    qPochhammerList [a*q,a*q/(b*c),a*q/(b*d),a*q/(c*d)] q n/
        qPochhammerList [a*q/b,a*q/c,a*q/d,a*q/(b*c*d)] q n := by
  have hqn : q^(-(n:ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hbal
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) he) hqn) hbal.symm
  have hbcde : b*c*d*e ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) he
  -- Step A: the terms are Watson's rational terms
  have hA : ∀ k ∈ range (n+1), qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q^(n+1)] q q k =
      DLMF.QSeries.Bailey.watsonR8 a b c d e q n k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine qPhiTerm_jackson_eq_watsonR8 hq0 n hbcde hbal k ?_
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exact Or.inl h0
    · right
      have h1 : qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k ≠ 0 :=
        mul_ne_zero (qPochhammer_ne_zero_of_le (left_ne_zero_of_mul hS) hkn)
          (qPochhammer_ne_zero_of_le (right_ne_zero_of_mul hS) hkn)
      refine ⟨fun h1a => ?_, h1⟩
      have h2 : qPochhammer (Complex.sqrt a) q 1 * qPochhammer (-Complex.sqrt a) q 1 ≠ 0 :=
        mul_ne_zero (qPochhammer_ne_zero_of_le (left_ne_zero_of_mul hS) (by omega))
          (qPochhammer_ne_zero_of_le (right_ne_zero_of_mul hS) (by omega))
      have hs : (Complex.sqrt a)^2 = a := by
        rw [Complex.sqrt, ← Complex.cpow_nat_mul]; norm_num
      apply h2
      simp only [qPochhammer_one]
      linear_combination -hs - h1a
  have hYeq : d*e*q⁻¹^n/a = a*q/(b*c) := by
    rw [zpow_neg, zpow_natCast] at hbal
    rw [inv_pow]
    field_simp
    field_simp at hbal
    linear_combination -hbal
  have hW := DLMF.QSeries.Bailey.watson_transformation_rational n ha hb hc hd he hq0
      (fun m _ => qPochhammer_self_ne_zero hq m)
    hB hC hD hE (by rw [hYeq]; exact hY) (by rw [show a*q*q^n = a*q^(n+1) by ring]; exact hN)
  rw [sum_congr rfl hA, hW]
  have hXeq : d*e*q^(1-(n:ℤ))/(a*q/b) = a*q/c := by
    rw [zpow_sub₀ hq0, zpow_one, zpow_natCast]
    rw [zpow_neg, zpow_natCast] at hbal
    field_simp
    field_simp at hbal
    linear_combination -hbal
  have hCs : ∀ k ∈ range (n+1), DLMF.QSeries.Bailey.watsonR4 a b c d e q n k =
      saalTerm d e (a*q/b) q n k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hYk : qPochhammer (a*q/(b*c)) q k ≠ 0 := qPochhammer_ne_zero_of_le hY hkn
    rw [DLMF.QSeries.Bailey.watsonR4, hYeq, saalTerm, hXeq]
    simp only [zpow_neg, zpow_natCast, inv_pow]
    field_simp
  rw [sum_congr rfl hCs, PfaffSaalschutz.sum_eq_cleared_value
    (div_ne_zero (mul_ne_zero ha hq0) hb) hq0 hq n hB
    (by rw [hXeq]; exact hC), saalValue]
  have e2 : a*q/b/e = c*d/a*q^(-(n:ℤ)) := by field_simp; linear_combination hbal
  have e3 : a*q/b/(d*e) = c/a*q^(-(n:ℤ)) := by field_simp; linear_combination hbal
  have e4 : a*q/(d*e) = b*c/a*q^(-(n:ℤ)) := by field_simp; linear_combination hbal
  have e5 : a*q/e = b*c*d/a*q^(-(n:ℤ)) := by field_simp; linear_combination hbal
  rw [PfaffSaalschutz.prod_sub_mul_pow_eq_pow_mul_qPochhammer hd,
    PfaffSaalschutz.prod_sub_mul_pow_eq_pow_mul_qPochhammer he,
      PfaffSaalschutz.prod_sub_mul_pow_eq_pow_mul_qPochhammer (mul_ne_zero hd he), e2, e3, e4,
    qPochhammer_shift_negative (div_ne_zero (mul_ne_zero hc hd) ha) hq0,
    qPochhammer_shift_negative (div_ne_zero hc ha) hq0,
    qPochhammer_shift_negative (div_ne_zero (mul_ne_zero hb hc) ha) hq0,
    show a*q/b/d = a*q/(b*d) by ring]
  rw [e5, qPochhammer_shift_negative (div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) ha) hq0]
    at hE
  rw [e5, qPochhammer_shift_negative (div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) ha) hq0]
  have hE' := left_ne_zero_of_mul (left_ne_zero_of_mul hE)
  rw [show q/(c*d/a) = a*q/(c*d) by field_simp, show q/(c/a) = a*q/c by field_simp,
    show q/(b*c/a) = a*q/(b*c) by field_simp, show q/(b*c*d/a) = a*q/(b*c*d) by field_simp] at *
  simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hC0 : q^(-(n.choose 2:ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  simp only [neg_div]
  rw [neg_pow (c*d/a/q), neg_pow (c/a/q), neg_pow (b*c/a/q), neg_pow (b*c*d/a/q)]
  simp only [div_pow, mul_pow]
  have hm1 : ((-1:ℂ))^n ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize qPochhammer (a*q) q n = P1 at *
  generalize qPochhammer (a*q/(b*c)) q n = P2 at *
  generalize qPochhammer (a*q/d) q n = P3 at *
  generalize qPochhammer (a*q/(b*c*d)) q n = P4 at *
  generalize qPochhammer (a*q/(b*d)) q n = P5 at *
  generalize qPochhammer (a*q/(c*d)) q n = P6 at *
  generalize qPochhammer (a*q/b) q n = P7 at *
  generalize qPochhammer (a*q/c) q n = P8 at *
  generalize q^(-(n.choose 2:ℤ)) = Z at *
  generalize ((-1:ℂ))^n = M at *
  field_simp

/-- Away from one point, `1 - X/t` has no zeros near a nonzero point. -/
private lemma eventually_one_sub_div_ne (X b : ℂ) (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] b, 1 - X/t ≠ 0 := by
  by_cases h : 1 - X/b = 0
  · have hX : X = b := by field_simp at h; linear_combination -h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds hb)] with t ht ht0
    rw [hX]
    intro h'
    apply ht
    rw [Set.mem_singleton_iff]
    field_simp at h'
    linear_combination h'
  · have hc : ContinuousAt (fun t : ℂ => 1 - X/t) b := by fun_prop (disch := exact hb)
    exact nhdsWithin_le_nhds (hc.eventually_ne h)

/-- `(aq/(tc);q)_n` is nonzero for `t` near, but distinct from, a nonzero point. -/
private lemma eventually_qPochhammer_div_mul_ne_zero (a c q b : ℂ) (n : ℕ) (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] b, qPochhammer (a*q/(t*c)) q n ≠ 0 := by
  have h := (Finset.eventually_all (range n)).mpr fun j _ =>
    eventually_one_sub_div_ne (a*q*q^j/c) b hb
  filter_upwards [h, nhdsWithin_le_nhds (eventually_ne_nhds hb)] with t ht ht0
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  intro j hj
  have := ht j hj
  by_cases hc : c = 0
  · simp [hc]
  · convert this using 2; field_simp

/-- Nonvanishing of a list of shifted factorials passes to shorter lengths. -/
theorem qPochhammerList_ne_zero_of_le {q : ℂ} {k n : ℕ} (hk : k ≤ n) :
    ∀ l : List ℂ, qPochhammerList l q n ≠ 0 → qPochhammerList l q k ≠ 0
  | [], _ => by simp [qPochhammerList]
  | x :: l, h => by
    simp only [qPochhammerList, List.map_cons, List.prod_cons] at h ⊢
    exact mul_ne_zero (qPochhammer_ne_zero_of_le (left_ne_zero_of_mul h) hk)
      (qPochhammerList_ne_zero_of_le hk l (right_ne_zero_of_mul h))

/-- In Jackson's sum, `(aq/(bcd);q)_n ≠ 0` follows from `(aq/e;q)_n ≠ 0` by the balance. -/
private lemma qPochhammer_div_mul_mul_ne_zero_of_balanced {a b c d e q : ℂ} (hq0 : q≠0) (n : ℕ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hd : d≠0) (he : e≠0) (hbal : a^2*q=b*c*d*e*q^(-(n:ℤ))) (hE : qPochhammer (a*q/e) q n ≠ 0) :
    qPochhammer (a*q/(b*c*d)) q n ≠ 0 := by
  have e5 : a*q/e = b*c*d/a*q^(-(n:ℤ)) := by field_simp; linear_combination hbal
  rw [e5, qPochhammer_shift_negative (div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) ha) hq0,
    show q/(b*c*d/a) = a*q/(b*c*d) by field_simp] at hE
  exact left_ne_zero_of_mul (left_ne_zero_of_mul hE)

/-- Jackson's terminating very-well-poised balanced `8φ7` summation (DLMF 17.7.E14). -/
@[dlmf 17.7.E14]
theorem jackson_eight_phi_seven {a b c d e q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ)
    (hbcd : b*c*d≠0) (he : e≠0) (hbal : a^2*q=b*c*d*e*q^(-(n:ℤ)))
    (hd : QDenominatorRegularThrough
        [Complex.sqrt a, -Complex.sqrt a, a*q/b, a*q/c, a*q/d, a*q/e, a*q^(n+1)] q n) :
    qPhi [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q^(n+1)] q q=
      qPochhammerList [a*q,a*q/(b*c),a*q/(b*d),a*q/(c*d)] q n/
        qPochhammerList [a*q/b,a*q/c,a*q/d,a*q/(b*c*d)] q n := by
  have hb : b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc : c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hbcd
  have hqn : q^(-(n:ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hbal
    exact (mul_ne_zero (mul_ne_zero hbcd he) hqn) hbal.symm
  have hdd := hd
  simp only [QDenominatorRegularThrough, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ne_eq, mul_eq_zero, not_or] at hdd
  obtain ⟨hS1, hS2, hB, hC, hD, hE, hN⟩ := hdd
  rw [PfaffSaalschutz.qPhi_eq_sum_of_mem hq0 n (by simp)]
  by_cases hY : qPochhammer (a*q/(b*c)) q n ≠ 0
  · exact jackson_sum_of_regular hq0 hq n hb hc hd0 he hbal (mul_ne_zero hS1 hS2) hB hC hD hE hN hY
  set E : ℂ → ℂ := fun t => a^2*q*q^n/(t*c*d) with hEdef
  have hEb : e = E b := by
    simp only [hEdef]
    rw [zpow_neg, zpow_natCast] at hbal
    field_simp
    field_simp at hbal
    linear_combination -hbal
  have hE0 : ∀ t, t ≠ 0 → E t ≠ 0 := fun t ht => by
    simp only [hEdef]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hq0) (pow_ne_zero n hq0))
      (mul_ne_zero (mul_ne_zero ht hc) hd0)
  have hbalE : ∀ t, t ≠ 0 → a^2*q = t*c*d*E t*q^(-(n:ℤ)) := fun t ht => by
    simp only [hEdef, zpow_neg, zpow_natCast]
    field_simp
  subst hEb
  have hbcd' : b*c*d ≠ 0 := hbcd
  set g : ℂ → ℂ := fun t => (∑ k ∈ range (n+1),
      qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,t,c,d,E t,q^(-(n:ℤ))]
        [Complex.sqrt a,-Complex.sqrt a,a*q/t,a*q/c,a*q/d,a*q/E t,a*q^(n+1)] q q k) -
      qPochhammerList [a*q,a*q/(t*c),a*q/(t*d),a*q/(c*d)] q n/
        qPochhammerList [a*q/t,a*q/c,a*q/d,a*q/(t*c*d)] q n with hgdef
  suffices g b = 0 by simpa [hgdef, sub_eq_zero] using this
  have hcore : ∀ t, t ≠ 0 → qPochhammer (a*q/t) q n ≠ 0 → qPochhammer (a*q/E t) q n ≠ 0 →
      qPochhammer (a*q/(t*c)) q n ≠ 0 → g t = 0 := by
    intro t ht hBt hEt hYt
    simp only [hgdef, sub_eq_zero]
    exact jackson_sum_of_regular hq0 hq n ht hc hd0 (hE0 t ht) (hbalE t ht)
        (mul_ne_zero hS1 hS2) hBt hC
      hD hEt hN hYt
  have hEc : ContinuousAt E b := by simp only [hEdef]; fun_prop (disch := exact hbcd')
  have hEb0 := hE0 b hb
  have hBc : ContinuousAt (fun t : ℂ => qPochhammer (a*q/t) q n) b := by
    fun_prop (disch := exact hb)
  have hEtc : ContinuousAt (fun t : ℂ => qPochhammer (a*q/E t) q n) b := by
    fun_prop (disch := exact hEb0)
  have hev : g =ᶠ[𝓝[≠] b] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hb),
      nhdsWithin_le_nhds (hBc.eventually_ne hB), nhdsWithin_le_nhds (hEtc.eventually_ne hE),
      eventually_qPochhammer_div_mul_ne_zero a c q b n hb] with t h1 h2 h3 h4
    exact hcore t h1 h2 h3 h4
  have hbcdn := qPochhammer_div_mul_mul_ne_zero_of_balanced hq0 n ha hb hc hd0 hEb0 hbal hE
  have hg : ContinuousAt g b := by
    simp only [hgdef]
    refine ContinuousAt.sub ?_ ?_
    · refine tendsto_finsetSum _ fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hU := qPochhammerList_ne_zero_of_le hkn _ hd
      have hden : qPochhammerList [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/E b,
          a*q^(n+1)] q k * qPochhammer q q k ≠ 0 := mul_ne_zero hU (qPochhammer_self_ne_zero hq k)
      have hform : (fun t => qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,t,c,d,E t,q^(-(n:ℤ))]
          [Complex.sqrt a,-Complex.sqrt a,a*q/t,a*q/c,a*q/d,a*q/E t,a*q^(n+1)] q q k) =
          fun t => qPochhammerList [a,q*Complex.sqrt a,-q*Complex.sqrt a,t,c,d,E t,q^(-(n:ℤ))] q k /
            (qPochhammerList [Complex.sqrt a,-Complex.sqrt a,a*q/t,a*q/c,a*q/d,a*q/E t,a*q^(n+1)]
              q k * qPochhammer q q k) * q^k := by
        funext t
        simp only [qPhiTerm, qPhiExponent, List.length_cons, List.length_nil]
        norm_num
      show ContinuousAt (fun t => qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,t,c,d,E t,
        q^(-(n:ℤ))] [Complex.sqrt a,-Complex.sqrt a,a*q/t,a*q/c,a*q/d,a*q/E t,a*q^(n+1)] q q k) b
      rw [hform]
      refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ hden) continuousAt_const
      · simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        fun_prop
      · simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        fun_prop (disch := first | exact hb | exact hEb0)
    · have hden : qPochhammerList [a*q/b,a*q/c,a*q/d,a*q/(b*c*d)] q n ≠ 0 := by
        simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one]
        exact mul_ne_zero hB (mul_ne_zero hC (mul_ne_zero hD hbcdn))
      refine ContinuousAt.div ?_ ?_ hden
      · simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        fun_prop (disch := first | exact hb | exact mul_ne_zero hb hc | exact mul_ne_zero hb hd0)
      · simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        fun_prop (disch := first | exact hb | exact hbcd')
  have h1 : Tendsto g (𝓝[≠] b) (𝓝 (g b)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' hev.symm)

/-- The rational terms of the terminating very-well-poised `₆φ₅` sum. -/
@[expose]
def sixTerm (a b c q : ℂ) (n k : ℕ) : ℂ :=
  DLMF.QSeries.Bailey.unitD a q k * (qPochhammer b q k * qPochhammer c q k * qPochhammer (q^(-(n:ℤ))) q k) /
    (qPochhammer (a*q/b) q k * qPochhammer (a*q/c) q k * qPochhammer (a*q^(n+1)) q k *
      qPochhammer q q k) * (a*q^(n+1)/(b*c))^k

/-- The defining formula of `sixTerm`. -/
theorem sixTerm_def (a b c q : ℂ) (n k : ℕ) :
    sixTerm a b c q n k =
      DLMF.QSeries.Bailey.unitD a q k *
        (qPochhammer b q k * qPochhammer c q k * qPochhammer (q^(-(n:ℤ))) q k) /
        (qPochhammer (a*q/b) q k * qPochhammer (a*q/c) q k * qPochhammer (a*q^(n+1)) q k *
          qPochhammer q q k) * (a*q^(n+1)/(b*c))^k := rfl

/-- The terminating `₆φ₅` sum in rational form when `(aq;q)_{2n} ≠ 0`, from Bailey's lemma. -/
private lemma sum_sixTerm_of_qPochhammer_two_mul_ne_zero {a b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (n : ℕ) (hb : b≠0) (hc : c≠0)
    (hB : qPochhammer (a*q/b) q n ≠ 0) (hC : qPochhammer (a*q/c) q n ≠ 0)
    (haq : qPochhammer (a*q) q (n+n) ≠ 0) :
    ∑ k ∈ range (n+1), sixTerm a b c q n k =
      qPochhammer (a*q) q n * qPochhammer (a*q/(b*c)) q n /
        (qPochhammer (a*q/b) q n * qPochhammer (a*q/c) q n) := by
  have hqq : ∀ m, qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq
  have h := DLMF.QSeries.Bailey.bailey_relation (a := a) (q := q) (n := n) (rho1 := b) (rho2 := c)
    (α := DLMF.QSeries.Bailey.unitAlpha a q) (β := fun k => if k = 0 then 1 else 0)
    (fun k hk => DLMF.QSeries.Bailey.unit_pair a q k (fun m _ => hqq m)
      (qPochhammer_ne_zero_of_le haq (by omega))) hb hc (fun m _ => hqq m) haq hB hC
  rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)] at h
  have han : qPochhammer (a*q) q n ≠ 0 := qPochhammer_ne_zero_of_le haq (by omega)
  have key : ∀ k ∈ range (n+1), qPochhammer b q k * qPochhammer c q k *
      (a*q/(b*c))^k * DLMF.QSeries.Bailey.unitAlpha a q k / (qPochhammer (a*q/b) q k *
        qPochhammer (a*q/c) q k) / (qPochhammer q q (n-k) * qPochhammer (a*q) q (n+k)) =
      sixTerm a b c q n k / (qPochhammer q q n * qPochhammer (a*q) q n) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hQp : q^(1-(n:ℤ))/q = q^(-(n:ℤ)) := by
      rw [zpow_sub₀ hq0, zpow_one, zpow_neg]; field_simp
    have hNm : qPochhammer (q^(-(n:ℤ))) q k ≠ 0 :=
      PfaffSaalschutz.pochhammer_zpow_neg_ne_zero hq0 hq hkn
    have h2 := qPochhammer_sub_index hq0 hq0 hkn (by rw [hQp]; exact hNm)
    rw [hQp] at h2
    have h3 := qPochhammer_add (a*q) q n k
    rw [show a*q*q^n = a*q^(n+1) by ring] at h3
    have hBk := qPochhammer_ne_zero_of_le hB hkn
    have hCk := qPochhammer_ne_zero_of_le hC hkn
    have hNk : qPochhammer (a*q^(n+1)) q k ≠ 0 := by
      intro h0; apply haq
      rw [show n+n = (n+k) + (n-k) by omega, qPochhammer_add, h3, h0]; simp
    rw [h2, h3, DLMF.QSeries.Bailey.unitAlpha, sixTerm,
      show (-q/q) = -1 by field_simp]
    have hE : q^((k.choose 2:ℤ)-(n:ℤ)*k) = q^(k.choose 2) / q^(n*k) := by
      rw [zpow_sub₀ hq0]; norm_cast
    rw [hE]
    have hm1 : ((-1:ℂ))^k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hqk := hqq k
    have hc2 : q^(k.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hnk : q^(n*k) ≠ 0 := pow_ne_zero _ hq0
    simp only [div_pow, mul_pow, ← pow_mul]
    rw [show (n+1)*k = n*k + k by ring, pow_add]
    field_simp
    ring
  rw [sum_congr rfl key, ← sum_div] at h
  simp only [ite_true, pow_zero, mul_one, Nat.sub_zero, qPochhammer_zero, one_mul] at h
  have hqn := hqq n
  rw [eq_div_iff (mul_ne_zero hqn han)] at h
  rw [← h]
  field_simp

/-- Away from one point, `1 - tX` has no zeros near any point. -/
private lemma eventually_one_sub_mul_ne (X a : ℂ) : ∀ᶠ t in 𝓝[≠] a, 1 - t*X ≠ 0 := by
  by_cases h : 1 - a*X = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht h'
    apply ht
    rw [Set.mem_singleton_iff]
    have hX : X ≠ 0 := by rintro rfl; simp at h
    apply mul_right_cancel₀ hX
    linear_combination h - h'
  · have hc : ContinuousAt (fun t : ℂ => 1 - t*X) a := by fun_prop
    exact nhdsWithin_le_nhds (hc.eventually_ne h)

attribute [local fun_prop] DLMF.QSeries.Bailey.continuous_unitD

/-- The terminating `₆φ₅` sum in rational form for every regular `a`. -/
lemma sum_sixTerm_eq {a b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ) (hb : b≠0) (hc : c≠0)
    (hB : qPochhammer (a*q/b) q n ≠ 0) (hC : qPochhammer (a*q/c) q n ≠ 0)
    (hN : qPochhammer (a*q^(n+1)) q n ≠ 0) :
    ∑ k ∈ range (n+1), sixTerm a b c q n k =
      qPochhammer (a*q) q n * qPochhammer (a*q/(b*c)) q n /
        (qPochhammer (a*q/b) q n * qPochhammer (a*q/c) q n) := by
  set g : ℂ → ℂ := fun t => ∑ k ∈ range (n+1), sixTerm t b c q n k -
    qPochhammer (t*q) q n * qPochhammer (t*q/(b*c)) q n /
        (qPochhammer (t*q/b) q n * qPochhammer (t*q/c) q n) with hgdef
  suffices g a = 0 by simpa [hgdef, sub_eq_zero] using this
  have hBc : ContinuousAt (fun t : ℂ => qPochhammer (t*q/b) q n) a := by fun_prop
  have hCc : ContinuousAt (fun t : ℂ => qPochhammer (t*q/c) q n) a := by fun_prop
  have hNc : ContinuousAt (fun t : ℂ => qPochhammer (t*q^(n+1)) q n) a := by fun_prop
  have hev : g =ᶠ[𝓝[≠] a] fun _ => 0 := by
    have hA := (Finset.eventually_all (range (n+n))).mpr fun j _ =>
      eventually_one_sub_mul_ne (q*q^j) a
    filter_upwards [nhdsWithin_le_nhds (hBc.eventually_ne hB),
      nhdsWithin_le_nhds (hCc.eventually_ne hC), hA] with t h1 h2 h3
    simp only [hgdef, sub_eq_zero]
    refine sum_sixTerm_of_qPochhammer_two_mul_ne_zero hq0 hq n hb hc h1 h2 ?_
    rw [qPochhammer_eq_prod, prod_ne_zero_iff]
    intro j hj
    have := h3 j hj
    rwa [show t*q*q^j = t*(q*q^j) by ring]
  have hg : ContinuousAt g a := by
    simp only [hgdef]
    refine ContinuousAt.sub ?_ ?_
    · refine tendsto_finsetSum _ fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hden : qPochhammer (a*q/b) q k * qPochhammer (a*q/c) q k * qPochhammer (a*q^(n+1)) q k *
          qPochhammer q q k ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (qPochhammer_ne_zero_of_le hB hkn)
          (qPochhammer_ne_zero_of_le hC hkn)) (qPochhammer_ne_zero_of_le hN hkn))
          (qPochhammer_self_ne_zero hq k)
      have hbc : b*c ≠ 0 := mul_ne_zero hb hc
      show ContinuousAt (fun t => sixTerm t b c q n k) a
      simp only [sixTerm]
      fun_prop (disch := first | exact hden | exact hbc)
    · fun_prop (disch :=
          first | exact mul_ne_zero hB hC | exact hb | exact hc | exact mul_ne_zero hb hc)
  have h1 : Tendsto g (𝓝[≠] a) (𝓝 (g a)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' hev.symm)

/-- The terminating very-well-poised `6φ5` summation with upper parameter `q^(-n)` (DLMF
17.7.E16). -/
@[dlmf 17.7.E16]
theorem six_phi_five_terminating {a b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n : ℕ) (hbc : b*c≠0)
    (hd : QDenominatorRegularThrough [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q^(n+1)] q n) :
    qPhi [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q^(n+1)] q (a*q^(n+1)/(b*c))=
      qPochhammerList [a*q,a*q/(b*c)] q n/qPochhammerList [a*q/b,a*q/c] q n := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbc
  have hc : c ≠ 0 := right_ne_zero_of_mul hbc
  have hdd := hd
  simp only [QDenominatorRegularThrough, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ne_eq, mul_eq_zero, not_or] at hdd
  obtain ⟨hS1, hS2, hB, hC, hN⟩ := hdd
  rw [PfaffSaalschutz.qPhi_eq_sum_of_mem hq0 n (by simp)]
  have hterm : ∀ k ∈ range (n+1), qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,q^(-(n:ℤ))]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q^(n+1)] q (a*q^(n+1)/(b*c)) k =
      sixTerm a b c q n k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hk' : k = 0 ∨ (a ≠ 1 ∧
        qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k ≠ 0) := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · exact Or.inl h0
      · right
        refine ⟨fun h1a => ?_, mul_ne_zero (qPochhammer_ne_zero_of_le hS1 hkn)
          (qPochhammer_ne_zero_of_le hS2 hkn)⟩
        have h2 : qPochhammer (Complex.sqrt a) q 1 * qPochhammer (-Complex.sqrt a) q 1 ≠ 0 :=
          mul_ne_zero (qPochhammer_ne_zero_of_le hS1 (by omega))
            (qPochhammer_ne_zero_of_le hS2 (by omega))
        have hs : (Complex.sqrt a)^2 = a := by
          rw [Complex.sqrt, ← Complex.cpow_nat_mul]; norm_num
        apply h2
        simp only [qPochhammer_one]
        linear_combination -hs - h1a
    have hu := veryWellPoised_factor_eq_unitD k hk'
    calc _ = qPochhammer a q k * qPochhammer (q*Complex.sqrt a) q k *
          qPochhammer (-q*Complex.sqrt a) q k /
          (qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k) *
          ((qPochhammer b q k * qPochhammer c q k * qPochhammer (q^(-(n:ℤ))) q k) /
          (qPochhammer (a*q/b) q k * qPochhammer (a*q/c) q k * qPochhammer (a*q^(n+1)) q k *
            qPochhammer q q k) * (a*q^(n+1)/(b*c))^k) := by
          simp only [qPhiTerm, qPhiExponent, qPochhammerList, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
          norm_num
          ring
      _ = _ := by rw [hu, sixTerm]; ring
  rw [sum_congr rfl hterm, sum_sixTerm_eq hq0 hq n hb hc hB hC hN]
  simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- The nonterminating very-well-poised balanced `8φ7` summation (DLMF 17.7.E17). -/
@[dlmf 17.7.E17]
theorem nonterminating_eight_phi_seven {a b c d e f q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (habcdef : a*b*c*d*e*f≠0) (hbal : q*a^2=b*c*d*e*f)
    (hd : QDenominatorRegular [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q/f,
      b/Complex.sqrt a,-b/Complex.sqrt a,b*q/a,b*q/c,b*q/d,b*q/e,b*q/f,
      b*c/a,b*d/a,b*e/a,b*f/a,b^2*q/a] q) :
    qPhi [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e,f]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e,a*q/f] q q-
      b/a*qPochhammerListInf [a*q,c,d,e,f,b*q/a,b*q/c,b*q/d,b*q/e,b*q/f] q/
        qPochhammerListInf [a*q/b,a*q/c,a*q/d,a*q/e,a*q/f,b*c/a,b*d/a,b*e/a,b*f/a,b^2*q/a] q*
        qPhi [b^2/a,q*b/Complex.sqrt a,-q*b/Complex.sqrt a,b,b*c/a,b*d/a,b*e/a,b*f/a]
          [b/Complex.sqrt a,-b/Complex.sqrt a,b*q/a,b*q/c,b*q/d,b*q/e,b*q/f] q q=
      qPochhammerListInf [a*q,b/a,a*q/(c*d),a*q/(c*e),a*q/(c*f),a*q/(d*e),a*q/(d*f),a*q/(e*f)] q/
        qPochhammerListInf [a*q/c,a*q/d,a*q/e,a*q/f,b*c/a,b*d/a,b*e/a,b*f/a] q := by
  sorry

end DLMF.QHypergeometric
