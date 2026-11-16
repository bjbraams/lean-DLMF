/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Ramanujan
public import DLMF.QHypergeometric.Convergence
public import DLMF.QHypergeometric.QuintupleProduct
public import DLMF.QHypergeometric.VeryWellPoisedSums
public import DLMF.QHypergeometric.BaileyBilateral
public import DLMF.QHypergeometric.BaileySixSummation
public import DLMF.QHypergeometric.BaileySixBridge
import DLMF.QHypergeometric.BilateralParameterContinuity
import DLMF.QHypergeometric.BilateralEven

/-!
# Bilateral basic summations and continuation (DLMF §17.8)

This file proves the bilateral summation formulas of DLMF §17.8, from Ramanujan's `₁ψ₁` sum to
Bailey's `₆ψ₆` sum, together with the quintuple product identity, and shows that the product
sides continue the bilateral series analytically.

## Main definitions

* `qRamanujanValue`, `qBilateralTwoValue`, `qBilateralThreeValue`, `qBilateralFourValue`,
  `qBilateralSixValue`, `qBilateralEvenValue`: the product quotients of the summations.
* `qQuintupleExponent`: the integer triangular exponent in the quintuple product.

## Main results

* `ramanujan_one_psi_one`: Ramanujan's `₁ψ₁` summation for `|b/a| < |z| < 1` (DLMF 17.8.2).
* `quintuple_product`: the quintuple product identity (DLMF 17.8.3).
* `bilateral_two_sum`, `bilateral_three_sum`, `bilateral_four_sum`, `bilateral_six_sum`,
  `bilateral_even_sum`: DLMF 17.8.4–17.8.8.
* `ramanujan_continues`, `bilateral_two_continues`, `bilateral_three_continues`,
  `bilateral_four_continues`, `bilateral_six_continues`, `bilateral_even_continues`: the
  product sides continue the bilateral series analytically.

## Implementation notes

The series are asserted only on their convergence annuli. Analytic continuation is recorded
for their germs using TauCeti's `ContinuesInside` API, so a divergent `tsum` value is never
confused with the continued value. Cancelled product forms retain upper-parameter cases where
the displayed quotient has a removable `0/0`.

The `₃ψ₃` sum (DLMF 17.8.5) is the limit `a → 1` of the very-well-poised `₆φ₅` sum
`six_phi_five_sum`, taken after clearing the lower-parameter products so that the terms stay
bounded near `a = 1`.

For DLMF 17.8.8 the annulus of convergence additionally requires `|c/b²| < 1`. The weaker
printed inequality `|cq²/b²| < 1` describes a larger continuation region, not convergence of
the bilateral sum. The Jacobi triple product is `DLMF.QSeries.jacobi_triple_product`.
-/

public noncomputable section
open Complex Filter Finset Set MeasureTheory DLMF.QSeries
open scoped Real Topology
namespace DLMF.QHypergeometric

/-- The product quotient in the bilateral two-psi-two sum. -/
@[expose]
def qBilateralTwoValue (a b c q : ℂ) : ℂ :=
  qPochhammerInf (a*q/(b*c)) q*qPochhammerListInf [a*q^2/b^2,a*q^2/c^2,q^2,a*q,q/a] (q^2)/
    qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q
/-- The product quotient in the bilateral three-psi-three sum. -/
@[expose]
def qBilateralThreeValue (b c d q : ℂ) : ℂ :=
  qPochhammerListInf [q,q/(b*c),q/(b*d),q/(c*d)] q/qPochhammerListInf [q/b,q/c,q/d,q/(b*c*d)] q
/-- Four-psi-four products with both removable square-root quotient factors cancelled. -/
@[expose]
def qBilateralFourValue (a b c d q : ℂ) : ℂ :=
  let r := Complex.sqrt a
  let t := Complex.sqrt q
  qPochhammerListInf [r*t, -r*t, -r*q, t/r, -t/r, -q/r, a*q/(b*c), a*q/(b*d), a*q/(c*d), q*r/b,
      q*r/c, q*r/d, q] q/
    qPochhammerListInf [a*q/b,a*q/c,a*q/d,q/b,q/c,q/d,q*a*r/(b*c*d)] q
/-- Bailey's six-psi-six product quotient. -/
@[expose]
def qBilateralSixValue (a b c d e q : ℂ) : ℂ :=
  qPochhammerListInf [a*q,a*q/(b*c),a*q/(b*d),a*q/(b*e),a*q/(c*d),a*q/(c*e),a*q/(d*e),q,q/a] q/
    qPochhammerListInf [a*q/b,a*q/c,a*q/d,a*q/e,q/b,q/c,q/d,q/e,q*a^2/(b*c*d*e)] q
/-- The even-base two-psi-two product, with the b√q denominator factors cancelled. -/
@[expose]
def qBilateralEvenValue (b c q : ℂ) : ℂ :=
  qPochhammerListInf [q^2,q/b^2,c*q/b^2] (q^2)/
    (2*qPochhammerListInf [c*q,c*q^2/b^2,q^2/b^2,c/b^2] (q^2))*
      (qPochhammerInf (-b*Complex.sqrt q) q*qPochhammerInf (c*Complex.sqrt q/b) q+
       qPochhammerInf (b*Complex.sqrt q) q*qPochhammerInf (-c*Complex.sqrt q/b) q)
/-- The integer triangular exponent in the quintuple product. -/
@[expose]
def qQuintupleExponent (n : ℤ) : ℤ := n*(3*n-1)/2
/-- The quintuple product identity (DLMF 17.8.E3). -/
@[dlmf 17.8.E3]
theorem quintuple_product {q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : z≠0) :
    HasSum (fun n : ℤ => (-1:ℂ)^n*q^qQuintupleExponent n*z^(3*n)*(1+z*q^n))
      (qPochhammerListInf [q,-z,-q/z] q*qPochhammerListInf [q*z^2,q/z^2] (q^2)) := by
  have h := QuintupleProduct.hasSum_quintuple hq0 hq hz
  convert h using 1
  · rfl
  · simp only [QuintupleProduct.productSide, qPochhammerListInf, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring

/-- The well-poised `2ψ2` summation (DLMF 17.8.E4). -/
@[dlmf 17.8.E4]
theorem bilateral_two_sum {a b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0) (hz : ‖q*a‖<‖b*c‖)
    (hreg : QBilateralRegular [b,c] [a*q/b,a*q/c] q) :
    qPsi [b,c] [a*q/b,a*q/c] q (-a*q/(b*c))=qBilateralTwoValue a b c q := by
  have hbc : b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact (norm_nonneg _).not_gt hz
  have hb : b ≠ 0 := left_ne_zero_of_mul hbc
  have hc : c ≠ 0 := right_ne_zero_of_mul hbc
  have hz' : ‖-a * q / (b * c)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hbc), norm_mul, norm_neg]
    simpa only [norm_mul, mul_comm] using hz
  have eB : a * q * (1 / c) = a * q / c := by ring
  have eQ : q * (1 / c) = q / c := by ring
  have eZ : -a * q * (1 / c) / b = -a * q / (b * c) := by field_simp
  have hreg' : QBilateralRegular [b, 1 / (1 / c)] [a * q / b, a * q * (1 / c)] q := by
    simpa only [one_div_one_div, eB] using hreg
  have H := BaileyBilateral.denominator_mul_qPsi_eq_productSide hq0 hq ha hb
    (one_div_ne_zero hc) (by simpa only [eZ] using hz') hreg'
  unfold BaileyBilateral.denominator BaileyBilateral.productSide at H
  rw [one_div_one_div, eB, eQ, eZ,
    show a * q ^ 2 * (1 / c) ^ 2 = a * q ^ 2 / c ^ 2 by ring] at H
  have hA : qPochhammerInf (a * q / b) q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun n h => hreg.1 _ (by simp) n (sub_eq_zero.mp h).symm
  have hB : qPochhammerInf (a * q / c) q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun n h => hreg.1 _ (by simp) n (sub_eq_zero.mp h).symm
  have hQb := RamanujanPsi.qPochhammerInf_q_div_ne_zero hq hb (hreg.2 _ (by simp))
  have hQc := RamanujanPsi.qPochhammerInf_q_div_ne_zero hq hc (hreg.2 _ (by simp))
  have hZ := qPochhammerInf_ne_zero_of_norm_lt_one hz' hq
  have hZ' : qPochhammerInf (-(a * q / (b * c))) q ≠ 0 := by
    simpa only [neg_div, neg_mul] using hZ
  unfold qBilateralTwoValue
  simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at H ⊢
  field_simp [hZ'] at H ⊢
  linear_combination H

/-- A term of the very-well-poised `₆φ₅` series in the parameter `a`, multiplied by the
lower-parameter products; it is continuous at `a = 1`. -/
private noncomputable def threeClearedTerm (b c d q a : ℂ) (k : ℕ) : ℂ :=
  DLMF.Bailey.unitD a q k * qPochhammer b q k * qPochhammer c q k * qPochhammer d q k *
    qPochhammerInf (a*q/b*q^k) q * qPochhammerInf (a*q/c*q^k) q * qPochhammerInf (a*q/d*q^k) q /
    qPochhammer q q k * (a*q/(b*c*d))^k

/-- The lower-parameter products clearing the `₆φ₅` denominators. -/
private noncomputable def threeDen (b c d q a : ℂ) : ℂ :=
  qPochhammerInf (a*q/b) q * qPochhammerInf (a*q/c) q * qPochhammerInf (a*q/d) q

/-- The cleared bilateral summand satisfies a uniform summable bound. -/
private lemma threeCleared_bound {b c d q : ℂ} (hq : ‖q‖ < 1) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hz : ‖q‖ < ‖b*c*d‖) :
    ∃ δ > 0, ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ a ∈ Metric.closedBall (1:ℂ) δ, ∀ k, ‖threeClearedTerm b c d q a k‖ ≤ M * ρ^k := by
  have hbcd : 0 < ‖b*c*d‖ := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hb hc) hd)
  set δ := (‖b*c*d‖ - ‖q‖)/(2*(‖q‖+1)) with hδ
  have hgap : 0 < ‖b*c*d‖ - ‖q‖ := by linarith
  have hδ0 : 0 < δ := div_pos hgap (by positivity)
  set R₁ := 1 + δ with hR₁
  have hqR : ‖q‖ * R₁ < ‖b*c*d‖ := by
    have : ‖q‖ * δ ≤ (‖b*c*d‖ - ‖q‖)/2 := by
      rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg q]
    rw [hR₁]; nlinarith
  set ρ := ‖q‖ * R₁ / ‖b*c*d‖ with hρ
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hbcd]; exact hqR
  have hρ0 : 0 ≤ ρ := by positivity
  set Y := ‖q‖*R₁ + ‖b‖ + ‖c‖ + ‖d‖ + R₁*‖q‖/‖b‖ + R₁*‖q‖/‖c‖ + R₁*‖q‖/‖d‖
  set E := Real.exp (Y / (1 - ‖q‖)) with hE
  obtain ⟨C, hC⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq
    (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hEP : ∀ x : ℂ, ‖x‖ ≤ Y → ∀ k, ‖qPochhammer x q k‖ ≤ E := fun x hx k =>
    (norm_qPochhammer_le_exp hq k).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hx (by linarith)))
  have hEI : ∀ x : ℂ, ‖x‖ ≤ Y → ‖qPochhammerInf x q‖ ≤ E := fun x hx =>
    (norm_qPochhammerInf_le_exp hq).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hx (by linarith)))
  have hpow : ∀ k : ℕ, ‖q‖^k ≤ 1 := fun k => pow_le_one₀ (norm_nonneg _) hq.le
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd0 : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hn1 : 0 ≤ R₁*‖q‖/‖b‖ := by positivity
  have hn2 : 0 ≤ R₁*‖q‖/‖c‖ := by positivity
  have hn3 : 0 ≤ R₁*‖q‖/‖d‖ := by positivity
  have hn4 : 0 ≤ ‖q‖*R₁ := by positivity
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by have := hq; positivity)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨δ, hδ0, E^7 * (1 + R₁) * C, ρ, hρ0, hρ1, fun a ha k => ?_⟩
  have ha' : ‖a‖ ≤ R₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at ha
    have := norm_le_norm_add_norm_sub' a 1
    rw [hR₁, ← norm_one (α := ℂ)]; linarith [norm_sub_rev a 1]
  have hqa : ‖q‖ * ‖a‖ ≤ ‖q‖ * R₁ := mul_le_mul_of_nonneg_left ha' (norm_nonneg q)
  have hU : ‖DLMF.Bailey.unitD a q k‖ ≤ E * (1 + R₁) := by
    rcases k with _ | k
    · simp only [DLMF.Bailey.unitD, norm_one]; nlinarith
    · simp only [DLMF.Bailey.unitD, norm_mul]
      have h1 : ‖qPochhammer (a*q) q k‖ ≤ E := hEP _ (by rw [norm_mul]; linarith) k
      have h2 : ‖1 - a*q^(2*(k+1))‖ ≤ 1 + R₁ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_pow]
        nlinarith [hpow (2*(k+1)), norm_nonneg a, pow_nonneg (norm_nonneg q) (2*(k+1))]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
  have a3 : ‖b‖ ≤ Y := by linarith
  have a4 : ‖c‖ ≤ Y := by linarith
  have a5 : ‖d‖ ≤ Y := by linarith
  have hsq : ∀ x : ℂ, 0 < ‖x‖ → ‖a*q/x*q^k‖ ≤ R₁*‖q‖/‖x‖ := by
    intro x hx
    rw [norm_mul, norm_div, norm_mul, norm_pow]
    have h1 : ‖a‖*‖q‖/‖x‖ ≤ R₁*‖q‖/‖x‖ := by gcongr
    have h2 : 0 ≤ ‖a‖*‖q‖/‖x‖ := by positivity
    nlinarith [hpow k, pow_nonneg (norm_nonneg q) k]
  have a6 : ‖a*q/b*q^k‖ ≤ Y := by linarith [hsq b hb0]
  have a7 : ‖a*q/c*q^k‖ ≤ Y := by linarith [hsq c hc0]
  have a8 : ‖a*q/d*q^k‖ ≤ Y := by linarith [hsq d hd0]
  have hz' : ‖a*q/(b*c*d)‖ ≤ ρ := by
    rw [norm_div, norm_mul, hρ, mul_comm ‖a‖]; gcongr
  have hform : threeClearedTerm b c d q a k = DLMF.Bailey.unitD a q k * qPochhammer b q k *
      qPochhammer c q k * qPochhammer d q k * qPochhammerInf (a*q/b*q^k) q *
      qPochhammerInf (a*q/c*q^k) q * qPochhammerInf (a*q/d*q^k) q *
      (qPochhammer q q k)⁻¹ * (a*q/(b*c*d))^k := by
    unfold threeClearedTerm; ring
  rw [hform]
  simp only [norm_mul, norm_pow]
  calc _ ≤ E * (1 + R₁) * E * E * E * E * E * E * C * ρ^k := by
        gcongr
        all_goals first
          | exact hEP _ a3 k | exact hEP _ a4 k | exact hEP _ a5 k
          | exact hEI _ a6 | exact hEI _ a7 | exact hEI _ a8 | exact hC k
    _ = E^7 * (1 + R₁) * C * ρ^k := by ring

/-- The cleared bilateral summand agrees with its product representation. -/
private lemma threeClearedTerm_eq {a b c d q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (ha : a ≠ 1)
    (hS : qPochhammer (Complex.sqrt a) q k * qPochhammer (-Complex.sqrt a) q k ≠ 0)
    (h1 : qPochhammer (a*q/b) q k ≠ 0) (h2 : qPochhammer (a*q/c) q k ≠ 0)
    (h3 : qPochhammer (a*q/d) q k ≠ 0) :
    threeClearedTerm b c d q a k = threeDen b c d q a *
      qPhiTerm [a,q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d]
        [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d] q (a*q/(b*c*d)) k := by
  have h4 := qPochhammer_self_ne_zero hq k
  have hu := veryWellPoised_factor_eq_unitD (a := a) (q := q) k (Or.inr ⟨ha, hS⟩)
  unfold threeClearedTerm threeDen
  rw [← hu, qPochhammerInf_mul_qPochhammer hq k (a := a*q/b),
    qPochhammerInf_mul_qPochhammer hq k (a := a*q/c),
    qPochhammerInf_mul_qPochhammer hq k (a := a*q/d)]
  simp only [qPhiTerm, qPhiExponent, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
  norm_num only [zpow_zero, mul_one]
  generalize qPochhammer (a*q/b) q k = X1 at h1 ⊢
  generalize qPochhammer (a*q/c) q k = X2 at h2 ⊢
  generalize qPochhammer (a*q/d) q k = X3 at h3 ⊢
  have hs1 := left_ne_zero_of_mul hS
  have hs2 := right_ne_zero_of_mul hS
  field_simp

/-- The cleared bilateral summand at its initial index has the stated value. -/
private lemma threeClearedTerm_one {b c d q : ℂ} (hq : ‖q‖ < 1) (k : ℕ)
    (h1 : qPochhammer (q/b) q k ≠ 0) (h2 : qPochhammer (q/c) q k ≠ 0)
    (h3 : qPochhammer (q/d) q k ≠ 0) :
    threeClearedTerm b c d q 1 k = threeDen b c d q 1 *
      ((if k = 0 then 1 else 1 + q^k) * (qPochhammerList [b,c,d] q k /
        qPochhammerList [q/b,q/c,q/d] q k * (q/(b*c*d))^k)) := by
  unfold threeClearedTerm threeDen
  simp only [one_mul]
  rw [qPochhammerInf_mul_qPochhammer hq k (a := q/b),
    qPochhammerInf_mul_qPochhammer hq k (a := q/c),
    qPochhammerInf_mul_qPochhammer hq k (a := q/d)]
  simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rcases k with _ | k
  · simp [DLMF.Bailey.unitD, qPochhammer_zero]
  · have h4 := qPochhammer_self_ne_zero hq k
    have h5 : 1 - q*q^k ≠ 0 := by
      have := qPochhammer_self_ne_zero hq (k+1)
      rw [qPochhammer_succ] at this; exact right_ne_zero_of_mul this
    simp only [DLMF.Bailey.unitD, one_mul, Nat.succ_ne_zero, ite_false, qPochhammer_succ q q k]
    generalize qPochhammer (q/b) q (k+1) = X1 at h1 ⊢
    generalize qPochhammer (q/c) q (k+1) = X2 at h2 ⊢
    generalize qPochhammer (q/d) q (k+1) = X3 at h3 ⊢
    rw [show 1 - q^(2*(k+1)) = (1 - q*q^k) * (1 + q^(k+1)) by ring]
    field_simp

/-- The `3ψ3` summation at argument `q/(bcd)` (DLMF 17.8.E5). -/
@[dlmf 17.8.E5]
theorem bilateral_three_sum {b c d q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖q‖<‖b*c*d‖)
    (hreg : QBilateralRegular [b,c,d] [q/b,q/c,q/d] q) :
    qPsi [b,c,d] [q/b,q/c,q/d] q (q/(b*c*d))=qBilateralThreeValue b c d q := by
  have hbcd : b*c*d ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact (norm_nonneg _).not_gt hz
  have hb : b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc : c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd : d ≠ 0 := right_ne_zero_of_mul hbcd
  have hregI : ∀ x : ℂ, (∀ j : ℕ, x*q^j ≠ 1) → qPochhammerInf x q ≠ 0 :=
    fun x hx => qPochhammerInf_ne_zero hq (fun j h => hx j (sub_eq_zero.mp h).symm)
  have hregk : ∀ x : ℂ, (∀ j : ℕ, x*q^j ≠ 1) → ∀ k, qPochhammer x q k ≠ 0 :=
    fun x hx k => qPochhammer_ne_zero_of_factors hq (fun j h => hx j (sub_eq_zero.mp h).symm) k
  have hB : ∀ j : ℕ, q/b*q^j ≠ 1 := hreg.1 _ (by simp)
  have hC : ∀ j : ℕ, q/c*q^j ≠ 1 := hreg.1 _ (by simp)
  have hD : ∀ j : ℕ, q/d*q^j ≠ 1 := hreg.1 _ (by simp)
  have hz1 : ‖q/(b*c*d)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hbcd)]; exact hz
  -- the bilateral series as two unilateral series
  have hsplit := qPsi_split hq0 hq hreg (by simp [hb, hc, hd]) (by simp [hb, hc, hd, hq0])
    (div_ne_zero hq0 hbcd) (by simp) (by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [show q/b*(q/c*(q/d))/(b*(c*d)*(q/(b*c*d))) = q*(q/(b*c*d)) by field_simp, norm_mul]
      nlinarith [norm_nonneg q, norm_nonneg (q/(b*c*d))]) (fun _ => hz1)
  set t : ℕ → ℂ := fun k => qPochhammerList [b,c,d] q k / qPochhammerList [q/b,q/c,q/d] q k *
    (q/(b*c*d))^k with ht
  have hpos : ∀ k : ℕ, qPsiTerm [b,c,d] [q/b,q/c,q/d] q (q/(b*c*d)) k = t k := by
    intro k
    simp only [qPsiTerm, qPsiExponent, qPochhammerListInt_natCast, ht, List.length_cons,
      List.length_nil]
    norm_num only [zpow_zero, mul_one, zpow_natCast]
  have hneg : ∀ k : ℕ, qPochhammerList ([q/b,q/c,q/d].map fun bi => q/bi) q (k+1) /
      qPochhammerList ([b,c,d].map fun ai => q/ai) q (k+1) *
      ([q/b,q/c,q/d].prod/([b,c,d].prod*(q/(b*c*d))))^(k+1) = q^(k+1) * t (k+1) := by
    intro k
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ht]
    rw [show q/(q/b) = b by field_simp, show q/(q/c) = c by field_simp,
      show q/(q/d) = d by field_simp,
      show q/b*(q/c*(q/d))/(b*(c*d)*(q/(b*c*d))) = q*(q/(b*c*d)) by field_simp, mul_pow]
    ring
  rw [hsplit, tsum_congr hpos, tsum_congr hneg]
  -- the `₆φ₅` sum in the limit `a → 1`
  obtain ⟨δ, hδ, M, ρ, hρ0, hρ1, hbound⟩ := threeCleared_bound hq hb hc hd hz
  have hcI : Continuous fun x => qPochhammerInf x q :=
    continuousOn_univ.mp (qPochhammerInf_analytic hq).continuousOn
  have hcL : ContinuousAt (fun a => ∑' k, threeClearedTerm b c d q a k) 1 := by
    refine (continuousOn_tsum (fun k => Continuous.continuousOn ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left M)
      (fun k a ha => hbound a ha k)).continuousAt (Metric.closedBall_mem_nhds 1 hδ)
    have hU : Continuous fun a => DLMF.Bailey.unitD a q k := by
      rcases k with _ | k
      · simp only [DLMF.Bailey.unitD]; exact continuous_const
      · simp only [DLMF.Bailey.unitD]
        exact ((continuous_qPochhammer q k).comp (continuous_id.mul continuous_const)).mul
          (by fun_prop)
    unfold threeClearedTerm
    exact (((((hU.mul continuous_const).mul continuous_const).mul continuous_const).mul
      (hcI.comp (by fun_prop))).mul (hcI.comp (by fun_prop))).mul (hcI.comp (by fun_prop))
      |>.div_const _ |>.mul (by fun_prop)
  have hcR : ContinuousAt (fun a : ℂ => qPochhammerListInf [a*q, a*q/(b*c), a*q/(b*d),
      a*q/(c*d)] q / qPochhammerInf (a*q/(b*c*d)) q) 1 := by
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    refine ContinuousAt.div (Continuous.continuousAt ?_) (hcI.comp (by fun_prop)).continuousAt
      (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hz1 hq)
    exact (hcI.comp (by fun_prop)).mul ((hcI.comp (by fun_prop)).mul ((hcI.comp
      (by fun_prop)).mul (hcI.comp (by fun_prop))))
  have hsq : ∀ x : ℂ, (Complex.sqrt x)^2 = x := fun x => by
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]; norm_num
  have hsqrt : Tendsto Complex.sqrt (𝓝[≠] 1) (𝓝[≠] 1) := by
    have hc1 : ContinuousAt Complex.sqrt 1 := by
      unfold Complex.sqrt; exact continuousAt_cpow_const (by simp)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
      rwa [Complex.sqrt_one] at this
    · filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 1)
      intro h
      apply ha
      rw [← hsq a, show Complex.sqrt a = 1 from h, one_pow]
  have hsqrt' : Tendsto (fun a => -Complex.sqrt a) (𝓝 1) (𝓝 (-1)) := by
    have hc1 : ContinuousAt Complex.sqrt 1 := by
      unfold Complex.sqrt; exact continuousAt_cpow_const (by simp)
    have := hc1.tendsto.neg
    rwa [Complex.sqrt_one] at this
  have hm1 : ∀ j : ℕ, -1*q^j ≠ 1 := by
    intro j h
    rcases j with _ | j
    · norm_num at h
    · have h1 : ‖q^(j+1)‖ = 1 := by
        rw [show q^(j+1) = -1 by linear_combination -h, norm_neg, norm_one]
      rw [norm_pow] at h1
      exact absurd h1 (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)).ne
  have hev : ∀ᶠ a in 𝓝[≠] (1:ℂ), ∑' k, threeClearedTerm b c d q a k =
      qPochhammerListInf [a*q, a*q/(b*c), a*q/(b*d), a*q/(c*d)] q /
        qPochhammerInf (a*q/(b*c*d)) q := by
    have e2 : ∀ᶠ a in 𝓝 (1:ℂ), ‖a*q‖ < ‖b*c*d‖ :=
      ((by fun_prop : Continuous fun a : ℂ => ‖a*q‖).tendsto 1).eventually
        (gt_mem_nhds (by rw [one_mul]; exact hz))
    have e3 := hsqrt.eventually (eventually_mul_pow_ne_one_nhdsNE hq 1)
    have e4 := hsqrt'.eventually (eventually_mul_pow_ne_one_nhds hq hm1)
    have e5 : ∀ᶠ a in 𝓝 (1:ℂ), ∀ j : ℕ, a*q/b*q^j ≠ 1 :=
      ((by fun_prop : Continuous fun a : ℂ => a*q/b).tendsto 1).eventually
        (eventually_mul_pow_ne_one_nhds hq (by rw [one_mul]; exact hB))
    have e6 : ∀ᶠ a in 𝓝 (1:ℂ), ∀ j : ℕ, a*q/c*q^j ≠ 1 :=
      ((by fun_prop : Continuous fun a : ℂ => a*q/c).tendsto 1).eventually
        (eventually_mul_pow_ne_one_nhds hq (by rw [one_mul]; exact hC))
    have e7 : ∀ᶠ a in 𝓝 (1:ℂ), ∀ j : ℕ, a*q/d*q^j ≠ 1 :=
      ((by fun_prop : Continuous fun a : ℂ => a*q/d).tendsto 1).eventually
        (eventually_mul_pow_ne_one_nhds hq (by rw [one_mul]; exact hD))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e2, e3, nhdsWithin_le_nhds e4,
      nhdsWithin_le_nhds e5, nhdsWithin_le_nhds e6, nhdsWithin_le_nhds e7]
      with a (h1 : a ≠ 1) h2 h3 h4 h5 h6 h7
    have hd6 : QDenominatorRegular [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d] q := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    rw [tsum_congr fun k => threeClearedTerm_eq hq k h1
      (mul_ne_zero (hregk _ h3 k) (hregk _ h4 k)) (hregk _ h5 k) (hregk _ h6 k) (hregk _ h7 k),
      tsum_mul_left]
    change threeDen b c d q a * qPhi _ _ q _ = _
    rw [six_phi_five_sum hq h2 hd6]
    unfold threeDen
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    have f5 := hregI _ h5
    have f6 := hregI _ h6
    have f7 := hregI _ h7
    field_simp
  have hlim := tendsto_nhds_unique (hcL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun a h => h.symm))
  have hsumm1 : Summable (threeClearedTerm b c d q 1) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left M)
      (hbound 1 (Metric.mem_closedBall_self hδ.le))
  set u : ℕ → ℂ := fun k => (if k = 0 then 1 else 1 + q^k) * t k with hu_def
  have hTu : ∀ k, threeClearedTerm b c d q 1 k = threeDen b c d q 1 * u k := fun k =>
    threeClearedTerm_one hq k (hregk _ hB k) (hregk _ hC k) (hregk _ hD k)
  have hD1 : threeDen b c d q 1 ≠ 0 := by
    unfold threeDen; simp only [one_mul]
    exact mul_ne_zero (mul_ne_zero (hregI _ hB) (hregI _ hC)) (hregI _ hD)
  have hu : Summable u := (hsumm1.div_const (threeDen b c d q 1)).congr fun k => by
    rw [hTu]; field_simp
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have htsum : Summable t := by
    refine Summable.of_norm_bounded (hu.norm.div_const (1 - ‖q‖)) fun k => ?_
    rw [le_div_iff₀ h1q]
    rcases k with _ | k
    · simp only [hu_def, ite_true, one_mul]
      nlinarith [norm_nonneg (t 0), norm_nonneg q]
    · simp only [hu_def, Nat.succ_ne_zero, ite_false, norm_mul]
      have h1 := norm_sub_norm_le (1:ℂ) (-(q^(k+1)))
      rw [norm_one, norm_neg, sub_neg_eq_add, norm_pow] at h1
      have h2 : ‖q‖^(k+1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero k)
      nlinarith [norm_nonneg (t (k+1))]
  have ht1 : Summable fun k => t (k+1) := (summable_nat_add_iff 1).mpr htsum
  have hsq' : Summable fun k => q^(k+1) * t (k+1) :=
    Summable.of_norm_bounded ht1.norm fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have key : ∑' k, u k = ∑' k, t k + ∑' k, q^(k+1) * t (k+1) := by
    rw [hu.tsum_eq_zero_add, htsum.tsum_eq_zero_add, add_assoc, ← ht1.tsum_add hsq']
    simp only [hu_def, ite_true, one_mul, Nat.succ_ne_zero, ite_false]
    congr 1
    exact tsum_congr fun k => by ring
  rw [tsum_congr hTu, tsum_mul_left, key] at hlim
  refine mul_left_cancel₀ hD1 (hlim.trans ?_)
  unfold threeDen qBilateralThreeValue
  simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul]
  have f1 := hregI _ hB
  have f2 := hregI _ hC
  have f3 := hregI _ hD
  field_simp

/-- The very-well-poised `6ψ6` summation (DLMF 17.8.E7). -/
@[dlmf 17.8.E7]
theorem bilateral_six_sum {a b c d e q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a^2‖<‖b*c*d*e‖)
    (hreg : QBilateralRegular [q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e] q) :
    qPsi [q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e] q
      (q*a^2/(b*c*d*e))=qBilateralSixValue a b c d e q := by
  have hB : b * c * d * e ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hbcd := left_ne_zero_of_mul hB
  have hR := BaileySixSummation.rootless_regular_of_regular hreg
  have hL : QDenominatorRegular [a * q / b, a * q / c, a * q / d] q := by
    intro u hu j
    apply hR.1 u _ j
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu ⊢
    tauto
  have hU : ∀ u ∈ [b, c, d], ∀ j : ℕ, u ≠ q ^ (j + 1) := by
    intro u hu j
    apply hR.2 u _ j
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu ⊢
    tauto
  have harg : BaileySixSummation.scale a b c d q * e⁻¹ = q * a ^ 2 / (b * c * d * e) := by
    simp only [BaileySixSummation.scale, div_eq_mul_inv, mul_inv_rev]
    ring
  have hz' : ‖BaileySixSummation.scale a b c d q * e⁻¹‖ < 1 := by
    rw [harg, norm_div, div_lt_one (norm_pos_iff.mpr hB)]
    exact hz
  have hT : 0 < ‖BaileySixSummation.scale a b c d q‖ :=
    norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hq0 (pow_ne_zero 2 ha)) hbcd)
  have hx : ‖e⁻¹‖ < ‖BaileySixSummation.scale a b c d q‖⁻¹ := by
    rw [← one_div ‖BaileySixSummation.scale a b c d q‖, lt_div_iff₀ hT]
    simpa only [norm_mul, mul_comm] using hz'
  have hs := BaileySixSummation.tsum_term_eq_productSide hq0 hq ha
    (BaileySixSummation.ne_one_of_regular hreg) hbcd hL hU hx
  rw [← BaileySixSummation.denominator_mul_qPsi_eq_tsum_term hq0 hq ha hz hreg] at hs
  unfold qBilateralSixValue
  rw [← BaileySixSummation.productSide_div_denominator a b c d e q]
  apply (eq_div_iff (BaileySixSummation.denominator_ne_zero_of_regular hq0 hq ha hz hreg)).mpr
  simpa only [mul_comm] using hs

namespace FourPsiFour

/-- The cancelled `4ψ4` product with an arbitrary square-root parameter `r`; all products
use the fixed base `q` and totalized division. -/
@[expose]
def rootValue (r b c d q : ℂ) : ℂ :=
  qPochhammerListInf [r*sqrt q,-r*sqrt q,-r*q,sqrt q/r,-sqrt q/r,-q/r,
    r^2*q/(b*c),r^2*q/(b*d),r^2*q/(c*d),q*r/b,q*r/c,q*r/d,q] q /
    qPochhammerListInf [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q

/-- The defining cancelled-root product quotient. -/
lemma rootValue_def (r b c d q : ℂ) : rootValue r b c d q =
    qPochhammerListInf [r*sqrt q,-r*sqrt q,-r*q,sqrt q/r,-sqrt q/r,-q/r,
      r^2*q/(b*c),r^2*q/(b*d),r^2*q/(c*d),q*r/b,q*r/c,q*r/d,q] q /
      qPochhammerListInf [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q := by rfl

/-- An integer q-shifted factorial is nonzero when both q-lattices are excluded. -/
lemma qPochhammerInt_ne_zero {u q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hl : ∀ j : ℕ, u * q ^ j ≠ 1) (hu : ∀ j : ℕ, u ≠ q ^ (j+1)) (n : ℤ) :
    qPochhammerInt u q n ≠ 0 := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,qPochhammerInt_natCast]
    exact qPochhammer_ne_zero_of_factors hq (fun j hj => hl j (sub_eq_zero.mp hj).symm) n
  | negSucc n =>
    rw [qPochhammerInt_negSucc]
    apply inv_ne_zero
    have he : u * q ^ (-((n : ℤ)+1)) = u / q ^ (n+1) := by
      rw [show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) by push_cast;rfl,zpow_neg,zpow_natCast,div_eq_mul_inv]
    rw [he]
    exact FiniteBilateral.qPochhammer_div_pow_ne_zero hq0 hu (n+1)

/-- The symmetric pair of roots in Bailey’s `6ψ6` sum permits either square root. -/
lemma qPsi_six_eq_product_of_square {a b c d e q r : ℂ} (hr : r ^ 2 = a) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hz : ‖q * a ^ 2‖ < ‖b * c * d * e‖)
    (hreg : QBilateralRegular [q*r,-q*r,b,c,d,e] [r,-r,a*q/b,a*q/c,a*q/d,a*q/e] q) :
    qPsi [q*r,-q*r,b,c,d,e] [r,-r,a*q/b,a*q/c,a*q/d,a*q/e] q
      (q*a^2/(b*c*d*e)) = qBilateralSixValue a b c d e q := by
  have hsq : (sqrt a)^2=a := by rw [Complex.sqrt,← cpow_nat_mul];norm_num
  have hs : sqrt a = r ∨ sqrt a = -r :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hr.symm)
  rcases hs with hs | hs
  · simpa only [hs] using bilateral_six_sum hq0 hq ha hz (by simpa only [hs] using hreg)
  · have hreg' : QBilateralRegular [q * sqrt a,-q * sqrt a,b,c,d,e]
        [sqrt a,-sqrt a,a*q/b,a*q/c,a*q/d,a*q/e] q := by
      simp only [hs,mul_neg,neg_mul,neg_neg]
      constructor
      · intro u hu j
        apply hreg.1 u _ j
        simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_comm,
          or_left_comm,neg_mul] using hu
      · intro u hu j
        apply hreg.2 u _ j
        simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_comm,
          or_left_comm,neg_mul] using hu
    have H := bilateral_six_sum hq0 hq ha hz hreg'
    simp only [hs,mul_neg,neg_mul,neg_neg] at H
    rw [FiniteBilateral.qPsi_perm (List.Perm.swap _ _ _) (List.Perm.swap _ _ _)] at H
    simpa only [neg_mul] using H

/-- Cancelling the sixth upper parameter specializes `6ψ6` to `4ψ4` off the root q-lattice. -/
lemma qPsi_four_eq_six {r b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr0 : r ≠ 0) (hz : ‖q*r^3‖ < ‖b*c*d‖)
    (hneg : ∀ j : ℕ, r*q^j ≠ 1) (hpos : ∀ j : ℕ, r ≠ q^(j+1))
    (hreg : QBilateralRegular [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q) :
    qPsi [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q (q*r^3/(b*c*d)) =
      qBilateralSixValue (r^2) b c d r q := by
  have hqrNeg (j : ℕ) : (q*r)*q^j ≠ 1 := by
    rw [show q*r*q^j=r*q^(j+1) by ring]
    exact hneg _
  have hqrPos (j : ℕ) : q*r ≠ q^(j+1) := by
    intro he
    have he' : r = q^j := by apply mul_left_cancel₀ hq0;rw [he];ring
    cases j with
    | zero => exact hneg 0 (by simpa using he')
    | succ j => exact hpos j he'
  have hreg6 : QBilateralRegular [q*r,-q*r,b,c,d,r]
      [r,-r,r^2*q/b,r^2*q/c,r^2*q/d,r^2*q/r] q := by
    constructor
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hneg j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · rw [show r^2*q/r=q*r by field_simp];exact hqrNeg j
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hqrPos j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hpos j
  have hz6 : ‖q*(r^2)^2‖ < ‖b*c*d*r‖ := by
    have h := mul_lt_mul_of_pos_right hz (norm_pos_iff.mpr hr0)
    simpa only [← norm_mul,show q*r^3*r=q*(r^2)^2 by ring] using h
  have H := qPsi_six_eq_product_of_square rfl hq0 hq (pow_ne_zero _ hr0) hz6 hreg6
  have hL : qPsi [q*r,-q*r,b,c,d,r] [r,-r,r^2*q/b,r^2*q/c,r^2*q/d,r^2*q/r]
        q (q*(r^2)^2/(b*c*d*r)) =
      qPsi [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q (q*r^3/(b*c*d)) := by
    rw [show r^2*q/r=q*r by field_simp,show q*(r^2)^2/(b*c*d*r)=q*r^3/(b*c*d) by field_simp]
    unfold qPsi
    refine tsum_congr fun n => ?_
    have hrn := qPochhammerInt_ne_zero hq0 hq hneg hpos n
    have hqrn := qPochhammerInt_ne_zero hq0 hq hqrNeg hqrPos n
    simp only [qPsiTerm,qPsiExponent,qPochhammerListInt,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,List.length_cons,List.length_nil]
    norm_num only [zpow_zero,mul_one]
    field_simp [hrn,hqrn]
  rw [hL] at H
  exact H

/-- Splitting both removable root products reduces the `6ψ6` quotient to the `4ψ4` quotient. -/
lemma qBilateralSixValue_eq_rootValue (r b c d q : ℂ) (hq : ‖q‖ < 1) (hr0 : r ≠ 0)
    (hneg : ∀ j : ℕ, r*q^j ≠ 1) (hpos : ∀ j : ℕ, r ≠ q^(j+1)) :
    qBilateralSixValue (r^2) b c d r q =
      qPochhammerListInf [r*sqrt q,-r*sqrt q,-r*q,sqrt q/r,-sqrt q/r,-q/r,
        r^2*q/(b*c),r^2*q/(b*d),r^2*q/(c*d),q*r/b,q*r/c,q*r/d,q] q /
      qPochhammerListInf [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q := by
  have hqrNeg (j : ℕ) : (q*r)*q^j ≠ 1 := by
    rw [show q*r*q^j=r*q^(j+1) by ring]
    exact hneg _
  have split (u : ℂ) : qPochhammerInf (u^2*q) q =
      qPochhammerInf (u*sqrt q) q * qPochhammerInf (-u*sqrt q) q *
        qPochhammerInf (-u*q) q * qPochhammerInf (q*u) q := by
    have hsq : (u*sqrt q)^2=u^2*q := by
      rw [mul_pow]
      congr 1
      rw [Complex.sqrt,← cpow_nat_mul]
      norm_num
    rw [qPochhammerInf_split_sq hq (a := u^2*q),neg_mul,neg_mul,
      qPochhammerInf_mul_qPochhammerInf_neg hq,hsq,
      mul_assoc _ (qPochhammerInf (-(u*q)) q),mul_comm (qPochhammerInf (-(u*q)) q),
      mul_comm q u,qPochhammerInf_mul_qPochhammerInf_neg hq]
    ring_nf
  have hqr := qPochhammerInf_ne_zero hq (fun j hj => hqrNeg j (sub_eq_zero.mp hj).symm)
  have hqi : qPochhammerInf (q/r) q ≠ 0 := by
    apply qPochhammerInf_ne_zero hq
    intro j hj
    apply hpos j
    have he := sub_eq_zero.mp hj
    have he' := congrArg (fun z : ℂ => z*r) he
    field_simp at he'
    rw [pow_succ]
    linear_combination he'

  let N := qPochhammerListInf [r*sqrt q,-r*sqrt q,-r*q,sqrt q/r,-sqrt q/r,-q/r,
    r^2*q/(b*c),r^2*q/(b*d),r^2*q/(c*d),q*r/b,q*r/c,q*r/d,q] q
  let D := qPochhammerListInf [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q
  have hN : qPochhammerListInf [r^2*q,r^2*q/(b*c),r^2*q/(b*d),r^2*q/(b*r),
      r^2*q/(c*d),r^2*q/(c*r),r^2*q/(d*r),q,q/(r^2)] q =
      N * (qPochhammerInf (q*r) q * qPochhammerInf (q/r) q) := by
    dsimp only [N,qPochhammerListInf]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show r^2*q/(b*r)=q*r/b by field_simp,show r^2*q/(c*r)=q*r/c by field_simp,
      show r^2*q/(d*r)=q*r/d by field_simp,split r,show q/r^2=r⁻¹^2*q by ring,split r⁻¹,
      show r⁻¹*sqrt q=sqrt q/r by ring,show -r⁻¹*sqrt q= -sqrt q/r by ring,
      show -r⁻¹*q= -q/r by ring,show q*r⁻¹=q/r by ring]
    ring
  have hD : qPochhammerListInf [r^2*q/b,r^2*q/c,r^2*q/d,r^2*q/r,q/b,q/c,q/d,q/r,
      q*(r^2)^2/(b*c*d*r)] q = D * (qPochhammerInf (q*r) q * qPochhammerInf (q/r) q) := by
    dsimp only [D,qPochhammerListInf]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show r^2*q/r=q*r by field_simp,show q*(r^2)^2/(b*c*d*r)=q*r^3/(b*c*d) by field_simp]
    ring
  rw [qBilateralSixValue,hN,hD]
  exact mul_div_mul_right N D (mul_ne_zero hqr hqi)

/-- Original bilateral regularity and the convergence inequality regularize all product divisors. -/
lemma qDenominatorRegular_rootValue {r b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr0 : r ≠ 0) (hz : ‖q*r^3‖ < ‖b*c*d‖)
    (hreg : QBilateralRegular [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q) :
    QDenominatorRegular [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q := by
  have hbcd : b*c*d ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd := right_ne_zero_of_mul hbcd
  have hRec := FiniteBilateral.qDenominatorRegular_reciprocal
    (a := [-q*r,b,c,d]) (by simp [hq0,hr0,hb,hc,hd]) hreg.2
  have hz1 : ‖q*r^3/(b*c*d)‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hbcd)];exact hz
  intro u hu j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hreg.1 _ (by simp) j
  · exact hreg.1 _ (by simp) j
  · exact hreg.1 _ (by simp) j
  · exact hRec _ (by simp) j
  · exact hRec _ (by simp) j
  · exact hRec _ (by simp) j
  · intro he
    have hnorm : ‖q*r^3/(b*c*d)*q^j‖ < 1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz1
    rw [he,norm_one] at hnorm
    exact (lt_irrefl _ hnorm)

/-- The cancelled product depends continuously on the nonzero root parameter. -/
lemma continuousAt_rootValue {r b c d q : ℂ} (hq : ‖q‖ < 1) (hr0 : r ≠ 0)
    (hden : QDenominatorRegular [r^2*q/b,r^2*q/c,r^2*q/d,q/b,q/c,q/d,q*r^3/(b*c*d)] q) :
    ContinuousAt (fun u => rootValue u b c d q) r := by
  dsimp only [rootValue]
  apply ContinuousAt.div₀
  · apply BilateralContinuity.continuousAt_qPochhammerListInf (l :=
      [fun u => u*sqrt q,fun u => -u*sqrt q,fun u => -u*q,
        fun u => sqrt q/u,fun u => -sqrt q/u,fun u => -q/u,
        fun u => u^2*q/(b*c),fun u => u^2*q/(b*d),fun u => u^2*q/(c*d),
        fun u => q*u/b,fun u => q*u/c,fun u => q*u/d,fun _ => q]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> fun_prop
  · apply BilateralContinuity.continuousAt_qPochhammerListInf (l :=
      [fun u => u^2*q/b,fun u => u^2*q/c,fun u => u^2*q/d,fun _ => q/b,
        fun _ => q/c,fun _ => q/d,fun u => q*u^3/(b*c*d)]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> fun_prop
  · exact FiniteBilateral.qPochhammerListInf_ne_zero hq hden

/-- The `4ψ4` series is continuous in its root parameter throughout its convergence annulus. -/
lemma continuousAt_qPsi_four {r b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr0 : r ≠ 0) (hz : ‖q*r^3‖ < ‖b*c*d‖)
    (hreg : QBilateralRegular [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q) :
    ContinuousAt (fun u => qPsi [-q*u,b,c,d] [-u,u^2*q/b,u^2*q/c,u^2*q/d] q
      (q*u^3/(b*c*d))) r := by
  have hbcd : b*c*d ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd := right_ne_zero_of_mul hbcd
  have hz1 : ‖q*r^3/(b*c*d)‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hbcd)];exact hz
  apply BilateralContinuity.continuousAt_qPsi
    (a := [fun u => -q*u,fun _ => b,fun _ => c,fun _ => d])
    (b := [fun u => -u,fun u => u^2*q/b,fun u => u^2*q/c,fun u => u^2*q/d]) hq0 hq
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> fun_prop
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> fun_prop
  · fun_prop
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp [hq0,hr0,hb,hc,hd]
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp [hq0,hr0,hb,hc,hd]
  · exact div_ne_zero (mul_ne_zero hq0 (pow_ne_zero _ hr0)) hbcd
  · rfl
  · exact hreg
  · have he : ((-r)*(r^2*q/b*(r^2*q/c*(r^2*q/d*1)))) /
        ((-q*r)*(b*(c*(d*1)))*(q*r^3/(b*c*d))) = q*r^3/(b*c*d) := by field_simp
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,he] using hz1
  · exact hz1

/-- The `4ψ4` summation retains every cancelled-root value by a parameter limit. -/
lemma qPsi_four_eq_rootValue {r b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hr0 : r ≠ 0) (hz : ‖q*r^3‖ < ‖b*c*d‖)
    (hreg : QBilateralRegular [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q) :
    qPsi [-q*r,b,c,d] [-r,r^2*q/b,r^2*q/c,r^2*q/d] q (q*r^3/(b*c*d)) =
      rootValue r b c d q := by
  have hbcd : b*c*d ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd := right_ne_zero_of_mul hbcd
  have hRec0 := FiniteBilateral.qDenominatorRegular_reciprocal
    (a := [-q*r,b,c,d]) (by simp [hq0,hr0,hb,hc,hd]) hreg.2
  let L : List (ℂ → ℂ) := [fun u => -u,fun u => u^2*q/b,fun u => u^2*q/c,fun u => u^2*q/d]
  let R : List (ℂ → ℂ) := [fun u => q/(-q*u),fun _ => q/b,fun _ => q/c,fun _ => q/d]
  have hL : ∀ f ∈ L, ContinuousAt f r := by
    intro f hf
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> fun_prop
  have hnqr : -q*r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) hr0
  have hR : ∀ f ∈ R, ContinuousAt f r := by
    intro f hf
    simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> fun_prop
  have hLreg : QDenominatorRegular (L.map fun f => f r) q := hreg.1
  have hRreg : QDenominatorRegular (R.map fun f => f r) q := by
    simpa only [R,List.map_cons,List.map_nil] using hRec0
  have hmap : Tendsto (fun u : ℂ => q/u) (𝓝[≠] r) (𝓝[≠] (q/r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuousAt_const.div₀ continuousAt_id hr0).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu he
      apply hu
      apply inv_injective
      apply mul_left_cancel₀ hq0
      simpa only [mem_singleton_iff,div_eq_mul_inv] using he
  have epos : ∀ᶠ u in 𝓝[≠] r, ∀ j : ℕ, u ≠ q^(j+1) := by
    filter_upwards [hmap.eventually (eventually_mul_pow_ne_one_nhdsNE hq (q/r))] with u hu j he
    apply hu j
    rw [he,pow_succ]
    field_simp
  have eL := BilateralContinuity.eventually_qDenominatorRegular_list hq hL hLreg
  have eR := BilateralContinuity.eventually_qDenominatorRegular_list hq hR hRreg
  have earg : ∀ᶠ u in 𝓝 r, ‖q*u^3‖ < ‖b*c*d‖ :=
    ((continuous_const.mul (continuous_id.pow 3)).norm.tendsto r).eventually (Iio_mem_nhds hz)
  have e0 : ∀ᶠ u in 𝓝 r, u ≠ 0 := continuousAt_id.eventually_ne hr0
  have hEq : ∀ᶠ u in 𝓝[≠] r,
      qPsi [-q*u,b,c,d] [-u,u^2*q/b,u^2*q/c,u^2*q/d] q (q*u^3/(b*c*d)) =
        rootValue u b c d q := by
    filter_upwards [nhdsWithin_le_nhds eL,nhdsWithin_le_nhds eR,
      nhdsWithin_le_nhds earg,nhdsWithin_le_nhds e0,
      eventually_mul_pow_ne_one_nhdsNE hq r,epos] with u huL huR huarg hu0 huneg hupos
    have huRec : QDenominatorRegular ([-q*u,b,c,d].map fun v => q/v) q := by
      simpa only [R,List.map_cons,List.map_nil] using huR
    have huUpper : ∀ v ∈ [-q*u,b,c,d], ∀ j : ℕ, v ≠ q^(j+1) := by
      intro v hv j he
      apply huRec (q/v) (List.mem_map.mpr ⟨v,hv,rfl⟩) j
      rw [he,pow_succ]
      field_simp
    exact (qPsi_four_eq_six hq0 hq hu0 huarg huneg hupos ⟨huL,huUpper⟩).trans
      (qBilateralSixValue_eq_rootValue u b c d q hq hu0 huneg hupos)
  exact tendsto_nhds_unique
    ((continuousAt_qPsi_four hq0 hq hr0 hz hreg).tendsto.mono_left nhdsWithin_le_nhds)
    (((continuousAt_rootValue hq hr0
      (qDenominatorRegular_rootValue hq0 hq hr0 hz hreg)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (hEq.mono fun _ he => he.symm))

end FourPsiFour

/-- The `4ψ4` summation (DLMF 17.8.E6). -/
@[dlmf 17.8.E6]
theorem bilateral_four_sum {a b c d q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a*Complex.sqrt a‖<‖b*c*d‖)
    (hreg : QBilateralRegular [-q*Complex.sqrt a,b,c,d] [-Complex.sqrt a,a*q/b,a*q/c,a*q/d] q) :
    qPsi [-q*Complex.sqrt a,b,c,d] [-Complex.sqrt a,a*q/b,a*q/c,a*q/d] q
      (q*a*Complex.sqrt a/(b*c*d))=qBilateralFourValue a b c d q := by
  have hsq : (sqrt a)^2=a := by rw [Complex.sqrt,← cpow_nat_mul];norm_num
  have hr0 : sqrt a ≠ 0 := by
    intro h0
    rw [h0,zero_pow two_ne_zero] at hsq
    exact ha hsq.symm
  have harg : q*(sqrt a)^3=q*a*sqrt a := by rw [pow_succ,hsq,mul_assoc]
  have H := FourPsiFour.qPsi_four_eq_rootValue hq0 hq hr0 (by simpa only [harg] using hz)
    (by simpa only [hsq] using hreg)
  simpa only [harg,hsq,FourPsiFour.rootValue_def,qBilateralFourValue] using H

/-- The actual series identity uses the full bilateral annulus; the continuation below covers the
larger printed region. -/
@[dlmf 17.8.E8]
theorem bilateral_even_sum {b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hb : b≠0) (hc : c≠0)
    (hz : ‖c/b^2‖<1)
    (hreg : QBilateralRegular [b^2,b^2/c] [q,c*q] (q^2)) :
    qPsi [b^2,b^2/c] [q,c*q] (q^2) (c*q^2/b^2)=qBilateralEvenValue b c q := by
  have hs : (sqrt q)^2=q := by rw [Complex.sqrt,← cpow_nat_mul];norm_num
  simpa only [qBilateralEvenValue] using
    BilateralEvenSummation.qPsi_even_eq hq0 hq hb hc hs hz hreg

/-- The product side of Ramanujan's `1ψ1` sum is analytic off its zeros and continues the
bilateral series analytically from its annulus of convergence. -/
theorem ramanujan_continues {a b q z₀ : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hreg : QBilateralRegular [a] [b] q) (hz : ‖b/a‖<‖z₀‖ ∧ ‖z₀‖<1) :
    let U : Set ℂ := {z | z≠0 ∧ qPochhammerListInf [b,q/a,z,b/(a*z)] q≠0}
    AnalyticOnNhd ℂ (qRamanujanValue a b q) U ∧
    (qPsi [a] [b] q=ᶠ[𝓝 z₀] qRamanujanValue a b q) ∧
    TauCeti.ContinuesInside (qPsi [a] [b] q) U z₀ := by
  intro U
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [b,q/a,w,b/(a*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul ((hAz analyticAt_id).mul
      (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero ha hz0)))))
  have hnum : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q,b/a,a*w,q/(a*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.mul analyticAt_id)).mul (hAz (analyticAt_const.div
        (analyticAt_const.mul analyticAt_id) (mul_ne_zero ha hz0)))))
  have hF : AnalyticOnNhd ℂ (qRamanujanValue a b q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun w => qPochhammerListInf [b,q/a,w,b/(a*w)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : qPsi [a] [b] q=ᶠ[𝓝 z₀] qRamanujanValue a b q := by
    have hopen : IsOpen {z : ℂ | ‖b/a‖<‖z‖ ∧ ‖z‖<1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds hz] with z hz'
    exact ramanujan_one_psi_one hq0 hq ha hreg hz'
  exact ⟨hF, heq, qPsi_continuesInside_of_eq hUo hF heq⟩

/-- The product side of the `2ψ2` sum, as a function of `a`, analytically continues the bilateral
series. -/
theorem bilateral_two_continues {a₀ b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a₀≠0)
    (hz : ‖q*a₀‖<‖b*c‖) (hreg : QBilateralRegular [b,c] [a₀*q/b,a₀*q/c] q) :
    let U : Set ℂ := {a | a≠0 ∧ qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q≠0}
    AnalyticOnNhd ℂ (fun a => qBilateralTwoValue a b c q) U ∧
    ((fun a => qPsi [b, c] [a*q/b, a*q/c] q (-a*q/(b*c)))=ᶠ[𝓝 a₀]
        (fun a => qBilateralTwoValue a b c q)) ∧
    TauCeti.ContinuesInside (fun a => qPsi [b,c] [a*q/b,a*q/c] q (-a*q/(b*c))) U a₀ := by
  intro U
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hP := qPochhammerInf_analytic hq
  have hP₂ := qPochhammerInf_analytic hQ
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hAz₂ : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) (q ^ 2)) z :=
    fun hf => (hP₂ _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, AnalyticAt ℂ
      (fun a => qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q) z := by
    intro z
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (hAz (by fun_prop)).mul ((hAz (by fun_prop)).mul
      (analyticAt_const.mul (analyticAt_const.mul (hAz (by fun_prop)))))
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun a => qPochhammerInf (a*q/(b*c)) q *
        qPochhammerListInf [a*q^2/b^2,a*q^2/c^2,q^2,a*q,q/a] (q^2)) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (hAz (by fun_prop)).mul ((hAz₂ (by fun_prop)).mul ((hAz₂ (by fun_prop)).mul
      (analyticAt_const.mul ((hAz₂ (by fun_prop)).mul
        (hAz₂ (analyticAt_const.div analyticAt_id hz0))))))
  have hF : AnalyticOnNhd ℂ (fun a => qBilateralTwoValue a b c q) U := fun z hz =>
    (hnum z hz.1).div (hden z) hz.2
  have hUo : IsOpen U := by
    have hdc : Continuous (fun a : ℂ =>
        qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q) :=
      continuous_iff_continuousAt.mpr fun z => (hden z).continuousAt
    exact isOpen_ne.inter (hdc.isOpen_preimage _ isOpen_ne)
  have htB : Tendsto (fun a : ℂ => a * q / b) (𝓝 a₀) (𝓝 (a₀*q/b)) :=
    ((continuousAt_id.mul continuousAt_const).div_const b).tendsto
  have htC : Tendsto (fun a : ℂ => a * q / c) (𝓝 a₀) (𝓝 (a₀*q/c)) :=
    ((continuousAt_id.mul continuousAt_const).div_const c).tendsto
  have hopen : IsOpen {a : ℂ | ‖q*a‖ < ‖b*c‖} :=
    isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
  have heq : (fun a => qPsi [b, c] [a*q/b,a*q/c] q (-a*q/(b*c))) =ᶠ[𝓝 a₀]
      (fun a => qBilateralTwoValue a b c q) := by
    filter_upwards [hopen.mem_nhds hz, isOpen_ne.mem_nhds ha,
      htB.eventually (eventually_mul_pow_ne_one_nhds hq (hreg.1 _ (by simp))),
      htC.eventually (eventually_mul_pow_ne_one_nhds hq (hreg.1 _ (by simp)))]
      with a hza ha0 hba hca
    apply bilateral_two_sum hq0 hq ha0 hza
    refine ⟨?_, hreg.2⟩
    intro t ht n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hba n
    · exact hca n
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `3ψ3` sum, as a function of `d`, analytically continues the bilateral
series. -/
theorem bilateral_three_continues {b c d₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (hz : ‖q‖<‖b*c*d₀‖) (hreg : QBilateralRegular [b,c,d₀] [q/b,q/c,q/d₀] q) :
    let U : Set ℂ := {d | d≠0 ∧ qPochhammerListInf [q/b,q/c,q/d,q/(b*c*d)] q≠0}
    AnalyticOnNhd ℂ (fun d => qBilateralThreeValue b c d q) U ∧
    ((fun d => qPsi [b, c, d] [q/b, q/c, q/d] q (q/(b*c*d)))=ᶠ[𝓝 d₀]
        (fun d => qBilateralThreeValue b c d q)) ∧
    TauCeti.ContinuesInside (fun d => qPsi [b,c,d] [q/b,q/c,q/d] q (q/(b*c*d))) U d₀ := by
  intro U
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hbc : b*c ≠ 0 := by
    intro h; rw [h, zero_mul, norm_zero] at hz; exact (norm_nonneg _).not_gt hz
  have hd₀ : d₀ ≠ 0 := by
    rintro rfl; rw [mul_zero, norm_zero] at hz; exact (norm_nonneg _).not_gt hz
  have hden : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q/b,q/c,q/w,q/(b*c*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul ((hAz (analyticAt_const.div analyticAt_id
      hz0)).mul (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero hbc hz0)))))
  have hnum : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q,q/(b*c),q/(b*w),q/(c*w)] q) z := by
    intro z hz0
    have hb : b ≠ 0 := left_ne_zero_of_mul hbc
    have hc : c ≠ 0 := right_ne_zero_of_mul hbc
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hb hz0))).mul
        (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0)))))
  have hF : AnalyticOnNhd ℂ (fun d => qBilateralThreeValue b c d q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun w => qPochhammerListInf [q/b,q/c,q/w,q/(b*c*w)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun d => qPsi [b, c, d] [q/b, q/c, q/d] q (q/(b*c*d)))=ᶠ[𝓝 d₀]
      (fun d => qBilateralThreeValue b c d q) := by
    have h0 : ∀ j : ℕ, q/d₀*q^j ≠ 1 := hreg.1 _ (by simp)
    have ht : Tendsto (fun d : ℂ => q/d) (𝓝 d₀) (𝓝 (q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have hopen : IsOpen {d : ℂ | ‖q‖<‖b*c*d‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz, ht.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      isOpen_ne.mem_nhds hd₀] with d hzd hrd hd0
    refine bilateral_three_sum hq0 hq hzd ⟨?_, ?_⟩
    · intro bi hbi n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbi
      rcases hbi with rfl | rfl | rfl
      · exact hreg.1 _ (by simp) n
      · exact hreg.1 _ (by simp) n
      · exact hrd n
    · intro ai hai n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hai
      rcases hai with rfl | rfl | rfl
      · exact hreg.2 _ (by simp) n
      · exact hreg.2 _ (by simp) n
      · intro h
        apply hrd n
        rw [h, pow_succ]
        field_simp
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `4ψ4` sum, as a function of `d`, analytically continues the bilateral
series. -/
theorem bilateral_four_continues {a b c d₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a*Complex.sqrt a‖<‖b*c*d₀‖)
    (hreg : QBilateralRegular [-q*Complex.sqrt a,b,c,d₀] [-Complex.sqrt a,a*q/b,a*q/c,a*q/d₀] q) :
    let U : Set ℂ := {d | d≠0 ∧
                        qPochhammerListInf [a*q/b, a*q/c, a*q/d, q/b, q/c, q/d,
                        q*a*Complex.sqrt a/(b*c*d)] q≠0}
    AnalyticOnNhd ℂ (fun d => qBilateralFourValue a b c d q) U ∧
    ((fun d => qPsi [-q*Complex.sqrt a, b, c, d] [-Complex.sqrt a, a*q/b, a*q/c, a*q/d] q
        (q*a*Complex.sqrt a/(b*c*d)))=ᶠ[𝓝 d₀] (fun d => qBilateralFourValue a b c d q)) ∧
    TauCeti.ContinuesInside
        (fun d => qPsi [-q*Complex.sqrt a, b, c, d] [-Complex.sqrt a, a*q/b, a*q/c, a*q/d] q
        (q*a*Complex.sqrt a/(b*c*d))) U d₀ := by
  intro U
  have hB : b*c*d₀ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hbc := left_ne_zero_of_mul hB
  have hb := left_ne_zero_of_mul hbc
  have hc := right_ne_zero_of_mul hbc
  have hd₀ := right_ne_zero_of_mul hB
  have hden : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun d => qPochhammerListInf [a*q/b,a*q/c,a*q/d,q/b,q/c,q/d,
        q*a*sqrt a/(b*c*d)] q) z := by
    intro z hz0
    apply BilateralContinuity.analyticAt_qPochhammerListInf (l :=
      [fun _ => a*q/b,fun _ => a*q/c,fun d => a*q/d,fun _ => q/b,
        fun _ => q/c,fun d => q/d,fun d => q*a*sqrt a/(b*c*d)]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hbc hz0)
      | fun_prop
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun d => qPochhammerListInf [sqrt a*sqrt q,-sqrt a*sqrt q,-sqrt a*q,
        sqrt q/sqrt a,-sqrt q/sqrt a,-q/sqrt a,a*q/(b*c),a*q/(b*d),a*q/(c*d),
        q*sqrt a/b,q*sqrt a/c,q*sqrt a/d,q] q) z := by
    intro z hz0
    apply BilateralContinuity.analyticAt_qPochhammerListInf (l :=
      [fun _ => sqrt a*sqrt q,fun _ => -sqrt a*sqrt q,fun _ => -sqrt a*q,
        fun _ => sqrt q/sqrt a,fun _ => -sqrt q/sqrt a,fun _ => -q/sqrt a,
        fun _ => a*q/(b*c),fun d => a*q/(b*d),fun d => a*q/(c*d),
        fun _ => q*sqrt a/b,fun _ => q*sqrt a/c,fun d => q*sqrt a/d,fun _ => q]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hb hz0)
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0)
      | fun_prop
  have hF : AnalyticOnNhd ℂ (fun d => qBilateralFourValue a b c d q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hdc : ContinuousOn (fun d : ℂ => qPochhammerListInf
        [a*q/b,a*q/c,a*q/d,q/b,q/c,q/d,q*a*sqrt a/(b*c*d)] q) {z | z≠0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hdc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun d => qPsi [-q*sqrt a,b,c,d] [-sqrt a,a*q/b,a*q/c,a*q/d] q
      (q*a*sqrt a/(b*c*d))) =ᶠ[𝓝 d₀] (fun d => qBilateralFourValue a b c d q) := by
    have h0 : ∀ j : ℕ, a*q/d₀*q^j ≠ 1 := hreg.1 _ (by simp)
    have h1 : ∀ j : ℕ, q/d₀*q^j ≠ 1 := by
      intro j he
      apply hreg.2 d₀ (by simp) j
      rw [pow_succ']
      field_simp at he
      linear_combination -he
    have ht0 : Tendsto (fun d : ℂ => a*q/d) (𝓝 d₀) (𝓝 (a*q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have ht1 : Tendsto (fun d : ℂ => q/d) (𝓝 d₀) (𝓝 (q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have hopen : IsOpen {d : ℂ | ‖q*a*sqrt a‖ < ‖b*c*d‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz,isOpen_ne.mem_nhds hd₀,
      ht0.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      ht1.eventually (eventually_mul_pow_ne_one_nhds hq h1)] with d hzd hd0 hLd hUd
    apply bilateral_four_sum hq0 hq ha hzd
    constructor
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hLd j
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · intro he
        apply hUd j
        rw [he,pow_succ q j]
        field_simp
  exact ⟨hF,heq,(TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `6ψ6` sum, as a function of `e`, analytically continues the bilateral
series. -/
theorem bilateral_six_continues {a b c d e₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a^2‖<‖b*c*d*e₀‖)
    (hreg : QBilateralRegular [q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e₀]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e₀] q) :
    let U : Set ℂ := {e | e≠0 ∧
                        qPochhammerListInf [a*q/b, a*q/c, a*q/d, a*q/e, q/b, q/c, q/d, q/e,
                        q*a^2/(b*c*d*e)] q≠0}
    AnalyticOnNhd ℂ (fun e => qBilateralSixValue a b c d e q) U ∧
    ((fun e => qPsi [q*Complex.sqrt a, -q*Complex.sqrt a, b, c, d, e]
        [Complex.sqrt a, -Complex.sqrt a, a*q/b, a*q/c, a*q/d, a*q/e] q (q*a^2/(b*c*d*e)))=ᶠ[𝓝 e₀]
        (fun e => qBilateralSixValue a b c d e q)) ∧
    TauCeti.ContinuesInside
        (fun e => qPsi [q*Complex.sqrt a, -q*Complex.sqrt a, b, c, d, e]
        [Complex.sqrt a, -Complex.sqrt a, a*q/b, a*q/c, a*q/d, a*q/e] q
        (q*a^2/(b*c*d*e))) U e₀ := by
  intro U
  have hB : b * c * d * e₀ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hbcd := left_ne_zero_of_mul hB
  have he₀ := right_ne_zero_of_mul hB
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd := right_ne_zero_of_mul hbcd
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun e => qPochhammerListInf [a * q / b, a * q / c, a * q / d, a * q / e,
        q / b, q / c, q / d, q / e, q * a ^ 2 / (b * c * d * e)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div analyticAt_id hz0)).mul
        (analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
          ((hAz (analyticAt_const.div analyticAt_id hz0)).mul
            (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
              (mul_ne_zero hbcd hz0))))))))))
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun e => qPochhammerListInf [a * q, a * q / (b * c), a * q / (b * d),
        a * q / (b * e), a * q / (c * d), a * q / (c * e), a * q / (d * e), q, q / a] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero hb hz0))).mul
        (analyticAt_const.mul ((hAz (analyticAt_const.div
          (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0))).mul
          ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
            (mul_ne_zero hd hz0))).mul (analyticAt_const.mul analyticAt_const)))))))
  have hF : AnalyticOnNhd ℂ (fun e => qBilateralSixValue a b c d e q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hdc : ContinuousOn (fun e : ℂ => qPochhammerListInf
        [a * q / b, a * q / c, a * q / d, a * q / e,
          q / b, q / c, q / d, q / e, q * a ^ 2 / (b * c * d * e)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hdc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun e => qPsi [q * Complex.sqrt a, -q * Complex.sqrt a, b, c, d, e]
      [Complex.sqrt a, -Complex.sqrt a, a * q / b, a * q / c, a * q / d, a * q / e]
      q (q * a ^ 2 / (b * c * d * e))) =ᶠ[𝓝 e₀] (fun e => qBilateralSixValue a b c d e q) := by
    have h0 : ∀ j : ℕ, a * q / e₀ * q ^ j ≠ 1 := hreg.1 _ (by simp)
    have h1 : ∀ j : ℕ, q / e₀ * q ^ j ≠ 1 := by
      intro j he
      apply hreg.2 e₀ (by simp) j
      rw [pow_succ']
      field_simp at he
      linear_combination -he
    have ht0 : Tendsto (fun e : ℂ => a * q / e) (𝓝 e₀) (𝓝 (a * q / e₀)) :=
      (continuousAt_const.div continuousAt_id he₀).tendsto
    have ht1 : Tendsto (fun e : ℂ => q / e) (𝓝 e₀) (𝓝 (q / e₀)) :=
      (continuousAt_const.div continuousAt_id he₀).tendsto
    have hopen : IsOpen {e : ℂ | ‖q * a ^ 2‖ < ‖b * c * d * e‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz, isOpen_ne.mem_nhds he₀,
      ht0.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      ht1.eventually (eventually_mul_pow_ne_one_nhds hq h1)] with e hze he0 hLe hUe
    apply bilateral_six_sum hq0 hq ha hze
    constructor
    · intro u hu j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hLe j
    · intro u hu j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · intro he
        apply hUe j
        rw [he, pow_succ q j]
        field_simp
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the base-`q²` bilateral sum, as a function of `c`, analytically continues
the bilateral series. -/
theorem bilateral_even_continues {b c₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hb : b≠0) (hc : c₀≠0)
    (hz : ‖c₀/b^2‖<1) (hreg : QBilateralRegular [b^2,b^2/c₀] [q,c₀*q] (q^2)) :
    let U : Set ℂ := {c | qPochhammerListInf [c*q,c*q^2/b^2,q^2/b^2,c/b^2] (q^2)≠0}
    AnalyticOnNhd ℂ (fun c => qBilateralEvenValue b c q) U ∧
    ((fun c => qPsi [b^2, b^2/c] [q, c*q] (q^2) (c*q^2/b^2))=ᶠ[𝓝 c₀]
        (fun c => qBilateralEvenValue b c q)) ∧
    TauCeti.ContinuesInside (fun c => qPsi [b^2,b^2/c] [q,c*q] (q^2) (c*q^2/b^2)) U c₀ := by
  dsimp only
  let U : Set ℂ := {c | qPochhammerListInf [c*q,c*q^2/b^2,q^2/b^2,c/b^2] (q^2)≠0}
  have hQ0 := pow_ne_zero 2 hq0
  have hQ : ‖q^2‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  let N : List (ℂ → ℂ) := [fun _ => q^2,fun _ => q/b^2,fun t => t*q/b^2]
  let D : List (ℂ → ℂ) := [fun t => t*q,fun t => t*q^2/b^2,fun _ => q^2/b^2,fun t => t/b^2]
  have haN (x : ℂ) : ∀ f∈N,AnalyticAt ℂ f x := by
    intro f hf
    simp only [N,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact analyticAt_const
    · exact analyticAt_const
    · exact (analyticAt_id.mul analyticAt_const).div_const
  have haD (x : ℂ) : ∀ f∈D,AnalyticAt ℂ f x := by
    intro f hf
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact analyticAt_id.mul analyticAt_const
    · exact (analyticAt_id.mul analyticAt_const).div_const
    · exact analyticAt_const
    · exact analyticAt_id.div_const
  have hN (x : ℂ) := BilateralContinuity.analyticAt_qPochhammerListInf hQ (haN x)
  have hD (x : ℂ) := BilateralContinuity.analyticAt_qPochhammerListInf hQ (haD x)
  have hF : AnalyticOnNhd ℂ (fun c => qBilateralEvenValue b c q) U := by
    intro x hx
    have hS : AnalyticAt ℂ (fun t : ℂ => t*sqrt q/b) x :=
      (analyticAt_id.mul analyticAt_const).div_const
    have hSm : AnalyticAt ℂ (fun t : ℂ => -t*sqrt q/b) x :=
      (analyticAt_id.neg.mul analyticAt_const).div_const
    have hI := ((qPochhammerInf_analytic hq) _ (mem_univ _)).comp hS
    have hIm := ((qPochhammerInf_analytic hq) _ (mem_univ _)).comp hSm
    have hden : (2:ℂ)*qPochhammerListInf (D.map fun f => f x) (q^2)≠0 := by
      apply mul_ne_zero (by norm_num)
      simpa only [U,Set.mem_ofPred_eq,D,List.map_cons,List.map_nil] using hx
    simpa only [qBilateralEvenValue,N,D,List.map_cons,List.map_nil,Pi.mul_def,Pi.add_def,
      Pi.div_def,Function.comp_def] using
      (((hN x).div (analyticAt_const.mul (hD x)) hden).mul
        ((analyticAt_const.mul hI).add (analyticAt_const.mul hIm)))
  have hUo : IsOpen U := by
    have hDC : Continuous (fun x => qPochhammerListInf (D.map fun f => f x) (q^2)) :=
      continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
    simpa only [U,D,List.map_cons,List.map_nil] using isOpen_ne_fun hDC continuous_const
  have heq : (fun c => qPsi [b^2,b^2/c] [q,c*q] (q^2) (c*q^2/b^2))=ᶠ[𝓝 c₀]
      (fun c => qBilateralEvenValue b c q) := by
    have hBR := BilateralContinuity.eventually_qBilateralRegular_two (a := fun _ : ℂ => b^2)
      (b := fun t : ℂ => b^2/t) (c := fun _ : ℂ => q) (d := fun t : ℂ => t*q)
      hQ0 hQ continuousAt_const (continuousAt_const.div₀ continuousAt_id hc)
      continuousAt_const (continuousAt_id.mul_const _) (pow_ne_zero 2 hb)
      (div_ne_zero (pow_ne_zero 2 hb) hc) hreg
    have hZ : ∀ᶠ c : ℂ in 𝓝 c₀,‖c/b^2‖<1 :=
      ((continuous_id.div_const (b^2)).norm.continuousAt).eventually_lt_const hz
    have hne : ∀ᶠ c : ℂ in 𝓝 c₀,c≠0 := continuousAt_id.eventually_ne hc
    filter_upwards [hBR,hZ,hne] with c hBc hZc hc0
    exact bilateral_even_sum hq0 hq hb hc0 hZc hBc
  exact ⟨hF, heq,
    (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr heq.symm⟩

end DLMF.QHypergeometric
