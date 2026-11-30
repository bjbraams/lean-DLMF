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

/-!
# Product ratios and transformations of `₂φ₁` and `₃φ₂` (DLMF 17.9.1–17.9.9)

The `q`-product ratios and the transformation formulas DLMF 17.9.1–17.9.9 for `₂φ₁` and `₃φ₂`
series, including Sears' transformations.

## Main definitions

* `qProductRatio`, `qProductRatioInf`: quotients of finite and infinite `q`-products.

## Main results

* `two_phi_one_eq_two_phi_two`, `terminating_two_phi_one_eq_three_phi_one`,
  `two_phi_one_eq_add_three_phi_two`, `two_phi_one_eq_add_three_phi_two_of_ab`:
  DLMF 17.9.1–17.9.3.
* `terminating_two_phi_one_eq_three_phi_two_reversed`,
  `terminating_two_phi_one_eq_three_phi_two`: DLMF 17.9.4–17.9.5.
* `three_phi_two_sears_first`, `three_phi_two_sears_second`: Sears' transformations
  (DLMF 17.9.6–17.9.7).
* `terminating_three_phi_two_first`, `terminating_three_phi_two_second`: DLMF 17.9.8–17.9.9.
* `two_phi_one_eq_two_phi_two'`: a stronger form of 17.9.1 without the hypothesis `q ≠ 0`.

## Implementation notes

The general phase factor is the integer exponent of `DLMF.QHypergeometric.Basic`, including
the `₃φ₁` case.
-/

public noncomputable section
open Complex Finset
open DLMF.QSeries
namespace DLMF.QHypergeometric

/-- Quotient of finite q-products, retaining all parameter repetitions. -/
@[expose]
def qProductRatio (N : ℕ) (a b : List ℂ) (q : ℂ) : ℂ :=
  qPochhammerList a q N / qPochhammerList b q N

/-- The defining formula of `qProductRatio`. -/
theorem qProductRatio_def (N : ℕ) (a b : List ℂ) (q : ℂ) :
    qProductRatio N a b q = qPochhammerList a q N / qPochhammerList b q N := rfl

/-- Quotient of convergent infinite q-products. -/
@[expose]
def qProductRatioInf (a b : List ℂ) (q : ℂ) : ℂ :=
  qPochhammerListInf a q / qPochhammerListInf b q

/-- The defining formula of `qProductRatioInf`. -/
theorem qProductRatioInf_def (a b : List ℂ) (q : ℂ) :
    qProductRatioInf a b q = qPochhammerListInf a q / qPochhammerListInf b q := rfl

/-- The weight `∏_{j<k} (c q^j - b) q^{k(k-1)/2}` of the polynomial `q`-Chu–Vandermonde sum. -/
private def chuWeight (q b : ℂ) (k : ℕ) (c : ℂ) : ℂ :=
  (∏ j ∈ range k, (c*q^j-b))*q^(k.choose 2)

/-- The recursion of `chuWeight` in `k`. -/
private lemma chuWeight_succ (q b : ℂ) (k : ℕ) (c : ℂ) :
    chuWeight q b (k+1) c = (c-b)*q^k*chuWeight q b k (c*q) := by
  simp only [chuWeight, prod_range_succ', pow_zero, mul_one]
  rw [show (k+1).choose 2 = k.choose 2 + k by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]]
  rw [show ∏ j ∈ range k, (c*q^(j+1)-b) = ∏ j ∈ range k, (c*q*q^j-b) from
    prod_congr rfl fun j _ => by ring]
  ring

/-- A polynomial form of the `q`-Chu–Vandermonde sum, valid for all `b`, `c`, `q`. -/
private lemma sum_qBinom_chuWeight (q b : ℂ) (n : ℕ) : ∀ c : ℂ,
    ∑ k ∈ range (n+1), qBinom q n k*chuWeight q b k c*qPochhammer (c*q^k) q (n-k) =
      qPochhammer b q n := by
  induction n with
  | zero => intro c; simp [chuWeight, qPochhammer_zero]
  | succ n ih =>
    intro c
    rw [sum_range_succ']
    simp only [qBinom_succ_succ', add_mul, sum_add_distrib]
    have hS2 : ∑ k ∈ range (n+1), q^(n-k)*qBinom q n k*chuWeight q b (k+1) c*
        qPochhammer (c*q^(k+1)) q (n+1-(k+1)) = (c-b)*q^n*qPochhammer b q n := by
      rw [← ih (c*q), mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [chuWeight_succ, show n+1-(k+1) = n-k by omega, show c*q^(k+1) = c*q*q^k by ring,
        show q^n = q^(n-k)*q^k by rw [← pow_add, Nat.sub_add_cancel hkn]]
      ring
    have hS1 : ∑ k ∈ range (n+1), qBinom q n (k+1)*chuWeight q b (k+1) c*
        qPochhammer (c*q^(k+1)) q (n+1-(k+1)) + qBinom q (n+1) 0*chuWeight q b 0 c*
        qPochhammer (c*q^0) q (n+1-0) = (1-c*q^n)*qPochhammer b q n := by
      rw [← ih c, sum_range_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), sum_range_succ',
        mul_add, mul_sum]
      simp only [zero_mul, add_zero, qBinom_zero_right, Nat.sub_zero, pow_zero, mul_one]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hkn : k < n := mem_range.mp hk
        rw [show n+1-(k+1) = (n-(k+1))+1 by omega, qPochhammer_succ,
          show c*q^(k+1)*q^(n-(k+1)) = c*q^n by
            rw [mul_assoc, ← pow_add, show k+1+(n-(k+1)) = n by omega]]
        ring
      · rw [qPochhammer_succ]; ring
    rw [show ∀ x y z : ℂ, x + y + z = (x + z) + y from fun x y z => by ring]
    rw [show (∑ k ∈ range (n+1), qBinom q n (k+1)*chuWeight q b (k+1) c*
        qPochhammer (c*q^(k+1)) q (n+1-(k+1))) +
        qBinom q (n+1) 0*chuWeight q b 0 c*qPochhammer (c*q^0) q (n+1-0) = _ from hS1]
    rw [show (∑ k ∈ range (n+1), q^(n-k)*qBinom q n k*chuWeight q b (k+1) c*
        qPochhammer (c*q^(k+1)) q (n+1-(k+1))) = _ from hS2, qPochhammer_succ]
    ring

/-- Rearranging an absolutely summable double series along antidiagonals. -/
private lemma tsum_prod_eq_tsum_sum_antidiagonal {T : ℕ × ℕ → ℂ} (h : Summable T) :
    ∑' p, T p = ∑' n, ∑ kl ∈ antidiagonal n, T kl := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq T]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr h).tsum_sigma'
    (fun n ↦ (hasSum_fintype _).summable)

/-- `(q;q)_∞ ≠ 0` for `|q| < 1`. -/
private lemma qPochhammerInf_self_ne_zero'' {q : ℂ} (hq : ‖q‖<1) : qPochhammerInf q q≠0 :=
  qPochhammerInf_ne_zero hq fun n => by
    simpa [pow_succ, mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n

/-- DLMF 17.9.E1 (Jackson's transformation); stronger than DLMF, which assumes `q ≠ 0`. -/
@[dlmf 17.9.E1]
theorem two_phi_one_eq_two_phi_two' (a b c q z : ℂ)
    (hq : ‖q‖<1)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c,a*z,z] q)
    (hz : ‖z‖<1) :
    qPhi [a,b] [c] q (z) =
      qProductRatioInf [z*a] [z] q * qPhi [a,c/b] [c,a*z] q (b*z) := by
  have hb0 : b≠0 := hpar b (by simp)
  have hcn : ∀ n, qPochhammer c q n≠0 := fun n =>
    qPochhammer_ne_zero_of_factors hq (fun j h => hden c (by simp) j (sub_eq_zero.mp h).symm) n
  have hazn : ∀ n, qPochhammer (a*z) q n≠0 := fun n =>
    qPochhammer_ne_zero_of_factors hq (fun j h => hden (a*z) (by simp) j (sub_eq_zero.mp h).symm) n
  have hqn := qPochhammer_self_ne_zero hq
  have hzI : qPochhammerInf z q≠0 := qPochhammerInf_ne_zero_of_norm_lt_one hz hq
  set Y : ℕ → ℂ := fun k => qPochhammer a q k*chuWeight q b k c/
    (qPochhammer c q k*qPochhammer q q k)*z^k
  set T : ℕ × ℕ → ℂ := fun p =>
    Y p.1*(qPochhammer (a*q^p.1) q p.2/qPochhammer q q p.2*z^p.2)
  -- the right side, row by row
  have hrow (k : ℕ) : qProductRatioInf [z*a] [z] q*qPhiTerm [a,c/b] [c,a*z] q (b*z) k =
      ∑' m, T (k,m) := by
    simp only [T]
    rw [tsum_mul_left, ← q_binomial_theorem hq hz]
    have htri : DLMF.QSeries.TripleProduct.tri (k:ℤ) = ((k.choose 2 : ℕ) : ℤ) := by
      simpa using (DLMF.QSeries.TripleProduct.tri_sub_cast k 0).symm
    have hW : chuWeight q b k c = qPochhammer (c/b) q k*(-1)^k*q^(k.choose 2)*b^k := by
      simp only [chuWeight, qPochhammer_eq_prod]
      rw [mul_comm (_ * _) (b^k), ← mul_assoc, ← mul_assoc, show b^k*∏ i ∈ range k,
        (1-c/b*q^i) = ∏ i ∈ range k, (b*(1-c/b*q^i)) by rw [prod_mul_distrib, prod_const,
        card_range], show (-1:ℂ)^k = ∏ _i ∈ range k, (-1:ℂ) by rw [prod_const, card_range],
        ← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun i _ => by field_simp; ring
    simp only [qProductRatioInf, qPhiTerm, qPhiExponent, qPochhammerListInf, qPochhammerList,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons,
      List.length_nil, htri, Y, hW]
    rw [qPochhammerInf_mul_qPochhammer (a := z*a) hq k, show z*a = a*z by ring,
      show a*q^k*z = a*z*q^k by ring]
    norm_num
    have := hcn k; have := hazn k; have := hqn k
    field_simp
    ring
  -- summability of the double series
  obtain ⟨C1,hC1⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq
    (qPochhammerInf_ne_zero hq fun n h => hden c (by simp) n (sub_eq_zero.mp h).symm)
  obtain ⟨C2,hC2⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq
    (qPochhammerInf_self_ne_zero'' hq)
  set Ea := Real.exp (‖a‖/(1-‖q‖))
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2' : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hYb (k : ℕ) : ‖Y k‖ ≤ Ea*C1*C2*((‖c‖+‖b‖)*‖z‖)^k*‖q‖^(k.choose 2) := by
    simp only [Y, chuWeight, div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_prod]
    have h1 := norm_qPochhammer_le_exp (w := a) hq k
    have h2 : ∏ j ∈ range k, ‖c*q^j-b‖ ≤ (‖c‖+‖b‖)^k := by
      calc ∏ j ∈ range k, ‖c*q^j-b‖ ≤ ∏ _j ∈ range k, (‖c‖+‖b‖) := by
            gcongr with j hj
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_pow]
            gcongr
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
        _ = (‖c‖+‖b‖)^k := by rw [prod_const, card_range]
    have h3 := hC1 k
    have h4 := hC2 k
    rw [mul_pow]
    calc _ = ‖qPochhammer a q k‖*‖(qPochhammer c q k)⁻¹‖*‖(qPochhammer q q k)⁻¹‖*
          (∏ j ∈ range k, ‖c*q^j-b‖)*‖z‖^k*‖q‖^(k.choose 2) := by ring
      _ ≤ Ea*C1*C2*(‖c‖+‖b‖)^k*‖z‖^k*‖q‖^(k.choose 2) := by gcongr
      _ = _ := by ring
  have hYs : Summable fun k => ‖Y k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hYb
      (((summable_pow_mul_pow_choose_two (R := (‖c‖+‖b‖)*‖z‖) (by positivity) (norm_nonneg q)
        hq).mul_left (Ea*C1*C2)).congr fun k => by ring)
  have hGb (k m : ℕ) : ‖qPochhammer (a*q^k) q m/qPochhammer q q m*z^m‖ ≤ Ea*C2*‖z‖^m := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have hak : ‖a*q^k‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h1 : ‖qPochhammer (a*q^k) q m‖ ≤ Ea := (norm_qPochhammer_le_exp hq m).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hak (by linarith [norm_nonneg q])))
    have h2 := hC2 m
    gcongr
  have hT : Summable T := by
    refine Summable.of_norm_bounded ((hYs.mul_of_nonneg
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (Ea*C2))
      (fun _ => norm_nonneg _) (fun _ => by positivity))) fun p => ?_
    simp only [T, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [norm_mul] using hGb p.1 p.2) (norm_nonneg _)
  -- assemble
  have hrhs : qProductRatioInf [z*a] [z] q*qPhi [a,c/b] [c,a*z] q (b*z) = ∑' p, T p := by
    rw [qPhi, ← tsum_mul_left, hT.tsum_prod]
    exact tsum_congr hrow
  rw [hrhs, tsum_prod_eq_tsum_sum_antidiagonal hT, qPhi_eq_basicHypergeometric (by simp)]
  simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m => T (k,m)) n]
  have hS := sum_qBinom_chuWeight q b n c
  have hS' : ∑ k ∈ range (n+1), chuWeight q b k c/(qPochhammer c q k*qPochhammer q q k*
      qPochhammer q q (n-k)) = qPochhammer b q n/(qPochhammer c q n*qPochhammer q q n) := by
    rw [← hS, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hB := qBinom_mul_qPochhammer q k (n-k)
    have hC := qPochhammer_add c q k (n-k)
    rw [Nat.add_sub_cancel' hkn] at hB hC
    rw [← hB, hC]
    have := hcn k; have := hcn n; have := hqn k; have := hqn (n-k)
    have hcc : qPochhammer (c*q^k) q (n-k) ≠ 0 := by
      intro h; apply hcn n; rw [hC, h, mul_zero]
    have hqb : qBinom q n k ≠ 0 := by intro h; apply hqn n; rw [← hB, h]; ring
    field_simp
  rw [show qPochhammer a q n*qPochhammer b q n/(qPochhammer c q n*qPochhammer q q n)*z^n =
    qPochhammer a q n*z^n*(qPochhammer b q n/(qPochhammer c q n*qPochhammer q q n)) by ring,
    ← hS', mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hA := qPochhammer_add a q k (n-k)
  rw [Nat.add_sub_cancel' hkn] at hA
  have hz' : z^n = z^k*z^(n-k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  simp only [T, Y]
  rw [hA, hz']
  have := hcn k; have := hqn k; have := hqn (n-k)
  field_simp

/-- Heine-type transformation of `₂φ₁` into `₂φ₂` (DLMF 17.9.1):
`₂φ₁(a, b; c; q, z) = (az; q)_∞ / (z; q)_∞ · ₂φ₂(a, c/b; c, az; q, bz)`,
for `0 < |q| < 1`, `|z| < 1`, `b ≠ 0`, and `c`, `az`, `z` off the lattices `q^{-n}`. -/
@[dlmf 17.9.E1]
theorem two_phi_one_eq_two_phi_two (a b c q z : ℂ)
    (hq : ‖q‖<1) (_hq0 : q≠0)
    (hpar : ∀ x ∈ [b], x≠0)
    (hden : QDenominatorRegular [c,a*z,z] q)
    (hz : ‖z‖<1) :
    qPhi [a,b] [c] q (z) =
      qProductRatioInf [z*a] [z] q * qPhi [a,c/b] [c,a*z] q (b*z) :=
  two_phi_one_eq_two_phi_two' a b c q z hq hpar hden hz

/-- Terminating `₂φ₁` as a `₃φ₁` (DLMF 17.9.2):
`₂φ₁(q^{-n}, b; c; q, z) = (c/b; q)_n / (c; q)_n · bⁿ · ₃φ₁(q^{-n}, b, q/z; b q^{1-n}/c; q, z/c)`,
for `0 < |q| < 1`, nonzero `b`, `c`, `z`, and `c`, `b q^{1-n}/c` off the lattices `q^{-m}`. -/
@[dlmf 17.9.E2]
theorem terminating_two_phi_one_eq_three_phi_one (n : ℕ) (b c q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,z], x≠0)
    (hden : QDenominatorRegular [c,b*q^(1-(n:ℤ))/c] q) :
    qPhi [q^(-(n:ℤ)),b] [c] q (z) =
      qProductRatio n [c/b] [c] q * b^n * qPhi [q^(-(n:ℤ)),b,q/z] [b*q^(1-(n:ℤ))/c] q (z/c) := by
  have hreg : ∀ x ∈ [c,b*q^(1-(n:ℤ))/c], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hC := hreg c (by simp)
  have h₁ := hreg (b*q^(1-(n:ℤ))/c) (by simp)
  rw [hz'] at h₁
  have H := phiSum_two_one_three_one n hq0 hq (hpar b (by simp)) (hpar c (by simp))
    (hpar z (by simp)) hC h₁
  rw [qPhi_three_one_eq_sum hq0, qPhi_two_one_eq_phiSum hq0, hz']
  simp only [qProductRatio, qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hC]
  linear_combination H

/-- Nonterminating `₂φ₁` as a sum of two `₃φ₂` series at argument `q` (DLMF 17.9.3):
`₂φ₁(a, b; c; q, z) = (abz/c; q)_∞/(bz/c; q)_∞ · ₃φ₂(a, c/b, 0; c, cq/(bz); q, q)
  + (a, bz, c/b; q)_∞/(c, z, c/(bz); q)_∞ · ₃φ₂(z, abz/c, 0; bz, bzq/c; q, q)`,
for `0 < |q| < 1`, `|z| < 1`, nonzero `b`, `c`, `z`, and the listed lower parameters and
product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.9.E3]
theorem two_phi_one_eq_add_three_phi_two (a b c q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,z], x≠0)
    (hden : QDenominatorRegular [c,b*z/c,z,c/(b*z),b*z,b*z*q/c,c*q/(b*z)] q)
    (hz : ‖z‖<1) :
    qPhi [a,b] [c] q (z) =
      qProductRatioInf [a*b*z/c] [b*z/c] q * qPhi [a, c/b, 0] [c, c*q/(b*z)] q (q) +
          qProductRatioInf [a, b*z, c/b] [c, z, c/(b*z)] q *
          qPhi [z, a*b*z/c, 0] [b*z, b*z*q/c] q (q) := by
  sorry

/-- Second decomposition of a nonterminating `₂φ₁` into two `₃φ₂` series at argument `q`
(DLMF 17.9.3_5):
`₂φ₁(a, b; c; q, z) = (c/a, c/b; q)_∞/(c, c/(ab); q)_∞ · ₃φ₂(a, b, abz/c; qab/c, 0; q, q)
  + (a, b, abz/c; q)_∞/(c, ab/c, z; q)_∞ · ₃φ₂(c/a, c/b, z; qc/(ab), 0; q, q)`,
for `0 < |q| < 1`, `|z| < 1`, nonzero `a`, `b`, `c`, and the listed lower parameters and
product denominators off the lattices `q^{-n}`. -/
@[dlmf 17.9.E3_5]
theorem two_phi_one_eq_add_three_phi_two_of_ab (a b c q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c], x≠0)
    (hden : QDenominatorRegular [c,c/(a*b),a*b/c,z,q*a*b/c,q*c/(a*b),0] q)
    (hz : ‖z‖<1) :
    qPhi [a,b] [c] q (z) =
      qProductRatioInf [c/a, c/b] [c, c/(a*b)] q * qPhi [a, b, a*b*z/c] [q*a*b/c, 0] q (q) +
          qProductRatioInf [a, b, a*b*z/c] [c, a*b/c, z] q *
          qPhi [c/a, c/b, z] [q*c/(a*b), 0] q (q) := by
  sorry

/-- Terminating `₂φ₁` as a balanced `₃φ₂` obtained by reversing the order of summation
(DLMF 17.9.4):
`₂φ₁(q^{-n}, b; c; q, z) = (c/b; q)_n/(c; q)_n · (bz/q)ⁿ ·
  ₃φ₂(q^{-n}, q/z, q^{1-n}/c; b q^{1-n}/c, 0; q, q)`,
for `0 < |q| < 1`, nonzero `b`, `c`, `z`, and `c`, `b q^{1-n}/c` off the lattices `q^{-m}`. -/
@[dlmf 17.9.E4]
theorem terminating_two_phi_one_eq_three_phi_two_reversed (n : ℕ) (b c q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,z], x≠0)
    (hden : QDenominatorRegular [c,b*q^(1-(n:ℤ))/c,0] q) :
    qPhi [q^(-(n:ℤ)),b] [c] q (z) =
      qProductRatio n [c/b] [c] q * (b*z/q)^n *
          qPhi [q^(-(n:ℤ)), q/z, q^(1-(n:ℤ))/c] [b*q^(1-(n:ℤ))/c, 0] q (q) := by
  have hreg : ∀ x ∈ [c,b*q^(1-(n:ℤ))/c,0], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hz1 : q^(1-(n:ℤ)) = q*q⁻¹^n := SearsTransformation.zpow_one_sub_natCast hq0 n
  have hb := hpar b (by simp)
  have hc := hpar c (by simp)
  have hz := hpar z (by simp)
  have hQ0 : q⁻¹^n ≠ 0 := pow_ne_zero _ (inv_ne_zero hq0)
  have hC := hreg c (by simp)
  have h₁ := hreg (b*q^(1-(n:ℤ))/c) (by simp)
  rw [hz'] at h₁
  have H5 := phiSum_two_one_sears z n hq0 hq hb hc hC h₁
  have H8 := searsSum_three_two_first (c := b*z*q⁻¹^n/c) (d := b*q*q⁻¹^n/c) (e := 0) n hq0 hq
    hb (div_ne_zero (by simp [*]) hc)
    (div_ne_zero (by simp [*]) hc) h₁ (by simp [qPochhammer_zero_param])
    (by simp [qPochhammer_zero_param])
  simp only [mul_zero, zero_div, qPochhammer_zero_param, one_mul, mul_one] at H8
  rw [show b * q * q⁻¹ ^ n / c / b = q * q⁻¹ ^ n / c by field_simp,
    show b * q * q⁻¹ ^ n / c / (b * z * q⁻¹ ^ n / c) = q / z by field_simp,
    show b * (b * z * q⁻¹ ^ n / c) / (b * q * q⁻¹ ^ n / c) = b * z / q by field_simp] at H8
  have hs : searsSum q n (q * q⁻¹ ^ n / c) (q / z) 0 (b * q * q⁻¹ ^ n / c) 0 0 =
      searsSum q n (q / z) (q * q⁻¹ ^ n / c) 0 (b * q * q⁻¹ ^ n / c) 0 0 := by
    unfold searsSum; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs] at H8
  rw [qPhi_three_two_eq_searsSum hq0, qPhi_two_one_eq_phiSum hq0, hz', hz1]
  simp only [qProductRatio, qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hC, mul_assoc, ← H8]
  linear_combination H5

/-- Terminating `₂φ₁` as a `₃φ₂` at argument `q` (DLMF 17.9.5):
`₂φ₁(q^{-n}, b; c; q, z) = (c/b; q)_n/(c; q)_n · ₃φ₂(q^{-n}, b, bzq^{-n}/c; b q^{1-n}/c, 0; q, q)`,
for `0 < |q| < 1`, nonzero `b`, `c`, and `c`, `b q^{1-n}/c` off the lattices `q^{-m}`. -/
@[dlmf 17.9.E5]
theorem terminating_two_phi_one_eq_three_phi_two (n : ℕ) (b c q z : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c], x≠0)
    (hden : QDenominatorRegular [c,b*q^(1-(n:ℤ))/c,0] q) :
    qPhi [q^(-(n:ℤ)),b] [c] q (z) =
      qProductRatio n [c/b] [c] q *
          qPhi [q^(-(n:ℤ)), b, b*z*q^(-(n:ℤ))/c] [b*q^(1-(n:ℤ))/c, 0] q (q) := by
  have hreg : ∀ x ∈ [c,b*q^(1-(n:ℤ))/c,0], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hzn : q^(-(n:ℤ)) = q⁻¹^n := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hC := hreg c (by simp)
  have h₁ := hreg (b*q^(1-(n:ℤ))/c) (by simp)
  rw [hz'] at h₁
  have H := phiSum_two_one_sears z n hq0 hq (hpar b (by simp)) (hpar c (by simp)) hC h₁
  rw [qPhi_three_two_eq_searsSum hq0, qPhi_two_one_eq_phiSum hq0, hzn, hz']
  simp only [qProductRatio, qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [div_mul_eq_mul_div, eq_div_iff hC]
  linear_combination H

/-- Sears' first transformation of a nonterminating `₃φ₂` with argument `de/(abc)`
(DLMF 17.9.6):
`₃φ₂(a, b, c; d, e; q, de/(abc)) = (e/a, de/(bc); q)_∞/(e, de/(abc); q)_∞ ·
  ₃φ₂(a, d/b, d/c; d, de/(bc); q, e/a)`,
for `0 < |q| < 1`, nonzero `a`, `b`, `c`, `|de/(abc)| < 1`, `|e/a| < 1`, and `d`, `e`,
`de/(abc)`, `de/(bc)` off the lattices `q^{-n}`. -/
@[dlmf 17.9.E6]
theorem three_phi_two_sears_first (a b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c], x≠0)
    (hden : QDenominatorRegular [d,e,d*e/(a*b*c),d*e/(b*c)] q)
    (hz : ‖d*e/(a*b*c)‖<1)
    (he : ‖e/a‖<1) :
    qPhi [a,b,c] [d,e] q (d*e/(a*b*c)) =
      qProductRatioInf [e/a, d*e/(b*c)] [e, d*e/(a*b*c)] q *
          qPhi [a, d/b, d/c] [d, d*e/(b*c)] q (e/a) := by
  have ha0 : a ≠ 0 := hpar a (by simp)
  have hb0 : b ≠ 0 := hpar b (by simp)
  have hc0 : c ≠ 0 := hpar c (by simp)
  have hI0 : qPochhammerInf (0 : ℂ) q = 1 := by simp [qPochhammerInf]
  by_cases he0 : e = 0
  · subst e
    simp [qProductRatioInf, qPochhammerListInf, hI0]
  by_cases hd0 : d = 0
  · subst d
    have hEI : qPochhammerInf e q ≠ 0 := qPochhammerInf_ne_zero hq
      fun j h => hden e (by simp) j (sub_eq_zero.mp h).symm
    have hWI := qPochhammerInf_ne_zero_of_norm_lt_one he hq
    have hG := one_phi_zero (a := a) hq he
    rw [show a * (e / a) = e by field_simp] at hG
    simp only [zero_mul, zero_div, qPhi_zero, qProductRatioInf, qPochhammerListInf,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hI0, mul_one]
    rw [SearsLimit.qPhi_three_two_zero_parameters, hG]
    field_simp
  have hz0 : d * e / (a * b * c) ≠ 0 :=
    div_ne_zero (mul_ne_zero hd0 he0) (mul_ne_zero (mul_ne_zero ha0 hb0) hc0)
  have hbal : d * e = a * b * c * (d * e / (a * b * c)) := by field_simp
  have hv : a * (d * e / (a * b * c)) = d * e / (b * c) := by field_simp
  have hreg : QDenominatorRegular [d, e, a * (d * e / (a * b * c))] q := by
    intro x hx j
    rw [hv] at hx
    exact hden x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) j
  have H := SearsLimit.first_transformation hq0 hq ha0 hb0 hc0 hd0 he0 hz0 hz he hbal hreg
  simpa only [hv, qProductRatioInf, qPochhammerListInf, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using H

/-- Sears' second transformation of a nonterminating `₃φ₂` with argument `de/(abc)`
(DLMF 17.9.7):
`₃φ₂(a, b, c; d, e; q, de/(abc)) = (b, de/(ab), de/(bc); q)_∞/(d, e, de/(abc); q)_∞ ·
  ₃φ₂(d/b, e/b, de/(abc); de/(ab), de/(bc); q, b)`,
for `0 < |q| < 1`, nonzero `a`, `b`, `c`, `|de/(abc)| < 1`, `|b| < 1`, and the lower
parameters off the lattices `q^{-n}`. -/
@[dlmf 17.9.E7]
theorem three_phi_two_sears_second (a b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [a,b,c], x≠0)
    (hden : QDenominatorRegular [d,e,d*e/(a*b*c),d*e/(a*b),d*e/(b*c)] q)
    (hz : ‖d*e/(a*b*c)‖<1)
    (hb : ‖b‖<1) :
    qPhi [a,b,c] [d,e] q (d*e/(a*b*c)) =
      qProductRatioInf [b, d*e/(a*b), d*e/(b*c)] [d, e, d*e/(a*b*c)] q *
          qPhi [d/b, e/b, d*e/(a*b*c)] [d*e/(a*b), d*e/(b*c)] q (b) := by
  have ha0 : a ≠ 0 := hpar a (by simp)
  have hb0 : b ≠ 0 := hpar b (by simp)
  have hc0 : c ≠ 0 := hpar c (by simp)
  have hI0 : qPochhammerInf (0 : ℂ) q = 1 := by simp [qPochhammerInf]
  have hBI := qPochhammerInf_ne_zero_of_norm_lt_one hb hq
  by_cases he0 : e = 0
  · subst e
    have hDI : qPochhammerInf d q ≠ 0 := qPochhammerInf_ne_zero hq
      fun j h => hden d (by simp) j (sub_eq_zero.mp h).symm
    have hG := one_phi_zero (a := d / b) hq hb
    rw [show d / b * b = d by field_simp] at hG
    simp only [mul_zero, zero_div, qPhi_zero, qProductRatioInf, qPochhammerListInf,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hI0, mul_one]
    rw [SearsLimit.qPhi_three_two_zero_parameters, hG]
    field_simp
  by_cases hd0 : d = 0
  · subst d
    have hEI : qPochhammerInf e q ≠ 0 := qPochhammerInf_ne_zero hq
      fun j h => hden e (by simp) j (sub_eq_zero.mp h).symm
    have hG := one_phi_zero (a := e / b) hq hb
    rw [show e / b * b = e by field_simp] at hG
    simp only [zero_mul, zero_div, qPhi_zero, qProductRatioInf, qPochhammerListInf,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hI0, mul_one, one_mul]
    rw [SearsLimit.qPhi_three_two_zero_parameters_middle, hG]
    field_simp
  have hz0 : d * e / (a * b * c) ≠ 0 :=
    div_ne_zero (mul_ne_zero hd0 he0) (mul_ne_zero (mul_ne_zero ha0 hb0) hc0)
  have hbal : d * e = a * b * c * (d * e / (a * b * c)) := by field_simp
  have H := SearsLimit.second_transformation hq0 hq ha0 hb0 hc0 hd0 he0 hz0 hz hb hbal hden
  simpa only [qProductRatioInf, qPochhammerListInf, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc] using H

/-- First transformation of a terminating `₃φ₂` at argument `q` (DLMF 17.9.8):
`₃φ₂(q^{-n}, b, c; d, e; q, q) = (de/(bc); q)_n/(e; q)_n · (bc/d)ⁿ ·
  ₃φ₂(q^{-n}, d/b, d/c; d, de/(bc); q, q)`,
for `0 < |q| < 1`, nonzero `b`, `c`, `d`, and `d`, `e`, `de/(bc)` off the lattices `q^{-m}`. -/
@[dlmf 17.9.E8]
theorem terminating_three_phi_two_first (n : ℕ) (b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,d], x≠0)
    (hden : QDenominatorRegular [d,e,d*e/(b*c)] q) :
    qPhi [q^(-(n:ℤ)),b,c] [d,e] q (q) =
      qProductRatio n [d*e/(b*c)] [e] q * (b*c/d)^n *
          qPhi [q^(-(n:ℤ)), d/b, d/c] [d, d*e/(b*c)] q (q) := by
  have hreg : ∀ x ∈ [d,e,d*e/(b*c)], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hE := hreg e (by simp)
  have H := searsSum_three_two_first n hq0 hq (hpar b (by simp)) (hpar c (by simp))
    (hpar d (by simp)) (hreg d (by simp)) hE (hreg (d*e/(b*c)) (by simp))
  simp only [qPhi_three_two_eq_searsSum hq0, qProductRatio, qPochhammerList, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hE]
  linear_combination H

/-- Second transformation of a terminating `₃φ₂` at argument `q` (DLMF 17.9.9):
`₃φ₂(q^{-n}, b, c; d, e; q, q) = (e/c; q)_n/(e; q)_n · cⁿ ·
  ₃φ₂(q^{-n}, c, d/b; d, c q^{1-n}/e; q, bq/e)`,
for `0 < |q| < 1`, nonzero `b`, `c`, `e`, and `d`, `e`, `c q^{1-n}/e` off the lattices
`q^{-m}`. -/
@[dlmf 17.9.E9]
theorem terminating_three_phi_two_second (n : ℕ) (b c d e q : ℂ)
    (hq : ‖q‖<1) (hq0 : q≠0)
    (hpar : ∀ x ∈ [b,c,e], x≠0)
    (hden : QDenominatorRegular [d,e,c*q^(1-(n:ℤ))/e] q) :
    qPhi [q^(-(n:ℤ)),b,c] [d,e] q (q) =
      qProductRatio n [e/c] [e] q * c^n *
          qPhi [q^(-(n:ℤ)), c, d/b] [d, c*q^(1-(n:ℤ))/e] q (b*q/e) := by
  have hreg : ∀ x ∈ [d,e,c*q^(1-(n:ℤ))/e], qPochhammer x q n ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hden hx n
  have hz' : ∀ x : ℂ, x*q^(1-(n:ℤ)) = x*q*q⁻¹^n := fun x => by
    rw [SearsTransformation.zpow_one_sub_natCast hq0]; ring
  have hE := hreg e (by simp)
  have h₁ := hreg (c*q^(1-(n:ℤ))/e) (by simp)
  rw [hz'] at h₁
  have H := phiSum_three_two_second n hq0 hq (hpar b (by simp)) (hpar c (by simp))
    (hpar e (by simp)) (hreg d (by simp)) hE h₁
  simp only [qPhi_three_two_eq_searsSum hq0, qPhi_three_two_eq_phiSum hq0, qProductRatio,
    qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hz']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hE]
  linear_combination H

end DLMF.QHypergeometric
