/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.OrthogonalPolynomials.QOrthogonalityTools
import TauCeti.Probability.Distributions.LogNormal.Basic
import DLMF.OrthogonalPolynomials.QFamilies.RogersOrthogonality
import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonOrthogonality
import DLMF.QHypergeometric.BasicSummations.QGauss
import DLMF.QHypergeometric.BasicSummations.OnePhiZero
import DLMF.QHypergeometric.Convergence
import DLMF.QSeries.QBinomial
import DLMF.OrthogonalPolynomials.Hahn.Orthogonality
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.OrthogonalPolynomials.QFamilies.QHahnAndLittleJacobi

/-!
# Orthogonality and identities of q-orthogonal polynomial families

Stieltjes–Wigert orthogonality (DLMF §18.27), and the Laurent form, orthogonality and q-Racah
duality of the Askey–Wilson class (DLMF §18.28). The families themselves are defined in
`DLMF.OrthogonalPolynomials.Basic.QFamilies`; the q-Hahn, little q-Jacobi and q-Laguerre
orthogonality relations live in `DLMF.OrthogonalPolynomials.QFamilies.QHahnAndLittleJacobi`.

## Main results

* `stieltjesWigert_orthogonal`: DLMF 18.27.20.
* `askeyWilson_laurent_representation`: DLMF 18.28.1_5.
* `askeyWilson_orthogonal`: DLMF 18.28.2.
* `qGegenbauer_orthogonal`: DLMF 18.28.15; the continuous `q`-Hermite orthogonality 18.28.17 is in
  `DLMF.OrthogonalPolynomials.QFamilies.ContinuousQHermite`.
* `qRacah_duality`: DLMF 18.28.23.

## Implementation notes

The finite form `askeyWilson` requires `a ≠ 0`; statements keep that hypothesis rather than
assigning continuation values at `a = 0`. Stieltjes–Wigert

orthogonality uses the log-normal density and moments from
`TauCeti.Probability.Distributions.LogNormal.Basic`, followed by Cauchy's finite q-binomial
theorem.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public section

open Complex Polynomial MeasureTheory Filter DLMF.QSeries

open scoped Real Nat Topology NNReal ENNReal

open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- A triangular-number identity for the exponents of the lognormal moments. -/
private lemma twice_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

open TauCeti.Probability in
/-- Gaussian-in-logarithm moments, obtained from TauCeti’s lognormal density and moments. -/
private lemma logGaussian_moment {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(Real.log x) ^ 2 / (2 * s))) (Set.Ioi 0) ∧
    ∫ x : ℝ in Set.Ioi 0, x ^ k * Real.exp (-(Real.log x) ^ 2 / (2 * s)) =
      Real.sqrt (2 * Real.pi * s) * Real.exp ((k + 1 : ℝ) ^ 2 * s / 2) := by
  let v : ℝ≥0 := ⟨s, hs.le⟩
  have hv : v ≠ 0 := by intro h; have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h; exact hs.ne' this
  have hC : Real.sqrt (2 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have htop (x : ℝ) : logNormalPDF 0 v x < ∞ := by
    rcases le_or_gt x 0 with hx | hx
    · rw [logNormalPDF_of_nonpos hx]
      exact ENNReal.zero_lt_top
    · rw [logNormalPDF_of_pos hx]
      exact ENNReal.ofReal_lt_top
  have hint := integrable_pow_logNormalMeasure 0 v (k + 1)
  rw [logNormalMeasure_eq_withDensity 0 hv,
    integrable_withDensity_iff (measurable_logNormalPDF 0 v)
      (Filter.Eventually.of_forall htop)] at hint
  simp only [toReal_logNormalPDF] at hint
  have hI := integral_pow_logNormalMeasure 0 v (k + 1)
  rw [logNormalMeasure_eq_withDensity 0 hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_logNormalPDF 0 v)
      (Filter.Eventually.of_forall htop)] at hI
  simp only [smul_eq_mul] at hI
  simp only [toReal_logNormalPDF] at hI
  change (∫ x : ℝ, logNormalPDFReal 0 v x * x ^ (k + 1)) =
    Real.exp (((k + 1 : ℕ) : ℝ) * 0 + (((k + 1 : ℕ) : ℝ)) ^ 2 * s / 2) at hI
  simp only [Nat.cast_add, Nat.cast_one, mul_zero, zero_add] at hI
  have he : (Set.Ioi (0 : ℝ)).indicator
      (fun x => x ^ k * Real.exp (-(Real.log x) ^ 2 / (2 * s))) =
      fun x => Real.sqrt (2 * Real.pi * s) * (x ^ (k + 1) * logNormalPDFReal 0 v x) := by
    funext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, logNormalPDFReal_of_pos hx]
      change x ^ k * Real.exp (-(Real.log x) ^ 2 / (2 * s)) =
        Real.sqrt (2 * Real.pi * s) * (x ^ (k + 1) *
          ((x * Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(Real.log x - 0) ^ 2 / (2 * s))))
      simp only [sub_zero, pow_succ]
      field_simp
    · rw [Set.indicator_of_notMem hx, logNormalPDFReal_of_nonpos (le_of_not_gt hx)]
      simp
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, he]
    exact hint.const_mul _
  · rw [← integral_indicator measurableSet_Ioi, he, integral_const_mul]
    rw [show (fun x => x ^ (k + 1) * logNormalPDFReal 0 v x) =
      (fun x => logNormalPDFReal 0 v x * x ^ (k + 1)) by ext; ring]
    rw [hI]

/-- The scaled monomial moments of the Stieltjes–Wigert weight are reciprocal triangular powers of
`q`. -/
theorem stieltjesWigert_scaled_moment_real {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (Real.sqrt q * x) ^ k *
      Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹))) (Set.Ioi 0) ∧
    ∫ x : ℝ in Set.Ioi 0, (Real.sqrt q * x) ^ k *
      Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹)) =
      (Real.sqrt (2 * Real.pi * (-Real.log q)) * Real.exp (-Real.log q / 2)) /
        q ^ (k + 1).choose 2 := by
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  obtain ⟨hint, hI⟩ := logGaussian_moment hs k
  have he : (fun x : ℝ => (Real.sqrt q * x) ^ k *
      Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹))) =
      fun x => Real.sqrt q ^ k * (x ^ k * Real.exp (-(Real.log x) ^ 2 / (2 * -Real.log q))) := by
    funext x
    rw [Real.log_inv, mul_pow]
    ring
  rw [he]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hI]
  have heq : Real.sqrt q ^ k * Real.exp ((k + 1 : ℝ) ^ 2 * (-Real.log q) / 2) =
      Real.exp (-Real.log q / 2) / q ^ (k + 1).choose 2 := by
    rw [← Real.exp_log hq, ← Real.exp_half, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
    simp only [Real.log_exp]
    congr 1
    have hc : (2 : ℝ) * ((k + 1).choose 2 : ℝ) + (k + 1) = (k + 1) ^ 2 := by
      exact_mod_cast twice_choose_two_add (k + 1)
    linear_combination Real.log q / 2 * hc
  calc _ = Real.sqrt (2 * Real.pi * -Real.log q) *
      (Real.sqrt q ^ k * Real.exp ((k + 1 : ℝ) ^ 2 * (-Real.log q) / 2)) := by ring
       _ = _ := by rw [heq]; ring

/-- Cauchy’s finite q-binomial theorem cancels every moment below the polynomial’s degree. -/
theorem stieltjesWigert_moment_sum {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {i n : ℕ} (hin : i < n) :
    ∑ k ∈ Finset.range (n + 1), q ^ (k ^ 2) * (-1) ^ k /
      (qPochhammer q q k * qPochhammer q q (n - k)) / q ^ (i + k + 1).choose 2 = 0 := by
  have he (k : ℕ) : k ^ 2 + (i + 1).choose 2 + i * k =
      k.choose 2 + (i + k + 1).choose 2 := by
    have h1 := twice_choose_two_add k
    have h2 := twice_choose_two_add (i + 1)
    have h3 := twice_choose_two_add (i + k + 1)
    nlinarith
  have hz : qPochhammer (q⁻¹ ^ i) q n = 0 :=
    QOrthogonality.qPochhammer_eq_zero hin (by simp [inv_pow, hq0])
  rw [← zero_div (qPochhammer q q n * q ^ (i + 1).choose 2), ← hz,
    qPochhammer_eq_sum_qBinom, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
  have hB := qBinom_mul_qPochhammer q k (n - k)
  rw [Nat.add_sub_cancel' hkn] at hB
  have h1 := qPochhammer_self_ne_zero hq k
  have h2 := qPochhammer_self_ne_zero hq (n - k)
  have h3 := qPochhammer_self_ne_zero hq n
  rw [inv_pow, inv_pow, ← pow_mul]
  have hp : q ^ (k ^ 2) * q ^ (i + 1).choose 2 * q ^ (i * k) =
      q ^ k.choose 2 * q ^ (i + k + 1).choose 2 := by
    simp only [← pow_add]
    rw [he]
  field_simp
  rw [← hB]
  linear_combination (qBinom q n k * qPochhammer q q k * qPochhammer q q (n - k)) * hp

/-- Orthogonality of the Stieltjes–Wigert polynomials on `(0, ∞)`, for `0 < q`, `q < 1` and `m ≠ n`
(DLMF 18.27.20): `∫ x : ℝ in Set.Ioi 0, stieltjesWigert q m (Real.sqrt q * x) * stieltjesWigert
q n (Real.sqrt q * x) * Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹)) = 0`. -/
@[dlmf 18.27.E20]
theorem stieltjesWigert_orthogonal {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x : ℝ in Set.Ioi 0, stieltjesWigert q m (Real.sqrt q * x) *
      stieltjesWigert q n (Real.sqrt q * x) *
      Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹)) = 0 := by
  let u (x : ℝ) : ℂ := Real.sqrt q * x
  let w (x : ℝ) : ℂ := Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹))
  let K : ℂ := Real.sqrt (2 * Real.pi * (-Real.log q)) * Real.exp (-Real.log q / 2)
  let c (n k : ℕ) : ℂ := (q : ℂ) ^ (k ^ 2) * (-1) ^ k /
    (qPochhammer q q k * qPochhammer q q (n - k))
  have hpoly (d : ℕ) (x : ℂ) :
      stieltjesWigert q d x = ∑ k ∈ Finset.range (d + 1), c d k * x ^ k := by
    unfold stieltjesWigert
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    rw [neg_pow]
    ring
  have hi (k : ℕ) : IntegrableOn (fun x => u x ^ k * w x) (Set.Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => (((Real.sqrt q * x) ^ k *
        Real.exp (-(Real.log x) ^ 2 / (2 * Real.log q⁻¹)) : ℝ) : ℂ)) (Set.Ioi 0) :=
      (stieltjesWigert_scaled_moment_real hq hq1 k).1.ofReal
    simpa only [u, w, ofReal_mul, ofReal_pow] using h
  have hI (k : ℕ) : (∫ x : ℝ in Set.Ioi 0, u x ^ k * w x) =
      K / (q : ℂ) ^ (k + 1).choose 2 := by
    have h := congrArg Complex.ofReal (stieltjesWigert_scaled_moment_real hq hq1 k).2
    rw [← integral_complex_ofReal] at h
    simpa only [u, w, K, ofReal_mul, ofReal_div, ofReal_pow] using h
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hterm (i d k : ℕ) : IntegrableOn (fun x => c d k * (u x ^ (i + k) * w x)) (Set.Ioi 0) :=
    (hi (i + k)).const_mul _
  have hsum (i d : ℕ) : (fun x => u x ^ i * stieltjesWigert q d (u x) * w x) =
      fun x => ∑ k ∈ Finset.range (d + 1), c d k * (u x ^ (i + k) * w x) := by
    funext x
    rw [hpoly, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  have hiP (i d : ℕ) : IntegrableOn (fun x => u x ^ i * stieltjesWigert q d (u x) * w x)
      (Set.Ioi 0) := by
    rw [hsum]
    exact integrable_finsetSum _ (fun k _ => hterm i d k)
  have hIP {i d : ℕ} (hid : i < d) :
      (∫ x : ℝ in Set.Ioi 0, u x ^ i * stieltjesWigert q d (u x) * w x) = 0 := by
    rw [hsum, integral_finsetSum _ (fun k _ => hterm i d k)]
    simp_rw [integral_const_mul, hI]
    have hz := stieltjesWigert_moment_sum hqc hq0 hid
    rw [← mul_zero K, ← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    ring
  have hlt {a b : ℕ} (hab : a < b) :
      (∫ x : ℝ in Set.Ioi 0, stieltjesWigert q a (u x) * stieltjesWigert q b (u x) * w x) = 0 := by
    have he : (fun x => stieltjesWigert q a (u x) * stieltjesWigert q b (u x) * w x) =
        fun x => ∑ k ∈ Finset.range (a + 1), c a k *
            (u x ^ k * stieltjesWigert q b (u x) * w x) := by
      funext x
      rw [hpoly, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [he, integral_finsetSum _ (fun k _ => (hiP k b).const_mul (c a k))]
    apply Finset.sum_eq_zero
    intro k hk
    rw [integral_const_mul, hIP (show k < b by have := Finset.mem_range.mp hk; omega), mul_zero]
  change (∫ x : ℝ in Set.Ioi 0, stieltjesWigert q m (u x) * stieltjesWigert q n (u x) * w x) = 0
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · rw [← hlt h]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring

/-- Split a finite q-Pochhammer product at an intermediate index. -/
theorem qPochhammer_split (w q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    qPochhammer w q n = qPochhammer w q k * qPochhammer (w * q ^ k) q (n - k) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hk]
  simp only [qPochhammer_eq_prod, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_add]
  ring

/-- Factor the Askey–Wilson quadratic kernel in a nonzero Laurent variable. -/
theorem askeyWilson_laurent_kernel (a q : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - 2 * a * q ^ j * ((z + z⁻¹) / 2) + a ^ 2 * q ^ (2 * j))) =
      qPochhammer (a * z) q k * qPochhammer (a / z) q k := by
  rw [qPochhammer_eq_prod, qPochhammer_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_mul]
  field_simp
  ring

/-- The Askey–Wilson polynomial as a Laurent polynomial in `z`, `x = (z + z⁻¹)/2`, for `‖q‖ < 1`,
`‖a * b‖ < 1`, `‖a * c‖ < 1`, `‖a * d‖ < 1` and `z ≠ 0` (DLMF §18.28, after (18.28.1)):
`askeyWilson a b c d q n ((z + z⁻¹) / 2) = a⁻¹ ^ n * qPochhammer (a * b) q n * qPochhammer (a *
c) q n * qPochhammer (a * d) q n * askeyWilsonLaurent a b c d q n z`. -/
@[dlmf 18.28.E1_5]
theorem askeyWilson_laurent_representation {a b c d q : ℂ}
    (hq1 : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (hac : ‖a * c‖ < 1) (had : ‖a * d‖ < 1) (n : ℕ)
        {z : ℂ} (hz : z ≠ 0) :
    askeyWilson a b c d q n ((z + z⁻¹) / 2) = a⁻¹ ^ n * qPochhammer (a * b) q n *
      qPochhammer (a * c) q n * qPochhammer (a * d) q n * askeyWilsonLaurent a b c d q n z := by
  have hne {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) : qPochhammer w q k ≠ 0 :=
    qPochhammer_ne_zero_of_factors hq1 (one_sub_mul_pow_ne_zero_of_norm hw hq1) k
  have hsplit {w : ℂ} (hw : ‖w‖ < 1) {k : ℕ} (hk : k ≤ n) :
      qPochhammer (w * q ^ k) q (n - k) = qPochhammer w q n / qPochhammer w q k := by
    rw [qPochhammer_split w q hk, mul_div_cancel_left₀ _ (hne hw k)]
  unfold askeyWilson askeyWilsonLaurent terminatingBasicHypergeometric
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_cons,
    List.length_nil, mul_one]
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, show (1 + (3 : ℤ) - 4) = 0 by norm_num,
    zpow_zero, mul_one]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
  rw [askeyWilson_laurent_kernel a q hz k, hsplit hab hkn, hsplit hac hkn, hsplit had hkn]
  ring

/-- Orthogonality of the Askey–Wilson polynomials, for `0 < q`, `q < 1`, `a ≠ 0`, `|a| < 1`, `|b| <
1`, `|c| < 1`, `|d| < 1` and `m ≠ n` (DLMF 18.28.2): `∫ θ : ℝ in (0 : ℝ)..Real.pi, askeyWilson a
b c d q m (Real.cos θ) * askeyWilson a b c d q n (Real.cos θ) * (‖qPochhammerInf (exp (2 * I *
θ)) q / (qPochhammerInf (a * exp (I * θ)) q * qPochhammerInf (b * exp (I * θ)) q *
qPochhammerInf (c * exp (I * θ)) q * qPochhammerInf (d * exp (I * θ)) q)‖ ^ 2 : ℝ) = 0`. -/
@[dlmf 18.28.E2]
theorem askeyWilson_orthogonal {a b c d q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (ha0 : a ≠ 0) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) (hd : |d| < 1) {m n : ℕ}
        (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, askeyWilson a b c d q m (Real.cos θ) *
      askeyWilson a b c d q n (Real.cos θ) *
      (‖qPochhammerInf (exp (2 * I * θ)) q /
        (qPochhammerInf (a * exp (I * θ)) q * qPochhammerInf (b * exp (I * θ)) q *
         qPochhammerInf (c * exp (I * θ)) q *
             qPochhammerInf (d * exp (I * θ)) q)‖ ^ 2 : ℝ) = 0 := by
  have hweight (θ : ℝ) :
      DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
        (DLMF.QHypergeometric.pairedShiftedFactorial a q θ *
          DLMF.QHypergeometric.pairedShiftedFactorial b q θ *
          DLMF.QHypergeometric.pairedShiftedFactorial c q θ *
          DLMF.QHypergeometric.pairedShiftedFactorial d q θ) =
      (‖qPochhammerInf (exp (2 * I * θ)) q /
        (qPochhammerInf (a * exp (I * θ)) q * qPochhammerInf (b * exp (I * θ)) q *
          qPochhammerInf (c * exp (I * θ)) q * qPochhammerInf (d * exp (I * θ)) q)‖ ^ 2 : ℝ) := by
    have hconj (r t : ℝ) : starRingEnd ℂ (qPochhammerInf (r * exp (I * t)) q) =
        qPochhammerInf (r * exp (-I * t)) q := by
      rw [conj_qPochhammerInf]
      simp only [map_mul, conj_ofReal, ← exp_conj, conj_I]
    have hpos : exp (I * ((2 * θ : ℝ) : ℂ)) = exp (2 * I * θ) := by
      congr 1
      push_cast
      ring_nf
    have hneg : exp (-I * ((2 * θ : ℝ) : ℂ)) = exp (-2 * I * θ) := by
      congr 1
      push_cast
      ring_nf
    have hnum := hconj 1 (2 * θ)
    simp only [ofReal_one, one_mul, hpos, hneg] at hnum
    have hAlg (N A B C D : ℂ) :
        (N * starRingEnd ℂ N) /
          ((A * starRingEnd ℂ A) * (B * starRingEnd ℂ B) *
            (C * starRingEnd ℂ C) * (D * starRingEnd ℂ D)) =
          (‖N / (A * B * C * D)‖ ^ 2 : ℝ) := by
      have hD : (A * starRingEnd ℂ A) * (B * starRingEnd ℂ B) *
          (C * starRingEnd ℂ C) * (D * starRingEnd ℂ D) =
            (A * B * C * D) * starRingEnd ℂ (A * B * C * D) := by
        simp only [map_mul]
        ring
      rw [hD, ← div_mul_div_comm, ← map_div₀, mul_conj, normSq_eq_norm_sq]
    simp only [DLMF.QHypergeometric.pairedShiftedFactorial_def, hpos, hneg, one_mul]
    rw [← hnum, ← hconj a θ, ← hconj b θ, ← hconj c θ, ← hconj d θ]
    exact hAlg _ _ _ _ _
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact hq1
  have hparam (r : ℝ) (hr : |r| < 1) : ‖(a : ℂ) * (r : ℂ)‖ < 1 := by
    simp only [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr.le).trans_lt ha
  have hab := hparam b hb
  have hac := hparam c hc
  have had := hparam d hd
  have hP {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) : qPochhammer w q k ≠ 0 :=
    qPochhammer_ne_zero_of_factors hqC (one_sub_mul_pow_ne_zero_of_norm hw hqC) k
  let N (k : ℕ) : ℂ := (a : ℂ)⁻¹ ^ k * qPochhammer ((a : ℂ) * b) q k *
    qPochhammer ((a : ℂ) * c) q k * qPochhammer ((a : ℂ) * d) q k
  have hN (k : ℕ) : N k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero k (inv_ne_zero (ofReal_ne_zero.mpr ha0))) (hP hab k)) (hP hac k)) (hP had k)
  have hBridge (k : ℕ) (θ : ℝ) : askeyWilsonLaurent a b c d q k (exp (I * θ)) =
      askeyWilson a b c d q k (Real.cos θ) / N k := by
    have hcos : (Real.cos θ : ℂ) = (exp (I * θ) + (exp (I * θ))⁻¹) / 2 := by
      rw [ofReal_cos, Complex.cos, ← exp_neg]
      congr 2 <;> ring_nf
    have hR := askeyWilson_laurent_representation (a := (a : ℂ)) (b := (b : ℂ))
      (c := (c : ℂ)) (d := (d : ℂ)) hqC hab hac had k (z := exp (I * θ)) (exp_ne_zero _)
    rw [← hcos] at hR
    apply (eq_div_iff (hN k)).mpr
    dsimp only [N]
    linear_combination -hR
  have ht := integral_askeyWilsonLaurent_mul_eq_zero
    (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ)) (d := (d : ℂ)) hq hq1
    (by simpa only [norm_real, Real.norm_eq_abs] using ha)
    (by simpa only [norm_real, Real.norm_eq_abs] using hb)
    (by simpa only [norm_real, Real.norm_eq_abs] using hc)
    (by simpa only [norm_real, Real.norm_eq_abs] using hd) hmn
  simp_rw [hBridge, hweight] at ht
  let f (θ : ℝ) : ℂ := askeyWilson a b c d q m (Real.cos θ) *
    askeyWilson a b c d q n (Real.cos θ) *
      (‖qPochhammerInf (exp (2 * I * θ)) q /
        (qPochhammerInf (a * exp (I * θ)) q * qPochhammerInf (b * exp (I * θ)) q *
          qPochhammerInf (c * exp (I * θ)) q * qPochhammerInf (d * exp (I * θ)) q)‖ ^ 2 : ℝ)
  have hI : (N m * N n)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, f θ) = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    convert ht using 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [f]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  exact (mul_eq_zero.mp hI).resolve_left (inv_ne_zero (mul_ne_zero (hN m) (hN n)))

/-- Orthogonality of the continuous `q`-ultraspherical (Rogers) polynomials, for `0 < q`, `q < 1`,
`|β| < 1` and `m ≠ n` (DLMF 18.28.15): `∫ θ : ℝ in (0 : ℝ)..Real.pi, qGegenbauer β q m (exp (I *
θ)) * qGegenbauer β q n (exp (I * θ)) * (‖qPochhammerInf (exp (2 * I * θ)) q / qPochhammerInf (β
* exp (2 * I * θ)) q‖ ^ 2 : ℝ) = 0`. -/
@[dlmf 18.28.E15]
theorem qGegenbauer_orthogonal {β q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hβ : |β| < 1) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, qGegenbauer β q m (exp (I * θ)) * qGegenbauer β q n (exp (I * θ)) *
      (‖qPochhammerInf (exp (2 * I * θ)) q /
          qPochhammerInf (β * exp (2 * I * θ)) q‖ ^ 2 : ℝ) = 0 := by
  have hweight (θ : ℝ) :
      DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
        DLMF.QHypergeometric.pairedShiftedFactorial β q (2 * θ) =
      (‖qPochhammerInf (exp (2 * I * θ)) q /
        qPochhammerInf (β * exp (2 * I * θ)) q‖ ^ 2 : ℝ) := by
    have hc (a : ℝ) : starRingEnd ℂ (qPochhammerInf (a * exp (2 * I * θ)) q) =
        qPochhammerInf (a * exp (-2 * I * θ)) q := by
      rw [conj_qPochhammerInf]
      simp only [map_mul, conj_ofReal, ← exp_conj, conj_I, map_ofNat]
      congr 2
      ring_nf
    have ha : exp (I * ((2 * θ : ℝ) : ℂ)) = exp (2 * I * θ) := by
      congr 1
      push_cast
      ring_nf
    have hb : exp (-I * ((2 * θ : ℝ) : ℂ)) = exp (-2 * I * θ) := by
      congr 1
      push_cast
      ring_nf
    simp only [DLMF.QHypergeometric.pairedShiftedFactorial_def, ha, hb, one_mul]
    have hc₁ := hc 1
    simp only [ofReal_one, one_mul] at hc₁
    rw [← hc₁, ← hc β, ← div_mul_div_comm, ← map_div₀, mul_conj,
      normSq_eq_norm_sq]
  have ht := qGegenbauer_orthogonal' (β := (β : ℂ)) hq hq1
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hβ) hmn
  simp_rw [hweight] at ht
  exact ht

/-- The factor with index `m` makes `(q⁻ᵐ;q)_k` vanish for `m < k`. -/
theorem qPochhammer_recip_pow_eq_zero {q : ℂ} (hq : q ≠ 0) {m k : ℕ} (hmk : m < k) :
    qPochhammer (q⁻¹ ^ m) q k = 0 := by
  rw [inv_pow]; exact DLMF.QSeries.qPochhammer_recip_pow_eq_zero hq hmk

/-- Factoring the quadratic kernel on the q-Racah lattice. -/
theorem qRacah_lattice_kernel {q : ℂ} (hq : q ≠ 0) (c d : ℂ) (y k : ℕ) :
    (∏ j ∈ Finset.range k,
      (1 - q ^ j * (q⁻¹ ^ y + c * d * q ^ (y + 1)) + c * d * q ^ (2 * j + 1))) =
      qPochhammer (q⁻¹ ^ y) q k * qPochhammer (c * d * q ^ (y + 1)) q k := by
  rw [qPochhammer_eq_prod, qPochhammer_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hqpow : q⁻¹ ^ y * q ^ (y + 1) = q := by
    rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
  rw [show q ^ (2 * j + 1) = q ^ j * q ^ j * q by rw [pow_add, pow_mul]; ring]
  linear_combination -c * d * q ^ j * q ^ j * hqpow

/-- The terminating q-Racah sum may be padded to any larger degree. -/
theorem qRacah_eq_sum_lattice {q : ℂ} (hq : q ≠ 0) (a b c d : ℂ)
    (n y N : ℕ) (hn : n ≤ N) :
    qRacah a b c d q n (q⁻¹ ^ y + c * d * q ^ (y + 1)) =
      ∑ k ∈ Finset.range (N + 1),
        q ^ k * qPochhammer (q⁻¹ ^ n) q k * qPochhammer (a * b * q ^ (n + 1)) q k /
          (qPochhammer (a * q) q k * qPochhammer (b * d * q) q k *
            qPochhammer (c * q) q k * qPochhammer q q k) *
          (qPochhammer (q⁻¹ ^ y) q k * qPochhammer (c * d * q ^ (y + 1)) q k) := by
  unfold qRacah
  simp_rw [qRacah_lattice_kernel hq]
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro k hk hkn
  have hnk : n < k := by simp only [Finset.mem_range] at hkn; omega
  rw [qPochhammer_recip_pow_eq_zero hq hnk]
  simp

/-- Duality of the `q`-Racah polynomials, for `q ≠ 0` (DLMF 18.28.23): `qRacah a b c d q n (q⁻¹ ^ y
+ c * d * q ^ (y + 1)) = qRacah c d a b q y (q⁻¹ ^ n + a * b * q ^ (n + 1))`. -/
@[dlmf 18.28.E23]
theorem qRacah_duality {a b c d q : ℂ} (hq : q ≠ 0) (n y : ℕ) :
    qRacah a b c d q n (q⁻¹ ^ y + c * d * q ^ (y + 1)) =
      qRacah c d a b q y (q⁻¹ ^ n + a * b * q ^ (n + 1)) := by
  rw [qRacah_eq_sum_lattice hq a b c d n y (max n y) (le_max_left _ _),
    qRacah_eq_sum_lattice hq c d a b y n (max n y) (le_max_right _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [show d * b * q = b * d * q by ring]
  ring

end DLMF.OrthogonalPolynomials
end
end
