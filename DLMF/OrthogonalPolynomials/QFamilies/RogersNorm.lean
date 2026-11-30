/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.Basic.RogersEquation
public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DLMF.QSeries.Basic.Series
import DLMF.OrthogonalPolynomials.QFamilies.RogersOrthogonality
import DLMF.OrthogonalPolynomials.QFamilies.ContinuousBetaIntegrals
import DLMF.QSeries.Basic.ProductAnalyticity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.RCLike.Sqrt
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Tactic.Polynomial.Basic

/-!
# The full Rogers orthogonality norm

The constant norm is the Askey–Wilson beta integral at two opposite square-root pairs.
Even and odd infinite-product factors recover the Rogers weight. The three-term
recurrence and orthogonality determine every norm by a finite shifted-factorial ratio.
This argument first uses a positive real base and allows an arbitrary complex parameter
in the unit disk.

Joint analyticity of finite and infinite shifted factorials, followed by TauCeti's
compact analytic-integral theorem, gives holomorphic base dependence of the bilinear
pairing. Mathlib's analytic identity principle extends its value to every complex base
in the open unit disk, including zero. The real-angle set integral and the interval
integral thus have the same full paired-product norm.
-/

public noncomputable section
open Complex Set Metric MeasureTheory Filter DLMF.QSeries DLMF.QHypergeometric
open scoped Topology
namespace DLMF.OrthogonalPolynomials.RogersNorm
/-- The constant Rogers norm is an Askey–Wilson beta integral. -/
private theorem integral_angularWeight {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) :
    (∫ θ : ℝ in Ioo 0 Real.pi,
      pairedShiftedFactorial 1 q (2 * θ) / pairedShiftedFactorial β q (2 * θ)) =
      2 * Real.pi * qPochhammerInf β q * qPochhammerInf (β * q) q /
        (qPochhammerInf (β ^ 2) q * qPochhammerInf q q) := by
  let r := Complex.sqrt β
  let t := Complex.sqrt (β * q)
  have hr : r ^ 2 = β := by
    dsimp only [r]
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have ht : t ^ 2 = β * q := by
    dsimp only [t]
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hrn : ‖r‖ < 1 := by
    have he : ‖r‖ ^ 2 = ‖β‖ := by rw [← norm_pow, hr]
    nlinarith [norm_nonneg r]
  have htn : ‖t‖ < 1 := by
    have he : ‖t‖ ^ 2 = ‖β * q‖ := by rw [← norm_pow, ht]
    nlinarith [norm_nonneg t, hnorm β q hβ hq]
  have hpair (θ : ℝ) :
      pairedShiftedFactorial r q θ * pairedShiftedFactorial (-r) q θ *
          pairedShiftedFactorial t q θ * pairedShiftedFactorial (-t) q θ =
        pairedShiftedFactorial β q (2 * θ) := by
    calc
      _ = (pairedShiftedFactorial r q θ * pairedShiftedFactorial (-r) q θ) *
          (pairedShiftedFactorial t q θ * pairedShiftedFactorial (-t) q θ) := by ring
      _ = _ := by
        rw [pairedShiftedFactorial_mul_neg_self hq,
          pairedShiftedFactorial_mul_neg_self hq, hr, ht,
          ← pairedShiftedFactorial_eq_mul_sq_base hq]
  have hAW := (askey_wilson_integral (a := r) (b := -r) (c := t) (d := -t) hq hrn
    (by simpa only [norm_neg] using hrn)
    htn (by simpa only [norm_neg] using htn)).2
  simp_rw [hpair] at hAW
  have hAB : r * -r = -β := by rw [mul_neg, ← pow_two, hr]
  have hAD : r * -t = -(r * t) := by ring
  have hBC : -r * t = -(r * t) := by ring
  have hBD : -r * -t = r * t := by ring
  have hCD : t * -t = -(β * q) := by rw [mul_neg, ← pow_two, ht]
  have hT : r * -r * t * -t = β ^ 2 * q := by
    calc
      _ = r ^ 2 * t ^ 2 := by ring
      _ = _ := by rw [hr, ht]; ring
  rw [hT, hAB, hAD, hBC, hBD, hCD] at hAW
  rw [hAW]
  let D := qPochhammerInf (-β) q * qPochhammerInf (r * t) q *
    qPochhammerInf (-(r * t)) q * qPochhammerInf (-(r * t)) q *
    qPochhammerInf (r * t) q * qPochhammerInf (-(β * q)) q
  have hU : (r * t) ^ 2 = β ^ 2 * q := by rw [mul_pow, hr, ht]; ring
  have hcross : D * (qPochhammerInf β q * qPochhammerInf (β * q) q) =
      qPochhammerInf (β ^ 2) q * qPochhammerInf (β ^ 2 * q) q := by
    calc
      _ = (qPochhammerInf β q * qPochhammerInf (-β) q) *
          (qPochhammerInf (β * q) q * qPochhammerInf (-(β * q)) q) *
          (qPochhammerInf (r * t) q * qPochhammerInf (-(r * t)) q) ^ 2 := by
        dsimp only [D]
        ring
      _ = qPochhammerInf (β ^ 2) (q ^ 2) * qPochhammerInf ((β * q) ^ 2) (q ^ 2) *
          qPochhammerInf ((r * t) ^ 2) (q ^ 2) ^ 2 := by
        rw [qPochhammerInf_mul_neg_self hq,
          qPochhammerInf_mul_neg_self hq, qPochhammerInf_mul_neg_self hq]
      _ = _ := by
        rw [qPochhammerInf_eq_mul_sq_base (a := β ^ 2) hq,
          qPochhammerInf_eq_mul_sq_base (a := β ^ 2 * q) hq, hU, mul_pow,
          show β ^ 2 * q * q = β ^ 2 * q ^ 2 by ring]
        ring
  have hD : D ≠ 0 := by
    dsimp only [D]
    have hU0 := qPochhammerInf_ne_zero_of_norm_lt_one (hnorm r t hrn htn) hq
    have hUn : qPochhammerInf (-(r * t)) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (by simpa only [norm_neg] using hnorm r t hrn htn) hq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one (by simpa only [norm_neg] using hβ) hq) hU0)
      hUn) hUn) hU0) (qPochhammerInf_ne_zero_of_norm_lt_one
        (by simpa only [norm_neg] using hnorm β q hβ hq) hq)
  have hQ := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hB2 : qPochhammerInf (β ^ 2) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (by simpa only [pow_two] using hnorm β β hβ hβ) hq
  have hden : qPochhammerInf q q * qPochhammerInf (-β) q * qPochhammerInf (r * t) q *
      qPochhammerInf (-(r * t)) q * qPochhammerInf (-(r * t)) q *
      qPochhammerInf (r * t) q * qPochhammerInf (-(β * q)) q = qPochhammerInf q q * D := by
    dsimp only [D]
    ring
  rw [hden]
  apply (div_eq_div_iff (mul_ne_zero hQ hD) (mul_ne_zero hB2 hQ)).mpr
  linear_combination -2 * (Real.pi : ℂ) * qPochhammerInf q q * hcross

/-- The angular Rogers polynomial. -/
private def polynomial (β q : ℂ) (n : ℕ) (θ : ℝ) : ℂ := qGegenbauer β q n (exp (I * θ))
/-- The defining formula for `polynomial`. -/
private theorem polynomial_def (β q : ℂ) (n : ℕ) (θ : ℝ) :
    polynomial β q n θ =
   qGegenbauer β q n (exp (I * θ)) := by
  simp only [polynomial]

/-- The paired Rogers weight. -/
private def angularWeight (β q : ℂ) (θ : ℝ) : ℂ :=
  pairedShiftedFactorial 1 q (2 * θ) / pairedShiftedFactorial β q (2 * θ)
/-- The defining formula for `angularWeight`. -/
private theorem angularWeight_def (β q : ℂ) (θ : ℝ) :
    angularWeight β q θ =
    pairedShiftedFactorial 1 q (2 * θ) / pairedShiftedFactorial β q (2 * θ) := by
  simp only [angularWeight]

/-- The bilinear squared norm of a Rogers polynomial. -/
private def normIntegral (β q : ℂ) (n : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, polynomial β q n θ ^ 2 * angularWeight β q θ
/-- The defining formula for `normIntegral`. -/
private theorem normIntegral_def (β q : ℂ) (n : ℕ) :
    normIntegral β q n =
    ∫ θ in (0 : ℝ)..Real.pi, polynomial β q n θ ^ 2 * angularWeight β q θ := by
  simp only [normIntegral]

/-- Continuity of every angular Rogers polynomial. -/
private theorem continuous_polynomial (β q : ℂ) (n : ℕ) : Continuous (polynomial β q n) := by
  unfold polynomial qGegenbauer
  fun_prop (disch := simp)
/-- Continuity of the paired Rogers weight in the angle. -/
private theorem continuous_angularWeight {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) :
    Continuous (angularWeight β q) :=
  ((continuous_pairedShiftedFactorial 1 hq).comp (by fun_prop)).div
    ((continuous_pairedShiftedFactorial β hq).comp (by fun_prop))
    (fun θ => pairedShiftedFactorial_ne_zero hβ hq (2 * θ))

/-- The norms satisfy the cleared three-term norm ratio. -/
private theorem normIntegral_succ {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : ‖β‖ < 1) (n : ℕ) :
    (1 - (q : ℂ) ^ (n + 1)) * (1 - β * (q : ℂ) ^ (n + 1)) *
        normIntegral β q (n + 1) =
      (1 - β ^ 2 * (q : ℂ) ^ n) * (1 - β * (q : ℂ) ^ n) * normIntegral β q n := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  let C := polynomial β q
  let W := angularWeight β q
  let X (θ : ℝ) := exp (I * θ) + (exp (I * θ))⁻¹
  let R (k : ℕ) := 1 - β * (q : ℂ) ^ k
  let A (k : ℕ) := 1 - (q : ℂ) ^ (k + 1)
  let B (k : ℕ) := if k = 0 then 0 else 1 - β ^ 2 * (q : ℂ) ^ (k - 1)
  let P (k l : ℕ) := ∫ θ in (0 : ℝ)..Real.pi, C k θ * C l θ * W θ
  let J (k l : ℕ) := ∫ θ in (0 : ℝ)..Real.pi, X θ * C k θ * C l θ * W θ
  have hA0 : 1 - (q : ℂ) ≠ 0 := by
    simpa only [Nat.zero_add, pow_one] using qPochhammerInf_pow_succ_ne_zero hq 0
  have hrec (k : ℕ) (θ : ℝ) : X θ * R k * C k θ =
      A k * C (k + 1) θ + B k * C (k - 1) θ := by
    cases k with
    | zero =>
      simp only [X, R, C, A, B, polynomial, pow_zero, mul_one, ite_true, zero_mul,
        add_zero, Nat.zero_add]
      rw [qGegenbauer_one]
      have hz := qGegenbauer_zero β (q : ℂ) (exp (I * θ))
      rw [hz]
      field_simp [hA0]
    | succ k =>
      simpa only [X, R, C, A, B, polynomial, Nat.succ_eq_add_one,
        Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] using
          qGegenbauer_recurrence hq β k (exp_ne_zero (I * θ))
  have hP (k l : ℕ) : IntervalIntegrable (fun θ => C k θ * C l θ * W θ)
      volume 0 Real.pi :=
    (((continuous_polynomial β q k).mul (continuous_polynomial β q l)).mul
      (continuous_angularWeight hq hβ)).intervalIntegrable _ _
  have hEq (k l : ℕ) : R k * J k l = A k * P (k + 1) l + B k * P (k - 1) l := by
    have hp : (∫ θ in (0 : ℝ)..Real.pi, R k * (X θ * C k θ * C l θ * W θ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          A k * (C (k + 1) θ * C l θ * W θ) +
            B k * (C (k - 1) θ * C l θ * W θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      linear_combination (C l θ * W θ) * hrec k θ
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hP _ _).const_mul _) ((hP _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hp
    exact hp
  have horth (k l : ℕ) (hkl : k ≠ l) : P k l = 0 :=
    qGegenbauer_orthogonal' hq0 hq1 hβ hkl
  have hself (k : ℕ) : P k k = normIntegral β q k := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [normIntegral, P]
    ring
  have hsym : J (n + 1) n = J n (n + 1) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [J]
    ring
  have he₁ := hEq n (n + 1)
  have he₂ := hEq (n + 1) n
  rw [hself, horth (n - 1) (n + 1) (by omega), mul_zero, add_zero] at he₁
  rw [horth (n + 1 + 1) n (by omega), Nat.add_sub_cancel, hself,
    mul_zero, zero_add, hsym] at he₂
  have hB : B (n + 1) = 1 - β ^ 2 * (q : ℂ) ^ n := by
    simp only [B, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
  rw [hB] at he₂
  dsimp only [A, R] at he₁ he₂
  linear_combination (1 - β * (q : ℂ) ^ n) * he₂ -
    (1 - β * (q : ℂ) ^ (n + 1)) * he₁

/-- The finite ratio between the nth Rogers norm and its constant norm. -/
private def normRatio (β q : ℂ) (n : ℕ) : ℂ :=
  (1 - β) * qPochhammer (β ^ 2) q n /
    ((1 - β * q ^ n) * qPochhammer q q n)
/-- The defining formula for `normRatio`. -/
private theorem normRatio_def (β q : ℂ) (n : ℕ) :
    normRatio β q n =
    (1 - β) * qPochhammer (β ^ 2) q n /
      ((1 - β * q ^ n) * qPochhammer q q n) := by
  simp only [normRatio]

/-- The initial finite norm ratio equals one. -/
private theorem normRatio_zero {β : ℂ} (hβ : ‖β‖ < 1) (q : ℂ) : normRatio β q 0 = 1 := by
  have hβ0 : 1 - β ≠ 0 := by
    simpa only [pow_zero, mul_one] using
      one_sub_mul_pow_ne_zero_of_norm (q := (0 : ℂ)) hβ (by norm_num) 0
  simp only [normRatio, qPochhammer_zero, pow_zero, mul_one, div_self hβ0]
/-- The finite norm ratio satisfies the same cleared recurrence as the integral. -/
private theorem normRatio_succ {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * (1 - β * q ^ (n + 1)) * normRatio β q (n + 1) =
      (1 - β ^ 2 * q ^ n) * (1 - β * q ^ n) * normRatio β q n := by
  have hB1 : 1 - q ^ (n + 1) * β ≠ 0 := by
    simpa only [mul_comm] using one_sub_mul_pow_ne_zero_of_norm hβ hq (n + 1)
  dsimp only [normRatio]
  rw [qPochhammer_succ, qPochhammer_succ, ← pow_succ' q n]
  field_simp [hB1, qPochhammer_self_ne_zero hq n, qPochhammerInf_pow_succ_ne_zero hq n,
    one_sub_mul_pow_ne_zero_of_norm hβ hq n,
    one_sub_mul_pow_ne_zero_of_norm hβ hq (n + 1)]
/-- The positive-real-base norms are determined by their initial value and recurrence. -/
private theorem normIntegral_eq_normRatio {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : ‖β‖ < 1) (n : ℕ) :
    normIntegral β q n = normRatio β q n * normIntegral β q 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  induction n with
  | zero => rw [normRatio_zero hβ, one_mul]
  | succ n ih =>
    have he := normIntegral_succ hq0 hq1 hβ n
    rw [ih] at he
    have hc := normRatio_succ hq hβ n
    apply mul_left_cancel₀ (mul_ne_zero (qPochhammerInf_pow_succ_ne_zero hq n)
      (one_sub_mul_pow_ne_zero_of_norm hβ hq (n + 1)))
    linear_combination he - normIntegral β q 0 * hc
/-- The constant norm equals the Askey–Wilson specialization for every complex base. -/
private theorem normIntegral_zero {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) :
    normIntegral β q 0 =
      2 * Real.pi * qPochhammerInf β q * qPochhammerInf (β * q) q /
        (qPochhammerInf (β ^ 2) q * qPochhammerInf q q) := by
  have hz (θ : ℝ) : polynomial β q 0 θ = 1 := by
    simpa only [polynomial] using qGegenbauer_zero β q (exp (I * θ))
  unfold normIntegral
  simp_rw [hz, one_pow, one_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  exact integral_angularWeight hq hβ
/-- The full positive-real-base Rogers norm, with arbitrary complex parameter. -/
private theorem normIntegral_eq {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : ‖β‖ < 1) (n : ℕ) :
    normIntegral β q n =
      2 * Real.pi * (1 - β) * qPochhammer (β ^ 2) q n *
        qPochhammerInf β q * qPochhammerInf (β * q) q /
          ((1 - β * (q : ℂ) ^ n) * qPochhammer q q n *
            qPochhammerInf (β ^ 2) q * qPochhammerInf q q) := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  rw [normIntegral_eq_normRatio hq0 hq1 hβ, normIntegral_zero hq hβ]
  dsimp only [normRatio]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The angular polynomial with a complex angle and base. -/
private def complexPolynomial (β : ℂ) (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  qGegenbauer β p.1 n (exp (I * p.2))
/-- The defining formula for `complexPolynomial`. -/
private theorem complexPolynomial_def (β : ℂ) (n : ℕ) (p : ℂ × ℂ) :
    complexPolynomial β n p =
    qGegenbauer β p.1 n (exp (I * p.2)) := by
  simp only [complexPolynomial]

/-- Joint analyticity of a finite Rogers polynomial in its base and complex angle. -/
private theorem analyticAt_complexPolynomial {q : ℂ} (hq : ‖q‖ < 1) (β : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (complexPolynomial β n) (q, z) := by
  have hP (a : ℂ) (k : ℕ) : AnalyticAt ℂ
      (fun p : ℂ × ℂ => qPochhammer a p.1 k) (q, z) :=
    (analyticOnNhd_qPochhammer_uncurry k (a, q) (mem_univ _)).comp_of_eq
      (analyticAt_const.prod analyticAt_fst) rfl
  have hQ (k : ℕ) : AnalyticAt ℂ
      (fun p : ℂ × ℂ => qPochhammer p.1 p.1 k) (q, z) :=
    (analyticOnNhd_qPochhammer_uncurry k (q, q) (mem_univ _)).comp_of_eq
      (analyticAt_fst.prod analyticAt_fst) rfl
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ => exp (I * p.2)) (q, z) :=
    (analyticAt_const.fun_mul analyticAt_snd).cexp
  unfold complexPolynomial qGegenbauer
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (((hP β k).fun_mul (hP β (n - k))).fun_div ((hQ k).fun_mul (hQ (n - k)))
    (mul_ne_zero (qPochhammer_self_ne_zero hq k) (qPochhammer_self_ne_zero hq (n - k)))).fun_mul
      (hz.zpow (exp_ne_zero (I * z)))
/-- The paired Rogers weight at a complex angle. -/
private def complexWeight (β : ℂ) (p : ℂ × ℂ) : ℂ :=
  qPochhammerInf (exp (2 * I * p.2)) p.1 *
      qPochhammerInf (exp (-2 * I * p.2)) p.1 /
    (qPochhammerInf (β * exp (2 * I * p.2)) p.1 *
      qPochhammerInf (β * exp (-2 * I * p.2)) p.1)
/-- The defining formula for `complexWeight`. -/
private theorem complexWeight_def (β : ℂ) (p : ℂ × ℂ) :
    complexWeight β p =
    qPochhammerInf (exp (2 * I * p.2)) p.1 *
        qPochhammerInf (exp (-2 * I * p.2)) p.1 /
      (qPochhammerInf (β * exp (2 * I * p.2)) p.1 *
        qPochhammerInf (β * exp (-2 * I * p.2)) p.1) := by
  simp only [complexWeight]

/-- Joint analyticity of the base and angle along the real integration interval. -/
private theorem analyticAt_complexWeight {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) (θ : ℝ) :
    AnalyticAt ℂ (complexWeight β) (q, (θ : ℂ)) := by
  have hp (a s : ℂ) : AnalyticAt ℂ
      (fun p : ℂ × ℂ => qPochhammerInf (a * exp (s * p.2)) p.1) (q, (θ : ℂ)) := by
    have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ => (a * exp (s * p.2), p.1))
        (q, (θ : ℂ)) :=
      (analyticAt_const.fun_mul (analyticAt_const.fun_mul analyticAt_snd).cexp).prod
        analyticAt_fst
    exact (analyticOnNhd_qPochhammerInf_uncurry (a * exp (s * θ), q) hq).comp_of_eq hmap rfl
  have hnum : AnalyticAt ℂ (fun p : ℂ × ℂ => qPochhammerInf (exp (2 * I * p.2)) p.1 *
      qPochhammerInf (exp (-2 * I * p.2)) p.1) (q, (θ : ℂ)) := by
    simpa only [one_mul] using (hp 1 (2 * I)).fun_mul (hp 1 (-2 * I))
  apply hnum.fun_div ((hp β (2 * I)).fun_mul (hp β (-2 * I)))
  have hpos : I * ((2 * θ : ℝ) : ℂ) = 2 * I * θ := by push_cast; ring
  have hneg : -I * ((2 * θ : ℝ) : ℂ) = -2 * I * θ := by push_cast; ring
  simpa only [pairedShiftedFactorial_def, hpos, hneg] using
    pairedShiftedFactorial_ne_zero hβ hq (2 * θ)
/-- Restriction of the complex-angle polynomial to the real angle. -/
private theorem complexPolynomial_ofReal (β q : ℂ) (n : ℕ) (θ : ℝ) :
    complexPolynomial β n (q, (θ : ℂ)) = polynomial β q n θ := by
  simp only [complexPolynomial, polynomial]
/-- Restriction of the complex-angle weight to the real angle. -/
private theorem complexWeight_ofReal (β q : ℂ) (θ : ℝ) :
    complexWeight β (q, (θ : ℂ)) = angularWeight β q θ := by
  have hpos : I * ((2 * θ : ℝ) : ℂ) = 2 * I * θ := by push_cast; ring
  have hneg : -I * ((2 * θ : ℝ) : ℂ) = -2 * I * θ := by push_cast; ring
  simp only [complexWeight, angularWeight, pairedShiftedFactorial_def, one_mul, hpos, hneg]
/-- The bilinear angular pairing for two Rogers polynomials. -/
private def integralPair (β q : ℂ) (m n : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    polynomial β q m θ * polynomial β q n θ * angularWeight β q θ
/-- The defining formula for `integralPair`. -/
private theorem integralPair_def (β q : ℂ) (m n : ℕ) :
    integralPair β q m n =
    ∫ θ in (0 : ℝ)..Real.pi,
      polynomial β q m θ * polynomial β q n θ * angularWeight β q θ := by
  simp only [integralPair]

/-- The bilinear pairing is analytic throughout the complex base disk. -/
private theorem analyticOnNhd_integralPair_right {β : ℂ} (hβ : ‖β‖ < 1) (m n : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => integralPair β q m n) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) Real.pi
  let φ : ℝ → ℂ := fun θ => ((projIcc 0 Real.pi Real.pi_pos.le θ : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (θ : ℝ) : φ θ ∈ K :=
    ⟨_, (projIcc 0 Real.pi Real.pi_pos.le θ).property, rfl⟩
  have hA : ∀ z ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      complexPolynomial β m p * complexPolynomial β n p * complexWeight β p) (q, z) := by
    rintro z ⟨θ, _, rfl⟩
    exact ((analyticAt_complexPolynomial hq' β m θ).fun_mul
      (analyticAt_complexPolynomial hq' β n θ)).fun_mul (analyticAt_complexWeight hq' hβ θ)
  have hg : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ))
      (b := Real.pi) (c := (1 : ℂ))).1
  have h := TauCeti.analyticAt_integral_smul
    (μ := volume.restrict (Ioc (0 : ℝ) Real.pi)) (g := fun _ : ℝ => (1 : ℂ))
    hK hφ hφK hA hg
  apply h.congr
  exact Filter.Eventually.of_forall fun r => by
    dsimp only [integralPair]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    simp only [one_smul, φ, projIcc_of_mem Real.pi_pos.le (Ioc_subset_Icc_self hθ),
      complexPolynomial_ofReal, complexWeight_ofReal]

/-- The product expression for the full Rogers norm. -/
private def normProduct (β q : ℂ) (n : ℕ) : ℂ :=
  2 * Real.pi * (1 - β) * qPochhammer (β ^ 2) q n *
    qPochhammerInf β q * qPochhammerInf (β * q) q /
      ((1 - β * q ^ n) * qPochhammer q q n *
        qPochhammerInf (β ^ 2) q * qPochhammerInf q q)
/-- The defining formula for `normProduct`. -/
private theorem normProduct_def (β q : ℂ) (n : ℕ) :
    normProduct β q n =
    2 * Real.pi * (1 - β) * qPochhammer (β ^ 2) q n *
      qPochhammerInf β q * qPochhammerInf (β * q) q /
        ((1 - β * q ^ n) * qPochhammer q q n *
          qPochhammerInf (β ^ 2) q * qPochhammerInf q q) := by
  simp only [normProduct]

/-- The product expression is analytic on the whole complex base disk. -/
private theorem analyticOnNhd_normProduct_right {β : ℂ} (hβ : ‖β‖ < 1) (n : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => normProduct β q n) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
  have hf (a : ℂ) (k : ℕ) : AnalyticAt ℂ (fun u : ℂ => qPochhammer a u k) q :=
    (analyticOnNhd_qPochhammer_uncurry k (a, q) (mem_univ _)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hfself (k : ℕ) : AnalyticAt ℂ (fun u : ℂ => qPochhammer u u k) q :=
    (analyticOnNhd_qPochhammer_uncurry k (q, q) (mem_univ _)).comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hP (a : ℂ) : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf a u) q :=
    (analyticOnNhd_qPochhammerInf_uncurry (a, q) hq').comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hPself : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf u u) q :=
    (analyticOnNhd_qPochhammerInf_uncurry (q, q) hq').comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hPshift : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf (β * u) u) q :=
    (analyticOnNhd_qPochhammerInf_uncurry (β * q, q) hq').comp_of_eq
      ((analyticAt_const.fun_mul analyticAt_id).prod analyticAt_id) rfl
  apply (((analyticAt_const.fun_mul (hf (β ^ 2) n)).fun_mul (hP β)).fun_mul hPshift).fun_div
    (((analyticAt_const.fun_sub (analyticAt_const.fun_mul (analyticAt_id.pow n))).fun_mul
      (hfself n)).fun_mul (hP (β ^ 2)) |>.fun_mul hPself)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (one_sub_mul_pow_ne_zero_of_norm hβ hq' n) (qPochhammer_self_ne_zero hq' n))
    (qPochhammerInf_ne_zero_of_norm_lt_one (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hβ two_ne_zero) hq'))
    (qPochhammerInf_ne_zero_of_norm_lt_one hq' hq')
/-- The bilinear pairing for a positive real base, including equal degrees. -/
private theorem integralPair_eq_real {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : ‖β‖ < 1) (m n : ℕ) :
    integralPair β q m n = if m = n then normProduct β q n else 0 := by
  by_cases hmn : m = n
  · subst n
    have hself : integralPair β q m m = normIntegral β q m := by
      unfold integralPair normIntegral
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      ring
    rw [ite_eq_left rfl, hself]
    simpa only [normProduct] using normIntegral_eq hq0 hq1 hβ m
  · simp only [ite_eq_right hmn]
    exact qGegenbauer_orthogonal' hq0 hq1 hβ hmn
/-- Holomorphic base continuation gives the full Rogers pairing for every base in the disk. -/
private theorem integralPair_eq {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) (m n : ℕ) :
    integralPair β q m n = if m = n then normProduct β q n else 0 := by
  have hF := analyticOnNhd_integralPair_right hβ m n
  have hG : AnalyticOnNhd ℂ (fun q : ℂ => if m = n then normProduct β q n else 0)
      (Metric.ball 0 1) := by
    by_cases hmn : m = n
    · simpa only [ite_eq_left hmn] using analyticOnNhd_normProduct_right hβ n
    · simp only [ite_eq_right hmn]
      exact analyticOnNhd_const
  have he (k : ℕ) : integralPair β ((1 / 2 : ℂ) ^ (k + 1)) m n =
      if m = n then normProduct β ((1 / 2 : ℂ) ^ (k + 1)) n else 0 := by
    have hr0 : 0 < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
    have hr1 : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
    simpa only [ofReal_pow, ofReal_div, ofReal_one, ofReal_ofNat] using
      integralPair_eq_real hr0 hr1 hβ m n
  have hpow : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1)) Filter.atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).mul_const (1 / 2 : ℂ)
  have hpunct : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1))
      Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpow, Filter.Eventually.of_forall fun k => by
      simpa only [mem_compl_iff, mem_singleton_iff] using
        pow_ne_zero (k + 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)⟩
  exact (hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball (0 : ℂ) 1).isPreconnected
    (by simp) (hpunct.frequently (Filter.Frequently.of_forall he)))
      (by simpa only [Metric.mem_ball, dist_zero_right] using hq)
end DLMF.OrthogonalPolynomials.RogersNorm

namespace DLMF.OrthogonalPolynomials
open RogersNorm in
/-- The full Rogers paired-product norm over the angle interval for every complex base
and parameter of norm less than one, including equal degrees. -/
theorem integral_qGegenbauer_mul {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1) (m n : ℕ) :
    (∫ θ : ℝ in (0 : ℝ)..Real.pi,
      qGegenbauer β q m (exp (I * θ)) * qGegenbauer β q n (exp (I * θ)) *
        pairedShiftedFactorial 1 q (2 * θ) / pairedShiftedFactorial β q (2 * θ)) =
      if m = n then
        2 * Real.pi * (1 - β) * qPochhammer (β ^ 2) q n *
          qPochhammerInf β q * qPochhammerInf (β * q) q /
            ((1 - β * q ^ n) * qPochhammer q q n *
              qPochhammerInf (β ^ 2) q * qPochhammerInf q q)
      else 0 := by
  simpa only [integralPair_def, polynomial_def, angularWeight_def, normProduct_def,
    div_eq_mul_inv, mul_assoc] using integralPair_eq hq hβ m n
end DLMF.OrthogonalPolynomials
