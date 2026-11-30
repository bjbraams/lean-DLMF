/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import DLMF.OrthogonalPolynomials.Basic.RogersEquation
import DLMF.QSeries.Pochhammer
import DLMF.OrthogonalPolynomials.QFamilies.RogersNorm
import DLMF.OrthogonalPolynomials.QFamilies.ContinuousQHermitePoisson
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Rogers and continuous q-Hermite polynomial identities

Andrews, Askey and Roy, *Special Functions*, §§6.11 and 10.11. The canonical
functions use the Laurent variable `z = exp(iθ)` rather than `cos θ`.
The full Rogers norm uses paired products and allows complex q and β.
The generating functions follow from the proved `q`-binomial theorem and Mathlib's
absolute Cauchy-product formula `hasSum_sum_range_mul_of_summable_norm`.
The same finite coefficients satisfy a formal `q`-difference equation; Mathlib's
`PowerSeries.rescale` and coefficient API give the Rogers recurrence, including `q=0`.
The finite q-Hermite linearization follows by a two-step induction using that recurrence
and an adjacent-coefficient identity; the complex base may be zero.
-/

public section

open MeasureTheory
open DLMF.QSeries DLMF.QHypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Rogers generating function in a Laurent variable.
Andrews–Askey–Roy, *Special Functions*, §6.11. -/
theorem hasSum_qGegenbauer_generating {q z t : ℂ} (hq : ‖q‖ < 1)
    (hz : z ≠ 0) (htz : ‖t * z‖ < 1) (htz' : ‖t / z‖ < 1) (β : ℂ) :
    HasSum (fun n : ℕ => qGegenbauer β q n z * t ^ n)
      (qPochhammerInf (β * t * z) q * qPochhammerInf (β * t / z) q /
        (qPochhammerInf (t * z) q * qPochhammerInf (t / z) q)) := by
  have hleft := (summable_q_binomial_series (a := β) hq htz').norm
  have hright := (summable_q_binomial_series (a := β) hq htz).norm
  have he := hasSum_sum_range_mul_of_summable_norm hleft hright
  rw [← q_binomial_theorem hq htz', ← q_binomial_theorem hq htz] at he
  have hterm (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1),
        (qPochhammer β q k / qPochhammer q q k * (t / z) ^ k) *
          (qPochhammer β q (n - k) / qPochhammer q q (n - k) * (t * z) ^ (n - k))) =
        qGegenbauer β q n z * t ^ n := by
    rw [qGegenbauer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    have hexp : (n : ℤ) - 2 * k = ((n - k : ℕ) : ℤ) - k := by omega
    rw [hexp, zpow_sub₀ hz, zpow_natCast, zpow_natCast, div_pow, mul_pow]
    have ht : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    calc
      _ = (qPochhammer β q k * qPochhammer β q (n - k) /
        (qPochhammer q q k * qPochhammer q q (n - k))) *
          (z ^ (n - k) / z ^ k) * (t ^ k * t ^ (n - k)) := by ring_nf
      _ = _ := by rw [ht]
  simp_rw [hterm] at he
  convert he using 1
  simp only [mul_div_assoc]
  ring_nf

/-- The full Rogers orthogonality norm, including equal degrees and complex parameters.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.11.1. Products are paired, rather than squared
absolute values. -/
theorem qGegenbauer_integral_mul {β q : ℂ} (hq : ‖q‖ < 1) (hβ : ‖β‖ < 1)
    (m n : ℕ) :
    (∫ θ : ℝ in Set.Ioo 0 Real.pi,
      qGegenbauer β q m (Complex.exp (Complex.I * θ)) *
        qGegenbauer β q n (Complex.exp (Complex.I * θ)) *
        pairedShiftedFactorial 1 q (2 * θ) / pairedShiftedFactorial β q (2 * θ)) =
      if m = n then
        2 * Real.pi * (1 - β) * qPochhammer (β ^ 2) q n *
          qPochhammerInf β q * qPochhammerInf (β * q) q /
          ((1 - β * q ^ n) * qPochhammer q q n *
            qPochhammerInf (β ^ 2) q * qPochhammerInf q q)
      else 0 := by
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integral_qGegenbauer_mul hq hβ m n

/-- The continuous q-Hermite generating function. Andrews–Askey–Roy,
*Special Functions*, §10.11. -/
theorem hasSum_continuousQHermiteLaurent_generating {q z t : ℂ} (hq : ‖q‖ < 1)
    (hz : z ≠ 0) (htz : ‖t * z‖ < 1) (htz' : ‖t / z‖ < 1) :
    HasSum (fun n : ℕ => continuousQHermiteLaurent q n z * t ^ n / qPochhammer q q n)
      ((qPochhammerInf (t * z) q * qPochhammerInf (t / z) q)⁻¹) := by
  have h := hasSum_qGegenbauer_generating hq hz htz htz' 0
  have hzero : qPochhammerInf 0 q = 1 := by simp [qPochhammerInf]
  simp only [zero_mul, zero_div, hzero, mul_one, one_div] at h
  refine h.congr_fun fun n => ?_
  simp only [continuousQHermiteLaurent]
  have hn := qPochhammer_self_ne_zero hq n
  field_simp

namespace ContinuousQHermiteLinearization

open Complex Finset

/-- The finite coefficient in the product of two continuous q-Hermite polynomials. -/
private def coefficient (q : ℂ) (m n k : ℕ) : ℂ :=
  qPochhammer q q m * qPochhammer q q n /
    (qPochhammer q q k * qPochhammer q q (m - k) * qPochhammer q q (n - k))
/-- The explicit coefficient quotient. -/
private theorem coefficient_def (q : ℂ) (m n k : ℕ) : coefficient q m n k =
    qPochhammer q q m * qPochhammer q q n /
      (qPochhammer q q k * qPochhammer q q (m - k) * qPochhammer q q (n - k)) := rfl
/-- A one-step shift of the base factorial. -/
private theorem factorial_succ (q : ℂ) (n : ℕ) : qPochhammer q q (n + 1) =
    qPochhammer q q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ, pow_succ']
/-- The degree-zero product coefficient equals one. -/
private theorem coefficient_zero {q : ℂ} (hq : ‖q‖ < 1) (m n : ℕ) :
    coefficient q m n 0 = 1 := by
  simp only [coefficient, Nat.sub_zero, qPochhammer_zero, one_mul]
  exact div_self (mul_ne_zero (qPochhammer_self_ne_zero hq m)
    (qPochhammer_self_ne_zero hq n))
/-- Adjacent coefficients obey the three-term product recursion. -/
private theorem coefficient_step {q : ℂ} (hq : ‖q‖ < 1) {m n k : ℕ}
    (hkn : k ≤ m) (hmn : m + 2 ≤ n) :
    coefficient q (m + 2) n (k + 1) = coefficient q (m + 1) n (k + 1) +
      (1 - q ^ (m + n + 1 - 2 * k)) * coefficient q (m + 1) n k -
      (1 - q ^ (m + 1)) * coefficient q m n k := by
  have he1 : m + 2 - (k + 1) = m - k + 1 := by omega
  have he2 : m + 1 - (k + 1) = m - k := by omega
  have he3 : n - k = n - (k + 1) + 1 := by omega
  have he4 : m + 1 - k = m - k + 1 := by omega
  have hp1 : q ^ (m + n + 1 - 2 * k) = q ^ (m - k + 1) * q ^ (n - k) := by
    rw [←pow_add]; congr 1; omega
  have hp2 : q ^ (m + 2) = q ^ (m - k + 1) * q ^ (k + 1) := by
    rw [←pow_add]; congr 1; omega
  have hf (l : ℕ) : 1 - q ^ (l + 1) ≠ 0 := by
    simpa only [pow_succ'] using one_sub_mul_pow_ne_zero_of_norm hq hq l
  have hp3 : q ^ (m + 1) = q ^ (m - k + 1) * q ^ k := by
    rw [←pow_add]; congr 1; omega
  unfold coefficient
  rw [he1, he2, he4, factorial_succ q (m + 1), factorial_succ q m,
    factorial_succ q k, factorial_succ q (m - k)]
  rw [he3, factorial_succ q (n - (k + 1)), hp1, hp2]
  rw [hp3, show q ^ (n - k) = q ^ (n - (k + 1) + 1) from congrArg (q^·) he3]
  field_simp [qPochhammer_self_ne_zero hq m, qPochhammer_self_ne_zero hq (m - k),
    qPochhammer_self_ne_zero hq (n - (k + 1)), qPochhammer_self_ne_zero hq k,
    hf k, hf (m - k), hf (n - (k + 1))]
  ring
/-- The final coefficient is supplied by the last lowered basis polynomial. -/
private theorem coefficient_top {q : ℂ} (hq : ‖q‖ < 1) {m n : ℕ} (hmn : m + 1 ≤ n) :
    coefficient q (m + 1) n (m + 1) =
      (1 - q ^ (n - m)) * coefficient q m n m := by
  have hn : n - m = n - (m + 1) + 1 := by omega
  have hf : 1 - q ^ (n - (m + 1) + 1) ≠ 0 := by
    simpa only [pow_succ'] using one_sub_mul_pow_ne_zero_of_norm hq hq (n - (m + 1))
  simp only [coefficient, Nat.sub_self, qPochhammer_zero, mul_one]
  rw [hn, factorial_succ q (n - (m + 1))]
  field_simp [qPochhammer_self_ne_zero hq m, qPochhammer_self_ne_zero hq (m + 1),
    qPochhammer_self_ne_zero hq (n - (m + 1)), hf]
/-- The continuous q-Hermite recurrence with its vanishing degree-zero term included. -/
private theorem recurrence {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (n : ℕ) :
    (z + z⁻¹) * continuousQHermiteLaurent q n z = continuousQHermiteLaurent q (n + 1) z +
      (1 - q ^ n) * continuousQHermiteLaurent q (n - 1) z := by
  cases n with
  | zero =>
    have hq1 : q ≠ 1 := by intro h; simp [h] at hq
    simp [continuousQHermiteLaurent_one hq1]
  | succ n => simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one] using
      continuousQHermiteLaurent_recurrence hq n hz
/-- The product expansion when the first degree is at most the second. -/
private theorem product_of_le {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (m : ℕ) :
    ∀ n : ℕ, m ≤ n → continuousQHermiteLaurent q m z * continuousQHermiteLaurent q n z =
      ∑ k ∈ range (m + 1), coefficient q m n k * continuousQHermiteLaurent q (m + n - 2 * k) z := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro n _
    simp [coefficient_zero hq]
  | one =>
    intro n hn
    have hq1 : q ≠ 1 := by intro h; simp [h] at hq
    rw [continuousQHermiteLaurent_one hq1, recurrence hq hz n]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_zero, Nat.sub_zero,
      coefficient_zero hq, one_mul]
    rw [coefficient_top hq hn, coefficient_zero hq]
    rw [show 1 + n - 2 * 1 = n - 1 by omega, show 1 + n = n + 1 by omega]
    simp only [Nat.sub_zero, mul_one]
  | more m ih0 ih1 =>
    intro n hn
    let H (j : ℕ) := continuousQHermiteLaurent q j z
    have he : H (m + 2) * H n = (z + z⁻¹) * (H (m + 1) * H n) - (1 - q ^ (m + 1)) * (H m * H n)
      := by
      dsimp only [H]
      have ht := recurrence hq hz (m + 1)
      simp only [Nat.add_sub_cancel] at ht
      linear_combination -continuousQHermiteLaurent q n z * ht
    rw [he, ih0 n (by omega), ih1 n (by omega)]
    have hr (k : ℕ) (hk : k∈range (m + 2)) :
        (z + z⁻¹) * (coefficient q (m + 1) n k * H (m + 1 + n - 2 * k)) =
          coefficient q (m + 1) n k * H (m + n + 2 - 2 * k) +
          (1 - q ^ (m + n + 1 - 2 * k)) * coefficient q (m + 1) n k * H (m + n - 2 * k) := by
      have he1 : m + 1 + n - 2 * k + 1 = m + n + 2 - 2 * k := by have := mem_range.mp hk; omega
      have he2 : m + 1 + n - 2 * k - 1 = m + n - 2 * k := by have := mem_range.mp hk; omega
      have he3 : m + 1 + n - 2 * k = m + n + 1 - 2 * k := by omega
      rw [mul_left_comm, recurrence hq hz _, he1, he2, he3]
      ring
    rw [mul_sum, mul_sum, sum_congr rfl hr, sum_add_distrib]
    rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ'
      (f := fun k => coefficient q (m + 1) n k * H (m + n + 2 - 2 * k))]
    rw [sum_range_succ (f := fun k => (1 - q ^ (m + n + 1 - 2 * k))*
      coefficient q (m + 1) n k * H (m + n - 2 * k))]
    rw [sum_range_succ (f := fun k => coefficient q (m + 2) n k * H (m + 2 + n - 2 * k)),
      sum_range_succ' (f := fun k => coefficient q (m + 2) n k * H (m + 2 + n - 2 * k))]
    have hmid : (∑ k ∈ range (m + 1), coefficient q (m + 1) n (k + 1) * H (m + n + 2 - 2 * (k +
      1))) +
        (∑ k ∈ range (m + 1), (1 - q ^ (m + n + 1 - 2 * k)) * coefficient q (m + 1) n k * H (m +
          n - 2 * k)) -
        (∑ k ∈ range (m + 1), (1 - q ^ (m + 1)) * (coefficient q m n k * H (m + n - 2 * k))) =
        ∑ k ∈ range (m + 1), coefficient q (m + 2) n (k + 1) * H (m + 2 + n - 2 * (k + 1)) := by
      rw [←sum_add_distrib, ←sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [coefficient_step hq hk hn,
        show m + n + 2 - 2 * (k + 1) = m + n - 2 * k by omega,
        show m + 2 + n - 2 * (k + 1) = m + n - 2 * k by omega]
      ring
    have htop : (1 - q ^ (m + n + 1 - 2 * (m + 1))) * coefficient q (m + 1) n (m + 1) * H (m + n
      - 2 * (m + 1)) =
        coefficient q (m + 2) n (m + 2) * H (m + 2 + n - 2 * (m + 2)) := by
      rw [coefficient_top hq hn]
      rw [show m + n + 1 - 2 * (m + 1) = n - (m + 1) by omega,
        show m + n - 2 * (m + 1) = m + 2 + n - 2 * (m + 2) by omega]
    have hzero : coefficient q (m + 1) n 0 * H (m + n + 2 - 2 * 0) =
        coefficient q (m + 2) n 0 * H (m + 2 + n - 2 * 0) := by
      simp only [coefficient_zero hq, one_mul, mul_zero, Nat.sub_zero]
      exact congrArg H (by omega)
    linear_combination hmid + htop + hzero
/-- The coefficients are symmetric in the two polynomial degrees. -/
private theorem coefficient_comm (q : ℂ) (m n k : ℕ) :
    coefficient q m n k = coefficient q n m k := by
  unfold coefficient
  ring

end ContinuousQHermiteLinearization

/-- The finite continuous q-Hermite linearization formula. Andrews–Askey–Roy,
*Special Functions*, §10.11. -/
theorem continuousQHermiteLaurent_mul {q : ℂ} (hq : ‖q‖ < 1)
    (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    continuousQHermiteLaurent q m z * continuousQHermiteLaurent q n z =
      ∑ k ∈ Finset.range (min m n + 1),
        qPochhammer q q m * qPochhammer q q n /
          (qPochhammer q q k * qPochhammer q q (m - k) * qPochhammer q q (n - k)) *
          continuousQHermiteLaurent q (m + n - 2 * k) z := by
  rcases le_total m n with hmn|hnm
  · simpa only [min_eq_left hmn, ContinuousQHermiteLinearization.coefficient_def] using
    ContinuousQHermiteLinearization.product_of_le hq hz m n hmn
  · rw [mul_comm, min_eq_right hnm]
    have h := ContinuousQHermiteLinearization.product_of_le hq hz n m hnm
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [ContinuousQHermiteLinearization.coefficient_comm,
      ContinuousQHermiteLinearization.coefficient_def, add_comm n m]


/-- The Poisson kernel of continuous q-Hermite polynomials.
Andrews–Askey–Roy, *Special Functions*, §10.11. -/
theorem hasSum_continuousQHermiteLaurent_poisson {q r : ℂ}
    (hq : ‖q‖ < 1) (hr : ‖r‖ < 1) (θ φ : ℝ) :
    HasSum (fun n : ℕ =>
      continuousQHermiteLaurent q n (Complex.exp (Complex.I * θ)) *
        continuousQHermiteLaurent q n (Complex.exp (Complex.I * φ)) *
        r ^ n / qPochhammer q q n)
      (qPochhammerInf (r ^ 2) q /
        (pairedShiftedFactorial r q (θ + φ) * pairedShiftedFactorial r q (θ - φ))) := by
  have he (t : ℝ) : ‖Complex.exp (Complex.I * t)‖ = 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self,
      Real.exp_zero]
  have hadd : Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * φ) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hsub : Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * φ))⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  have hneg (t : ℝ) : Complex.exp (-Complex.I * t) = (Complex.exp (Complex.I * t))⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  have hden : qPochhammerInf (r * (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * φ))) q *
      qPochhammerInf (r * ((Complex.exp (Complex.I * θ))⁻¹ * (Complex.exp (Complex.I * φ))⁻¹)) q *
      qPochhammerInf (r * (Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * φ))⁻¹)) q *
      qPochhammerInf (r * ((Complex.exp (Complex.I * θ))⁻¹ * Complex.exp (Complex.I * φ))) q =
      pairedShiftedFactorial r q (θ + φ) * pairedShiftedFactorial r q (θ - φ) := by
    rw [pairedShiftedFactorial_def, pairedShiftedFactorial_def, hneg, hneg, hadd, hsub]
    simp only [mul_inv_rev, inv_inv]
    ring_nf
  have h := hasSum_continuousQHermiteLaurent_poisson_of_norm_eq_one hq (he θ) (he φ) hr
  rwa [hden] at h

end DLMF.OrthogonalPolynomials
