/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
import DLMFMathlib.NumberTheory.LcmGrowth
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Gamma.Pochhammer
import DLMF.OrthogonalPolynomials.Topics

/-!
# Beukers integrals and integer linear forms in zeta of three

The supporting lemmas of Andrews, Askey and Roy, *Special Functions*, §7.7, and Apéry's
theorem `irrational_riemannZeta_three` (AAR Theorem 7.7.2).
-/

public section

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The power moments of the unit interval. -/
theorem integral_Ioo_zero_one_pow (n : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, y ^ n) = 1 / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

/-- The logarithmic power moments of the unit interval. -/
theorem integral_Ioo_zero_one_neg_log_mul_pow (n : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, -Real.log y * y ^ n) = 1 / ((n : ℝ) + 1) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  set F : ℝ → ℝ := fun y => y ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
    y ^ n * (y * Real.log y) / ((n : ℝ) + 1)
  have hcont : Continuous F := by
    have := Real.continuous_mul_log
    fun_prop
  have hderiv (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (-Real.log y * y ^ n) y := by
    have hy0 : y ≠ 0 := hy.1.ne'
    have h1 := ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)).sub
      (((hasDerivAt_pow n y).mul ((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0))).div_const
        ((n : ℝ) + 1))
    convert h1 using 1
    · exact funext fun z => rfl
    rcases n with _ | n
    · simp
      field_simp
      ring
    · simp only [id, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.mul_apply]
      field_simp
      ring
  have hint : IntervalIntegrable (fun y : ℝ => -Real.log y * y ^ n) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn (by fun_prop)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv
      hint]
  simp [F]

/-- The logarithmic power functions are integrable on the unit interval. -/
theorem integrableOn_Ioo_zero_one_neg_log_mul_pow (n : ℕ) :
    IntegrableOn (fun y : ℝ => -Real.log y * y ^ n) (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn (by fun_prop))

/-- The geometric expansion of the inner Beukers integral at a fixed `x ∈ (0, 1)`. -/
theorem integral_beukers_kernel_inner (r s : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      ∑' k : ℕ, x ^ (r + k) *
        (-Real.log x / ((s + k : ℕ) + 1 : ℝ) + 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2) := by
  have hx0 := hx.1
  have hlogx : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2.le)
  set f : ℕ → ℝ → ℝ := fun k y => -Real.log (x * y) * x ^ (r + k) * y ^ (s + k)
  have hsplit (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : f k y =
      x ^ (r + k) * (-Real.log x) * y ^ (s + k) + x ^ (r + k) * (-Real.log y * y ^ (s + k)) := by
    simp only [f, Real.log_mul hx0.ne' hy.1.ne']
    ring
  have hpow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) (volume.restrict (Set.Ioo 0 1)) :=
    (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint (k : ℕ) : IntegrableOn (f k) (Set.Ioo 0 1) := by
    have h1 : IntegrableOn (fun y => x ^ (r + k) * (-Real.log x) * y ^ (s + k) +
        x ^ (r + k) * (-Real.log y * y ^ (s + k))) (Set.Ioo 0 1) :=
      ((hpow (s + k)).const_mul _).add
        ((integrableOn_Ioo_zero_one_neg_log_mul_pow (s + k)).const_mul _)
    exact h1.congr_fun (fun y hy => (hsplit k y hy).symm) measurableSet_Ioo
  have hval (k : ℕ) : (∫ y in Set.Ioo 0 1, f k y) = x ^ (r + k) *
      (-Real.log x / ((s + k : ℕ) + 1 : ℝ) + 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (hsplit k), integral_add
      ((hpow (s + k)).const_mul _)
      ((integrableOn_Ioo_zero_one_neg_log_mul_pow (s + k)).const_mul _), integral_const_mul,
      integral_const_mul, integral_Ioo_zero_one_pow, integral_Ioo_zero_one_neg_log_mul_pow]
    ring
  have hnn (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ f k y := by
    rw [hsplit k y hy]
    have := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)
    have := hy.1.le
    positivity
  have hsum : Summable fun k => ∫ y in Set.Ioo 0 1, ‖f k y‖ := by
    have he (k : ℕ) : (∫ y in Set.Ioo 0 1, ‖f k y‖) = ∫ y in Set.Ioo 0 1, f k y :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy => Real.norm_of_nonneg (hnn k y hy)
    simp_rw [he, hval]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one hx0.le hx.2).mul_left (x ^ r * (-Real.log x + 1)))
    have h1 : -Real.log x / ((s + k : ℕ) + 1 : ℝ) ≤ -Real.log x :=
      div_le_self hlogx (by have := Nat.cast_nonneg (α := ℝ) (s + k); linarith)
    have h2 : 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) (s + k)
      nlinarith
    calc x ^ (r + k) * (-Real.log x / ((s + k : ℕ) + 1 : ℝ) + 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2)
        ≤ x ^ (r + k) * (-Real.log x + 1) := by gcongr
      _ = x ^ r * (-Real.log x + 1) * x ^ k := by ring
  have hhas (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      HasSum (fun k => f k y) (-Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) := by
    have hxy0 : 0 ≤ x * y := mul_nonneg hx0.le hy.1.le
    have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
    convert (hasSum_geometric_of_lt_one hxy0 hxy1).mul_left
      (-Real.log (x * y) * x ^ r * y ^ s) using 1
    · funext k
      simp only [f, pow_add, mul_pow]
      ring
    · field_simp [(sub_pos.mpr hxy1).ne']
  rw [setIntegral_congr_fun measurableSet_Ioo fun y hy => (hhas y hy).tsum_eq.symm,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]

/-- The Beukers monomial double integral as a series of rational terms. -/
theorem integral_beukers_kernel_eq_tsum (r s : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      ∑' k : ℕ, (1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) +
        1 / (((r + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx => integral_beukers_kernel_inner r s hx]
  set g : ℕ → ℝ → ℝ := fun k x => x ^ (r + k) *
    (-Real.log x / ((s + k : ℕ) + 1 : ℝ) + 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2)
  have hsplit (k : ℕ) (x : ℝ) : g k x = 1 / ((s + k : ℕ) + 1 : ℝ) * (-Real.log x * x ^ (r + k)) +
      1 / ((s + k : ℕ) + 1 : ℝ) ^ 2 * x ^ (r + k) := by
    simp only [g]
    ring
  have hpow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) (volume.restrict (Set.Ioo 0 1)) :=
    (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint (k : ℕ) : IntegrableOn (g k) (Set.Ioo 0 1) := by
    have h1 : IntegrableOn (fun x => 1 / ((s + k : ℕ) + 1 : ℝ) * (-Real.log x * x ^ (r + k)) +
        1 / ((s + k : ℕ) + 1 : ℝ) ^ 2 * x ^ (r + k)) (Set.Ioo 0 1) :=
      ((integrableOn_Ioo_zero_one_neg_log_mul_pow (r + k)).const_mul _).add
        ((hpow (r + k)).const_mul _)
    exact h1.congr_fun (fun x _ => (hsplit k x).symm) measurableSet_Ioo
  have hval (k : ℕ) : (∫ x in Set.Ioo 0 1, g k x) =
      1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) +
        1 / (((r + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2) := by
    simp_rw [hsplit]
    rw [integral_add ((integrableOn_Ioo_zero_one_neg_log_mul_pow (r + k)).const_mul _)
      ((hpow (r + k)).const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioo_zero_one_pow, integral_Ioo_zero_one_neg_log_mul_pow]
    field_simp
  have hnn (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ g k x := by
    have := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have := hx.1.le
    simp only [g]
    positivity
  have hsum : Summable fun k => ∫ x in Set.Ioo 0 1, ‖g k x‖ := by
    have he (k : ℕ) : (∫ x in Set.Ioo 0 1, ‖g k x‖) = ∫ x in Set.Ioo 0 1, g k x :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => Real.norm_of_nonneg (hnn k x hx)
    simp_rw [he, hval]
    have hs2 : Summable fun k : ℕ => 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left 2 ?_
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa only [Nat.cast_add, Nat.cast_one] using this
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs2
    have hA : (k : ℝ) + 1 ≤ ((r + k : ℕ) + 1 : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hB : (k : ℝ) + 1 ≤ ((s + k : ℕ) + 1 : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hAB := mul_le_mul hA hB (by positivity) (by positivity)
    have t1 : 1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [hk, hAB])
    have t2 : 1 / (((r + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [hk, hAB])
    linarith
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr hval

/-- The square reciprocals shifted by `s + 1` are summable. -/
theorem summable_one_div_nat_add_one_sq (s : ℕ) :
    Summable fun k : ℕ => 1 / (((s + k : ℕ) + 1 : ℝ)) ^ 2 := by
  have := (summable_nat_add_iff (s + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun k => ?_
  push_cast
  ring_nf

/-- `ζ(3)` is the real series `∑ 1/n³`. -/
theorem riemannZeta_three_eq_ofReal_tsum :
    riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  push_cast at h
  rw [h, Complex.ofReal_tsum]
  push_cast
  rfl

/-- The monomial double integral on the diagonal. Andrews–Askey–Roy,
*Special Functions*, Lemma 7.7.3. -/
theorem integral_beukers_kernel_diagonal (r : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ r) =
      2 * ((riemannZeta 3).re - ∑ k ∈ Finset.Icc 1 r, (k : ℝ)⁻¹ ^ 3) := by
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ 3 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  rw [integral_beukers_kernel_eq_tsum, riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_re,
    ← hsum.sum_add_tsum_nat_add (r + 1),
    Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have he : ∀ k : ℕ, 1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((r + k : ℕ) + 1 : ℝ)) +
      1 / (((r + k : ℕ) + 1 : ℝ) * ((r + k : ℕ) + 1 : ℝ) ^ 2) =
      2 * (1 / ((k + (r + 1) : ℕ) : ℝ) ^ 3) := by
    intro k
    have : (0 : ℝ) < ((r + k : ℕ) + 1 : ℝ) := by positivity
    rw [show ((k + (r + 1) : ℕ) : ℝ) = ((r + k : ℕ) + 1 : ℝ) by push_cast; ring]
    field_simp
    ring
  have hfin : ∑ k ∈ Finset.range r, 1 / ((k + 1 : ℕ) : ℝ) ^ 3 =
      ∑ k ∈ Finset.range r, ((1 + k : ℕ) : ℝ)⁻¹ ^ 3 :=
    Finset.sum_congr rfl fun k _ => by rw [add_comm k 1, one_div, inv_pow]
  rw [tsum_congr he, tsum_mul_left, hfin]
  simp


/-- The off-diagonal monomial integral and its exact rational value.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.7.3. -/
theorem integral_beukers_kernel_off_diagonal {r s : ℕ} (hrs : s < r) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      (r - s : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (s + 1) r, (j : ℝ)⁻¹ ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, r = s + d := ⟨r - s, by omega⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set v : ℕ → ℝ := fun k => 1 / (((s + k : ℕ) + 1 : ℝ)) ^ 2
  have hv := summable_one_div_nat_add_one_sq s
  have he (k : ℕ) : 1 / ((((s + d) + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) +
      1 / ((((s + d) + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2) =
      (d : ℝ)⁻¹ * (v k - v (k + d)) := by
    simp only [v]
    push_cast
    field_simp
    ring
  rw [integral_beukers_kernel_eq_tsum, tsum_congr he, tsum_mul_left,
    hv.tsum_sub ((summable_nat_add_iff d).mpr hv), ← hv.sum_add_tsum_nat_add d,
    add_sub_cancel_right,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show s + d + 1 - (s + 1) = d by omega]
  push_cast
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div, inv_pow]
    ring

/-- `(n + 1)_j = (n + j)! / n!`. -/
theorem pochhammer_natCast_add_one (n j : ℕ) :
    DLMF.Hypergeometric.pochhammer ((n : ℂ) + 1) j =
      ((n + j).factorial : ℂ) / (n.factorial : ℂ) := by
  induction j with
  | zero =>
    rw [DLMF.Hypergeometric.pochhammer_zero, add_zero,
      div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  | succ j ih =>
    rw [DLMF.Hypergeometric.pochhammer_succ, ih, show n + (j + 1) = (n + j) + 1 by omega,
      Nat.factorial_succ]
    push_cast
    ring

/-- The shifted Legendre polynomial has the integer coefficients
`(-1)^j binom(n, j) binom(n + j, j)`. -/
theorem legendrePolynomialP_one_sub_two_mul (n : ℕ) (z : ℂ) :
    legendrePolynomialP n (1 - 2 * z) = ∑ j ∈ Finset.range (n + 1),
      (((-1 : ℤ) ^ j * (n.choose j * (n + j).choose j : ℕ) : ℤ) : ℂ) * z ^ j := by
  rw [legendrePolynomialP_def, jacobiPolynomialP_def, show (1 - (1 - 2 * z)) / 2 = z by ring,
    zero_add, DLMF.Hypergeometric.pochhammer_nat_one,
    DLMF.Hypergeometric.ordinaryHypergeometric_eq_sum_neg_nat,
    div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  congr 1
  rw [DLMF.Hypergeometric.gaussHypergeometricCoeff, DLMF.Gamma.pochhammer_neg_nat_eq]
  simp only [hjn, ↓reduceIte]
  rw [
    show (n : ℂ) + 0 + 0 + 1 = (n : ℂ) + 1 by ring, pochhammer_natCast_add_one,
    DLMF.Hypergeometric.pochhammer_nat_one]
  push_cast
  rw [Nat.cast_choose ℂ hjn, Nat.cast_choose ℂ (Nat.le_add_left j n),
    show n + j - j = n by omega]
  field_simp

/-- Expansion `(t (1 - t))^n = Σ_k (-1)^k C(n,k) t^(n+k)`. -/
theorem mul_one_sub_pow_eq_sum (n : ℕ) (t : ℝ) :
    (t * (1 - t)) ^ n = ∑ k ∈ range (n + 1), ((-1) ^ k * (n.choose k : ℝ)) * t ^ (n + k) := by
  rw [mul_pow, sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, neg_pow, pow_add]
  ring

/-- Rodrigues's formula for the shifted Legendre polynomial on the real line:
`n! P_n(1 - 2y) = dⁿ/dyⁿ (y (1 - y))ⁿ`. -/
theorem iteratedDeriv_mul_one_sub_pow (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun t : ℝ => (t * (1 - t)) ^ n) y =
      (n.factorial : ℝ) * (legendrePolynomialP n (1 - 2 * y)).re := by
  simp_rw [mul_one_sub_pow_eq_sum]
  rw [iteratedDeriv_fun_sum fun k _ => (contDiff_const.mul (contDiff_id.pow _)).contDiffAt]
  rw [show (1 - 2 * (y : ℂ)) = 1 - 2 * ((y : ℝ) : ℂ) from rfl,
    legendrePolynomialP_one_sub_two_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, show n + k - n = k by omega]
  rw [show (((((-1 : ℤ) ^ k * (n.choose k * (n + k).choose k : ℕ) : ℤ) : ℂ) * (y : ℂ) ^ k) =
      ((((-1) ^ k * (n.choose k * (n + k).choose k : ℕ) : ℝ) * y ^ k : ℝ) : ℂ)) by
    push_cast; ring, Complex.ofReal_re]
  rw [Nat.descFactorial_eq_div (by omega), show n + k - n = k by omega]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity), Nat.cast_mul,
    Nat.cast_choose ℝ (Nat.le_add_left k n), show n + k - k = n by omega]
  field_simp

/-- The derivatives of `(t (1 - t))^n` of order below `n` vanish at `0`. -/
theorem iteratedDeriv_mul_one_sub_pow_zero {n k : ℕ} (hk : k < n) :
    iteratedDeriv k (fun t : ℝ => (t * (1 - t)) ^ n) 0 = 0 := by
  have h : (fun t : ℝ => (t * (1 - t)) ^ n) = fun t => t ^ n * (1 - t) ^ n := by
    funext t; rw [mul_pow]
  rw [h, iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hin : i < n := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_pow, zero_pow (by omega)]
  simp

/-- The derivatives of `(t (1 - t))^n` of order below `n` vanish at `1`. -/
theorem iteratedDeriv_mul_one_sub_pow_one {n k : ℕ} (hk : k < n) :
    iteratedDeriv k (fun t : ℝ => (t * (1 - t)) ^ n) 1 = 0 := by
  have h : (fun t : ℝ => (t * (1 - t)) ^ n) =
      fun t => (fun u : ℝ => (u * (1 - u)) ^ n) (1 - t) := by
    funext t; ring
  rw [h, iteratedDeriv_comp_const_sub (f := fun u : ℝ => (u * (1 - u)) ^ n)]
  simp only [sub_self]
  rw [ iteratedDeriv_mul_one_sub_pow_zero hk,
    smul_zero]

/-- Repeated integration by parts on `[a, b]` against a function whose derivatives of order
below `m` vanish at both endpoints; the other factor is smooth on an open set containing
`[a, b]`. -/
theorem intervalIntegral_iteratedDeriv_mul_eq {F g : ℝ → ℝ} {a b : ℝ} {U : Set ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hU : IsOpen U) (hab : Set.uIcc a b ⊆ U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (m : ℕ) (ha : ∀ k < m, iteratedDeriv k F a = 0) (hb : ∀ k < m, iteratedDeriv k F b = 0) :
    ∫ x in a..b, iteratedDeriv m F x * g x =
      (-1) ^ m * ∫ x in a..b, F x * iteratedDeriv m g x := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hdg : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) U := hg.deriv_of_isOpen hU (by simp)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := g) (v := iteratedDeriv m F) (u' := deriv g) (v' := iteratedDeriv (m + 1) F)
      (fun x hx => ((hg.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hab hx))).hasDerivAt)
      (fun x _ => by
        rw [iteratedDeriv_succ]
        exact (hF.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)
          x).hasDerivAt)
      ((hdg.continuousOn.mono hab).intervalIntegrable)
      ((hF.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_top)).intervalIntegrable _ _)
    rw [ha m (by omega), hb m (by omega), mul_zero, mul_zero, sub_zero, zero_sub] at hparts
    simp_rw [mul_comm (iteratedDeriv (m + 1) F _)]
    have h := ih hdg (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega))
    simp_rw [mul_comm (iteratedDeriv m F _)] at h
    rw [hparts, iteratedDeriv_succ', h]
    ring

/-- The `y`-derivatives of `1 / (1 - (1 - xy) z)`. -/
theorem iteratedDeriv_inv_beukers_denom (n : ℕ) (x z y : ℝ) :
    iteratedDeriv n (fun y => 1 / (1 - (1 - x * y) * z)) y =
      (-1) ^ n * n.factorial * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
  have h : (fun y : ℝ => 1 / (1 - (1 - x * y) * z)) = fun y => ((x * z) * y + (1 - z))⁻¹ := by
    funext y; rw [one_div]; ring_nf
  rw [h, iteratedDeriv_eq_iterate, iter_deriv_inv_linear,
    show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
  simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]
  ring_nf

/-- Integration by parts in `y` in the Beukers integral: for `0 ≤ x` and `0 ≤ z < 1`,
`∫₀¹ P_n(1 - 2y) / (1 - (1 - xy) z) dy = ∫₀¹ (y (1 - y))^n (xz)^n / (1 - (1 - xy) z)^(n+1) dy`. -/
theorem integral_legendre_div_beukers_denom (n : ℕ) {x z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hx0 : 0 ≤ x) :
    (∫ y : ℝ in Set.Ioo 0 1, (legendrePolynomialP n (1 - 2 * y)).re / (1 - (1 - x * y) * z)) =
      ∫ y : ℝ in Set.Ioo 0 1,
        (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  set U : Set ℝ := {y | 0 < 1 - (1 - x * y) * z}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hsub : Set.uIcc (0 : ℝ) 1 ⊆ U := fun y hy => by
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp only [U, Set.mem_ofPred_eq]
    nlinarith [mul_nonneg (mul_nonneg hx0 hy.1) hz0]
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 1 / (1 - (1 - x * y) * z)) U :=
    contDiffOn_const.div (by fun_prop) fun y hy => ne_of_gt hy
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t * (1 - t)) ^ n) := by fun_prop
  have h := intervalIntegral_iteratedDeriv_mul_eq hF hU hsub hg n
    (fun k hk => iteratedDeriv_mul_one_sub_pow_zero hk)
    (fun k hk => iteratedDeriv_mul_one_sub_pow_one hk)
  simp_rw [iteratedDeriv_mul_one_sub_pow, iteratedDeriv_inv_beukers_denom] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hl : (∫ y in (0 : ℝ)..1, (legendrePolynomialP n (1 - 2 * (y : ℂ))).re /
      (1 - (1 - x * y) * z)) = (n.factorial : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1,
        (n.factorial : ℝ) * (legendrePolynomialP n (1 - 2 * (y : ℂ))).re *
          (1 / (1 - (1 - x * y) * z)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    field_simp
  rw [hl, h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp
  rw [h1, one_mul]

/-- Beukers's substitution `w = (1 - z) / (1 - (1 - xy) z)`:
`yⁿ ∫₀¹ (xz)ⁿ / (1 - (1 - xy) z)^(n+1) dz = ∫₀¹ (1 - w)ⁿ / (1 - (1 - xy) w) dw`. -/
theorem integral_beukers_substitution (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y ^ n * (∫ z in Set.Ioo 0 1, (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)) =
      ∫ w in Set.Ioo 0 1, (1 - w) ^ n / (1 - (1 - x * y) * w) := by
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
  have hD : ∀ z ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - (1 - x * y) * z := fun z hz => by
    rw [Set.uIcc_of_le zero_le_one] at hz
    nlinarith [hz.1, hz.2]
  set f : ℝ → ℝ := fun z => (1 - z) / (1 - (1 - x * y) * z)
  set f' : ℝ → ℝ := fun z => -(x * y) / (1 - (1 - x * y) * z) ^ 2
  set g : ℝ → ℝ := fun w => (1 - w) ^ n / (1 - (1 - x * y) * w)
  have hder : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' z) z := fun z hz => by
    have h1 : HasDerivAt f ((-1 * (1 - (1 - x * y) * z) - (1 - z) * -((1 - x * y) * 1)) /
        (1 - (1 - x * y) * z) ^ 2) z :=
      ((hasDerivAt_id z).const_sub 1).div
        (((hasDerivAt_id z).const_mul (1 - x * y)).const_sub 1) (hD z hz).ne'
    convert h1 using 2
    ring
  have hf'c : ContinuousOn f' (Set.uIcc 0 1) :=
    continuousOn_const.div ((continuous_const.sub (continuous_const.mul continuous_id)).pow
      2).continuousOn fun z hz => pow_ne_zero 2 (hD z hz).ne'
  have himg : f '' Set.uIcc 0 1 ⊆ Set.uIcc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hz
    rw [Set.uIcc_of_le zero_le_one] at hz ⊢
    have hDz := hD z hz'
    refine ⟨div_nonneg (by linarith [hz.2]) hDz.le, (div_le_one hDz).mpr ?_⟩
    nlinarith [hz.1, hz.2]
  have hgc : ContinuousOn g (f '' Set.uIcc 0 1) :=
    (continuousOn_const.sub continuousOn_id |>.pow n |>.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun w hw => (hD w (himg hw)).ne').mono (fun w hw => hw)
  have hcv := intervalIntegral.integral_comp_mul_deriv' hder hf'c hgc
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf0, hf1, intervalIntegral.integral_symm (f := g)] at hcv
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul, ← neg_neg (∫ w in (0 : ℝ)..1, g w), ← hcv,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z hz => ?_
  have hDz := (hD z hz).ne'
  simp only [Function.comp, f, f', g]
  have h1 : 1 - (1 - x * y) * ((1 - z) / (1 - (1 - x * y) * z)) =
      x * y / (1 - (1 - x * y) * z) := by
    rw [eq_div_iff hDz, sub_mul, mul_assoc, div_mul_cancel₀ _ hDz]; ring
  have h2 : 1 - (1 - z) / (1 - (1 - x * y) * z) = x * y * z / (1 - (1 - x * y) * z) := by
    rw [eq_div_iff hDz, sub_mul, div_mul_cancel₀ _ hDz]; ring
  rw [h1, h2]
  generalize 1 - (1 - x * y) * z = D at hDz ⊢
  have hx0 := hx.1.ne'
  have hy0 := hy.1.ne'
  field_simp
  rw [div_pow, pow_succ, mul_comm (D ^ n) D, mul_assoc D, mul_div_cancel₀ _ (pow_ne_zero n hDz)]
  ring

/-- The sharp elementary bound on the quotient in Beukers's triple integral.
Andrews–Askey–Roy, *Special Functions*, proof of Lemma 7.7.5. -/
theorem beukers_quotient_le {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    x * (1 - x) * y * (1 - y) * z * (1 - z) /
      (1 - (1 - x * y) * z) ≤ (Real.sqrt 2 - 1) ^ 4 := by
  let u := Real.sqrt (x * y)
  let d := 1 - (1 - x * y) * z
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hz0 : 0 ≤ z := hz.1
  have hx1 : x ≤ 1 := hx.2
  have hy1 : y ≤ 1 := hy.2
  have hz1 : z ≤ 1 := hz.2
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
  have hu1 : u ≤ 1 := by
    have H : x * y ≤ 1 := (mul_le_of_le_one_left hy0 hx1).trans hy1
    dsimp [u]
    simpa using Real.sqrt_le_sqrt H
  have hxy : 2 * u ≤ x + y := by
    have hs : (2 * u) ^ 2 ≤ (x + y) ^ 2 := by nlinarith only [hu2, sq_nonneg (x - y)]
    have H := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (add_nonneg hx0 hy0)] at H
  have hD : 0 ≤ d := by
    dsimp [d]
    nlinarith only [sub_nonneg.mpr hz1, mul_nonneg (mul_nonneg hx0 hy0) hz0]
  have hc2 : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases hD.eq_or_lt with hD | hD
  · rw [show (1 - (1 - x * y) * z) = 0 from hD.symm, div_zero]
    positivity
  have hZ : (1 + u) ^ 2 * (z * (1 - z)) ≤ d := by
    unfold d
    rw [← hu2]
    nlinarith only [sq_nonneg ((1 + u) * z - 1)]
  have hXY : (1 - x) * (1 - y) ≤ (1 - u) ^ 2 := by
    nlinarith only [hu2, hxy]
  have hS : u * (1 - u) ≤ (Real.sqrt 2 - 1) ^ 2 * (1 + u) := by
    nlinarith only [hc2, congrArg (fun t : ℝ => t * u) hc2,
      sq_nonneg (u - (Real.sqrt 2 - 1))]
  have hSq : (u * (1 - u)) ^ 2 ≤ ((Real.sqrt 2 - 1) ^ 2 * (1 + u)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu0 (sub_nonneg.mpr hu1)) hS 2
  have hT : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  have hBound : (u * (1 - u)) ^ 2 * (z * (1 - z)) ≤ (Real.sqrt 2 - 1) ^ 4 * d := by
    calc
      _ ≤ ((Real.sqrt 2 - 1) ^ 2 * (1 + u)) ^ 2 * (z * (1 - z)) :=
        mul_le_mul_of_nonneg_right hSq hT
      _ = (Real.sqrt 2 - 1) ^ 4 * ((1 + u) ^ 2 * (z * (1 - z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  apply (div_le_iff₀ hD).mpr
  calc x * (1 - x) * y * (1 - y) * z * (1 - z) =
      (x * y * ((1 - x) * (1 - y))) * (z * (1 - z)) := by ring
    _ ≤ (x * y * (1 - u) ^ 2) * (z * (1 - z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY (mul_nonneg hx0 hy0)) hT
    _ = (u * (1 - u)) ^ 2 * (z * (1 - z)) := by rw [← hu2, mul_pow]
    _ ≤ _ := hBound

/-- A series of nonnegative integrable functions with summable integrals is integrable. -/
theorem integrableOn_tsum_of_nonneg {s : Set ℝ} (hs : MeasurableSet s) {g : ℕ → ℝ → ℝ}
    (hint : ∀ k, IntegrableOn (g k) s) (hnn : ∀ k, ∀ x ∈ s, 0 ≤ g k x)
    (hsum : Summable fun k => ∫ x in s, g k x) :
    IntegrableOn (fun x => ∑' k, g k x) s := by
  have hnn' (k : ℕ) : 0 ≤ᵐ[volume.restrict s] g k :=
    (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall (hnn k))
  have hlin : ∫⁻ x in s, ∑' k, ENNReal.ofReal (g k x) ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hint k).aemeasurable.ennreal_ofReal]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (hnn' _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg_of_ae (hnn' k)) hsum]
    exact ENNReal.ofReal_ne_top
  have h := integrable_toReal_of_lintegral_ne_top
    (AEMeasurable.tsum fun k => (hint k).aemeasurable.ennreal_ofReal) hlin
  refine h.congr ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun x hx => ?_))
  simp only
  rw [ENNReal.tsum_toReal_eq fun k => ENNReal.ofReal_ne_top]
  exact tsum_congr fun k => ENNReal.toReal_ofReal (hnn k x hx)

/-- For fixed `x ∈ (0, 1)` the Beukers kernel times monomials is integrable in `y`. -/
theorem integrableOn_beukers_kernel_inner (r s : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y => -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) (Set.Ioo 0 1) := by
  have hx0 := hx.1
  have hlogx : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2.le)
  have hmaj : IntegrableOn (fun y : ℝ => (-Real.log x + -Real.log y * y ^ 0) / (1 - x))
      (Set.Ioo 0 1) :=
    ((integrableOn_const (by simp)).add (integrableOn_Ioo_zero_one_neg_log_mul_pow 0)).div_const _
  refine hmaj.mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Filter.Eventually.of_forall fun y hy => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioo
    have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
    have hxy0 : 0 < x * y := mul_pos hx0 hy.1
    exact (((Real.continuousAt_log hxy0.ne').comp (continuousAt_const.mul continuousAt_id)).neg.div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by show 1 - x * y ≠ 0; linarith)).mul
        continuousAt_const |>.mul (continuousAt_id.pow s) |>.continuousWithinAt
  · have hy0 := hy.1
    have hlogy : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy.2.le)
    have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hden : 1 - x ≤ 1 - x * y := by nlinarith [mul_pos hx0 (sub_pos.mpr hy.2)]
    have hlog : -Real.log (x * y) = -Real.log x + -Real.log y := by
      rw [Real.log_mul hx0.ne' hy0.ne']; ring
    have hxr : x ^ r ≤ 1 := pow_le_one₀ hx0.le hx.2.le
    have hys : y ^ s ≤ 1 := pow_le_one₀ hy0.le hy.2.le
    have hnum : 0 ≤ -Real.log x + -Real.log y := by linarith
    rw [Real.norm_of_nonneg (by rw [hlog]; positivity), pow_zero, mul_one, hlog]
    calc (-Real.log x + -Real.log y) / (1 - x * y) * x ^ r * y ^ s
        ≤ (-Real.log x + -Real.log y) / (1 - x * y) := by
          have : 0 ≤ (-Real.log x + -Real.log y) / (1 - x * y) := by
            apply div_nonneg hnum; linarith
          calc _ = (-Real.log x + -Real.log y) / (1 - x * y) * (x ^ r * y ^ s) := by ring
            _ ≤ _ := mul_le_of_le_one_right this
              ((mul_le_mul hxr hys (pow_nonneg hy0.le s) zero_le_one).trans_eq (one_mul 1))
      _ ≤ (-Real.log x + -Real.log y) / (1 - x) := div_le_div_of_nonneg_left hnum h1x hden

/-- The inner Beukers integral is an integrable function of the outer variable. -/
theorem integrableOn_beukers_kernel_outer (r s : ℕ) :
    IntegrableOn (fun x => ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) (Set.Ioo 0 1) := by
  set g : ℕ → ℝ → ℝ := fun k x => x ^ (r + k) *
    (-Real.log x / ((s + k : ℕ) + 1 : ℝ) + 1 / ((s + k : ℕ) + 1 : ℝ) ^ 2)
  have hsplit (k : ℕ) (x : ℝ) : g k x = 1 / ((s + k : ℕ) + 1 : ℝ) * (-Real.log x * x ^ (r + k)) +
      1 / ((s + k : ℕ) + 1 : ℝ) ^ 2 * x ^ (r + k) := by
    simp only [g]
    ring
  have hpow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) (volume.restrict (Set.Ioo 0 1)) :=
    (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint (k : ℕ) : IntegrableOn (g k) (Set.Ioo 0 1) := by
    have h1 : IntegrableOn (fun x => 1 / ((s + k : ℕ) + 1 : ℝ) * (-Real.log x * x ^ (r + k)) +
        1 / ((s + k : ℕ) + 1 : ℝ) ^ 2 * x ^ (r + k)) (Set.Ioo 0 1) :=
      ((integrableOn_Ioo_zero_one_neg_log_mul_pow (r + k)).const_mul _).add
        ((hpow (r + k)).const_mul _)
    exact h1.congr_fun (fun x _ => (hsplit k x).symm) measurableSet_Ioo
  have hval (k : ℕ) : (∫ x in Set.Ioo 0 1, g k x) =
      1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) +
        1 / (((r + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2) := by
    simp_rw [hsplit]
    rw [integral_add ((integrableOn_Ioo_zero_one_neg_log_mul_pow (r + k)).const_mul _)
      ((hpow (r + k)).const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioo_zero_one_pow, integral_Ioo_zero_one_neg_log_mul_pow]
    field_simp
  have hnn (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ g k x := by
    have := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have := hx.1.le
    simp only [g]
    positivity
  have hsum : Summable fun k => ∫ x in Set.Ioo 0 1, ‖g k x‖ := by
    have he (k : ℕ) : (∫ x in Set.Ioo 0 1, ‖g k x‖) = ∫ x in Set.Ioo 0 1, g k x :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => Real.norm_of_nonneg (hnn k x hx)
    simp_rw [he, hval]
    have hs2 : Summable fun k : ℕ => 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left 2 ?_
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa only [Nat.cast_add, Nat.cast_one] using this
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs2
    have hA : (k : ℝ) + 1 ≤ ((r + k : ℕ) + 1 : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hB : (k : ℝ) + 1 ≤ ((s + k : ℕ) + 1 : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hAB := mul_le_mul hA hB (by positivity) (by positivity)
    have t1 : 1 / (((r + k : ℕ) + 1 : ℝ) ^ 2 * ((s + k : ℕ) + 1 : ℝ)) ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [hk, hAB])
    have t2 : 1 / (((r + k : ℕ) + 1 : ℝ) * ((s + k : ℕ) + 1 : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [hk, hAB])
    linarith
  have hsum' : Summable fun k => ∫ x in Set.Ioo 0 1, g k x := by
    refine hsum.congr fun k => setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact Real.norm_of_nonneg (hnn k x hx)
  exact (integrableOn_tsum_of_nonneg measurableSet_Ioo hint hnn hsum').congr_fun
    (fun x hx => (integral_beukers_kernel_inner r s hx).symm) measurableSet_Ioo

/-- Bilinear expansion of the Beukers double integral of two polynomials. -/
theorem integral_beukers_bilinear (a : ℕ → ℝ) (N : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * (∑ r ∈ range N, a r * x ^ r) *
        (∑ s ∈ range N, a s * y ^ s)) =
      ∑ r ∈ range N, ∑ s ∈ range N, a r * a s * ∫ x : ℝ in Set.Ioo 0 1,
        ∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s := by
  have hexp (x y : ℝ) : -Real.log (x * y) / (1 - x * y) * (∑ r ∈ range N, a r * x ^ r) *
      (∑ s ∈ range N, a s * y ^ s) = ∑ r ∈ range N, ∑ s ∈ range N,
        a r * a s * (-Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * (∑ r ∈ range N, a r * x ^ r) *
        (∑ s ∈ range N, a s * y ^ s)) = ∑ r ∈ range N, ∑ s ∈ range N, a r * a s *
          ∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s := by
    intro x hx
    simp_rw [hexp x]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
      (integrableOn_beukers_kernel_inner r s hx).const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => (integrableOn_beukers_kernel_inner r s hx).const_mul _]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun s _ => (integrableOn_beukers_kernel_outer r s).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun s _ => (integrableOn_beukers_kernel_outer r s).const_mul _]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- The Beukers monomial double integral is symmetric in the two exponents. -/
theorem integral_beukers_kernel_comm (r s : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      ∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
        -Real.log (x * y) / (1 - x * y) * x ^ s * y ^ r := by
  rw [integral_beukers_kernel_eq_tsum, integral_beukers_kernel_eq_tsum]
  exact tsum_congr fun k => by ring

/-- The integer part of `lcm(1,…,n)³` times a Beukers monomial integral. -/
noncomputable def beukersIntCoeff (n r s : ℕ) : ℤ :=
  if r = s then -2 * ∑ k ∈ Icc 1 r, ((Nat.lcmUpto n ^ 3 / k ^ 3 : ℕ) : ℤ)
  else ∑ j ∈ Icc (min r s + 1) (max r s),
    ((Nat.lcmUpto n ^ 3 / ((max r s - min r s) * j ^ 2) : ℕ) : ℤ)

/-- `lcm(1,…,n)³` times a Beukers monomial integral is an integer, plus `2 lcm³ ζ(3)` on the
diagonal. -/
theorem lcmUpto_pow_three_mul_integral_beukers_kernel {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    (Nat.lcmUpto n : ℝ) ^ 3 * (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      beukersIntCoeff n r s +
        if r = s then 2 * (Nat.lcmUpto n : ℝ) ^ 3 * (riemannZeta 3).re else 0 := by
  set d := Nat.lcmUpto n
  have hd : ∀ k, 0 < k → k ≤ n → k ∣ d := fun k hk hkn =>
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
  have hoff : ∀ {a b : ℕ}, b < a → a ≤ n → (d : ℝ) ^ 3 * (∫ x : ℝ in Set.Ioo 0 1,
      ∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * x ^ a * y ^ b) =
      ∑ j ∈ Icc (b + 1) a, ((d ^ 3 / ((a - b) * j ^ 2) : ℕ) : ℝ) := by
    intro a b hab han
    rw [integral_beukers_kernel_off_diagonal hab, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hdvd : (a - b) * j ^ 2 ∣ d ^ 3 := by
      rw [show d ^ 3 = d * d ^ 2 by ring]
      exact mul_dvd_mul (hd _ (by omega) (by omega)) (pow_dvd_pow_of_dvd (hd j (by omega)
        (by omega)) 2)
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hab' : (0 : ℝ) < (a : ℝ) - b := by
      have : (b : ℝ) < a := by exact_mod_cast hab
      linarith
    have hpos : 0 < (a - b) * j ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne'), Nat.cast_mul, Nat.cast_sub hab.le]
    push_cast
    field_simp
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [integral_beukers_kernel_comm, hoff hrs hs]
    simp only [beukersIntCoeff, hrs.ne, ↓reduceIte, add_zero, min_eq_left hrs.le,
      max_eq_right hrs.le, Int.cast_sum, Int.cast_natCast]
    rfl
  · rw [integral_beukers_kernel_diagonal]
    simp only [beukersIntCoeff, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      Int.cast_sum, Int.cast_natCast]
    have hk : ∀ k ∈ Icc 1 r, ((d ^ 3 / k ^ 3 : ℕ) : ℝ) = (d : ℝ) ^ 3 * ((k : ℝ)⁻¹ ^ 3) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      rw [Nat.cast_div (pow_dvd_pow_of_dvd (hd k (by omega) (by omega)) 3) (by positivity)]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
    ring
  · rw [hoff hrs hr]
    simp only [beukersIntCoeff, hrs.ne', ↓reduceIte, add_zero, min_eq_right hrs.le,
      max_eq_left hrs.le, Int.cast_sum, Int.cast_natCast]
    rfl


/-- A positive integrable function on the unit interval has positive integral. -/
theorem setIntegral_Ioo_zero_one_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1))
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f x) : 0 < ∫ x in Set.Ioo 0 1, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
      fun x hx => (hpos x hx).le)) hf]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f ∩ Set.Ioo 0 1 :=
    fun x hx => ⟨(hpos x hx).ne', hx⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- The denominator of the Beukers triple integrand is positive on the closed cube. -/
theorem beukers_denom_pos {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - (1 - x * y) * z := by
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
  nlinarith [hz.1, hz.2]

/-- `∫₀¹ dz / (1 - (1 - xy) z) = -log(xy) / (1 - xy)`. -/
theorem integral_inv_beukers_denom {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z in Set.Ioo 0 1, 1 / (1 - (1 - x * y) * z)) = -Real.log (x * y) / (1 - x * y) := by
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
  have hpos : ∀ z ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - (1 - x * y) * z := fun z hz => by
    rw [Set.uIcc_of_le zero_le_one] at hz
    nlinarith [hz.1, hz.2]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => -Real.log (1 - (1 - x * y) * z) / (1 - x * y))]
  · simp only [mul_zero, sub_zero, Real.log_one, neg_zero, zero_div, mul_one,
      sub_sub_cancel]
  · intro z hz
    have h := ((hasDerivAt_id z).const_mul (1 - x * y)).const_sub 1 |>.log (hpos z hz).ne'
    have h2 : HasDerivAt (fun z => -Real.log (1 - (1 - x * y) * z) / (1 - x * y))
        (-(-((1 - x * y) * 1) / (1 - (1 - x * y) * z)) / (1 - x * y)) z :=
      (h.neg).div_const _
    convert h2 using 1
    have := (hpos z hz).ne'
    have : 1 - x * y ≠ 0 := by linarith
    field_simp
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun z hz => (hpos z hz).ne'

/-- The Beukers triple integrand is integrable in the innermost variable. -/
theorem integrableOn_beukers_triple_inner (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z => (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) (Set.Ioo 0 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
  exact (by fun_prop : Continuous fun z : ℝ => (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n)
    |>.continuousOn.div ((continuous_const.sub (continuous_const.mul continuous_id)).pow
      (n + 1)).continuousOn fun z hz => pow_ne_zero _ (beukers_denom_pos hx hy hz).ne'

/-- The reciprocal Beukers denominator is integrable in the innermost variable. -/
theorem integrableOn_inv_beukers_denom {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z => 1 / (1 - (1 - x * y) * z)) (Set.Ioo 0 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
  exact continuousOn_const.div (continuous_const.sub
    (continuous_const.mul continuous_id)).continuousOn fun z hz => (beukers_denom_pos hx hy hz).ne'

/-- Pointwise bounds of the Beukers triple integrand: it is positive, at most
`b^n / (1 - (1 - xy) z)` for `b = (√2 - 1)^4`, and at most `(1/40)^n / (1 - (1 - xy) z)` when
`x ≤ 1/10`. -/
theorem beukers_triple_integrand_bounds (n : ℕ) {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ∧
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
      ((Real.sqrt 2 - 1) ^ 4) ^ n * (1 / (1 - (1 - x * y) * z)) ∧
    (x ≤ 1 / 10 →
      (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
        (1 / 40 : ℝ) ^ n * (1 / (1 - (1 - x * y) * z))) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  have hD := beukers_denom_pos ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ⟨hz0.le, hz1.le⟩
  set D := 1 - (1 - x * y) * z
  set N := x * (1 - x) * y * (1 - y) * z * (1 - z)
  have hN : 0 < N := by
    have := sub_pos.mpr hx1; have := sub_pos.mpr hy1; have := sub_pos.mpr hz1
    positivity
  have hsplit : N ^ n / D ^ (n + 1) = (N / D) ^ n * (1 / D) := by
    rw [div_pow, pow_succ]; field_simp
  have hq0 : 0 ≤ N / D := (div_pos hN hD).le
  refine ⟨by positivity, ?_, fun hx10 => ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 (beukers_quotient_le
      ⟨hx0.le, hx1.le⟩ ⟨hy0.le, hy1.le⟩ ⟨hz0.le, hz1.le⟩) n) (by positivity)
  · rw [hsplit]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 ?_ n) (by positivity)
    have hD1 : 1 - z ≤ D := by simp only [D]; nlinarith [mul_pos hx0 hy0]
    rw [div_le_iff₀ hD]
    have hy4 : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hx4 : x * (1 - x) ≤ 1 / 10 := by nlinarith
    calc N = x * (1 - x) * (y * (1 - y)) * z * (1 - z) := by simp only [N]; ring
      _ ≤ (1 / 10) * (1 / 4) * z * (1 - z) := by
          have := mul_pos hx0 (sub_pos.mpr hx1)
          have := mul_pos hy0 (sub_pos.mpr hy1)
          gcongr
      _ ≤ 1 / 40 * D := by nlinarith

/-- Middle-level bounds of the Beukers triple integral. -/
theorem beukers_triple_middle_bounds (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) ∧
    (∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) ≤
      ((Real.sqrt 2 - 1) ^ 4) ^ n * (-Real.log (x * y) / (1 - x * y)) ∧
    (x ≤ 1 / 10 → (∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) ≤
        (1 / 40 : ℝ) ^ n * (-Real.log (x * y) / (1 - x * y))) := by
  have hi := integrableOn_beukers_triple_inner n hx hy
  have hd := integrableOn_inv_beukers_denom hx hy
  refine ⟨setIntegral_Ioo_zero_one_pos hi fun z hz =>
    (beukers_triple_integrand_bounds n hx hy hz).1, ?_, fun hx10 => ?_⟩
  · rw [← integral_inv_beukers_denom hx hy, ← integral_const_mul]
    exact setIntegral_mono_on hi (hd.const_mul _) measurableSet_Ioo fun z hz =>
      (beukers_triple_integrand_bounds n hx hy hz).2.1
  · rw [← integral_inv_beukers_denom hx hy, ← integral_const_mul]
    exact setIntegral_mono_on hi (hd.const_mul _) measurableSet_Ioo fun z hz =>
      (beukers_triple_integrand_bounds n hx hy hz).2.2 hx10

/-- The Beukers kernel integral in `y` is positive. -/
theorem integral_beukers_kernel_y_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) := by
  have h := integrableOn_beukers_kernel_inner 0 0 hx
  simp only [pow_zero, mul_one] at h
  refine setIntegral_Ioo_zero_one_pos h fun y hy => ?_
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2, hy.1]
  exact div_pos (neg_pos.mpr (Real.log_neg hxy hxy1)) (by linarith)

/-- `(√2 - 1)^4` exceeds `1/40`. -/
theorem one_div_forty_lt_sqrt_two_sub_one_pow_four : (1 / 40 : ℝ) < (Real.sqrt 2 - 1) ^ 4 := by
  have hs : Real.sqrt 2 < 1.4145 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Bounds of the inner double integral of the Beukers triple integrand at fixed `x`: it is
integrable in `y`, positive, at most `(√2 - 1)^(4n)` times the kernel integral in `y`, and at most
`(1/40)^n` times it when `x ≤ 1/10`. -/
theorem beukers_triple_outer_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y => ∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) (Set.Ioo 0 1) ∧
    0 < (∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) ∧
    (∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1)) ≤
      ((Real.sqrt 2 - 1) ^ 4) ^ n * ∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) ∧
    (x ≤ 1 / 10 → (∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1,
      (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)) ≤
        (1 / 40 : ℝ) ^ n * ∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y)) := by
  have hk := integrableOn_beukers_kernel_inner 0 0 hx
  simp only [pow_zero, mul_one] at hk
  have hmeas : StronglyMeasurable (fun q : ℝ × ℝ => ∫ z in Set.Ioo 0 1,
      (q.1 * (1 - q.1) * q.2 * (1 - q.2) * z * (1 - z)) ^ n /
        (1 - (1 - q.1 * q.2) * z) ^ (n + 1)) :=
    (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)).stronglyMeasurable.integral_prod_right'
  have hmid : IntegrableOn (fun y => ∫ z in Set.Ioo 0 1,
      (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1))
      (Set.Ioo 0 1) := by
    refine (hk.const_mul (((Real.sqrt 2 - 1) ^ 4) ^ n)).mono'
      (hmeas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy => ?_))
    have hb := beukers_triple_middle_bounds n hx hy
    rw [Real.norm_of_nonneg hb.1.le]
    exact hb.2.1
  refine ⟨hmid, setIntegral_Ioo_zero_one_pos hmid fun y hy =>
    (beukers_triple_middle_bounds n hx hy).1, ?_, fun hx10 => ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hmid (hk.const_mul _) measurableSet_Ioo fun y hy =>
      (beukers_triple_middle_bounds n hx hy).2.1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hmid (hk.const_mul _) measurableSet_Ioo fun y hy =>
      (beukers_triple_middle_bounds n hx hy).2.2 hx10

/-- The Beukers triple integral is positive and below `2 (√2 - 1)^(4n) ζ(3)` for `n > 0`. -/
theorem beukers_triple_bounds {n : ℕ} (hn : 0 < n) :
    0 < (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1, ∫ z : ℝ in Set.Ioo 0 1,
        (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
          (1 - (1 - x * y) * z) ^ (n + 1)) ∧
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1, ∫ z : ℝ in Set.Ioo 0 1,
        (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
          (1 - (1 - x * y) * z) ^ (n + 1)) <
      2 * (Real.sqrt 2 - 1) ^ (4 * n) * (riemannZeta 3).re := by
  set c : ℝ := ((Real.sqrt 2 - 1) ^ 4) ^ n
  set F : ℝ → ℝ := fun x => ∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1,
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)
  set Kin : ℝ → ℝ := fun x => ∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y)
  have hFm : StronglyMeasurable F :=
    (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)).stronglyMeasurable.integral_prod_right'
      |>.integral_prod_right'
  have hKin_int : IntegrableOn Kin (Set.Ioo 0 1) := by
    simpa only [pow_zero, mul_one] using integrableOn_beukers_kernel_outer 0 0
  have hB (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) := beukers_triple_outer_bounds n hx
  have hout : IntegrableOn F (Set.Ioo 0 1) := by
    refine (hKin_int.const_mul c).mono' hFm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg (hB x hx).2.1.le]
    exact (hB x hx).2.2.1
  refine ⟨setIntegral_Ioo_zero_one_pos hout fun x hx => (hB x hx).2.1, ?_⟩
  have hKtot : (∫ x in Set.Ioo 0 1, Kin x) = 2 * (riemannZeta 3).re := by
    have := integral_beukers_kernel_diagonal 0
    simp only [pow_zero, mul_one] at this
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, sub_zero] at this
    exact this
  have hc : (1 / 40 : ℝ) ^ n < c :=
    pow_lt_pow_left₀ one_div_forty_lt_sqrt_two_sub_one_pow_four (by norm_num) hn.ne'
  have hdiff : 0 < ∫ x in Set.Ioo 0 1, (c * Kin x - F x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun x hx => sub_nonneg.mpr (hB x hx).2.2.1))
      ((hKin_int.const_mul c).sub hout)]
    have hsub : Set.Ioc (0 : ℝ) (1 / 10) ⊆
        Function.support (fun x => c * Kin x - F x) ∩ Set.Ioo 0 1 := by
      intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have h2 : (1 / 40 : ℝ) ^ n * Kin x < c * Kin x :=
        mul_lt_mul_of_pos_right hc (integral_beukers_kernel_y_pos hx')
      exact ⟨(sub_pos.mpr (((hB x hx').2.2.2 hx.2).trans_lt h2)).ne', hx'⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub (hKin_int.const_mul c) hout, integral_const_mul, hKtot, sub_pos] at hdiff
  calc _ < c * (2 * (riemannZeta 3).re) := hdiff
    _ = 2 * (Real.sqrt 2 - 1) ^ (4 * n) * (riemannZeta 3).re := by
      simp only [c]; rw [pow_mul]; ring

/-- Almost every point of the product of two unit intervals lies in the open unit square. -/
theorem ae_mem_Ioo_prod_Ioo : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
    (volume.restrict (Set.Ioo (0 : ℝ) 1))), p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  exact Filter.Eventually.of_forall fun p hp => hp

/-- The shifted Legendre polynomial `y ↦ P_n(1 - 2y)` is continuous on the real line. -/
theorem continuous_legendrePolynomialP_one_sub_two_mul (n : ℕ) :
    Continuous fun y : ℝ => (legendrePolynomialP n (1 - 2 * (y : ℂ))).re := by
  have hPe : (fun y : ℝ => (legendrePolynomialP n (1 - 2 * (y : ℂ))).re) =
      fun y => ∑ j ∈ range (n + 1),
        (((-1 : ℤ) ^ j * (n.choose j * (n + j).choose j : ℕ) : ℤ) : ℝ) * y ^ j := by
    funext y
    rw [legendrePolynomialP_one_sub_two_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hPe]
  fun_prop

/-- The reciprocal Beukers denominator is integrable on the unit square in `(y, z)`. -/
theorem integrable_inv_beukers_denom_prod {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => 1 / (1 - (1 - x * p.1) * p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => 1 / (1 - (1 - x * p.1) * p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => 1 / (1 - (1 - x * p.1) * p.2)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hk := integrableOn_beukers_kernel_inner 0 0 hx
  simp only [pow_zero, mul_one] at hk
  refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
    fun y hy => integrableOn_inv_beukers_denom hx hy), ?_⟩
  refine hk.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only
  rw [← integral_inv_beukers_denom hx hy]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (beukers_denom_pos hx hy
    (Set.Ioo_subset_Icc_self hz)).le)]

/-- Pointwise bound used for Fubini in the Beukers integral. -/
theorem beukers_ibp_integrand_le (n : ℕ) {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ∧
    (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
      1 / (1 - (1 - x * y) * z) := by
  have hD := beukers_denom_pos hx hy (Set.Ioo_subset_Icc_self hz)
  have h0 : 0 ≤ y * (1 - y) * (x * z) :=
    (mul_pos (mul_pos hy.1 (sub_pos.mpr hy.2)) (mul_pos hx.1 hz.1)).le
  have h1 : y * (1 - y) * (x * z) ≤ 1 - (1 - x * y) * z := by
    nlinarith [mul_pos (mul_pos hx.1 hy.1) hz.1, hz.2, hy.1, mul_pos hx.1 hz.1]
  rw [← mul_pow]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hD, one_mul, pow_succ, mul_comm _ (1 - (1 - x * y) * z),
    mul_comm _ (1 - (1 - x * y) * z)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) hD.le

/-- The Beukers kernel against `P_n(1 - 2y)` after integration by parts in `y` and Beukers's
substitution. -/
theorem integral_beukers_kernel_mul_legendre (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) *
      (legendrePolynomialP n (1 - 2 * y)).re) =
      ∫ y in Set.Ioo 0 1, (1 - y) ^ n *
        ∫ w in Set.Ioo 0 1, (1 - w) ^ n / (1 - (1 - x * y) * w) := by
  set P : ℝ → ℝ := fun y => (legendrePolynomialP n (1 - 2 * (y : ℂ))).re
  have hPc : Continuous P := continuous_legendrePolynomialP_one_sub_two_mul n
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hPc.continuousOn
  have hsq := ae_mem_Ioo_prod_Ioo
  have hI := integrable_inv_beukers_denom_prod hx
  have hint1 : Integrable (Function.uncurry fun y z => P y / (1 - (1 - x * y) * z))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine (hI.const_mul C).mono' ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      P p.1 / (1 - (1 - x * p.1) * p.2)).aestronglyMeasurable) (hsq.mono fun p hp => ?_)
    have hD := beukers_denom_pos hx hp.1 (Set.Ioo_subset_Icc_self hp.2)
    simp only [Function.uncurry, norm_div, Real.norm_of_nonneg hD.le]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hC p.1 (Set.Ioo_subset_Icc_self hp.1)) hD.le
  have hint2 : Integrable (Function.uncurry fun y z =>
      (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine hI.mono' ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      (p.1 * (1 - p.1)) ^ n * (x * p.2) ^ n /
        (1 - (1 - x * p.1) * p.2) ^ (n + 1)).aestronglyMeasurable) (hsq.mono fun p hp => ?_)
    have hb := beukers_ibp_integrand_le n hx hp.1 hp.2
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  calc (∫ y : ℝ in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * P y)
      = ∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1, P y / (1 - (1 - x * y) * z) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        rw [← integral_inv_beukers_denom hx hy, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
        ring
    _ = ∫ z in Set.Ioo 0 1, ∫ y in Set.Ioo 0 1, P y / (1 - (1 - x * y) * z) :=
        integral_integral_swap hint1
    _ = ∫ z in Set.Ioo 0 1, ∫ y in Set.Ioo 0 1,
          (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) :=
        setIntegral_congr_fun measurableSet_Ioo fun z hz =>
          integral_legendre_div_beukers_denom n hz.1.le hz.2 hx.1.le
    _ = ∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1,
          (y * (1 - y)) ^ n * (x * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) :=
        (integral_integral_swap hint2).symm
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        rw [← integral_beukers_substitution n hx hy, ← integral_const_mul,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
        rw [mul_pow]
        ring


/-- The reciprocal Beukers denominator is integrable on the unit cube in `(x, (y, z))`. -/
theorem integrable_inv_beukers_denom_cube :
    Integrable (fun p : ℝ × (ℝ × ℝ) => 1 / (1 - (1 - p.1 * p.2.1) * p.2.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1)))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => 1 / (1 - (1 - p.1 * p.2.1) * p.2.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :=
    (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) =>
      1 / (1 - (1 - p.1 * p.2.1) * p.2.2)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hk := integrableOn_beukers_kernel_outer 0 0
  simp only [pow_zero, mul_one] at hk
  refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
    fun x hx => integrable_inv_beukers_denom_prod hx), ?_⟩
  refine hk.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only
  rw [integral_prod _ (integrable_inv_beukers_denom_prod hx).norm]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [← integral_inv_beukers_denom hx hy]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (beukers_denom_pos hx hy
    (Set.Ioo_subset_Icc_self hz)).le)]


/-- Domination of the integrand after the first integration by parts. -/
theorem norm_beukers_ibp_integrand_le (n : ℕ) {C : ℝ} {p : ℝ → ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p x‖ ≤ C) {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ‖p x * ((1 - y) ^ n * (1 - z) ^ n / (1 - (1 - x * y) * z))‖ ≤
      C * (1 / (1 - (1 - x * y) * z)) := by
  have hD := beukers_denom_pos hx hy (Set.Ioo_subset_Icc_self hz)
  have hy0 : 0 ≤ (1 - y) ^ n := pow_nonneg (by linarith [hy.2]) _
  have h1 : (1 - y) ^ n * (1 - z) ^ n ≤ 1 := by
    calc (1 - y) ^ n * (1 - z) ^ n ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1]))
            (pow_le_one₀ (by linarith [hz.2]) (by linarith [hz.1]))
            (pow_nonneg (by linarith [hz.2]) _) zero_le_one
      _ = 1 := one_mul 1
  have h0 : 0 ≤ (1 - y) ^ n * (1 - z) ^ n := mul_nonneg hy0 (pow_nonneg (by linarith [hz.2]) _)
  have hCx := hC x (Set.Ioo_subset_Icc_self hx)
  rw [norm_mul, norm_div, Real.norm_of_nonneg hD.le, Real.norm_of_nonneg h0]
  exact mul_le_mul hCx (div_le_div_of_nonneg_right h1 hD.le) (by positivity)
    ((norm_nonneg _).trans hCx)

/-- The second integration by parts, in `x`, at fixed `y` and `z` in the unit interval. -/
theorem integral_beukers_ibp_x (n : ℕ) {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x : ℝ in Set.Ioo 0 1, (legendrePolynomialP n (1 - 2 * x)).re *
      ((1 - y) ^ n * (1 - z) ^ n / (1 - (1 - x * y) * z))) =
      ∫ x : ℝ in Set.Ioo 0 1, (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
        (1 - (1 - x * y) * z) ^ (n + 1) := by
  have h := integral_legendre_div_beukers_denom n hz.1.le hz.2 hy.1.le
  calc (∫ x : ℝ in Set.Ioo 0 1, (legendrePolynomialP n (1 - 2 * x)).re *
        ((1 - y) ^ n * (1 - z) ^ n / (1 - (1 - x * y) * z)))
      = (1 - y) ^ n * (1 - z) ^ n * ∫ x : ℝ in Set.Ioo 0 1,
          (legendrePolynomialP n (1 - 2 * x)).re / (1 - (1 - y * x) * z) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        ring
    _ = _ := by
        rw [h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        simp only [mul_pow]
        ring

/-- Exchanging the two inner integrals of the Beukers triple integral, with the symmetry
`x ↔ y` of the integrand. -/
theorem integral_beukers_triple_inner_swap (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ b in Set.Ioo 0 1, ∫ c in Set.Ioo 0 1, (c * (1 - c) * a * (1 - a) * b * (1 - b)) ^ n /
      (1 - (1 - c * a) * b) ^ (n + 1)) =
      ∫ c in Set.Ioo 0 1, ∫ b in Set.Ioo 0 1, (a * (1 - a) * c * (1 - c) * b * (1 - b)) ^ n /
        (1 - (1 - a * c) * b) ^ (n + 1) := by
  have hQ : Integrable (Function.uncurry fun c b => (a * (1 - a) * c * (1 - c) * b * (1 - b)) ^ n /
      (1 - (1 - a * c) * b) ^ (n + 1)) ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine ((integrable_inv_beukers_denom_prod ha).const_mul
      (((Real.sqrt 2 - 1) ^ 4) ^ n)).mono'
      ((by fun_prop : Measurable fun p : ℝ × ℝ => (a * (1 - a) * p.1 * (1 - p.1) * p.2 *
        (1 - p.2)) ^ n / (1 - (1 - a * p.1) * p.2) ^ (n + 1)).aestronglyMeasurable)
      (ae_mem_Ioo_prod_Ioo.mono fun p hp => ?_)
    have hb := beukers_triple_integrand_bounds n ha hp.1 hp.2
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg hb.1.le]
    exact hb.2.1
  rw [integral_integral_swap hQ]
  refine setIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun c _ => ?_
  ring_nf

/-- Integration by parts turns the shifted Legendre double integral into a positive
triple integral. Andrews–Askey–Roy, *Special Functions*, Lemmas 7.7.4–7.7.5. -/
theorem integral_beukers_eq_triple (n : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) *
        (legendrePolynomialP n (1 - 2 * x)).re *
        (legendrePolynomialP n (1 - 2 * y)).re) =
      ∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1, ∫ z : ℝ in Set.Ioo 0 1,
        (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
          (1 - (1 - x * y) * z) ^ (n + 1) := by
  set P : ℝ → ℝ := fun y => (legendrePolynomialP n (1 - 2 * (y : ℂ))).re
  have hPc : Continuous P := continuous_legendrePolynomialP_one_sub_two_mul n
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hPc.continuousOn
  set F : ℝ → ℝ × ℝ → ℝ := fun x q =>
    P x * ((1 - q.1) ^ n * (1 - q.2) ^ n / (1 - (1 - x * q.1) * q.2))
  have hcube : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))),
      p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.prod_restrict, Measure.prod_restrict,
      ae_restrict_iff' (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))]
    exact Filter.Eventually.of_forall fun p hp => hp
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :=
    (integrable_inv_beukers_denom_cube.const_mul C).mono'
      ((by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) => F p.1 p.2).aestronglyMeasurable)
      (hcube.mono fun p hp => norm_beukers_ibp_integrand_le n hC hp.1 hp.2.1 hp.2.2)
  have hFx (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : Integrable (F x)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    ((integrable_inv_beukers_denom_prod hx).const_mul C).mono'
      ((by fun_prop : Measurable fun q : ℝ × ℝ => F x q).aestronglyMeasurable)
      (ae_mem_Ioo_prod_Ioo.mono fun q hq => norm_beukers_ibp_integrand_le n hC hx hq.1 hq.2)
  calc (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
        -Real.log (x * y) / (1 - x * y) * P x * P y)
      = ∫ x in Set.Ioo 0 1, ∫ q, F x q ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        rw [integral_prod _ (hFx x hx)]
        calc (∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * P x * P y)
            = P x * ∫ y in Set.Ioo 0 1, -Real.log (x * y) / (1 - x * y) * P y := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
              ring
          _ = _ := by
              rw [integral_beukers_kernel_mul_legendre n hx, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
              rw [← integral_const_mul, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
              simp only [F]
              ring
    _ = ∫ q, (∫ x in Set.Ioo 0 1, F x q) ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) 1))) := integral_integral_swap hFint
    _ = ∫ y in Set.Ioo 0 1, ∫ z in Set.Ioo 0 1, ∫ x in Set.Ioo 0 1, F x (y, z) :=
        integral_prod (fun q : ℝ × ℝ => ∫ x in Set.Ioo 0 1, F x q) hFint.integral_prod_right
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        rw [← integral_beukers_triple_inner_swap n hy]
        refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        exact integral_beukers_ibp_x n hy hz

/-- Beukers's integrals are nonzero integer linear forms divided by `lcm(1,...,n)^3`,
with a geometric bound. Andrews–Askey–Roy, *Special Functions*, Lemmas 7.7.4–7.7.5. -/
theorem exists_integer_linear_form_beukers {n : ℕ} (hn : 0 < n) :
    ∃ A B : ℤ,
      (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
        -Real.log (x * y) / (1 - x * y) *
          (legendrePolynomialP n (1 - 2 * x)).re *
          (legendrePolynomialP n (1 - 2 * y)).re) =
        ((A : ℝ) + B * (riemannZeta 3).re) / (Nat.lcmUpto n : ℝ) ^ 3 ∧
      0 < |(A : ℝ) + B * (riemannZeta 3).re| ∧
      |(A : ℝ) + B * (riemannZeta 3).re| / (Nat.lcmUpto n : ℝ) ^ 3 <
        2 * (Real.sqrt 2 - 1) ^ (4 * n) * (riemannZeta 3).re := by
  set a : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (n.choose j * (n + j).choose j : ℕ)
  have hP (x : ℝ) : (legendrePolynomialP n (1 - 2 * x)).re =
      ∑ j ∈ range (n + 1), (a j : ℝ) * x ^ j := by
    rw [legendrePolynomialP_one_sub_two_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (((a j : ℤ) : ℂ) * (x : ℂ) ^ j) = (((a j : ℝ) * x ^ j : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hI := integral_beukers_eq_triple n
  simp_rw [hP] at hI ⊢
  rw [integral_beukers_bilinear] at hI ⊢
  set T := ∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1, ∫ z : ℝ in Set.Ioo 0 1,
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)
  refine ⟨∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), a r * a s * beukersIntCoeff n r s,
    ∑ r ∈ range (n + 1), a r * a r * 2 * (Nat.lcmUpto n : ℤ) ^ 3, ?_⟩
  have hd : (0 : ℝ) < (Nat.lcmUpto n : ℝ) ^ 3 := by
    have := Nat.lcmUpto_pos n
    positivity
  have hkey : (Nat.lcmUpto n : ℝ) ^ 3 * T = ((∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      a r * a s * beukersIntCoeff n r s : ℤ) : ℝ) +
      ((∑ r ∈ range (n + 1), a r * a r * 2 * (Nat.lcmUpto n : ℤ) ^ 3 : ℤ) : ℝ) *
        (riemannZeta 3).re := by
    rw [← hI, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mul_sum]
    have hite : ∀ s ∈ range (n + 1), (Nat.lcmUpto n : ℝ) ^ 3 * ((a r : ℝ) * a s *
        ∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
          -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
        (a r : ℝ) * a s * beukersIntCoeff n r s +
          if r = s then (a r : ℝ) * a r * 2 * (Nat.lcmUpto n : ℝ) ^ 3 * (riemannZeta 3).re
          else 0 := by
      intro s hs
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h := lcmUpto_pow_three_mul_integral_beukers_kernel hrn hsn
      split_ifs at h ⊢ with hrs
      · subst hrs
        linear_combination ((a r : ℝ) * a r) * h
      · linear_combination ((a r : ℝ) * a s) * h
    rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [hr, ↓reduceIte]
  have hT : 0 < T ∧ T < 2 * (Real.sqrt 2 - 1) ^ (4 * n) * (riemannZeta 3).re :=
    beukers_triple_bounds hn
  have hpos : 0 < (Nat.lcmUpto n : ℝ) ^ 3 * T := mul_pos hd hT.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hI, eq_div_iff hd.ne', mul_comm, hkey]
  · rw [← hkey, abs_of_pos hpos]
    exact hpos
  · rw [← hkey, abs_of_pos hpos, mul_div_cancel_left₀ _ hd.ne']
    exact hT.2

/-- The real part of `ζ(3)` is at most `ζ(2) = π² / 6`. -/
theorem riemannZeta_three_re_le_pi_sq_div_six : (riemannZeta 3).re ≤ π ^ 2 / 6 := by
  rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_re]
  refine (Real.summable_one_div_nat_pow.mpr (by norm_num)).tsum_le_of_sum_le fun s => ?_
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_le_hasSum s (fun _ _ => by positivity)
    hasSum_zeta_two)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))

/-- The geometric constant `27 (√2 - 1)^4` of Beukers's estimate is at most `4 / 5`. -/
theorem sqrt_two_sub_one_pow_four_mul_le : (Real.sqrt 2 - 1) ^ 4 * 27 ≤ 4 / 5 := by
  have hs : Real.sqrt 2 ≤ 1.41422 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have h4 : (Real.sqrt 2 - 1) ^ 4 ≤ (0.41422 : ℝ) ^ 4 :=
    pow_le_pow_left₀ h0 (by linarith) 4
  norm_num at h4 ⊢
  linarith

/-- Arbitrarily small nonzero integer linear forms with an explicit geometric bound.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.7.1. -/
theorem exists_integer_linear_form_zeta_three_geometric (n : ℕ) :
    ∃ A B : ℤ, 0 < |(A : ℝ) + B * (riemannZeta 3).re| ∧
      |(A : ℝ) + B * (riemannZeta 3).re| ≤ 3 * (9 / 10 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp Nat.eventually_lcmUpto_lt_three_pow
  set m := max N (n + 1)
  obtain ⟨A, B, -, hpos, hlt⟩ :=
    exists_integer_linear_form_beukers (n := m) (by omega)
  refine ⟨A, B, hpos, ?_⟩
  set L := |(A : ℝ) + B * (riemannZeta 3).re|
  set ζ := (riemannZeta 3).re
  set c := (Real.sqrt 2 - 1) ^ 4
  have hl0 : 0 < (Nat.lcmUpto m : ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
  have hl : (Nat.lcmUpto m : ℝ) ^ 3 < 27 ^ m := by
    calc (Nat.lcmUpto m : ℝ) ^ 3 < ((3 : ℝ) ^ m) ^ 3 :=
          pow_lt_pow_left₀ (hN m (le_max_left _ _)) hl0.le (by norm_num)
      _ = 27 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcm : (Real.sqrt 2 - 1) ^ (4 * m) = c ^ m := pow_mul _ _ _
  have hlt' := (div_lt_iff₀ (pow_pos hl0 3)).mp hlt
  rw [hcm] at hlt'
  have hζ0 : 0 < ζ := by
    have h := hpos.trans hlt'
    have : 0 < 2 * c ^ m * ζ := pos_of_mul_pos_left h (by positivity)
    exact pos_of_mul_pos_right this (by positivity)
  have hζ : ζ ≤ 1.66 := by
    have := riemannZeta_three_re_le_pi_sq_div_six
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcm' : (c * 27) ^ m ≤ 4 / 5 * (9 / 10 : ℝ) ^ n := by
    calc (c * 27) ^ m ≤ (4 / 5 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) sqrt_two_sub_one_pow_four_mul_le m
      _ ≤ (4 / 5 : ℝ) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (le_max_right _ _)
      _ ≤ 4 / 5 * (9 / 10 : ℝ) ^ n := by
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
            (by norm_num)
  refine le_of_lt ?_
  calc L < 2 * c ^ m * ζ * (Nat.lcmUpto m : ℝ) ^ 3 := hlt'
    _ ≤ 2 * c ^ m * ζ * 27 ^ m := by gcongr
    _ = 2 * ζ * (c * 27) ^ m := by rw [mul_pow]; ring
    _ ≤ 2 * 1.66 * (4 / 5 * (9 / 10 : ℝ) ^ n) := by gcongr
    _ ≤ 3 * (9 / 10 : ℝ) ^ n := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) n]

/-- Apéry's theorem: `ζ(3)` is irrational (AAR §7.7). -/
theorem irrational_riemannZeta_three : Irrational (riemannZeta 3).re :=
  irrational_of_forall_exists_integer_linear_form exists_integer_linear_form_zeta_three_geometric

end DLMF.OrthogonalPolynomials
