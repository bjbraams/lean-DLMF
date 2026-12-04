/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import DLMFMathlib.NumberTheory.LcmGrowth
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Beukers integrals and integer linear forms in zeta of three

The supporting lemmas of Andrews, Askey and Roy, *Special Functions*, §7.7.
The final irrationality statement is already `irrational_riemannZeta_three`.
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
  sorry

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
  sorry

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

end DLMF.OrthogonalPolynomials
