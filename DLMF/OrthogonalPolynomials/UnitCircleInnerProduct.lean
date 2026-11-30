/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.QSeries.Pochhammer
public import DLMF.OrthogonalPolynomials.Basic.UnitCircle
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.OrthogonalPolynomials.SzegoAskeyOrthogonality
import DLMF.QSeries.Saalschutz
import DLMF.QSeries.RamanujanPsi
import DLMF.QHypergeometric.Ramanujan
import Mathlib.Analysis.Fourier.AddCircle
import DLMF.QHypergeometric.Convergence
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The inner product on the unit circle

The inner product of polynomials for a measure on the unit circle (DLMF §18.33), its algebra,
the algebra of reversed polynomials, and the Szegő recursion in terms of `φ_{n+1}(0)`.

## Main definitions

* `IsUnitCircleOP.innerProduct`: the `L²(μ)` inner product of two polynomials.

## Main results

* `IsUnitCircleOP.innerProduct_p_eq_zero`, `IsUnitCircleOP.innerProduct_self_ne_zero`:
  orthogonality to lower degrees and nonzero squared norms.
* `reflectedPolynomial_eval_of_norm_eq_one`: `f*(z) = zⁿ conj(f(z))` on the unit circle.
* `IsUnitCircleOP.szego`: `φ_{n+1} = z φ_n + φ_{n+1}(0) φ_n*`.
-/

public section

open Complex Polynomial MeasureTheory Filter Finset DLMF.QSeries
open scoped Real Nat Topology
open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

namespace IsUnitCircleOP

variable {μ : Measure ℂ} {p : ℕ → ℂ[X]}

/-- The `L²(μ)` inner product of two polynomials. -/
@[expose]
def innerProduct (μ : Measure ℂ) (f g : ℂ[X]) : ℂ := ∫ z, f.eval z * star (g.eval z) ∂μ

/-- `innerProduct` unfolds to its defining formula. -/
theorem innerProduct_def (μ : Measure ℂ) (f g : ℂ[X]) :
    innerProduct μ f g = ∫ z, f.eval z * star (g.eval z) ∂μ := rfl

/-- For a measure on the unit circle, `f(z) conj(g(z))` is integrable for polynomials `f, g`. -/
theorem integrable_eval_mul (h : IsUnitCircleOP μ p) (f g : ℂ[X]) :
    Integrable (fun z => f.eval z * star (g.eval z)) μ := by
  have := h.1
  have hc : Continuous fun z => f.eval z * star (g.eval z) :=
    (f.continuous.mul (continuous_star.comp g.continuous))
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [h.2.1] with z hz
  exact hC z (by simpa using hz)

/-- The inner product `innerProduct μ` is additive in its first argument. -/
theorem innerProduct_add_left (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    innerProduct μ (f + g) k = innerProduct μ f k + innerProduct μ g k := by
  unfold innerProduct
  rw [← integral_add (integrable_eval_mul h f k) (integrable_eval_mul h g k)]
  congr 1; funext z; simp [eval_add]; ring

/-- The inner product `innerProduct μ` respects subtraction in its first argument. -/
theorem innerProduct_sub_left (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    innerProduct μ (f - g) k = innerProduct μ f k - innerProduct μ g k := by
  unfold innerProduct
  rw [← integral_sub (integrable_eval_mul h f k) (integrable_eval_mul h g k)]
  congr 1; funext z; simp [eval_sub]; ring

/-- `⟨c f, k⟩ = c ⟨f, k⟩`. -/
theorem innerProduct_C_mul_left (f k : ℂ[X]) (c : ℂ) : innerProduct μ (C c * f) k = c *
    innerProduct μ f k := by
  unfold innerProduct
  rw [← integral_const_mul]
  congr 1; funext z; simp; ring

/-- `⟨f, c k⟩ = conj(c) ⟨f, k⟩`. -/
theorem innerProduct_C_mul_right (f k : ℂ[X]) (c : ℂ) : innerProduct μ f (C c * k) = star c *
    innerProduct μ f k := by
  unfold innerProduct
  rw [← integral_const_mul]
  congr 1; funext z; simp; ring

/-- The inner product `innerProduct μ` is additive in its second argument. -/
theorem innerProduct_add_right (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    innerProduct μ f (g + k) = innerProduct μ f g + innerProduct μ f k := by
  unfold innerProduct
  rw [← integral_add (integrable_eval_mul h f g) (integrable_eval_mul h f k)]
  congr 1; funext z; simp [eval_add]; ring

/-- The inner product `innerProduct μ` commutes with finite sums in its second argument. -/
theorem innerProduct_sum_right (h : IsUnitCircleOP μ p) (f : ℂ[X]) {ι : Type*} (s : Finset ι)
    (g : ι → ℂ[X]) : innerProduct μ f (∑ i ∈ s, g i) = ∑ i ∈ s, innerProduct μ f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProduct]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProduct_add_right h, ih]

/-- Hermitian symmetry: `⟨g, f⟩ = conj ⟨f, g⟩`. -/
theorem innerProduct_swap (f g : ℂ[X]) : innerProduct μ g f = star (innerProduct μ f g) := by
  unfold innerProduct
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  congr 1; funext z; simp [mul_comm]

/-- Multiplication by `z` is an isometry on the unit circle: `⟨z f, z g⟩ = ⟨f, g⟩`. -/
theorem innerProduct_X_mul (h : IsUnitCircleOP μ p) (f g : ℂ[X]) : innerProduct μ (X * f) (X * g) =
    innerProduct μ f g := by
  unfold innerProduct
  refine integral_congr_ae ?_
  filter_upwards [h.2.1] with z hz
  simp only [eval_mul, eval_X, star_mul']
  have : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  linear_combination (f.eval z * star (g.eval z)) * this

/-- `⟨f, 0⟩ = 0`. -/
theorem innerProduct_zero_right (f : ℂ[X]) : innerProduct μ f 0 = 0 := by simp [innerProduct]

/-- `⟨0, f⟩ = 0`. -/
theorem innerProduct_zero_left (f : ℂ[X]) : innerProduct μ 0 f = 0 := by simp [innerProduct]

/-- Peeling off the leading term against the monic `p d`. -/
theorem exists_decomp (h : IsUnitCircleOP μ p) (q : ℂ[X]) :
    ∃ t : ℂ[X], q = C q.leadingCoeff * p q.natDegree + t ∧
      (t = 0 ∨ t.natDegree < q.natDegree) := by
  set d := q.natDegree with hd
  have hm := (h.2.2.1 d).1
  have hdeg := (h.2.2.1 d).2
  refine ⟨q - C q.leadingCoeff * p d, by ring, ?_⟩
  by_cases ht : q - C q.leadingCoeff * p d = 0
  · exact Or.inl ht
  right
  by_cases hq : q = 0
  · simp [hq] at ht
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · exfalso; apply ht
    have hp0 : p d = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by rw [hdeg, h0])
    rw [hp0, mul_one, Polynomial.eq_C_of_natDegree_eq_zero (show q.natDegree = 0 from h0),
      leadingCoeff_C, sub_self]
  · have hlt : (q - C q.leadingCoeff * p d).degree < q.degree := by
      apply Polynomial.degree_sub_lt_left
      · rw [degree_C_mul (leadingCoeff_ne_zero.mpr hq), degree_eq_natDegree hm.ne_zero, hdeg,
          degree_eq_natDegree hq]
      · exact hq
      · rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq)),
          hm.leadingCoeff, mul_one]
    exact natDegree_lt_natDegree ht hlt

/-- `p m` is orthogonal to every polynomial of lower degree. -/
theorem innerProduct_p_eq_zero (h : IsUnitCircleOP μ p) (m : ℕ) :
    ∀ q : ℂ[X], q.natDegree < m → innerProduct μ (p m) q = 0 := by
  intro q
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    intro hdm
    obtain ⟨t, hqt, ht⟩ := exists_decomp h q
    have horth : innerProduct μ (p m) (p d) = 0 := h.2.2.2.2.2 m d (by omega)
    rw [hqt, innerProduct_add_right h, innerProduct_C_mul_right, hd, horth, mul_zero, zero_add]
    rcases ht with ht | ht
    · rw [ht, innerProduct_zero_right]
    · exact ih _ (by omega) t rfl (by omega)

end IsUnitCircleOP

/-- The reversed polynomial `f*` of degree `n` has constant term `conj(fₙ)`. -/
theorem reflectedPolynomial_eval_zero (n : ℕ) (f : ℂ[X]) :
    (reflectedPolynomial n f).eval 0 = star (f.coeff n) := by
  unfold reflectedPolynomial
  rw [eval_finsetSum, Finset.sum_range_succ']
  simp

/-- The reversed polynomial at degree `n` has degree at most `n`. -/
theorem natDegree_reflectedPolynomial_le (n : ℕ) (f : ℂ[X]) :
    (reflectedPolynomial n f).natDegree ≤ n := by
  unfold reflectedPolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The `j`-th coefficient of `f*` (at degree `n`) is `conj(f_{n-j})` for `j ≤ n`, else `0`. -/
theorem coeff_reflectedPolynomial (n : ℕ) (f : ℂ[X]) (j : ℕ) :
    (reflectedPolynomial n f).coeff j = if j ≤ n then star (f.coeff (n - j)) else 0 := by
  unfold reflectedPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj'; simp at hj'; omega
  · refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    simp only [ite_eq_right_iff]; intro h; omega

/-- Reversal at a fixed degree is additive. -/
theorem reflectedPolynomial_add (n : ℕ) (f g : ℂ[X]) :
    reflectedPolynomial n (f + g) = reflectedPolynomial n f + reflectedPolynomial n g := by
  ext j; simp only [coeff_add, coeff_reflectedPolynomial]; split_ifs <;> simp

/-- Reversal is conjugate-linear: `(c f)* = conj(c) f*`. -/
theorem reflectedPolynomial_C_mul (n : ℕ) (c : ℂ) (f : ℂ[X]) :
    reflectedPolynomial n (C c * f) = C (star c) * reflectedPolynomial n f := by
  ext j; simp only [coeff_C_mul, coeff_reflectedPolynomial]; split_ifs <;> simp [mul_comm]

/-- `(z f)*` at degree `n + 1` equals `f*` at degree `n`. -/
theorem reflectedPolynomial_X_mul {n : ℕ} {f : ℂ[X]} :
    reflectedPolynomial (n + 1) (X * f) = reflectedPolynomial n f := by
  ext j
  simp only [coeff_reflectedPolynomial]
  split_ifs with h1 h2 h2
  · rw [show n + 1 - j = (n - j) + 1 by omega, coeff_X_mul]
  · rw [show j = n + 1 by omega, Nat.sub_self, mul_comm, coeff_mul_X_zero, star_zero]
  · omega
  · rfl

/-- Reversing twice: `(f*)*` at degree `n + 1` is `z f` when `deg f ≤ n`. -/
theorem reflectedPolynomial_reflectedPolynomial {n : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ n) :
    reflectedPolynomial (n + 1) (reflectedPolynomial n f) = X * f := by
  ext j
  simp only [coeff_reflectedPolynomial]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show ¬ (n + 1 ≤ n) by omega, star_zero,
      mul_comm X f, coeff_mul_X_zero]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_mul]
    split_ifs with h1 h2
    · rw [show n - (n + 1 - (i + 1)) = i by omega, star_star]
    · omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- On the unit circle, `f*(z) = zⁿ conj(f(z))`. -/
theorem reflectedPolynomial_eval_of_norm_eq_one {n : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ n) {z : ℂ}
    (hz : ‖z‖ = 1) : (reflectedPolynomial n f).eval z = z ^ n * star (f.eval z) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hstar : star z = z⁻¹ := by
    rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  unfold reflectedPolynomial
  rw [eval_finsetSum, eval_eq_sum_range' (n := n + 1) (by omega), star_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega]
  simp only [eval_mul, eval_C, eval_pow, eval_X, star_mul', star_pow, hstar]
  rw [show z ^ n = z ^ (n - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
  rw [inv_pow, Nat.sub_sub_self hkn]
  field_simp

namespace IsUnitCircleOP

variable {μ : Measure ℂ} {p : ℕ → ℂ[X]}

/-- The monic orthogonal polynomials have nonzero squared norm. -/
theorem innerProduct_self_ne_zero (h : IsUnitCircleOP μ p) (d : ℕ) : innerProduct μ (p d)
    (p d) ≠ 0 := by
  have hpos := h.2.2.2.2.1 d
  have heq : innerProduct μ (p d) (p d) = ((∫ z, ‖(p d).eval z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold innerProduct
    rw [← integral_complex_ofReal]
    congr 1; funext z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq]
  exact ofReal_ne_zero.mpr hpos.ne'

/-- A polynomial orthogonal to all polynomials of degree below `n` and of degree below `n` is
zero. -/
theorem eq_zero_of_innerProduct_eq_zero (h : IsUnitCircleOP μ p) {n : ℕ} {s : ℂ[X]}
    (hs : s.natDegree < n)
    (horth : ∀ g : ℂ[X], g.natDegree < n → innerProduct μ s g = 0) : s = 0 := by
  by_contra hs0
  set d := s.natDegree
  obtain ⟨t, hst, ht⟩ := exists_decomp h s
  have h1 := horth (p d) (by rw [(h.2.2.1 d).2]; exact hs)
  have h2 : innerProduct μ t (p d) = 0 := by
    rcases ht with ht | ht
    · rw [ht, innerProduct_zero_left]
    · rw [innerProduct_swap, innerProduct_p_eq_zero h d t ht, star_zero]
  rw [hst, innerProduct_add_left h, innerProduct_C_mul_left, h2, add_zero] at h1
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact hs0 (leadingCoeff_eq_zero.mp h3)
  · exact innerProduct_self_ne_zero h d h3

/-- Orthogonality to the monomials `X^i`, `i < n`, gives orthogonality to all lower degrees. -/
theorem innerProduct_eq_zero_of_monomials (h : IsUnitCircleOP μ p) {n : ℕ} {s : ℂ[X]}
    (hmono : ∀ i < n, innerProduct μ s (X ^ i) = 0) (g : ℂ[X]) (hg : g.natDegree <
        n) : innerProduct μ s g = 0 := by
  rw [as_sum_range' g n hg, innerProduct_sum_right h]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, innerProduct_C_mul_right, hmono i (Finset.mem_range.mp hi),
      mul_zero]

/-- `p n^*` is orthogonal to `X^j` for `1 ≤ j ≤ n`. -/
theorem innerProduct_reflected_X_pow (h : IsUnitCircleOP μ p) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤
    n) :
    innerProduct μ (reflectedPolynomial n (p n)) (X ^ j) = 0 := by
  have hdeg : (p n).natDegree ≤ n := (h.2.2.1 n).2.le
  have key : innerProduct μ (reflectedPolynomial n (p n)) (X ^ j) =
      star (innerProduct μ (p n) (X ^ (n - j))) := by
    unfold innerProduct
    change _ = (starRingEnd ℂ) _
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [h.2.1] with z hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hstar : star z = z⁻¹ := by
      rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    rw [reflectedPolynomial_eval_of_norm_eq_one hdeg hz]
    simp only [eval_pow, eval_X, star_pow, hstar, map_mul, map_pow]
    rw [map_inv₀]
    simp only [← Complex.star_def, hstar, inv_inv]
    rw [show z ^ n = z ^ (n - j) * z ^ j by rw [← pow_add, Nat.sub_add_cancel hjn], inv_pow]
    field_simp
  rw [key, innerProduct_p_eq_zero h n _ (by rw [natDegree_X_pow]; omega), star_zero]

/-- The Szegő recursion in terms of `φ_{n+1}(0)`: `φ_{n+1} = z φ_n + φ_{n+1}(0) φ_n*`. -/
theorem szego (h : IsUnitCircleOP μ p) (n : ℕ) :
    p (n + 1) = X * p n + C ((p (n + 1)).eval 0) * reflectedPolynomial n (p n) := by
  set c0 := (p (n + 1)).eval 0
  set R := reflectedPolynomial n (p n)
  set r := p (n + 1) - X * p n - C c0 * R with hr
  have hmn := h.2.2.1 n
  have hmn1 := h.2.2.1 (n + 1)
  -- degree of r
  have hq : (p (n + 1) - X * p n).natDegree ≤ n := by
    have hX : (X * p n).Monic := monic_X.mul hmn.1
    have hXdeg : (X * p n).natDegree = n + 1 := by
      rw [natDegree_mul monic_X.ne_zero hmn.1.ne_zero, natDegree_X, hmn.2]; ring
    by_cases h0 : p (n + 1) - X * p n = 0
    · rw [h0, natDegree_zero]; omega
    have hlt : (p (n + 1) - X * p n).degree < (p (n + 1)).degree :=
      degree_sub_lt_left (by rw [degree_eq_natDegree hmn1.1.ne_zero, degree_eq_natDegree hX.ne_zero,
        hmn1.2, hXdeg]) hmn1.1.ne_zero (by rw [hmn1.1.leadingCoeff, hX.leadingCoeff])
    have := natDegree_lt_natDegree h0 hlt
    rw [hmn1.2] at this; omega
  have hrdeg : r.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hq ((natDegree_C_mul_le _ _).trans
      (natDegree_reflectedPolynomial_le n _)))
  have hr0 : r.eval 0 = 0 := by
    simp only [hr, eval_sub, eval_mul, eval_X, zero_mul, sub_zero, eval_C, R,
      reflectedPolynomial_eval_zero]
    have hc : (p n).coeff n = 1 := by have := hmn.1.coeff_natDegree; rwa [hmn.2] at this
    rw [hc, star_one, mul_one, sub_self]
  have hrX : ∀ j : ℕ, 1 ≤ j → j ≤ n → innerProduct μ r (X ^ j) = 0 := by
    intro j hj1 hjn
    rw [hr, innerProduct_sub_left h, innerProduct_sub_left h, innerProduct_C_mul_left,
        innerProduct_reflected_X_pow h hj1 hjn,
      innerProduct_p_eq_zero h (n + 1) _ (by rw [natDegree_X_pow]; omega),
      show (X : ℂ[X]) ^ j = X * X ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel hj1],
      innerProduct_X_mul h, innerProduct_p_eq_zero h n _ (by rw [natDegree_X_pow]; omega)]
    ring
  obtain ⟨t, ht⟩ : X ∣ r := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, hr0])
  have ht0 : t = 0 := by
    by_contra htne
    have htdeg : t.natDegree < n := by
      have := natDegree_mul X_ne_zero htne
      rw [← ht, natDegree_X] at this; omega
    refine htne (eq_zero_of_innerProduct_eq_zero h htdeg (innerProduct_eq_zero_of_monomials h ?_))
    intro i hi
    rw [← innerProduct_X_mul h, ← ht, ← pow_succ']
    exact hrX (i + 1) (by omega) (by omega)
  rw [ht0, mul_zero, hr] at ht
  linear_combination ht

/-- `‖φ_n*‖ = ‖φ_n‖` in `L²(μ)`. -/
theorem innerProduct_reflected_self (h : IsUnitCircleOP μ p) (n : ℕ) :
    innerProduct μ (reflectedPolynomial n (p n)) (reflectedPolynomial n (p n)) =
        innerProduct μ (p n) (p n) := by
  have hdeg : (p n).natDegree ≤ n := (h.2.2.1 n).2.le
  unfold innerProduct
  refine integral_congr_ae ?_
  filter_upwards [h.2.1] with z hz
  rw [reflectedPolynomial_eval_of_norm_eq_one hdeg hz]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  simp only [star_mul', star_pow, star_star]
  have : z ^ n * star z ^ n = 1 := by rw [← mul_pow, hzz, one_pow]
  linear_combination (star ((p n).eval z) * (p n).eval z) * this

/-- `⟨f, f⟩` is the real number `∫ |f|² dμ`. -/
theorem innerProduct_self_eq_ofReal (f : ℂ[X]) :
    innerProduct μ f f = ((∫ z, ‖f.eval z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold innerProduct
  rw [← integral_complex_ofReal]
  congr 1; funext z
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖φ_{n+1}‖² = (1 - |φ_{n+1}(0)|²) ‖φ_n‖²`, in inner-product form. -/
theorem innerProduct_succ_self (h : IsUnitCircleOP μ p) (n : ℕ) :
    innerProduct μ (p (n + 1)) (p (n + 1)) =
      (1 - (p (n + 1)).eval 0 * star ((p (n + 1)).eval 0)) * innerProduct μ (p n) (p n) := by
  set c0 := (p (n + 1)).eval 0
  set R := reflectedPolynomial n (p n)
  have hs : p (n + 1) = X * p n + C c0 * R := szego h n
  have hR : innerProduct μ (p (n + 1)) R = 0 :=
    innerProduct_p_eq_zero h (n +
        1) R ((natDegree_reflectedPolynomial_le n (p n)).trans_lt (by omega))
  have hXR : innerProduct μ (X * p n) R = -c0 * innerProduct μ (p n) (p n) := by
    have : X * p n = p (n + 1) - C c0 * R := by rw [hs]; ring
    rw [this, innerProduct_sub_left h, hR, innerProduct_C_mul_left,
        innerProduct_reflected_self h]; ring
  have hRX : innerProduct μ R (X * p n) = -star c0 * innerProduct μ (p n) (p n) := by
    rw [innerProduct_swap, hXR, star_mul', star_neg]
    have hN := innerProduct_self_eq_ofReal (μ := μ) (p n)
    rw [hN, Complex.star_def, Complex.conj_ofReal]
  have e1 : innerProduct μ (p (n + 1)) (p (n + 1)) =
      innerProduct μ (p (n + 1)) (X * p n) + star c0 * innerProduct μ (p (n + 1)) R := by
    conv_lhs => arg 3; rw [hs]
    rw [innerProduct_add_right h, innerProduct_C_mul_right]
  have e2 : innerProduct μ (p (n + 1)) (X * p n) = innerProduct μ (X * p n) (X * p n) + c0 *
      innerProduct μ R (X * p n) := by
    conv_lhs => arg 2; rw [hs]
    rw [innerProduct_add_left h, innerProduct_C_mul_left]
  rw [e1, e2, hR, innerProduct_X_mul h, hRX]
  ring

end IsUnitCircleOP

end DLMF.OrthogonalPolynomials

end

end
