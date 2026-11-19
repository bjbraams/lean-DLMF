/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Pochhammer
public import DLMF.Hypergeometric.Basic.SpecialValues
public import DLMF.OrthogonalPolynomials.SzegoAskeyOrthogonality
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
import DLMF.QSeries.Saalschutz
import DLMF.QSeries.RamanujanPsi
import DLMF.QHypergeometric.Ramanujan
import Mathlib.Analysis.Fourier.AddCircle
/-!
# Orthogonal polynomials on the unit circle

Monic orthogonal polynomials for a probability measure on the unit circle (DLMF §18.33): the
reversed polynomials, Verblunsky coefficients, Szegő's recurrences and their inverses,
Verblunsky's theorem, and the Szegő–Askey polynomials and their `q`-analogue.

## Main definitions

* `IsUnitCircleOP`: monic orthogonal polynomials for a probability measure on the unit circle
  (DLMF 18.33.17); positive norms in every degree exclude finite support.
* `reflectedPolynomial`: reverse-conjugation at a given degree (DLMF 18.33.22).
* `verblunskyCoefficient`: the Verblunsky coefficient `α_n = -conj(φ_{n+1}(0))`
  (DLMF 18.33.25).
* `szegoAskeyQ`: the `q`-analogue (DLMF 18.33.15) of the Szegő–Askey polynomials
  `szegoAskey` (DLMF 18.33.13, defined in `DLMF.OrthogonalPolynomials.SzegoAskeyOrthogonality`).
* `ip`: the `L²(μ)` inner product of two polynomials.

## Main results

* `szego_recurrence`, `szego_reflected_recurrence`: DLMF 18.33.23 and 18.33.24.
* `verblunskyCoefficient_norm_lt_one`: `|α_n| < 1` (DLMF 18.33.25).
* `unitCircle_norm_ratio`: `‖φ_{n+1}‖² = (1 - |α_n|²) ‖φ_n‖²` (DLMF 18.33.26).
* `inverse_szego_recurrence`, `inverse_reflected_szego_recurrence`: DLMF 18.33.27 and
  18.33.28.
* `unitCircle_three_term_recurrence`: DLMF 18.33.30.
* `verblunsky_theorem`: Verblunsky's theorem (DLMF §18.33(vi)).
* `szegoAskey_orthogonal`, `szegoAskeyQ_orthogonal`: DLMF 18.33.14 and 18.33.16.
  The latter follows from Ramanujan’s bilateral sum, terminating q-Pfaff–Saalschütz
  cancellation and continuity in the polynomial parameter.
-/

public section

open Complex Polynomial MeasureTheory Filter Finset DLMF.QSeries
open scoped Real Nat Topology
open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- Reverse-conjugation at a specified degree; meaningful even if the constant
coefficient vanishes. -/
@[expose,
  dlmf 18.33.E22]
def reflectedPolynomial (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (star (p.coeff (n - k))) * X ^ k

/-- Monic orthogonal polynomials for a probability measure supported on the unit
circle. Positive norms in every degree exclude finite support. -/
@[expose,
  dlmf 18.33.E17]
def IsUnitCircleOP (μ : Measure ℂ) (p : ℕ → ℂ[X]) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ = 1) ∧
    (∀ n, (p n).Monic ∧ (p n).natDegree = n) ∧
    (∀ n, Integrable (fun z => ‖(p n).eval z‖ ^ 2) μ) ∧
    (∀ n, 0 < ∫ z, ‖(p n).eval z‖ ^ 2 ∂μ) ∧
    ∀ m n, m ≠ n → ∫ z, (p m).eval z * star ((p n).eval z) ∂μ = 0

/-- The Verblunsky coefficient `α_n = -conj(φ_{n+1}(0))` of a monic OPUC sequence
(DLMF 18.33.25). -/
@[expose,
  dlmf 18.33.E25]
def verblunskyCoefficient (p : ℕ → ℂ[X]) (n : ℕ) : ℂ := -star ((p (n + 1)).eval 0)

/-- The `q`-analogue of the Szegő–Askey polynomials (DLMF 18.33.15). -/
@[expose,
  dlmf 18.33.E15]
def szegoAskeyQ (a q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), qPochhammer (a * q ^ 2) (q ^ 2) k *
    qPochhammer a (q ^ 2) (n - k) / (qPochhammer (q ^ 2) (q ^ 2) k *
      qPochhammer (q ^ 2) (q ^ 2) (n - k)) * (z / q) ^ k

namespace IsUnitCircleOP

variable {μ : Measure ℂ} {p : ℕ → ℂ[X]}

/-- The `L²(μ)` inner product of two polynomials. -/
@[expose]
def ip (μ : Measure ℂ) (f g : ℂ[X]) : ℂ := ∫ z, f.eval z * star (g.eval z) ∂μ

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

/-- The inner product `ip μ` is additive in its first argument. -/
theorem ip_add_left (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    ip μ (f + g) k = ip μ f k + ip μ g k := by
  unfold ip
  rw [← integral_add (integrable_eval_mul h f k) (integrable_eval_mul h g k)]
  congr 1; funext z; simp [eval_add]; ring

/-- The inner product `ip μ` respects subtraction in its first argument. -/
theorem ip_sub_left (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    ip μ (f - g) k = ip μ f k - ip μ g k := by
  unfold ip
  rw [← integral_sub (integrable_eval_mul h f k) (integrable_eval_mul h g k)]
  congr 1; funext z; simp [eval_sub]; ring

/-- `⟨c f, k⟩ = c ⟨f, k⟩`. -/
theorem ip_C_mul_left (f k : ℂ[X]) (c : ℂ) : ip μ (C c * f) k = c * ip μ f k := by
  unfold ip
  rw [← integral_const_mul]
  congr 1; funext z; simp; ring

/-- `⟨f, c k⟩ = conj(c) ⟨f, k⟩`. -/
theorem ip_C_mul_right (f k : ℂ[X]) (c : ℂ) : ip μ f (C c * k) = star c * ip μ f k := by
  unfold ip
  rw [← integral_const_mul]
  congr 1; funext z; simp; ring

/-- The inner product `ip μ` is additive in its second argument. -/
theorem ip_add_right (h : IsUnitCircleOP μ p) (f g k : ℂ[X]) :
    ip μ f (g + k) = ip μ f g + ip μ f k := by
  unfold ip
  rw [← integral_add (integrable_eval_mul h f g) (integrable_eval_mul h f k)]
  congr 1; funext z; simp [eval_add]; ring

/-- The inner product `ip μ` commutes with finite sums in its second argument. -/
theorem ip_sum_right (h : IsUnitCircleOP μ p) (f : ℂ[X]) {ι : Type*} (s : Finset ι)
    (g : ι → ℂ[X]) : ip μ f (∑ i ∈ s, g i) = ∑ i ∈ s, ip μ f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_right h, ih]

/-- Hermitian symmetry: `⟨g, f⟩ = conj ⟨f, g⟩`. -/
theorem ip_swap (f g : ℂ[X]) : ip μ g f = star (ip μ f g) := by
  unfold ip
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  congr 1; funext z; simp [mul_comm]

/-- Multiplication by `z` is an isometry on the unit circle: `⟨z f, z g⟩ = ⟨f, g⟩`. -/
theorem ip_X_mul (h : IsUnitCircleOP μ p) (f g : ℂ[X]) : ip μ (X * f) (X * g) = ip μ f g := by
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [h.2.1] with z hz
  simp only [eval_mul, eval_X, star_mul']
  have : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  linear_combination (f.eval z * star (g.eval z)) * this

/-- `⟨f, 0⟩ = 0`. -/
theorem ip_zero_right (f : ℂ[X]) : ip μ f 0 = 0 := by simp [ip]

/-- `⟨0, f⟩ = 0`. -/
theorem ip_zero_left (f : ℂ[X]) : ip μ 0 f = 0 := by simp [ip]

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
theorem ip_p_eq_zero (h : IsUnitCircleOP μ p) (m : ℕ) :
    ∀ q : ℂ[X], q.natDegree < m → ip μ (p m) q = 0 := by
  intro q
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    intro hdm
    obtain ⟨t, hqt, ht⟩ := exists_decomp h q
    have horth : ip μ (p m) (p d) = 0 := h.2.2.2.2.2 m d (by omega)
    rw [hqt, ip_add_right h, ip_C_mul_right, hd, horth, mul_zero, zero_add]
    rcases ht with ht | ht
    · rw [ht, ip_zero_right]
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
theorem ip_self_ne_zero (h : IsUnitCircleOP μ p) (d : ℕ) : ip μ (p d) (p d) ≠ 0 := by
  have hpos := h.2.2.2.2.1 d
  have heq : ip μ (p d) (p d) = ((∫ z, ‖(p d).eval z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold ip
    rw [← integral_complex_ofReal]
    congr 1; funext z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq]
  exact ofReal_ne_zero.mpr hpos.ne'

/-- A polynomial orthogonal to all polynomials of degree below `n` and of degree below `n` is
zero. -/
theorem eq_zero_of_ip_eq_zero (h : IsUnitCircleOP μ p) {n : ℕ} {s : ℂ[X]} (hs : s.natDegree < n)
    (horth : ∀ g : ℂ[X], g.natDegree < n → ip μ s g = 0) : s = 0 := by
  by_contra hs0
  set d := s.natDegree
  obtain ⟨t, hst, ht⟩ := exists_decomp h s
  have h1 := horth (p d) (by rw [(h.2.2.1 d).2]; exact hs)
  have h2 : ip μ t (p d) = 0 := by
    rcases ht with ht | ht
    · rw [ht, ip_zero_left]
    · rw [ip_swap, ip_p_eq_zero h d t ht, star_zero]
  rw [hst, ip_add_left h, ip_C_mul_left, h2, add_zero] at h1
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact hs0 (leadingCoeff_eq_zero.mp h3)
  · exact ip_self_ne_zero h d h3

/-- Orthogonality to the monomials `X^i`, `i < n`, gives orthogonality to all lower degrees. -/
theorem ip_eq_zero_of_monomials (h : IsUnitCircleOP μ p) {n : ℕ} {s : ℂ[X]}
    (hmono : ∀ i < n, ip μ s (X ^ i) = 0) (g : ℂ[X]) (hg : g.natDegree < n) : ip μ s g = 0 := by
  rw [as_sum_range' g n hg, ip_sum_right h]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, ip_C_mul_right, hmono i (Finset.mem_range.mp hi), mul_zero]

/-- `p n^*` is orthogonal to `X^j` for `1 ≤ j ≤ n`. -/
theorem ip_reflected_X_pow (h : IsUnitCircleOP μ p) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ip μ (reflectedPolynomial n (p n)) (X ^ j) = 0 := by
  have hdeg : (p n).natDegree ≤ n := (h.2.2.1 n).2.le
  have key : ip μ (reflectedPolynomial n (p n)) (X ^ j) = star (ip μ (p n) (X ^ (n - j))) := by
    unfold ip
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
  rw [key, ip_p_eq_zero h n _ (by rw [natDegree_X_pow]; omega), star_zero]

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
  have hrX : ∀ j : ℕ, 1 ≤ j → j ≤ n → ip μ r (X ^ j) = 0 := by
    intro j hj1 hjn
    rw [hr, ip_sub_left h, ip_sub_left h, ip_C_mul_left, ip_reflected_X_pow h hj1 hjn,
      ip_p_eq_zero h (n + 1) _ (by rw [natDegree_X_pow]; omega),
      show (X : ℂ[X]) ^ j = X * X ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel hj1],
      ip_X_mul h, ip_p_eq_zero h n _ (by rw [natDegree_X_pow]; omega)]
    ring
  obtain ⟨t, ht⟩ : X ∣ r := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, hr0])
  have ht0 : t = 0 := by
    by_contra htne
    have htdeg : t.natDegree < n := by
      have := natDegree_mul X_ne_zero htne
      rw [← ht, natDegree_X] at this; omega
    refine htne (eq_zero_of_ip_eq_zero h htdeg (ip_eq_zero_of_monomials h ?_))
    intro i hi
    rw [← ip_X_mul h, ← ht, ← pow_succ']
    exact hrX (i + 1) (by omega) (by omega)
  rw [ht0, mul_zero, hr] at ht
  linear_combination ht

/-- `‖φ_n*‖ = ‖φ_n‖` in `L²(μ)`. -/
theorem ip_reflected_self (h : IsUnitCircleOP μ p) (n : ℕ) :
    ip μ (reflectedPolynomial n (p n)) (reflectedPolynomial n (p n)) = ip μ (p n) (p n) := by
  have hdeg : (p n).natDegree ≤ n := (h.2.2.1 n).2.le
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [h.2.1] with z hz
  rw [reflectedPolynomial_eval_of_norm_eq_one hdeg hz]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  simp only [star_mul', star_pow, star_star]
  have : z ^ n * star z ^ n = 1 := by rw [← mul_pow, hzz, one_pow]
  linear_combination (star ((p n).eval z) * (p n).eval z) * this

/-- `⟨f, f⟩` is the real number `∫ |f|² dμ`. -/
theorem ip_self_eq_ofReal (f : ℂ[X]) :
    ip μ f f = ((∫ z, ‖f.eval z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold ip
  rw [← integral_complex_ofReal]
  congr 1; funext z
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖φ_{n+1}‖² = (1 - |φ_{n+1}(0)|²) ‖φ_n‖²`, in inner-product form. -/
theorem ip_succ_self (h : IsUnitCircleOP μ p) (n : ℕ) :
    ip μ (p (n + 1)) (p (n + 1)) =
      (1 - (p (n + 1)).eval 0 * star ((p (n + 1)).eval 0)) * ip μ (p n) (p n) := by
  set c0 := (p (n + 1)).eval 0
  set R := reflectedPolynomial n (p n)
  have hs : p (n + 1) = X * p n + C c0 * R := szego h n
  have hR : ip μ (p (n + 1)) R = 0 :=
    ip_p_eq_zero h (n + 1) R ((natDegree_reflectedPolynomial_le n (p n)).trans_lt (by omega))
  have hXR : ip μ (X * p n) R = -c0 * ip μ (p n) (p n) := by
    have : X * p n = p (n + 1) - C c0 * R := by rw [hs]; ring
    rw [this, ip_sub_left h, hR, ip_C_mul_left, ip_reflected_self h]; ring
  have hRX : ip μ R (X * p n) = -star c0 * ip μ (p n) (p n) := by
    rw [ip_swap, hXR, star_mul', star_neg]
    have hN := ip_self_eq_ofReal (μ := μ) (p n)
    rw [hN, Complex.star_def, Complex.conj_ofReal]
  have e1 : ip μ (p (n + 1)) (p (n + 1)) =
      ip μ (p (n + 1)) (X * p n) + star c0 * ip μ (p (n + 1)) R := by
    conv_lhs => arg 3; rw [hs]
    rw [ip_add_right h, ip_C_mul_right]
  have e2 : ip μ (p (n + 1)) (X * p n) = ip μ (X * p n) (X * p n) + c0 * ip μ R (X * p n) := by
    conv_lhs => arg 2; rw [hs]
    rw [ip_add_left h, ip_C_mul_left]
  rw [e1, e2, hR, ip_X_mul h, hRX]
  ring

/-- `|a|² = a conj(a)` in `ℂ`. -/
theorem norm_sq_eq_mul_star (a : ℂ) : (((‖a‖ ^ 2 : ℝ)) : ℂ) = a * star a := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end IsUnitCircleOP

open IsUnitCircleOP

/-- Szegő's recurrence `φ_{n+1}(z) = z φ_n(z) - conj(α_n) φ_n*(z)` (DLMF 18.33.23). -/
@[dlmf 18.33.E23]
theorem szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    p (n + 1) = X * p n - C (star (verblunskyCoefficient p n)) * reflectedPolynomial n (p n) := by
  rw [szego h n, verblunskyCoefficient, star_neg, star_star, map_neg]
  ring

/-- The reversed Szegő recurrence `φ_{n+1}* = φ_n* - α_n z φ_n` (DLMF 18.33.24). -/
@[dlmf 18.33.E24]
theorem szego_reflected_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    reflectedPolynomial (n + 1) (p (n + 1)) = reflectedPolynomial n (p n) -
      C (verblunskyCoefficient p n) * X * p n := by
  conv_lhs => rw [szego h n]
  rw [reflectedPolynomial_add, reflectedPolynomial_X_mul, reflectedPolynomial_C_mul,
    reflectedPolynomial_reflectedPolynomial (h.2.2.1 n).2.le, verblunskyCoefficient, map_neg]
  ring

/-- The squared norms of consecutive unit-circle orthogonal polynomials satisfy
`‖φ_{n+1}‖² = (1 - |α_n|²) ‖φ_n‖²` (DLMF 18.33.26). -/
@[dlmf 18.33.E26]
theorem unitCircle_norm_ratio {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    (∫ z, ‖(p (n + 1)).eval z‖ ^ 2 ∂μ) =
      (1 - ‖verblunskyCoefficient p n‖ ^ 2) * ∫ z, ‖(p n).eval z‖ ^ 2 ∂μ := by
  have h1 := ip_succ_self h n
  rw [ip_self_eq_ofReal, ip_self_eq_ofReal] at h1
  have hc : (p (n + 1)).eval 0 * star ((p (n + 1)).eval 0) =
      ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ) := by
    rw [verblunskyCoefficient, norm_neg, norm_star, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hc] at h1
  exact_mod_cast h1

/-- The Verblunsky coefficients satisfy `|α_n| < 1` (DLMF 18.33.25). -/
@[dlmf 18.33.E25]
theorem verblunskyCoefficient_norm_lt_one {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    ‖verblunskyCoefficient p n‖ < 1 := by
  have h1 := unitCircle_norm_ratio h n
  have hp1 := h.2.2.2.2.1 (n + 1)
  have hp0 := h.2.2.2.2.1 n
  have hlt : ‖verblunskyCoefficient p n‖ ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    rw [h1] at hp1
    nlinarith
  have := norm_nonneg (verblunskyCoefficient p n)
  nlinarith

/-- The inverse Szegő recurrence `(1 - |α_n|²) z φ_n = φ_{n+1} + conj(α_n) φ_{n+1}*`
(DLMF 18.33.27). -/
@[dlmf 18.33.E27]
theorem inverse_szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (1 - ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ)) * X * p n = p (n + 1) +
      C (star (verblunskyCoefficient p n)) * reflectedPolynomial (n + 1) (p (n + 1)) := by
  rw [szego_reflected_recurrence h n]
  conv_rhs => arg 1; rw [szego_recurrence h n]
  rw [norm_sq_eq_mul_star]
  simp only [map_sub, map_one, map_mul]
  ring

/-- The inverse reversed recurrence `(1 - |α_n|²) φ_n* = φ_{n+1}* + α_n φ_{n+1}`
(DLMF 18.33.28). -/
@[dlmf 18.33.E28]
theorem inverse_reflected_szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (1 - ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ)) * reflectedPolynomial n (p n) =
      reflectedPolynomial (n + 1) (p (n + 1)) + C (verblunskyCoefficient p n) * p (n + 1) := by
  rw [szego_reflected_recurrence h n]
  conv_rhs => arg 2; rw [szego_recurrence h n]
  rw [norm_sq_eq_mul_star]
  simp only [map_sub, map_one, map_mul]
  ring

/-- The three-term recurrence of monic OPUC eliminating the reversed polynomials
(DLMF 18.33.30). -/
@[dlmf 18.33.E30]
theorem unitCircle_three_term_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (star (verblunskyCoefficient p n)) * p (n + 2) =
      (C (star (verblunskyCoefficient p (n + 1))) + C (star (verblunskyCoefficient p n)) *
          X) * p (n + 1) -
      C (star (verblunskyCoefficient p (n + 1)) * (1 - (‖verblunskyCoefficient p n‖ ^ 2 : ℝ)))
          * X * p n := by
  have e23 := szego_recurrence h (n + 1)
  have e27 := inverse_szego_recurrence h n
  simp only [map_mul] at e27 ⊢
  push_cast at e27 ⊢
  linear_combination (C (star (verblunskyCoefficient p n))) * e23 +
    (C (star (verblunskyCoefficient p (n + 1)))) * e27

/-- Verblunsky's theorem: every sequence in the open unit disk is the sequence of Verblunsky
coefficients of a unique probability measure on the unit circle (DLMF 18.33(vi)). -/
@[dlmf 18.33.vi]
theorem verblunsky_theorem (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) :
    ∃! μ : Measure ℂ, ∃ p : ℕ → ℂ[X], IsUnitCircleOP μ p ∧ verblunskyCoefficient p = a := by
  sorry

/-- Orthogonality of the Szegő–Askey polynomials for the weight `(1 - cos θ)^λ` on the
unit circle (DLMF 18.33.14). -/
@[dlmf 18.33.E14]
theorem szegoAskey_orthogonal {lam : ℝ} (hlam : -1 / 2 < lam) {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskey lam m (exp (I * θ)) *
      star (szegoAskey lam n (exp (I * θ))) * (Real.rpow (1 - Real.cos θ) lam : ℂ) = 0 :=
  SzegoAskeyOrthogonality.integral_szegoAskey_mul_star_szegoAskey hlam hmn

namespace SzegoAskeyQOrthogonality

open DLMF.QHypergeometric

/-- The finite moment cancellation is the terminating q-Pfaff--Saalschütz sum. -/
private theorem finite_moment {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n j : ℕ} (hj : j < n)
    (hA : ∀ k ≤ n, qPochhammer ((1 / a) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hB : ∀ k ≤ n, qPochhammer ((a * q ^ 2) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hQ : ∀ k ≤ n, qPochhammer (q ^ 2) (q ^ 2) k ≠ 0) :
    ∑ k ∈ range (n + 1),
      qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
        (q⁻¹) ^ k *
        (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
          qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
            (a * q) ^ ((k : ℤ) - j)) = 0 := by
  let A := (1 / a) / (q ^ 2) ^ j
  let B := (a * q ^ 2) / (q ^ 2) ^ j
  have hAB : a * (a * q ^ 2) * A = B := by dsimp only [A, B]; field_simp
  have hax : a * A = ((q ^ 2) ^ j)⁻¹ := by dsimp only [A]; field_simp
  have hsum := sum_saalschutz_div (q ^ 2) a (a * q ^ 2) A n hQ (by rw [hAB]; exact hB n le_rfl)
  rw [hAB, hax, qPochhammer_recip_pow_eq_zero (pow_ne_zero _ hq) hj, mul_zero,
    zero_div] at hsum
  let C := (qPochhammer A (q ^ 2) j)⁻¹ * qPochhammer B (q ^ 2) j *
    ((a * q) ^ j)⁻¹
  have he (k : ℕ) (hk : k ∈ range (n + 1)) :
      qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
        (q⁻¹) ^ k *
        (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
          qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
            (a * q) ^ ((k : ℤ) - j)) =
      C * (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer A (q ^ 2) k *
        qPochhammer a (q ^ 2) (n - k) * a ^ k /
          (qPochhammer (q ^ 2) (q ^ 2) (n - k) *
            qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer B (q ^ 2) k)) := by
    have hkn : k ≤ n := by simpa using hk
    rw [RamanujanPsi.qPochhammerInt_natCast_sub (pow_ne_zero _ hq) j k (hA j hj.le),
      RamanujanPsi.qPochhammerInt_natCast_sub (pow_ne_zero _ hq) j k (hB j hj.le),
      zpow_sub₀ (mul_ne_zero ha hq), zpow_natCast, zpow_natCast, mul_pow, inv_pow]
    dsimp only [C, A, B]
    field_simp [hA j hj.le, hB k hkn, hQ k hkn, hQ (n - k) (Nat.sub_le _ _)]
  rw [sum_congr rfl he, ← mul_sum, hsum, mul_zero]
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Ramanujan's bilateral sum gives the circle moments of the q-Szegő weight. -/
private theorem fourier_weight {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) (hupper : ∀ k : ℕ, 1 / a ≠ (q ^ 2) ^ (k + 1))
    (l : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) =>
      qPochhammerInf (q * fourier 1 x) (q ^ 2) *
        qPochhammerInf (q / fourier 1 x) (q ^ 2) /
          (qPochhammerInf (a * q * fourier 1 x) (q ^ 2) *
            qPochhammerInf (a * q / fourier 1 x) (q ^ 2))) l =
      (qPochhammerInf (a * q ^ 2) (q ^ 2)) ^ 2 /
        (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (a ^ 2 * q ^ 2) (q ^ 2)) *
          (qPochhammerInt (1 / a) (q ^ 2) l /
            qPochhammerInt (a * q ^ 2) (q ^ 2) l * (a * q) ^ l) := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  have hQ : ‖Q‖ < 1 := by
    simpa only [Q, norm_pow] using
      pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hAQ : ‖a * Q‖ < 1 := by
    rw [show a * Q = (a * q) * q by dsimp only [Q]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)).trans_lt (by simpa using haq)
  have hAAQ : ‖a ^ 2 * Q‖ < 1 := by
    rw [show a ^ 2 * Q = (a * q) ^ 2 by dsimp only [Q]; ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) haq (by norm_num)
  have hreg : QDenominatorRegular [a * Q] Q := by
    intro b hb k
    have hb' : b = a * Q := by simpa using hb
    subst b
    exact fun he => (qPochhammerInf_ne_zero_of_norm_lt_one hAQ hQ)
      ((qPochhammerInf_eq_zero_iff hQ).2 ⟨k, he⟩)
  have hbil : QBilateralRegular [1 / a] [a * Q] Q := by
    refine ⟨hreg, ?_⟩
    intro b hb k
    have hb' : b = 1 / a := by simpa using hb
    subst b
    exact hupper k
  let K := (qPochhammerInf (a * Q) Q) ^ 2 /
    (qPochhammerInf Q Q * qPochhammerInf (a ^ 2 * Q) Q)
  have hK1 := qPochhammerInf_ne_zero_of_norm_lt_one hAQ hQ
  have hK2 := qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hK3 := qPochhammerInf_ne_zero_of_norm_lt_one hAAQ hQ
  apply congrFun (fourierCoeff_eq_of_hasSum (c := fun k : ℤ => K *
    (qPochhammerInt (1 / a) Q k / qPochhammerInt (a * Q) Q k * (a * q) ^ k)) ?_) l
  intro x
  let z : ℂ := fourier 1 x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have harg : ‖a * q * z‖ = ‖a * q‖ := by rw [norm_mul, hz, mul_one]
  have hann : ‖a * Q / ((1 / a) * (a * q * z))‖ < 1 := by
    rw [show a * Q / ((1 / a) * (a * q * z)) = a * q / z by
      dsimp only [Q]; field_simp, norm_div, hz, div_one]
    exact haq
  have hann' : ‖(a * Q) / (1 / a)‖ < ‖a * q * z‖ := by
    rw [← div_lt_one (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero ha hq0) hz0))]
    simpa only [norm_div, norm_mul, div_div] using hann
  have hs := qPsi_hasSum hQ0 hQ hbil (by simpa using one_div_ne_zero ha)
    (mul_ne_zero (mul_ne_zero ha hq0) hz0) (by simp) (by simpa using hann)
    (fun _ => by simpa only [harg] using haq)
  rw [ramanujan_one_psi_one hQ0 hQ (one_div_ne_zero ha) hbil
    ⟨hann', by simpa only [harg] using haq⟩] at hs
  have hid : K * qRamanujanValue (1 / a) (a * Q) Q (a * q * z) =
      qPochhammerInf (q * z) Q * qPochhammerInf (q / z) Q /
        (qPochhammerInf (a * q * z) Q * qPochhammerInf (a * q / z) Q) := by
    unfold qRamanujanValue
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [show a * Q / (1 / a) = a ^ 2 * Q by field_simp,
      show 1 / a * (a * q * z) = q * z by field_simp,
      show Q / (q * z) = q / z by dsimp only [Q]; field_simp,
      show Q / (1 / a) = a * Q by field_simp,
      show a * Q / (q * z) = a * q / z by
        dsimp only [Q]; field_simp]
    dsimp only [K]
    field_simp [hK1, hK2, hK3]
  rw [← hid]
  exact (hs.mul_left K).congr_fun fun k => by
    simp only [qPsiTerm, qPochhammerListInt, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, qPsiExponent, List.length_singleton,
      sub_self, zpow_zero, mul_one, mul_zpow, smul_eq_mul]
    have hp : fourier k x = z ^ k := by
      simp only [z, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
        one_zsmul]
    rw [hp]
    ring
/-- The q-Szegő polynomial is orthogonal to every smaller Laurent monomial. -/
private theorem integral_monomial {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n j : ℕ} (hj : j < n)
    (hA : ∀ k ≤ n, qPochhammer ((1 / a) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hB : ∀ k ≤ n, qPochhammer ((a * q ^ 2) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hQ : ∀ k ≤ n, qPochhammer (q ^ 2) (q ^ 2) k ≠ 0)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : Continuous f) (K : ℂ)
    (hcoeff : ∀ k : ℤ, fourierCoeff f k = K *
      (qPochhammerInt (1 / a) (q ^ 2) k / qPochhammerInt (a * q ^ 2) (q ^ 2) k *
        (a * q) ^ k)) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      fourier (j : ℤ) x * f x ∂AddCircle.haarAddCircle = 0 := by
  have hid (x : AddCircle (2 * Real.pi)) :
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * fourier (j : ℤ) x * f x =
      ∑ k ∈ range (n + 1),
        (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
            (q⁻¹) ^ k) * (fourier ((j : ℤ) - k) x * f x) := by
    simp only [szegoAskeyQ, sum_mul]
    apply sum_congr rfl
    intro k _
    have hp : (fourier 1 x)⁻¹ ^ k * fourier (j : ℤ) x =
        fourier ((j : ℤ) - k) x := by
      simp only [fourier_apply, AddCircle.toCircle_zsmul, one_zsmul, Circle.coe_zpow]
      rw [zpow_sub₀ (Circle.coe_ne_zero _), zpow_natCast, zpow_natCast]
      ring
    rw [div_pow]
    linear_combination (qPochhammer (a * q ^ 2) (q ^ 2) k *
      qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
          (q⁻¹) ^ k * f x) * hp
  simp_rw [hid]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hc (k : ℕ) : (∫ x : AddCircle (2 * Real.pi),
        fourier ((j : ℤ) - k) x * f x ∂AddCircle.haarAddCircle) =
          fourierCoeff f ((k : ℤ) - j) := by
      simp only [fourierCoeff, smul_eq_mul, neg_sub]
    simp_rw [hc, hcoeff]
    have hs := finite_moment ha hq hj hA hB hQ
    have he : (∑ k ∈ range (n + 1),
        (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
            (q⁻¹) ^ k) * (K *
          (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
            qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
              (a * q) ^ ((k : ℤ) - j)))) = K * 0 := by
      rw [← hs, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    simpa only [mul_zero] using he
  · intro k _
    exact ((fourier ((j : ℤ) - k)).continuous.mul hf).const_mul _ |>.integrable_of_hasCompactSupport
      (.of_compactSpace _)
/-- The bilateral q-Szegő weight, written without real conjugation. -/
private def weight (a q z : ℂ) : ℂ :=
  qPochhammerInf (q * z) (q ^ 2) * qPochhammerInf (q / z) (q ^ 2) /
    (qPochhammerInf (a * q * z) (q ^ 2) * qPochhammerInf (a * q / z) (q ^ 2))

/-- The defining product quotient of the bilateral weight. -/
private theorem weight_def (a q z : ℂ) : weight a q z =
    qPochhammerInf (q * z) (q ^ 2) * qPochhammerInf (q / z) (q ^ 2) /
      (qPochhammerInf (a * q * z) (q ^ 2) * qPochhammerInf (a * q / z) (q ^ 2)) := rfl

/-- The product weight is continuous on the additive circle inside its parameter disk. -/
private theorem continuous_weight {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a * q‖ < 1) :
    Continuous (fun x : AddCircle (2 * Real.pi) => weight a q (fourier 1 x)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hc := (differentiable_qPochhammerInf_left hQ).continuous
  have hz : ∀ x : AddCircle (2 * Real.pi), (fourier 1 x : ℂ) ≠ 0 :=
    fun _ => Circle.coe_ne_zero _
  apply (hc.comp (continuous_const.mul (fourier 1).continuous)).mul
    (hc.comp (continuous_const.div (fourier 1).continuous hz)) |>.div
      ((hc.comp (continuous_const.mul (fourier 1).continuous)).mul
        (hc.comp (continuous_const.div (fourier 1).continuous hz)))
  intro x
  have hn : ‖(fourier 1 x : ℂ)‖ = 1 := Circle.norm_coe _
  dsimp only [Pi.mul_apply, Pi.div_apply]
  exact mul_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one
      (by simpa only [Pi.mul_apply, norm_mul, hn, mul_one] using ha) hQ)
    (qPochhammerInf_ne_zero_of_norm_lt_one
      (by simpa only [Pi.div_apply, norm_div, hn, div_one] using ha) hQ)

/-- Nonreal numerator parameters avoid every finite real-base product zero. -/
private theorem regular_of_im_ne_zero {q : ℝ} (hq0 : q ≠ 0)
    {a : ℂ} (ha : a.im ≠ 0) (n j : ℕ) :
    a ≠ 0 ∧ (∀ k : ℕ, 1 / a ≠ ((q : ℂ) ^ 2) ^ (k + 1)) ∧
    (∀ k ≤ n, qPochhammer ((1 / a) / ((q : ℂ) ^ 2) ^ j) ((q : ℂ) ^ 2) k ≠ 0) ∧
    (∀ k ≤ n, qPochhammer ((a * (q : ℂ) ^ 2) / ((q : ℂ) ^ 2) ^ j)
      ((q : ℂ) ^ 2) k ≠ 0) := by
  have ha0 : a ≠ 0 := fun he => ha (by rw [he]; rfl)
  have hi : (1 / a).im ≠ 0 := by
    simp only [one_div, inv_im, ne_eq, div_eq_zero_iff, neg_eq_zero]
    exact not_or.mpr ⟨ha, (mt normSq_eq_zero.mp ha0)⟩
  have hprod (b : ℂ) (hb : b.im ≠ 0) (k : ℕ) :
      qPochhammer b ((q : ℂ) ^ 2) k ≠ 0 := by
    simpa only [← ofReal_pow] using qPochhammer_ne_zero_of_im_ne_zero (q ^ 2) hb k
  refine ⟨ha0, ?_, ?_, ?_⟩
  · intro k he
    exact hi (by rw [he]; simp only [← ofReal_pow, ofReal_im])
  · intro k _
    apply hprod
    simp only [← ofReal_pow, div_ofReal_im, ne_eq, div_eq_zero_iff]
    exact not_or.mpr ⟨hi, pow_ne_zero _ (pow_ne_zero _ hq0)⟩
  · intro k _
    apply hprod
    simp only [← ofReal_pow, div_ofReal_im, mul_im, ofReal_re, ofReal_im,
      mul_zero, zero_add, ne_eq, div_eq_zero_iff, mul_eq_zero]
    exact not_or.mpr ⟨not_or.mpr ⟨ha, pow_ne_zero _ hq0⟩,
      pow_ne_zero _ (pow_ne_zero _ hq0)⟩
/-- Nonreal parameters give the q-Szegő moment cancellation without removable factors. -/
private theorem integral_monomial_weight {q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    {a : ℂ} (ha : a.im ≠ 0) (haq : ‖a * q‖ < 1) {n j : ℕ} (hj : j < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      fourier (j : ℤ) x * weight a q (fourier 1 x) ∂AddCircle.haarAddCircle = 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have hQ : ‖(q : ℂ) ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg (q : ℂ)) hqc (by norm_num : 2 ≠ 0)
  obtain ⟨ha0, hupper, hA, hB⟩ := regular_of_im_ne_zero hq0.ne' ha n j
  exact integral_monomial ha0 (ofReal_ne_zero.mpr hq0.ne') hj hA hB
    (fun k _ => qPochhammer_self_ne_zero hQ k) (continuous_weight hqc haq) _
    (fun k => fourier_weight ha0 (ofReal_ne_zero.mpr hq0.ne') hqc haq hupper k)

/-- Distinct q-Szegő polynomials are bilinearly orthogonal at every nonreal parameter. -/
private theorem integral_polynomials_nonreal {q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    {a : ℂ} (ha : a.im ≠ 0) (haq : ‖a * q‖ < 1) {m n : ℕ} (hmn : m < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)
        ∂AddCircle.haarAddCircle = 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have hcont : Continuous (fun x : AddCircle (2 * Real.pi) =>
      szegoAskeyQ a q n ((fourier 1 x)⁻¹)) := by
    have hi := (fourier (T := 2 * Real.pi) 1).continuous.inv₀ (fun _ => Circle.coe_ne_zero _)
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((hi.div_const (q : ℂ)).pow k)
  have hid (x : AddCircle (2 * Real.pi)) :
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x) =
      ∑ j ∈ range (m + 1),
        (qPochhammer (a * (q : ℂ) ^ 2) ((q : ℂ) ^ 2) j *
          qPochhammer a ((q : ℂ) ^ 2) (m - j) /
            (qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) j *
              qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (m - j)) * (q : ℂ)⁻¹ ^ j) *
          (szegoAskeyQ a q n ((fourier 1 x)⁻¹) * fourier (j : ℤ) x *
            weight a q (fourier 1 x)) := by
    rw [szegoAskeyQ]
    simp only [sum_mul]
    apply sum_congr rfl
    intro j _
    have hp : (fourier 1 x) ^ j = fourier (j : ℤ) x := by
      simp only [fourier_apply, AddCircle.toCircle_zsmul, one_zsmul, zpow_natCast, Circle.coe_pow]
    rw [div_pow, hp]
    ring
  simp_rw [hid]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro j hj
    rw [integral_const_mul, integral_monomial_weight hq0 hq ha haq
      (by have := mem_range.mp hj; omega), mul_zero]
  · intro j _
    exact ((hcont.mul (fourier (j : ℤ)).continuous).mul (continuous_weight hqc haq)).const_mul _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
/-- The bilinear q-Szegő integral is continuous throughout its full parameter disk. -/
private theorem continuousOn_integral_polynomials {q : ℂ} (hq : ‖q‖ < 1) (m n : ℕ) :
    ContinuousOn (fun a : ℂ => ∫ x : AddCircle (2 * Real.pi),
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x) ∂AddCircle.haarAddCircle) {a : ℂ | ‖a * q‖ < 1} := by
  let U := {a : ℂ | ‖a * q‖ < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  have hQ : ‖q ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hc (k : ℕ) : Continuous (fun a : ℂ => qPochhammer a (q ^ 2) k) := by
    simp_rw [qPochhammer_eq_prod]
    fun_prop
  have hZ : Continuous (fun p : U × AddCircle (2 * Real.pi) => fourier 1 p.2) :=
    (fourier 1).continuous.comp continuous_snd
  have hZi := hZ.inv₀ (fun _ => Circle.coe_ne_zero _)
  have hleft (r : ℕ) : Continuous (fun p : U × AddCircle (2 * Real.pi) =>
      szegoAskeyQ p.1 q r (fourier 1 p.2)) := by
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact (((hc k).comp (by fun_prop)).mul ((hc (r - k)).comp (by fun_prop))).div_const _
      |>.mul ((hZ.div_const q).pow k)
  have hright (r : ℕ) : Continuous (fun p : U × AddCircle (2 * Real.pi) =>
      szegoAskeyQ p.1 q r ((fourier 1 p.2)⁻¹)) := by
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact (((hc k).comp (by fun_prop)).mul ((hc (r - k)).comp (by fun_prop))).div_const _
      |>.mul ((hZi.div_const q).pow k)
  have hP := (differentiable_qPochhammerInf_left hQ).continuous
  have hW : Continuous (fun p : U × AddCircle (2 * Real.pi) => weight p.1 q (fourier 1 p.2)) := by
    apply ((hP.comp (continuous_const.mul hZ)).mul
      (hP.comp (continuous_const.div hZ (fun _ => Circle.coe_ne_zero _)))).div
        ((hP.comp (by fun_prop)).mul (hP.comp
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div hZ
            (fun _ => Circle.coe_ne_zero _))))
    intro p
    have hz : ‖(fourier 1 p.2 : ℂ)‖ = 1 := Circle.norm_coe _
    have ha : ‖(p.1 : ℂ) * q‖ < 1 := p.1.property
    dsimp only [Function.comp_apply, Pi.mul_apply]
    exact mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one
        (by simpa only [norm_mul, hz, mul_one] using ha) hQ)
      (qPochhammerInf_ne_zero_of_norm_lt_one
        (by simpa only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, norm_div, hz,
          div_one] using ha) hQ)
  have hI := continuous_parametric_integral_of_continuous
    (μ := AddCircle.haarAddCircle)
    (f := fun a : U => fun x : AddCircle (2 * Real.pi) =>
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x)) ((hleft m).mul (hright n) |>.mul hW)
      (s := Set.univ) isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict, Set.domRestrict_def]
  simpa only [Measure.restrict_univ, U] using hI
/-- Continuity removes all exceptional factors, including the zero parameter. -/
private theorem integral_polynomials_ofReal {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)
        ∂AddCircle.haarAddCircle = 0 := by
  let F := fun a : ℂ => ∫ x : AddCircle (2 * Real.pi),
    szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      weight a q (fourier 1 x) ∂AddCircle.haarAddCircle
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have haqc : ‖(a : ℂ) * q‖ < 1 := by
    simpa only [← ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using haq
  have hU : IsOpen {b : ℂ | ‖b * q‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hc : ContinuousAt F (a : ℂ) :=
    (continuousOn_integral_polynomials hqc m n).continuousAt (hU.mem_nhds haqc)
  have ht : Tendsto (fun t : ℝ => (a : ℂ) + I * t) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by
    have h : ContinuousAt (fun t : ℝ => (a : ℂ) + I * t) 0 := by fun_prop
    simpa only [ofReal_zero, mul_zero, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => F ((a : ℂ) + I * t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    have hev := ht.eventually (hU.mem_nhds haqc)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hpos
    exact integral_polynomials_nonreal hq0 hq
      (by simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
        zero_mul, one_mul, zero_add] using ne_of_gt hpos) ht hmn
  exact tendsto_nhds_unique (hc.tendsto.comp ht) (tendsto_const_nhds.congr' heq.symm)
/-- Conjugation of the q-Szegő polynomial with real parameters acts on its argument. -/
private theorem star_polynomial (a q : ℝ) (n : ℕ) (z : ℂ) :
    star (szegoAskeyQ a q n z) = szegoAskeyQ a q n (star z) := by
  simp only [szegoAskeyQ, qPochhammer_eq_prod, star_sum, star_mul, star_div₀,
    star_pow, star_prod, star_sub, star_one, Complex.star_def,
    Complex.conj_ofReal, mul_comm, mul_assoc]

/-- On the unit circle, the bilateral q-Szegő weight is a squared norm. -/
private theorem weight_eq_norm_sq (a q : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    weight a q z =
      ((‖qPochhammerInf (q * z) (q ^ 2) /
        qPochhammerInf (a * q * z) (q ^ 2)‖ ^ 2 : ℝ) : ℂ) := by
  have hzc : (starRingEnd ℂ) z = z⁻¹ := by
    apply (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, ofReal_one,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num))]
  have hc (b : ℝ) :
      (starRingEnd ℂ) (qPochhammerInf (b * z) ((q : ℂ) ^ 2)) =
        qPochhammerInf (b / z) ((q : ℂ) ^ 2) := by
    rw [conj_qPochhammerInf, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_ofReal, hzc, ← div_eq_mul_inv]
  have hh := Complex.mul_conj
    (qPochhammerInf (q * z) ((q : ℂ) ^ 2) /
      qPochhammerInf ((a : ℂ) * q * z) ((q : ℂ) ^ 2))
  rw [Complex.normSq_eq_norm_sq] at hh
  rw [weight_def, ← hh, map_div₀, hc q]
  have hca := hc (a * q)
  simp only [ofReal_mul] at hca
  rw [hca]
  ring

/-- Haar orthogonality gives angular orthogonality in increasing degree. -/
private theorem angular_integral_of_lt {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m < n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  have hfour (θ : ℝ) : fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
      exp (I * θ) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  have hzero := integral_polynomials_ofReal hq0 hq haq hmn
  rw [AddCircle.integral_haarAddCircle] at hzero
  have hvol : (∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)) = 0 := by
    exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by positivity))
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0] at hvol
  simp only [zero_add] at hvol
  convert hvol using 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [hfour, star_polynomial]
  have hz : ‖exp (I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hzc : star (exp (I * (θ : ℂ))) = (exp (I * (θ : ℂ)))⁻¹ := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_neg]
    congr 1
    ring
  rw [hzc, weight_eq_norm_sq a q hz]

/-- The q-Szegő polynomials are orthogonal for every admissible real parameter. -/
private theorem angular_integral {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact angular_integral_of_lt hq0 hq haq h
  · have he := congrArg (starRingEnd ℂ) (angular_integral_of_lt hq0 hq haq h)
    rw [← intervalIntegral.intervalIntegral_conj] at he
    simpa only [map_zero, map_mul, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal, mul_comm] using he

end SzegoAskeyQOrthogonality

/-- Orthogonality of the `q`-Szegő–Askey polynomials on the unit circle (DLMF 18.33.16). -/
@[dlmf 18.33.E16]
theorem szegoAskeyQ_orthogonal {a q : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : |a * q| < 1) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  exact SzegoAskeyQOrthogonality.angular_integral hq hq1 ha hmn


end DLMF.OrthogonalPolynomials
