/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussEquation
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Hypergeometric.Solutions.Connections
import DLMF.Hypergeometric.Solutions.Equation
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries

/-!
# Linear and terminating transformations of `₂F₁` (DLMF §15.8(i)–(ii))

Regularized linear transformations, terminating reciprocal formulas and Gauss's quadratic
transformation.

## Main results

* `regularized_euler`, `regularized_pfaff`: Euler's and Pfaff's transformations in the
  regularized normalization, DLMF 15.8.1 (and 15.8.12).
* `regularized_connection_one_div_one_sub`, `regularized_connection_one_sub`,
  `regularized_connection_one_sub_recip`: the connection formulas DLMF 15.8.3–15.8.5.
* `terminating_reciprocal`, `terminating_reciprocal_one_sub`, `terminating_one_sub_recip`,
  `terminating_one_sub`: terminating transformations, DLMF 15.8.6–15.8.7.
* `eq_ordinaryHypergeometric_of_gaussOperator`: uniqueness of the analytic solution of the
  Gauss equation at the origin.
* `gauss_quadratic`: Gauss's quadratic transformation, DLMF 15.8.18 (AAR (3.1.3)).

-/

public section

open Complex Filter

open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.Hypergeometric

/-- Euler's transformation DLMF 15.8.1 for the regularized series: for `‖z‖ < 1`,
`𝐅(a, b; c; z) = (1 - z)^(c-a-b) 𝐅(c - a, c - b; c; z)`. -/
@[dlmf 15.8.E1]
theorem regularized_euler (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      (1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c z :=
  regularizedGaussHypergeometricFun_euler a b c hz

/-- Pfaff's transformation DLMF 15.8.1 for the regularized series: for `‖z‖ < 1` and
`‖z/(z - 1)‖ < 1`, `𝐅(a, b; c; z) = (1 - z)^(-a) 𝐅(a, c - b; c; z/(z - 1))`. -/
@[dlmf 15.8.E1]
theorem regularized_pfaff (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (ht : ‖z / (z - 1)‖ < 1) :
    regularizedGaussHGFun a b c z =
      (1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1)) :=
  regularizedGaussHypergeometricFun_pfaff a b c hz ht

/-- Connection to the variable `1 - z`, DLMF 15.8.4: for `‖z‖ < 1` and `‖1 - z‖ < 1`,
`(sin(π(c - a - b))/π) 𝐅(a, b; c; z) = 𝐅(a, b; a + b - c + 1; 1 - z)/(Γ(c - a) Γ(c - b))
- (1 - z)^(c-a-b)/(Γ(a) Γ(b)) 𝐅(c - a, c - b; c - a - b + 1; 1 - z)`, for all parameters. -/
@[dlmf 15.8.E4]
theorem regularized_connection_one_sub (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (ht : ‖1 - z‖ < 1) :
    sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a b (a + b - c + 1) (1 - z) / (Gamma (c - a) * Gamma (c - b)) -
          (1 - z) ^ (c - a
        - b) / (Gamma a * Gamma b) *
            regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have h := connLhs_eq_connRhs a b c (z := z) ⟨hz, ht⟩
  simp only [connLhs, connRhs] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z =
    (sin (Real.pi * (c - a - b)) * regularizedGaussHGFun a b c z) / Real.pi by ring, h]
  field_simp

/-- Connection to the variable `1/(1 - z)`, DLMF 15.8.3: for `‖z‖ < 1` and `‖1/(1 - z)‖ < 1`,
`(sin(π(b - a))/π) 𝐅(a, b; c; z)` is
`(1 - z)^(-a)/(Γ(b) Γ(c - a)) 𝐅(a, c - b; a - b + 1; 1/(1 - z))
- (1 - z)^(-b)/(Γ(a) Γ(c - b)) 𝐅(b, c - a; b - a + 1; 1/(1 - z))`, for all parameters. -/
@[dlmf 15.8.E3]
theorem regularized_connection_one_div_one_sub
    (a b c : ℂ)
    {z : ℂ}
    (hz : ‖z‖ < 1)
    (ht : ‖1 /
    (1 - z)‖ < 1) :
    sin (Real.pi * (b - a)) / Real.pi * regularizedGaussHGFun a b c z =
      (1 - z) ^ (-a) / (Gamma b * Gamma (c - a)) *
          regularizedGaussHGFun a (c - b) (a - b + 1) (1 / (1 - z))
        - (1 - z) ^ (-b) / (Gamma a * Gamma (c - b)) *
            regularizedGaussHGFun b (c - a) (b - a + 1) (1 / (1 -
        z)) := by
  have h1z : 1 - z ≠ 0 := by
    intro h
    have h1 : z = 1 := by linear_combination -h
    rw [h1] at hz
    simp at hz
  have hz1 : z - 1 ≠ 0 := by intro h; apply h1z; linear_combination -h
  have hw : 1 < ‖1 - z‖ := by
    rw [norm_div, norm_one, div_lt_iff₀ (norm_pos_iff.mpr h1z)] at ht
    linarith
  have hu : ‖z / (z - 1)‖ < 1 := by
    rw [norm_div, norm_sub_rev, div_lt_one (by linarith)]
    linarith
  have h1u : 1 - z / (z - 1) = 1 / (1 - z) := by
    field_simp
    ring
  have hslit : 1 - z ∈ slitPlane := by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (re_le_norm z).trans_lt hz
    simp only [sub_re, one_re]
    linarith
  have key := regularized_connection_one_sub a (c - b) c (z := z / (z - 1)) hu (by rwa [h1u])
  rw [show c - a - (c - b) = b - a by ring, show c - (c - b) = b by ring,
    show a + (c - b) - c + 1 = a - b + 1 by ring, show b - a + 1 = b - a + 1 by ring, h1u,
    regularizedGaussHGFun_symm (c - a) b] at key
  rw [regularized_pfaff a b c hz hu]
  have hp : (1 - z) ^ (-a) * (1 / (1 - z)) ^ (b - a) = (1 - z) ^ (-b) := by
    rw [one_div, inv_cpow _ _ (by
      intro h
      rcases mem_slitPlane_iff.mp hslit with h' | h'
      · rw [arg_eq_pi_iff] at h; linarith [h.1]
      · rw [arg_eq_pi_iff] at h; exact h' h.2), ← cpow_neg, ← cpow_add _ _ h1z]
    ring_nf
  calc sin (Real.pi * (b - a)) / Real.pi * ((1 - z) ^ (-a) *
        regularizedGaussHGFun a (c - b) c (z / (z - 1)))
      = (1 - z) ^ (-a) * (sin (Real.pi * (b - a)) / Real.pi *
        regularizedGaussHGFun a (c - b) c (z / (z - 1))) := by ring
    _ = _ := by
      rw [key, ← hp]
      ring

/-- Connection to the variable `1 - 1/z`, DLMF 15.8.5: for `‖z‖ < 1` and `‖1 - 1/z‖ < 1`,
`(sin(π(c - a - b))/π) 𝐅(a, b; c; z)` is
`z^(-a)/(Γ(c - a) Γ(c - b)) 𝐅(a, a - c + 1; a + b - c + 1; 1 - 1/z)
- (1 - z)^(c-a-b) z^(a-c)/(Γ(a) Γ(b)) 𝐅(c - a, 1 - a; c - a - b + 1; 1 - 1/z)`. -/
@[dlmf 15.8.E5]
theorem regularized_connection_one_sub_recip
    (a b c : ℂ)
    {z : ℂ}
    (hz : ‖z‖ < 1)
    (ht : ‖1 - 1 / z‖ < 1) :
    sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z =
      z ^ (-a) / (Gamma (c - a) * Gamma (c - b)) *
          regularizedGaussHGFun a (a - c + 1) (a + b - c + 1) (1 -
        1 / z) - (1 - z) ^ (c - a - b) * z ^ (a - c) / (Gamma a * Gamma b) *
            regularizedGaussHGFun (c - a)
        (1 - a) (c - a - b + 1) (1 - 1 / z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at ht
  have hlt : ‖1 - z‖ < ‖z‖ := by
    have : ‖(z - 1) / z‖ < 1 := by
      rw [show (z - 1) / z = 1 - 1 / z by field_simp]; exact ht
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz0), norm_sub_rev] at this
    exact this
  have hw : ‖1 - z‖ < 1 := hlt.trans hz
  have hmap : (1 - z) / (1 - z - 1) = 1 - 1 / z := by
    rw [show (1 : ℂ) - z - 1 = -z by ring]
    field_simp
    ring
  have hw' : ‖(1 - z) / (1 - z - 1)‖ < 1 := by rwa [hmap]
  have key := regularized_connection_one_sub a b c hz hw
  rw [regularized_pfaff a b (a + b - c + 1) hw hw', regularized_pfaff (c - a) (c - b)
    (c - a - b + 1) hw hw', hmap, sub_sub_cancel, show a + b - c + 1 - b = a - c + 1 by ring,
    show c - a - b + 1 - (c - b) = 1 - a by ring, show -(c - a) = a - c by ring] at key
  rw [key]
  ring

/-- Reflection of Pochhammer symbols: `(1-y-n)_n = (-1)^n (y)_n`. -/
theorem pochhammer_one_sub_sub (y : ℂ) (n : ℕ) : pochhammer (1 - y - n) n = (-1 : ℂ) ^ n *
    pochhammer y n :=
  pochhammer_reflect y n

/-- Reversal of a terminating series, DLMF 15.8.6: for `c` and `1 - b - m` not non-positive integers
and `z ≠ 0`, `₂F₁(-m, b; c; z) = (b)ₘ/(c)ₘ (-z)^m ₂F₁(-m, 1 - c - m; 1 - b - m; 1/z)`. -/
@[dlmf 15.8.E6]
theorem terminating_reciprocal
    {b c z : ℂ}
    (m : ℕ)
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, 1 - b - m ≠ -(k : ℂ))
    (hz : z ≠ 0) :
    ₂F₁ (-m : ℂ) b c z =
      pochhammer b m / pochhammer c m * (-z) ^ m *
          ₂F₁ (-m : ℂ) (1 - c - m) (1 - b - m) (1 / z) := by
  have hcm := pochhammer_ne_zero_of_not_neg_nat hc m
  rw [ordinaryHypergeometric_eq_sum_neg_nat, ordinaryHypergeometric_eq_sum_neg_nat,
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, gaussHypergeometricCoeff_neg_nat,
                                      gaussHypergeometricCoeff_neg_nat,
    Nat.choose_symm hkm]
  have hmk : m - (m - k) = k := by omega
  have hc1 := pochhammer_one_sub_sub_mul (x := c) (Nat.sub_le m k)
  have hb1 := pochhammer_one_sub_sub_mul (x := b) (Nat.sub_le m k)
  rw [hmk] at hc1 hb1
  have hbk : pochhammer (1 - b - m) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat ht k
  have hck : pochhammer c (m - k) ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc (m - k)
  have hpm : (-1 : ℂ) ^ m = (-1) ^ (m - k) * (-1) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hzm : z ^ m = z ^ (m - k) * z ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [neg_pow z, hpm, hzm, one_div, inv_pow]
  field_simp
  linear_combination (m.choose k : ℂ) * pochhammer c m * hb1 -
    (m.choose k : ℂ) * pochhammer b m * ((-1 : ℂ) ^ k) ^ 2 * hc1 -
    (m.choose k : ℂ) * (-1 : ℂ) ^ k * pochhammer b m * pochhammer c m * hsq

/-- Pfaff's transformation for a terminating series, for every `w ≠ 1`. -/
theorem terminating_pfaff (m : ℕ) {b c w : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hw : w ≠ 1) :
    ₂F₁ (-m : ℂ) b c w = (1 - w) ^ m * ₂F₁ (-m : ℂ) (c - b) c (w / (w - 1)) := by
  set Q : ℂ → ℂ := fun v => ∑ k ∈ Finset.range (m + 1),
    gaussHypergeometricCoeff (-m : ℂ) (c - b) c k * (-1 : ℂ) ^ k * v ^ k * (1 - v) ^ (m - k) with hQ
  have hQeq (v : ℂ) (hv : v ≠ 1) :
      (1 - v) ^ m * ₂F₁ (-m : ℂ) (c - b) c (v / (v - 1)) = Q v := by
    have hv1 : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    rw [ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show v / (v - 1) = -v / (1 - v) by rw [show v - 1 = -(1 - v) by ring, div_neg, neg_div],
      div_pow, neg_pow v, show (1 - v) ^ m = (1 - v) ^ (m - k) * (1 - v) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkm]]
    field_simp
  have hP : AnalyticOnNhd ℂ (fun v : ℂ => ₂F₁ (-m : ℂ) b c v) Set.univ := by
    have : (fun v : ℂ => ₂F₁ (-m : ℂ) b c v) =
        fun v => ∑ k ∈ Finset.range (m + 1), gaussHypergeometricCoeff (-(m : ℂ)) b c k * v ^ k := by
      funext v
      exact ordinaryHypergeometric_eq_sum_neg_nat m b c v
    rw [this]
    exact fun v _ => (Differentiable.analyticAt (by fun_prop) v)
  have hQa : AnalyticOnNhd ℂ Q Set.univ := fun v _ =>
    (Differentiable.analyticAt (by simp only [hQ]; fun_prop) v)
  have hball : Set.EqOn (fun v : ℂ => ₂F₁ (-m : ℂ) b c v) Q (Metric.ball 0 (1 / 2)) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv1 : v ≠ 1 := by rintro rfl; norm_num at hv
    have hn : 1 / 2 < ‖v - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) v
      rw [norm_one, norm_sub_rev] at this
      linarith
    have hvn : ‖v / (v - 1)‖ < 1 := by
      rw [norm_div, div_lt_one (by linarith)]
      linarith
    simp only
    rw [pfaff_transformation_of_ne_neg_nat hc (by linarith) hvn, show -(-(m : ℂ)) = m by ring,
      ← hQeq v hv1]
    norm_cast
  have hall := eq_of_analyticOnNhd_univ_of_eqOn hP hQa Metric.isOpen_ball
    ⟨0, by simp⟩ hball
  rw [hQeq w hw]
  exact congrFun hall w

/-- DLMF 15.8.6 in the variable `1/(1 - z)`: for `c` and `1 - b - m` not non-positive integers and
`z ≠ 1`, `₂F₁(-m, b; c; z) = (b)ₘ/(c)ₘ (1 - z)^m ₂F₁(-m, c - b; 1 - b - m; 1/(1 - z))`. -/
@[dlmf 15.8.E6]
theorem terminating_reciprocal_one_sub
    {b c z : ℂ}
    (m : ℕ)
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, 1 - b - m ≠ -(k : ℂ))
    (hz : z ≠ 1) :
    ₂F₁ (-m : ℂ) b c z =
      pochhammer b m / pochhammer c m * (1 - z) ^ m *
          ₂F₁ (-m : ℂ) (c - b) (1 - b - m) (1 / (1 - z)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hbm : pochhammer b m ≠ 0 := by
      intro h
      apply pochhammer_ne_zero_of_not_neg_nat ht m
      rw [pochhammer_one_sub_sub, h, mul_zero]
    rw [ordinaryHypergeometric_zero, sub_zero, div_one, one_pow, mul_one, chu_vandermonde m ht,
      show 1 - b - m - (c - b) = 1 - c - m by ring, pochhammer_one_sub_sub, pochhammer_one_sub_sub]
    field_simp [pochhammer_ne_zero_of_not_neg_nat hc m]
  · rw [terminating_reciprocal m hc ht hz0,
      terminating_pfaff m ht (by
        intro h
        apply hz
        field_simp at h
        exact h.symm),
      show 1 - b - m - (1 - c - m) = c - b by ring,
      show 1 / z / (1 / z - 1) = 1 / (1 - z) by
        have : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
        field_simp]
    rw [← mul_assoc, mul_assoc (pochhammer b m / pochhammer c m), ← mul_pow,
      show -z * (1 - 1 / z) = 1 - z by field_simp; ring]

/-- DLMF 15.8.7 in the variable `1 - 1/z`: for `c` and `b - c - m + 1` not non-positive integers and
`z ≠ 0`, `₂F₁(-m, b; c; z) = (c - b)ₘ/(c)ₘ z^m ₂F₁(-m, 1 - c - m; b - c - m + 1; 1 - 1/z)`. -/
@[dlmf 15.8.E7]
theorem terminating_one_sub_recip
    {b c z : ℂ}
    (m : ℕ)
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, b - c - m + 1 ≠ -(k : ℂ))
    (hz : z ≠ 0) :
    ₂F₁ (-m : ℂ) b c z =
      pochhammer (c - b) m / pochhammer c m * z ^ m *
          ₂F₁ (-m : ℂ) (1 - c - m) (b - c - m + 1) (1 - 1 / z) := by
  by_cases hz1 : z = 1
  · subst hz1
    rw [chu_vandermonde m hc, div_one, sub_self, ordinaryHypergeometric_zero, one_pow]
    ring
  · have hu0 : z / (z - 1) ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz1)
    have ht' : ∀ k : ℕ, 1 - (c - b) - m ≠ -(k : ℂ) := by
      simpa [show ∀ x : ℂ, b - c - m + 1 = x ↔ 1 - (c - b) - m = x from fun x => by
        constructor <;> intro h <;> linear_combination h] using ht
    rw [terminating_pfaff m hc hz1, terminating_reciprocal m hc ht' hu0,
      show 1 - (c - b) - m = b - c - m + 1 by ring,
      show 1 / (z / (z - 1)) = 1 - 1 / z by field_simp,
      show (1 - z) ^ m * (pochhammer (c - b) m / pochhammer c m * (-(z / (z - 1))) ^ m *
          ₂F₁ (-(m : ℂ)) (1 - c - m) (b - c - m + 1) (1 - 1 / z)) =
        pochhammer (c - b) m / pochhammer c m * ((1 - z) * -(z / (z - 1))) ^ m *
          ₂F₁ (-(m : ℂ)) (1 - c - m) (b - c - m + 1) (1 - 1 / z) by rw [mul_pow]; ring,
      show (1 - z) * -(z / (z - 1)) = z by
        have : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        field_simp
        ring]

/-- DLMF 15.8.7 in the variable `1 - z`: for `c` and `b - c - m + 1` not non-positive integers,
`₂F₁(-m, b; c; z) = (c - b)ₘ/(c)ₘ ₂F₁(-m, b; b - c - m + 1; 1 - z)` for every `z`. -/
@[dlmf 15.8.E7]
theorem terminating_one_sub
    {b c z : ℂ}
    (m : ℕ)
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, b - c - m + 1 ≠ -(k : ℂ)) :
    ₂F₁ (-m : ℂ) b c z =
      pochhammer (c - b) m / pochhammer c m * ₂F₁ (-m : ℂ) b (b - c - m + 1) (1 - z) := by
  have hCm : pochhammer (c - b) m ≠ 0 := by
    intro h
    apply pochhammer_ne_zero_of_not_neg_nat ht m
    rw [show b - c - m + 1 = 1 - (c - b) - m by ring, pochhammer_one_sub_sub, h, mul_zero]
  by_cases hz0 : z = 0
  · subst hz0
    rw [ordinaryHypergeometric_zero, sub_zero, chu_vandermonde m ht,
      show b - c - m + 1 - b = 1 - c - m by ring, show b - c - m + 1 = 1 - (c - b) - m by ring,
      pochhammer_one_sub_sub, pochhammer_one_sub_sub]
    field_simp [pochhammer_ne_zero_of_not_neg_nat hc m]
  · rw [terminating_one_sub_recip m hc ht hz0, terminating_pfaff m ht (by
        intro h
        have h' : (1 : ℂ) / z = 0 := by linear_combination -h
        simp [hz0] at h'),
      show b - c - m + 1 - (1 - c - m) = b by ring,
      show (1 - 1 / z) / (1 - 1 / z - 1) = 1 - z by field_simp; ring,
      show (1 : ℂ) - (1 - 1 / z) = 1 / z by ring]
    rw [show pochhammer (c - b) m / pochhammer c m * z ^ m *
        ((1 / z) ^ m * ₂F₁ (-(m : ℂ)) b (b - c - m + 1)
        (1 - z)) = pochhammer (c - b) m / pochhammer c m * (z * (1 / z)) ^ m *
          ₂F₁ (-(m : ℂ)) b (b - c - m + 1) (1 - z) by rw [mul_pow]; ring,
      mul_one_div_cancel hz0, one_pow, mul_one]

/-! ### Uniqueness at the origin and Gauss's quadratic transformation -/

/-- An analytic solution of the Gauss equation near the origin with value `1` there is
`₂F₁(a,b;c;·)`, when `c` is not a nonpositive integer. -/
theorem eq_ordinaryHypergeometric_of_gaussOperator {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r))
    (hode : ∀ w ∈ Metric.ball (0 : ℂ) r, gaussOperator a b c g w = 0) (h0 : g 0 = 1) :
    ∀ w ∈ Metric.ball (0 : ℂ) r, g w = ₂F₁ a b c w := by
  have hU : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖w‖ < 1 := fun w hw =>
    lt_of_lt_of_le (by simpa using hw) hr1
  have hF : AnalyticOnNhd ℂ (₂F₁ a b c : ℂ → ℂ) (Metric.ball 0 r) := fun w hw =>
    analyticAt_ordinaryHypergeometric (hU w hw)
  have hFode : ∀ w ∈ Metric.ball (0 : ℂ) r, gaussOperator a b c (₂F₁ a b c : ℂ → ℂ) w = 0 :=
    fun w hw => gaussOperator_ordinaryHypergeometric hc (hU w hw)
  have h0U : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hall (n : ℕ) : iteratedDeriv n g 0 = iteratedDeriv n (₂F₁ a b c) 0 := by
    induction n with
    | zero => simp [h0, ordinaryHypergeometric_zero]
    | succ n ih =>
      have hg' := gaussOperator_iteratedDeriv Metric.isOpen_ball hg hode n 0 h0U
      have hF' := gaussOperator_iteratedDeriv Metric.isOpen_ball hF hFode n 0 h0U
      have hcn : (n : ℂ) + c ≠ 0 := by
        simpa only [ne_eq, eq_neg_iff_add_eq_zero, add_comm] using hc n
      have hm : ((n : ℂ) + c) * (iteratedDeriv (n + 1) g 0 -
          iteratedDeriv (n + 1) (₂F₁ a b c) 0) = 0 := by
        linear_combination hg' - hF' -
          (-((n : ℂ) * (n - 1)) - n * (a + b + 1) - a * b) * ih
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hcn)
  have hp := (hg 0 h0U).hasFPowerSeriesAt
  have hq := (hF 0 h0U).hasFPowerSeriesAt
  simp_rw [hall] at hp
  have hev : g =ᶠ[𝓝 0] ₂F₁ a b c := by
    filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with w hw₁ hw₂
    exact hw₁.unique hw₂
  exact hg.eqOn_of_preconnected_of_eventuallyEq hF (convex_ball 0 r).isPreconnected h0U hev

/-- Principal square root of a square in the right half-plane. -/
theorem sq_cpow_half {x : ℂ} (hx : 0 < x.re) : (x ^ 2) ^ (1 / 2 : ℂ) = x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have harg : |x.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hsq : x ^ 2 = exp (2 * log x) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, exp_nat_mul, exp_log hx0]
  have hlog : log (x ^ 2) = 2 * log x := by
    rw [hsq, log_exp]
    · simp only [mul_im, log_im, re_ofNat, im_ofNat, zero_mul, add_zero]
      have := (abs_lt.mp harg).1
      linarith
    · simp only [mul_im, log_im, re_ofNat, im_ofNat, zero_mul, add_zero]
      have := (abs_lt.mp harg).2
      linarith
  rw [cpow_def_of_ne_zero (pow_ne_zero 2 hx0), hlog,
    show 2 * log x * (1 / 2) = log x by ring, exp_log hx0]

/-- The principal square root of a point of the right half-plane lies in the right half-plane. -/
theorem re_cpow_half_pos {y : ℂ} (hy : 0 < y.re) : 0 < (y ^ (1 / 2 : ℂ)).re := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have harg : |y.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [cpow_def_of_ne_zero hy0, exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [mul_im, log_im, log_re, one_div, inv_re, inv_im, re_ofNat, im_ofNat]
  have h1 := (abs_lt.mp harg).1
  have h2 := (abs_lt.mp harg).2
  constructor <;> norm_num <;> nlinarith [Real.pi_pos]

/-- `(y^{1/2})² = y` for `y ≠ 0`. -/
theorem cpow_half_sq {y : ℂ} (hy : y ≠ 0) : (y ^ (1 / 2 : ℂ)) ^ 2 = y := by
  rw [sq, ← cpow_add _ _ hy]
  norm_num

/-- The quadratic lobe `Re z < 1/2`, `‖4z(1-z)‖ < 1` lies in the unit disk. -/
theorem norm_lt_one_of_quadratic_lobe {z : ℂ} (hre : z.re < 1 / 2)
    (hzt : ‖4 * z * (1 - z)‖ < 1) : ‖z‖ < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 / 2 < ‖1 - z‖ := by
    have := re_le_norm (1 - z)
    simp only [sub_re, one_re] at this
    linarith
  rw [norm_mul, norm_mul] at hzt
  have : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [this] at hzt
  nlinarith [norm_nonneg z, norm_nonneg (1 - z)]

/-- The inverse of the quadratic map `z ↦ 4z(1-z)` on the unit disk. -/
theorem quadratic_lobe_of_mem_ball {w : ℂ} (hw : ‖w‖ < 1) :
    let z := (1 - (1 - w) ^ (1 / 2 : ℂ)) / 2
    ‖z‖ < 1 ∧ ‖4 * z * (1 - z)‖ < 1 ∧ z.re < 1 / 2 ∧ 4 * z * (1 - z) = w := by
  intro z
  have hre1 : 0 < (1 - w).re := by
    have := (re_le_norm w).trans_lt hw
    simp only [sub_re, one_re]
    linarith
  have h1w : 1 - w ≠ 0 := by rintro h; rw [h] at hre1; simp at hre1
  have hsq := cpow_half_sq h1w
  have hzw : 4 * z * (1 - z) = w := by
    simp only [z]
    linear_combination -hsq
  have hzre : z.re < 1 / 2 := by
    have := re_cpow_half_pos hre1
    simp only [z, div_re, sub_re, one_re, re_ofNat, im_ofNat, normSq_ofNat]
    norm_num
    linarith
  refine ⟨norm_lt_one_of_quadratic_lobe hzre (by rw [hzw]; exact hw), by rw [hzw]; exact hw,
    hzre, hzw⟩

/-- Gauss's quadratic transformation, AAR (3.1.3), on the component containing zero. -/
@[dlmf 15.8.E18]
theorem gauss_quadratic {a b z : ℂ}
    (hc : ∀ k : ℕ, a + b + 1 / 2 ≠ -(k : ℂ))
    (hz : ‖z‖ < 1) (hzt : ‖4 * z * (1 - z)‖ < 1) (hre : z.re < 1 / 2) :
    ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) z =
      ₂F₁ a b (a + b + 1 / 2) (4 * z * (1 - z)) := by
  set c := a + b + 1 / 2 with hcdef
  set G : ℂ → ℂ := fun w => ₂F₁ a b c (4 * w * (1 - w)) with hG
  have hφ : ∀ w : ℂ, HasDerivAt (fun w : ℂ => 4 * w * (1 - w)) (4 - 8 * w) w := by
    intro w
    exact (((hasDerivAt_id w).const_mul 4).mul
      ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w))).congr_deriv (by simp; ring)
  have hφa : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => 4 * w * (1 - w)) w := fun w =>
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
  -- Step 1: `G` solves the Gauss equation for `(2a, 2b, c)` near the origin.
  have hsmall : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), ‖4 * w * (1 - w)‖ < 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have : ‖1 - w‖ ≤ 1 + ‖w‖ := by
      have := norm_sub_le (1 : ℂ) w
      rwa [norm_one] at this
    nlinarith [norm_nonneg w, norm_nonneg (1 - w)]
  have hGan : AnalyticOnNhd ℂ G (Metric.ball 0 (1 / 8)) := fun w hw =>
    (analyticAt_ordinaryHypergeometric (hsmall w hw)).comp
      (f := fun v : ℂ => 4 * v * (1 - v)) (hφa w)
  have hGode : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), gaussOperator (2 * a) (2 * b) c G w = 0 := by
    intro w hw
    have hFw : AnalyticAt ℂ (₂F₁ a b c) (4 * w * (1 - w)) :=
      analyticAt_ordinaryHypergeometric (hsmall w hw)
    have hd1 : deriv G =ᶠ[𝓝 w] fun v => deriv (₂F₁ a b c) (4 * v * (1 - v)) * (4 - 8 * v) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
      exact ((analyticAt_ordinaryHypergeometric (hsmall v hv)).differentiableAt.hasDerivAt.comp
        v (hφ v)).deriv
    have hd2 : HasDerivAt (fun v => deriv (₂F₁ a b c) (4 * v * (1 - v)) * (4 - 8 * v))
        (iteratedDeriv 2 (₂F₁ a b c) (4 * w * (1 - w)) * (4 - 8 * w) * (4 - 8 * w) +
          deriv (₂F₁ a b c) (4 * w * (1 - w)) * (-8)) w := by
      have h1 := (hFw.deriv.differentiableAt.hasDerivAt).comp w (hφ w)
      have h2 : HasDerivAt (fun v : ℂ => 4 - 8 * v) (-8) w := by
        simpa using ((hasDerivAt_id w).const_mul 8).const_sub 4
      refine (h1.mul h2).congr_deriv ?_
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_apply]
    have hode := gaussOperator_ordinaryHypergeometric (a := a) (b := b) hc (hsmall w hw)
    simp only [gaussOperator] at hode ⊢
    rw [show iteratedDeriv 2 G w = deriv (deriv G) w by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero], hd1.deriv_eq, hd2.deriv, hd1.eq_of_nhds]
    simp only [hG]
    rw [hcdef] at hode ⊢
    linear_combination 4 * hode
  have hsmallEq := eq_ordinaryHypergeometric_of_gaussOperator
    (a := 2 * a) (b := 2 * b) (c := c) (by
      simpa [hcdef, show 2 * a + 2 * b = 2 * (a + b) by ring] using hc)
    (by norm_num) (by norm_num) hGan hGode (by simp [hG, ordinaryHypergeometric_zero])
  -- Step 2: extend along the lobe, the image of the unit disk under the inverse map.
  set D : Set ℂ := {w | ‖w‖ < 1 ∧ ‖4 * w * (1 - w)‖ < 1 ∧ w.re < 1 / 2} with hD
  have hDc : IsPreconnected D := by
    have himg : D = (fun w : ℂ => (1 - (1 - w) ^ (1 / 2 : ℂ)) / 2) '' Metric.ball 0 1 := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨4 * z * (1 - z), by simpa using h2, ?_⟩
        show (1 - (1 - 4 * z * (1 - z)) ^ (1 / 2 : ℂ)) / 2 = z
        rw [show 1 - 4 * z * (1 - z) = (1 - 2 * z) ^ 2 by ring,
          sq_cpow_half (by simp; linarith)]
        ring
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨h1, h2, h3, -⟩ := quadratic_lobe_of_mem_ball (by simpa using hw)
        exact ⟨h1, h2, h3⟩
    rw [himg]
    refine (convex_ball (0 : ℂ) 1).isPreconnected.image _ fun w hw => ?_
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hslit : 1 - w ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (Or.inl ?_)
      have := (re_le_norm w).trans_lt hw'
      simp only [sub_re, one_re]
      linarith
    exact ((continuousAt_const.sub ((continuousAt_cpow_const hslit).comp
      (continuousAt_const.sub continuousAt_id))).div_const 2).continuousWithinAt
  have hLan : AnalyticOnNhd ℂ (₂F₁ (2 * a) (2 * b) c : ℂ → ℂ) D := fun w hw =>
    analyticAt_ordinaryHypergeometric hw.1
  have hRan : AnalyticOnNhd ℂ G D := fun w hw =>
    (analyticAt_ordinaryHypergeometric hw.2.1).comp (f := fun v : ℂ => 4 * v * (1 - v)) (hφa w)
  have h0D : (0 : ℂ) ∈ D := by simp [hD]
  have hev : (₂F₁ (2 * a) (2 * b) c : ℂ → ℂ) =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with w hw
    exact (hsmallEq w hw).symm
  exact hLan.eqOn_of_preconnected_of_eventuallyEq hRan hDc h0D hev ⟨hz, hzt, hre⟩

/-- First derivative of `p · (F ∘ φ)` near a point, for analytic data. -/
theorem deriv_mul_comp_eventuallyEq {p φ F : ℂ → ℂ} {z : ℂ} (hp : AnalyticAt ℂ p z)
    (hφ : AnalyticAt ℂ φ z) (hF : AnalyticAt ℂ F (φ z)) :
    deriv (fun w => p w * F (φ w)) =ᶠ[𝓝 z]
      fun w => deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w) := by
  filter_upwards [hp.eventually_analyticAt, hφ.eventually_analyticAt,
    hφ.continuousAt.tendsto.eventually hF.eventually_analyticAt] with w h1 h2 h3
  exact (h1.differentiableAt.hasDerivAt.mul
    (h3.differentiableAt.hasDerivAt.comp w h2.differentiableAt.hasDerivAt)).deriv

/-- Second derivative of `p · (F ∘ φ)`, for analytic data. -/
theorem deriv_deriv_mul_comp {p φ F : ℂ → ℂ} {z : ℂ} (hp : AnalyticAt ℂ p z)
    (hφ : AnalyticAt ℂ φ z) (hF : AnalyticAt ℂ F (φ z)) :
    deriv (deriv (fun w => p w * F (φ w))) z =
      deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (iteratedDeriv 2 F (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z) := by
  rw [(deriv_mul_comp_eventuallyEq hp hφ hF).deriv_eq]
  have hFφ := hF.differentiableAt.hasDerivAt.comp z hφ.differentiableAt.hasDerivAt
  have hF'φ := hF.deriv.differentiableAt.hasDerivAt.comp z hφ.differentiableAt.hasDerivAt
  have h := (hp.deriv.differentiableAt.hasDerivAt.mul hFφ).add
    (hp.differentiableAt.hasDerivAt.mul (hF'φ.mul hφ.deriv.differentiableAt.hasDerivAt))
  have h' : HasDerivAt (fun w => deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w)) _ z := h
  rw [h'.deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_apply, Pi.mul_apply]
  ring

/-- Gauss operator of `p · (F ∘ φ)` in terms of the derivatives of `p`, `φ`, `F`. -/
theorem gaussOperator_mul_comp {a b c : ℂ} {p φ F : ℂ → ℂ} {z : ℂ} (hp : AnalyticAt ℂ p z)
    (hφ : AnalyticAt ℂ φ z) (hF : AnalyticAt ℂ F (φ z)) :
    gaussOperator a b c (fun w => p w * F (φ w)) z =
      z * (1 - z) * (deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (iteratedDeriv 2 F (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z)) +
      (c - (a + b + 1) * z) * (deriv p z * F (φ z) + p z * (deriv F (φ z) * deriv φ z)) -
      a * b * (p z * F (φ z)) := by
  rw [gaussOperator, show iteratedDeriv 2 (fun w => p w * F (φ w)) z =
      deriv (deriv (fun w => p w * F (φ w))) z by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero], deriv_deriv_mul_comp hp hφ hF,
    (deriv_mul_comp_eventuallyEq hp hφ hF).eq_of_nhds]

/-- Derivatives of an affine power `w ↦ (α + β w)^s`, written through the power itself. -/
theorem deriv_affine_cpow {α β s z : ℂ} (h : α + β * z ∈ slitPlane) :
    deriv (fun w => (α + β * w) ^ s) z = s * β * (α + β * z) ^ s / (α + β * z) := by
  have h0 : α + β * z ≠ 0 := slitPlane_ne_zero h
  have hd := ((hasDerivAt_id z).const_mul β |>.const_add α).cpow_const (c := s) (by simpa using h)
  have hd' : HasDerivAt (fun w => (α + β * w) ^ s) _ z := hd
  rw [hd'.deriv]
  simp only [id, mul_one]
  rw [cpow_sub _ _ h0, cpow_one]
  ring

attribute [dlmf 15.8.E12] regularized_euler
attribute [dlmf 15.10.E11] regularized_euler regularized_pfaff

end DLMF.Hypergeometric
end
end
