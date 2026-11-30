/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Basic.RecurrenceData
public import DLMF.Lame.Basic.SpectralData
import DLMF.Lame.FourierSeries.CoefficientRecurrences
import DLMF.Lame.FourierSeries.Expansions
import DLMF.Lame.FourierSeries.CoefficientRatios
import DLMF.Lame.Eigenvalues
import DLMF.Lame.Existence
import DLMF.Elliptic.Basic.Jacobi

/-!
# Normalized Fourier series of the Lamé functions `Ec`

The Parseval sum for `Ec^{2m}_ν` and the Fourier series, recurrences, normalizations, positivity
conditions, ratio limits and Parseval sum for `Ec^{2m+1}_ν` (DLMF 29.6.15–29.6.30). The
functions `Es` are treated in `DLMF.Lame.FourierSeries.EigenfunctionSeries`.

## Main results

* `Real.lameEc_even_fourier_parseval`: DLMF 29.6.15.
* `Real.lameEc_odd_hasSum_fourierA`, `Real.lameEc_odd_hasSum_fourierC`, with recurrences,
  normalizations, positivity and ratio limits such as `Real.lameEc_odd_fourierA_rec` and
  `Real.lameEc_odd_fourierC_ratio`, and `Real.lameEc_odd_fourier_parseval`:
  DLMF 29.6.16–29.6.30.

## Implementation notes

The three-term recurrences are proved from Lamé's equation for the coefficients defined as
Fourier integrals, by Green's identity (`integral_lame_kernel`,
`integral_lame_weighted_kernel`); the Parseval sums by termwise integration.
-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set

open scoped Real Topology

noncomputable section

namespace DLMF.Lame

variable {ν k : ℝ}


/-- DLMF 29.6.15: `∑ AC = (4/π) ∫₀^K (Ec^{2m}_ν)² dx`. -/
@[dlmf 29.6.E15]
theorem Real.lameEc_even_fourier_parseval
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    HasSum (fun p => (if p = 0 then 1 / 2 else 1) * A p * C p)
      (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.lameEc ν (2 * m) x k ^ 2) := by
  intro A C
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m) true
    (g := fun x => Real.lameEc ν (2 * m) x k) (continuous_lameEc hk0 hk1 _)
  simp only [↓reduceIte, div_one, integral_cos_lamePhi_mul] at h
  have h2 := h.mul_left (4 / π)
  convert hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [A, C, pow_succ, pow_mul]; norm_num
    split_ifs <;> field_simp
  · congr 1; congr 1; funext t; ring
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.16: `Ec^{2m+1}_ν(x, k²) = ∑_{p≥0} A_{2p+1} cos((2p+1)φ)` for real `x`, with `φ = π/2 -
am(x, k)` and the Fourier coefficients `A_{2p+1}` of `Real.lameCosCoeff` (weighted by `dn`). -/
@[dlmf 29.6.E16]
theorem Real.lameEc_odd_hasSum_fourierA
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1) *
      Real.cos (((2 * p + 1 : ℕ) : ℝ) * Real.lamePhi x k)) (Real.lameEc ν (2 * m + 1) x k) := by
  intro x
  have hs := hasSum_lameEc_cos (ν := ν) hk0 hk1 (2 * m + 1) true x
  simp only [↓reduceIte, div_one] at hs
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_succ, pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.17–29.6.18: with `H = 2·(eigenvalue) - ν(ν+1)k²`, `(β₀ - H)A₀ + α₀A₁ = 0` for the
recurrence `A1` (index `p` of the coefficient list). Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E17, dlmf 29.6.E18]
theorem Real.lameEc_odd_fourierA_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    let H : ℝ := 2 * Real.lameA ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.A1.beta ν k 0 - H) * A 0 +
      LameRecurrence.A1.alpha ν k 0 * A 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw true (j := 1) (by simp [hb.1])
    (by simp) hb.2
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta, ite_true]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.19: `γ_p A_{p-1} + (β_p - H)A_p + α_p A_{p+1} = 0`, `p ≥ 1` (indices of the
coefficient list), for the recurrence `A1`. Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E19]
theorem Real.lameEc_odd_fourierA_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    let H : ℝ := 2 * Real.lameA ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.A1.gamma ν k p * A (p - 1) +
      (LameRecurrence.A1.beta ν k p - H) * A p +
      LameRecurrence.A1.alpha ν k p * A (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw true (j := ((2 * (q + 1) + 1 : ℕ) : ℝ))
    (by simp [hb.1])
    (by rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π + π / 2 by
      push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]) hb.2
  rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 1 : ℕ) : ℝ) - 2 = ((2 * (q) + 1 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, ite_true]
  simp only [↓reduceIte] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.20: the normalization of the coefficients `A_{2p+1}`. -/
@[dlmf 29.6.E20]
theorem Real.lameEc_odd_fourierA_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    HasSum (fun p => A p ^ 2) 1 := by
  intro A
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m + 1) true
    (g := fun x => Real.lameEc ν (2 * m + 1) x k * Real.jacobiDnOfParameter x (k ^ 2))
    ((continuous_lameEc hk0 hk1 _).mul (Real.continuous_jacobiDnOfParameter hk))
  simp only [↓reduceIte, div_one, integral_cos_lamePhi_mul_dn] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEc ν (2 * m + 1) t k *
      (Real.lameEc ν (2 * m + 1) t k * Real.jacobiDnOfParameter t (k ^ 2))) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEc ν (2 * m + 1) t k ^ 2 by congr 1; funext t; ring,
    Real.lameEc_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [A, pow_succ, pow_mul]; norm_num
    field_simp
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.21: positivity (the value at `x = K`, where `φ = 0`; proved from the Fourier series
and `Ec(K) > 0`). -/
@[dlmf 29.6.E21]
theorem Real.lameEc_odd_fourierA_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    ∃ S, HasSum (fun p => A p) S ∧ 0 < S := by
  intro A
  have hs := Real.lameEc_odd_hasSum_fourierA (ν := ν) hk0 hk1 m
      (Real.completeEllipticKOfParameter (k ^ 2))
  simp only [lamePhi_K hk0 hk1, mul_zero, Real.cos_zero, mul_one] at hs
  exact ⟨_, hs, Real.lameEc_K_pos (ν := ν) hk0 hk1 _⟩

/-- DLMF 29.6.22: `A_{p+1}/A_p → k²/(1 + k')²` unless `ν = 2 * n + 1` with `m ≤ n`. -/
@[dlmf 29.6.E22]
theorem Real.lameEc_odd_fourierA_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    (∀ n : ℕ, ν = ((2 * n + 1 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => A (p + 1) / A p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEc_odd_fourierA_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEc_odd_fourierA_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameCosCoeff_le hk (continuous_lameEc (ν := ν) hk0 hk1 (2 * m + 1)) true
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEc_odd_fourierA_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameA ν (2 * m + 1) k = Real.lameEigenvalue ν k (lamePolyOddZero .sE)
      (lamePolyOddK .sE) m := by
    simp only [Real.lameA, lamePolyOddZero, lamePolyOddK]
    rw [show (2 * m + 1).bodd = true by simp [Nat.bodd_mul],
      show (2 * m + 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .sE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.23: `Ec^{2m+1}_ν(x, k²) = dn(x, k) ∑_p C_{2p+1} (trig)` for real `x`, with the
unweighted Fourier coefficients `C_{2p+1}`. -/
@[dlmf 29.6.E23]
theorem Real.lameEc_odd_hasSum_fourierC
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ => Real.jacobiDnOfParameter x (k ^ 2) * (
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1) *
      Real.cos (((2 * p + 1 : ℕ) : ℝ) * Real.lamePhi x k))) (Real.lameEc ν (2 * m + 1) x k) := by
  intro x
  have hd := (Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1) x).ne'
  have hs := (hasSum_lameEc_cos (ν := ν) hk0 hk1 (2 * m + 1) false x).mul_left
    (Real.jacobiDnOfParameter x (k ^ 2))
  simp only [Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ _ hd] at hs
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_succ, pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.24: `(β₀ - H)C₀ + α₀C₁ = 0` for the recurrence `C1`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E24]
theorem Real.lameEc_odd_fourierC_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    let H : ℝ := 2 * Real.lameA ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.C1.beta ν k 0 - H) * C 0 +
      LameRecurrence.C1.alpha ν k 0 * C 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw false (j := 1) (by simp [hb.1])
    (by simp) hb.2
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.25: `γ_p C_{p-1} + (β_p - H)C_p + α_p C_{p+1} = 0`, `p ≥ 1`, for the recurrence `C1`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E25]
theorem Real.lameEc_odd_fourierC_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    let H : ℝ := 2 * Real.lameA ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.C1.gamma ν k p * C (p - 1) +
      (LameRecurrence.C1.beta ν k p - H) * C p +
      LameRecurrence.C1.alpha ν k p * C (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw false (j := ((2 * (q + 1) + 1 : ℕ) : ℝ))
    (by simp [hb.1])
    (by rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π + π / 2 by
      push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]) hb.2
  rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 1 : ℕ) : ℝ) - 2 = ((2 * (q) + 1 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  simp only [↓reduceIte, Bool.false_eq_true] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.27: the normalization of the coefficients `C_{2p+1}` (both series converge). -/
@[dlmf 29.6.E27]
theorem Real.lameEc_odd_fourierC_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    ∃ S T : ℝ, HasSum (fun p => C p ^ 2) S ∧
      HasSum (fun p => C p * C (p + 1)) T ∧
      (1 - k ^ 2 / 2) * S - k ^ 2 / 2 * (C 0 ^ 2 / 2 + T) = 1 := by
  intro C
  have hk := modulus_sq_lt_one hk0 hk1
  have hE := continuous_lameEc (ν := ν) hk0 hk1 (2 * m + 1)
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m + 1) false
    (g := fun x => Real.lameEc ν (2 * m + 1) x k * Real.jacobiDnOfParameter x (k ^ 2) ^ 2)
    (hE.mul ((Real.continuous_jacobiDnOfParameter hk).pow 2))
  simp only [Bool.false_eq_true, ↓reduceIte, integral_cos_lamePhi_mul_dn_sq hk hE] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEc ν (2 * m + 1) t k /
      Real.jacobiDnOfParameter t (k ^ 2) *
          (Real.lameEc ν (2 * m + 1) t k * Real.jacobiDnOfParameter t (k ^ 2) ^ 2)) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEc ν (2 * m + 1) t k ^ 2 by
      congr 1; funext t; field_simp [(Real.jacobiDnOfParameter_pos hk t).ne'],
    Real.lameEc_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  have hCs : Summable fun p => |C p| := by
    have hs := summable_abs_lameCosCoeff hk0 hk1
      (contDiff_two_of_isLameSolution hk
          (Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)).1)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).2.2.2.2)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).2.1)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).1) false
    refine (hs.comp_injective (fun a b hab => by simpa using hab :
      Function.Injective fun p : ℕ => 2 * p + 1)).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun p => ?_
    simp only [Function.comp, C, pow_mul, pow_succ]; norm_num
  have h3 := hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2
  · obtain ⟨S, T, hS, hT, hST⟩ := lame_normalization_seq_identity hCs k 1 (C 0) (by
      convert h3 using 1
      funext p
      rcases p with _ | p
      · simp only [C]; norm_num [pow_mul, pow_succ]; field_simp
      · have e : Int.natAbs (((2 * (p + 1) + 1 : ℕ) : ℤ) - 2) = 2 * p + 1 := by omega
        simp only [C, e]; norm_num [pow_mul, pow_succ]
        rw [show 2 * (p + 1) + 1 + 2 = 2 * (p + 1 + 1) + 1 by ring]
        field_simp)
    exact ⟨S, T, by simpa using hS, hT, by linear_combination hST⟩
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_mul, pow_succ, this]

/-- DLMF 29.6.28: positivity (the value of `Ec/dn` at `x = K`; proved from the series and `Ec(K) >
0`). -/
@[dlmf 29.6.E28]
theorem Real.lameEc_odd_fourierC_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    ∃ S, HasSum (fun p => C p) S ∧ 0 < S := by
  intro C
  have hs := Real.lameEc_odd_hasSum_fourierC (ν := ν) hk0 hk1 m
      (Real.completeEllipticKOfParameter (k ^ 2))
  simp only [lamePhi_K hk0 hk1, mul_zero, Real.cos_zero, mul_one] at hs
  have hd := Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1)
      (Real.completeEllipticKOfParameter (k ^ 2))
  rw [show Real.lameEc ν (2 * m + 1) (Real.completeEllipticKOfParameter (k ^ 2)) k =
      Real.jacobiDnOfParameter (Real.completeEllipticKOfParameter (k ^ 2)) (k ^ 2) *
        (Real.lameEc ν (2 * m + 1) (Real.completeEllipticKOfParameter (k ^ 2)) k /
          Real.jacobiDnOfParameter (Real.completeEllipticKOfParameter (k ^ 2))
              (k ^ 2)) by field_simp,
    hasSum_mul_left_iff hd.ne'] at hs
  exact ⟨_, hs, div_pos (Real.lameEc_K_pos (ν := ν) hk0 hk1 _) hd⟩

/-- DLMF 29.6.29: `C_{p+1}/C_p → k²/(1 + k')²` unless `ν = 2 * n + 2` with `m ≤ n`. -/
@[dlmf 29.6.E29]
theorem Real.lameEc_odd_fourierC_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    (∀ n : ℕ, ν = ((2 * n + 2 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => C (p + 1) / C p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEc_odd_fourierC_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEc_odd_fourierC_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameCosCoeff_le hk (continuous_lameEc (ν := ν) hk0 hk1 (2 * m + 1)) false
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEc_odd_fourierC_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameA ν (2 * m + 1) k = Real.lameEigenvalue ν k (lamePolyOddZero .sdE)
      (lamePolyOddK .sdE) m := by
    simp only [Real.lameA, lamePolyOddZero, lamePolyOddK]
    rw [show (2 * m + 1).bodd = true by simp [Nat.bodd_mul],
      show (2 * m + 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .sdE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.30: `∑ AC = (4/π) ∫₀^K (Ec^{2m+1}_ν)² dx`. -/
@[dlmf 29.6.E30]
theorem Real.lameEc_odd_fourier_parseval
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k true (2 * p + 1)
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m + 1) x k) k false (2 * p + 1)
    HasSum (fun p => A p * C p)
      (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.lameEc ν (2 * m + 1) x k ^ 2) := by
  intro A C
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m + 1) true
    (g := fun x => Real.lameEc ν (2 * m + 1) x k) (continuous_lameEc hk0 hk1 _)
  simp only [↓reduceIte, div_one, integral_cos_lamePhi_mul] at h
  have h2 := h.mul_left (4 / π)
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [A, C, pow_succ, pow_mul]; norm_num
    field_simp
  · congr 1; congr 1; funext t; ring
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

end DLMF.Lame

end
end
