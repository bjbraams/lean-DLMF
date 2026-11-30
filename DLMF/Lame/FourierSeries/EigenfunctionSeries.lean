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
# Normalized Fourier series of Lamé eigenfunctions

The Fourier series, recurrences, normalizations, positivity conditions, ratio limits and Parseval
sums for `Es^{2m+1}_ν` and `Es^{2m+2}_ν` (DLMF 29.6.31–29.6.60). The corresponding results for
`Ec` (DLMF 29.6.15–29.6.30) are in `DLMF.Lame.FourierSeries.EcSeries`, which this module
re-exports.

## Main results

* `Real.lameEs_odd_hasSum_fourierB`, `Real.lameEs_odd_hasSum_fourierD` and companions such as
  `Real.lameEs_odd_fourierB_pos`, and `Real.lameEs_odd_fourier_parseval`:
  DLMF 29.6.31–29.6.45.
* `Real.lameEs_even_hasSum_fourierB`, `Real.lameEs_even_hasSum_fourierD` and companions such
  as `Real.lameEs_even_fourierD_normalization`, and `Real.lameEs_even_fourier_parseval`:
  DLMF 29.6.46–29.6.60.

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

/-- DLMF 29.6.31: `Es^{2m+1}_ν(x, k²) = ∑_{p≥0} B_{2p+1} sin((2p+1)φ)` for real `x`, with `φ = π/2 -
am(x, k)` and the Fourier coefficients `B_{2p+1}` of `Real.lameSinCoeff` (weighted by `dn`). -/
@[dlmf 29.6.E31]
theorem Real.lameEs_odd_hasSum_fourierB
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1) *
      Real.sin (((2 * p + 1 : ℕ) : ℝ) * Real.lamePhi x k)) (Real.lameEs ν (2 * m + 1) x k) := by
  intro x
  have hs := hasSum_lameEs_sin (ν := ν) hk0 hk1 (2 * m + 1) true x
  simp only [↓reduceIte, div_one] at hs
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_succ, pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.32–29.6.33: with `H = 2·(eigenvalue) - ν(ν+1)k²`, `(β₀ - H)B₀ + α₀B₁ = 0` for the
recurrence `B1` (index `p` of the coefficient list). Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E32, dlmf 29.6.E33]
theorem Real.lameEs_odd_fourierB_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.B1.beta ν k 0 - H) * B 0 +
      LameRecurrence.B1.alpha ν k 0 * B 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw true (j := 1) (by simp)
    (by simp [hb.1]) hb.2
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta, ite_true]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.34: `γ_p B_{p-1} + (β_p - H)B_p + α_p B_{p+1} = 0`, `p ≥ 1` (indices of the
coefficient list), for the recurrence `B1`. Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E34]
theorem Real.lameEs_odd_fourierB_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.B1.gamma ν k p * B (p - 1) +
      (LameRecurrence.B1.beta ν k p - H) * B p +
      LameRecurrence.B1.alpha ν k p * B (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw true (j := ((2 * (q + 1) + 1 : ℕ) : ℝ))
    (by rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π + π / 2 by
      push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero])
    (by simp [hb.1]) hb.2
  rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 1 : ℕ) : ℝ) - 2 = ((2 * (q) + 1 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, ite_true]
  simp only [↓reduceIte] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.35: the normalization of the coefficients `B_{2p+1}`. -/
@[dlmf 29.6.E35]
theorem Real.lameEs_odd_fourierB_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    HasSum (fun p => B p ^ 2) 1 := by
  intro B
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 1) true
    (g := fun x => Real.lameEs ν (2 * m + 1) x k * Real.jacobiDnOfParameter x (k ^ 2))
    ((continuous_lameEs hk0 hk1 _).mul (Real.continuous_jacobiDnOfParameter hk))
  simp only [↓reduceIte, div_one, integral_sin_lamePhi_mul_dn] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 1) t k *
      (Real.lameEs ν (2 * m + 1) t k * Real.jacobiDnOfParameter t (k ^ 2))) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEs ν (2 * m + 1) t k ^ 2 by congr 1; funext t; ring,
    Real.lameEs_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [B, pow_succ, pow_mul]; norm_num
    field_simp
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.36: positivity (`-dEs/dz` at `z = K` divided by `dn(K)`). -/
@[dlmf 29.6.E36]
theorem Real.lameEs_odd_fourierB_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    ∃ S, HasSum (fun p => ((2 * p + 1 : ℕ) : ℝ) * B p) S ∧ 0 < S := by
  intro B
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 (2 * m + 1)
  have hsol := (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)).1
  have hs := hasSum_mul_lameSinCoeff hk0 hk1 hsol (fun x => (hpar x).2.2.2.2)
    (fun x => (hpar x).2.1) (fun x => (hpar x).1) true
  have hK : Real.lameEs ν (2 * m + 1) (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
    have := (hpar (Real.completeEllipticKOfParameter (k ^ 2))).2.1
    rw [show 2 * Real.completeEllipticKOfParameter (k ^ 2) -
        Real.completeEllipticKOfParameter (k ^ 2) =
      Real.completeEllipticKOfParameter (k ^ 2) by ring] at this
    linarith
  have hpos := deriv_phiTransform_pos hk hsol.differentiable hK
    (Real.lameEs_deriv_K_neg (ν := ν) hk0 hk1 _) true
  refine ⟨_, ?_, hpos⟩
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp only [B, pow_succ, pow_mul]; norm_num
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.37: `B_{p+1}/B_p → k²/(1 + k')²` unless `ν = 2 * n + 1` with `m ≤ n`. -/
@[dlmf 29.6.E37]
theorem Real.lameEs_odd_fourierB_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    (∀ n : ℕ, ν = ((2 * n + 1 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => B (p + 1) / B p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEs_odd_fourierB_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEs_odd_fourierB_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameSinCoeff_le hk (continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 1)) true
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEs_odd_fourierB_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameB ν (2 * m + 1) k = Real.lameEigenvalue ν k (lamePolyOddZero .cE)
      (lamePolyOddK .cE) m := by
    simp only [Real.lameB, lamePolyOddZero, lamePolyOddK]
    rw [show (!(2 * m + 1).bodd) = false by simp [Nat.bodd_mul],
      show (2 * m + 1 - 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .cE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.38: `Es^{2m+1}_ν(x, k²) = dn(x, k) ∑_p D_{2p+1} (trig)` for real `x`, with the
unweighted Fourier coefficients `D_{2p+1}`. -/
@[dlmf 29.6.E38]
theorem Real.lameEs_odd_hasSum_fourierD
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ => Real.jacobiDnOfParameter x (k ^ 2) * (
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1) *
      Real.sin (((2 * p + 1 : ℕ) : ℝ) * Real.lamePhi x k))) (Real.lameEs ν (2 * m + 1) x k) := by
  intro x
  have hd := (Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1) x).ne'
  have hs := (hasSum_lameEs_sin (ν := ν) hk0 hk1 (2 * m + 1) false x).mul_left
    (Real.jacobiDnOfParameter x (k ^ 2))
  simp only [Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ _ hd] at hs
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_succ, pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.39: `(β₀ - H)D₀ + α₀D₁ = 0` for the recurrence `D1`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E39]
theorem Real.lameEs_odd_fourierD_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.D1.beta ν k 0 - H) * D 0 +
      LameRecurrence.D1.alpha ν k 0 * D 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw false (j := 1) (by simp)
    (by simp [hb.1]) hb.2
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.40: `γ_p D_{p-1} + (β_p - H)D_p + α_p D_{p+1} = 0`, `p ≥ 1`, for the recurrence `D1`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E40]
theorem Real.lameEs_odd_fourierD_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 1) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.D1.gamma ν k p * D (p - 1) +
      (LameRecurrence.D1.beta ν k p - H) * D p +
      LameRecurrence.D1.alpha ν k p * D (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw false (j := ((2 * (q + 1) + 1 : ℕ) : ℝ))
    (by rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π + π / 2 by
      push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero])
    (by simp [hb.1]) hb.2
  rw [show ((2 * (q + 1) + 1 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 1 : ℕ) : ℝ) - 2 = ((2 * (q) + 1 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  simp only [↓reduceIte, Bool.false_eq_true] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.42: the normalization of the coefficients `D_{2p+1}` (both series converge). -/
@[dlmf 29.6.E42]
theorem Real.lameEs_odd_fourierD_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    ∃ S T : ℝ, HasSum (fun p => D p ^ 2) S ∧
      HasSum (fun p => D p * D (p + 1)) T ∧
      (1 - k ^ 2 / 2) * S + k ^ 2 / 2 * (D 0 ^ 2 / 2 - T) = 1 := by
  intro D
  have hk := modulus_sq_lt_one hk0 hk1
  have hE := continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 1)
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 1) false
    (g := fun x => Real.lameEs ν (2 * m + 1) x k * Real.jacobiDnOfParameter x (k ^ 2) ^ 2)
    (hE.mul ((Real.continuous_jacobiDnOfParameter hk).pow 2))
  simp only [Bool.false_eq_true, ↓reduceIte, integral_sin_lamePhi_mul_dn_sq hk hE] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 1) t k /
      Real.jacobiDnOfParameter t (k ^ 2) *
          (Real.lameEs ν (2 * m + 1) t k * Real.jacobiDnOfParameter t (k ^ 2) ^ 2)) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEs ν (2 * m + 1) t k ^ 2 by
      congr 1; funext t; field_simp [(Real.jacobiDnOfParameter_pos hk t).ne'],
    Real.lameEs_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  have hCs : Summable fun p => |D p| := by
    have hs := summable_abs_lameSinCoeff hk0 hk1
      (contDiff_two_of_isLameSolution hk
          (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)).1)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).2.2.2.2)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).2.1)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).1) false
    refine (hs.comp_injective (fun a b hab => by simpa using hab :
      Function.Injective fun p : ℕ => 2 * p + 1)).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun p => ?_
    simp only [Function.comp, D, pow_mul, pow_succ]; norm_num
  have h3 := hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2
  · obtain ⟨S, T, hS, hT, hST⟩ := lame_normalization_seq_identity hCs k 1 (-D 0) (by
      convert h3 using 1
      funext p
      rcases p with _ | p
      · simp only [D]; norm_num [pow_mul, pow_succ]; field_simp
      · have e : Int.natAbs (((2 * (p + 1) + 1 : ℕ) : ℤ) - 2) = 2 * p + 1 := by omega
        simp only [D, e]; norm_num [pow_mul, pow_succ]
        rw [show 2 * (p + 1) + 1 + 2 = 2 * (p + 1 + 1) + 1 by ring]
        field_simp)
    exact ⟨S, T, by simpa using hS, hT, by linear_combination hST⟩
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_mul, pow_succ, this]

/-- DLMF 29.6.43: positivity (`-d(Es/dn)/dz` at `z = K`). -/
@[dlmf 29.6.E43]
theorem Real.lameEs_odd_fourierD_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    ∃ S, HasSum (fun p => ((2 * p + 1 : ℕ) : ℝ) * D p) S ∧ 0 < S := by
  intro D
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 (2 * m + 1)
  have hsol := (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 1)).1
  have hs := hasSum_mul_lameSinCoeff hk0 hk1 hsol (fun x => (hpar x).2.2.2.2)
    (fun x => (hpar x).2.1) (fun x => (hpar x).1) false
  have hK : Real.lameEs ν (2 * m + 1) (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
    have := (hpar (Real.completeEllipticKOfParameter (k ^ 2))).2.1
    rw [show 2 * Real.completeEllipticKOfParameter (k ^ 2) -
        Real.completeEllipticKOfParameter (k ^ 2) =
      Real.completeEllipticKOfParameter (k ^ 2) by ring] at this
    linarith
  have hpos := deriv_phiTransform_pos hk hsol.differentiable hK
    (Real.lameEs_deriv_K_neg (ν := ν) hk0 hk1 _) false
  refine ⟨_, ?_, hpos⟩
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) hs using 1
  · funext p
    simp only [D, pow_succ, pow_mul]; norm_num
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.44: `D_{p+1}/D_p → k²/(1 + k')²` unless `ν = 2 * n + 2` with `m ≤ n`. -/
@[dlmf 29.6.E44]
theorem Real.lameEs_odd_fourierD_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    (∀ n : ℕ, ν = ((2 * n + 2 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => D (p + 1) / D p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEs_odd_fourierD_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEs_odd_fourierD_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameSinCoeff_le hk (continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 1)) false
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEs_odd_fourierD_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameB ν (2 * m + 1) k = Real.lameEigenvalue ν k (lamePolyOddZero .cdE)
      (lamePolyOddK .cdE) m := by
    simp only [Real.lameB, lamePolyOddZero, lamePolyOddK]
    rw [show (!(2 * m + 1).bodd) = false by simp [Nat.bodd_mul],
      show (2 * m + 1 - 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .cdE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.45: `∑ BD = (4/π) ∫₀^K (Es^{2m+1}_ν)² dx`. -/
@[dlmf 29.6.E45]
theorem Real.lameEs_odd_fourier_parseval
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k true (2 * p + 1)
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 1) x k) k false (2 * p + 1)
    HasSum (fun p => B p * D p)
      (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.lameEs ν (2 * m + 1) x k ^ 2) := by
  intro B D
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 1) true
    (g := fun x => Real.lameEs ν (2 * m + 1) x k) (continuous_lameEs hk0 hk1 _)
  simp only [↓reduceIte, div_one, integral_sin_lamePhi_mul] at h
  have h2 := h.mul_left (4 / π)
  convert hasSum_two_mul_add_of_mod_two 1 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [B, D, pow_succ, pow_mul]; norm_num
    field_simp
  · congr 1; congr 1; funext t; ring
  · have := (neg_one_pow_eq_iff_mod_two j).1.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.46: `Es^{2m+2}_ν(x, k²) = ∑_{p≥0} B_{2p+2} sin((2p+2)φ)` for real `x`, with `φ = π/2 -
am(x, k)` and the Fourier coefficients `B_{2p+2}` of `Real.lameSinCoeff` (weighted by `dn`). -/
@[dlmf 29.6.E46]
theorem Real.lameEs_even_hasSum_fourierB
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2) *
      Real.sin (((2 * p + 2 : ℕ) : ℝ) * Real.lamePhi x k)) (Real.lameEs ν (2 * m + 2) x k) := by
  intro x
  have hs := hasSum_lameEs_sin (ν := ν) hk0 hk1 (2 * m + 2) true x
  simp only [↓reduceIte, div_one] at hs
  have h2 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs
  · rw [← hasSum_nat_add_iff' 1] at h2
    convert h2 using 1
    · funext p
      simp [pow_succ, pow_mul, mul_add]
    · simp
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.47–29.6.48: with `H = 2·(eigenvalue) - ν(ν+1)k²`, `(β₀ - H)B₀ + α₀B₁ = 0` for the
recurrence `B2` (index `p` of the coefficient list). Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E47, dlmf 29.6.E48]
theorem Real.lameEs_even_fourierB_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 2) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.B2.beta ν k 0 - H) * B 0 +
      LameRecurrence.B2.alpha ν k 0 * B 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw true (j := 2) (by simp [hb.1])
    (by rw [show (2 : ℝ) * (π / 2) = π by ring]; simp) hb.2
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta, ite_true]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.49: `γ_p B_{p-1} + (β_p - H)B_p + α_p B_{p+1} = 0`, `p ≥ 1` (indices of the
coefficient list), for the recurrence `B2`. Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E49]
theorem Real.lameEs_even_fourierB_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 2) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.B2.gamma ν k p * B (p - 1) +
      (LameRecurrence.B2.beta ν k p - H) * B p +
      LameRecurrence.B2.alpha ν k p * B (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw true (j := ((2 * (q + 1) + 2 : ℕ) : ℝ))
    (by simp [hb.1])
    (by rw [show ((2 * (q + 1) + 2 : ℕ) : ℝ) * (π / 2) = ((q + 2 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]) hb.2
  rw [show ((2 * (q + 1) + 2 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 2 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 2 : ℕ) : ℝ) - 2 = ((2 * (q) + 2 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, ite_true]
  simp only [↓reduceIte] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.50: the normalization of the coefficients `B_{2p+2}`. -/
@[dlmf 29.6.E50]
theorem Real.lameEs_even_fourierB_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    HasSum (fun p => B p ^ 2) 1 := by
  intro B
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 2) true
    (g := fun x => Real.lameEs ν (2 * m + 2) x k * Real.jacobiDnOfParameter x (k ^ 2))
    ((continuous_lameEs hk0 hk1 _).mul (Real.continuous_jacobiDnOfParameter hk))
  simp only [↓reduceIte, div_one, integral_sin_lamePhi_mul_dn] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 2) t k *
      (Real.lameEs ν (2 * m + 2) t k * Real.jacobiDnOfParameter t (k ^ 2))) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEs ν (2 * m + 2) t k ^ 2 by congr 1; funext t; ring,
    Real.lameEs_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2
  · rw [← hasSum_nat_add_iff' 1] at h3
    convert h3 using 1
    · funext p
      simp only [B, pow_succ, pow_mul]; norm_num
      rw [show 2 * (p + 1) = 2 * p + 2 by ring]
      field_simp
    · simp [Real.lameSinCoeff]
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.51: positivity (`-dEs/dz` at `z = K` divided by `dn(K)`). -/
@[dlmf 29.6.E51]
theorem Real.lameEs_even_fourierB_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    ∃ S, HasSum (fun p => ((2 * p + 2 : ℕ) : ℝ) * B p) S ∧ 0 < S := by
  intro B
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 (2 * m + 2)
  have hsol := (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)).1
  have hs := hasSum_mul_lameSinCoeff hk0 hk1 hsol (fun x => (hpar x).2.2.2.2)
    (fun x => (hpar x).2.1) (fun x => (hpar x).1) true
  have hK : Real.lameEs ν (2 * m + 2) (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
    have := (hpar (Real.completeEllipticKOfParameter (k ^ 2))).2.1
    rw [show 2 * Real.completeEllipticKOfParameter (k ^ 2) -
        Real.completeEllipticKOfParameter (k ^ 2) =
      Real.completeEllipticKOfParameter (k ^ 2) by ring] at this
    linarith
  have hpos := deriv_phiTransform_pos hk hsol.differentiable hK
    (Real.lameEs_deriv_K_neg (ν := ν) hk0 hk1 _) true
  refine ⟨_, ?_, hpos⟩
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs
  · rw [← hasSum_nat_add_iff' 1] at h3
    convert h3 using 1
    · funext p
      simp only [B, pow_succ, pow_mul]; norm_num
      rw [show 2 * (p + 1) = 2 * p + 2 by ring]; ring
    · simp
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.52: `B_{p+1}/B_p → k²/(1 + k')²` unless `ν = 2 * n + 2` with `m ≤ n`. -/
@[dlmf 29.6.E52]
theorem Real.lameEs_even_fourierB_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    (∀ n : ℕ, ν = ((2 * n + 2 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => B (p + 1) / B p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEs_even_fourierB_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEs_even_fourierB_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameSinCoeff_le hk (continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 2)) true
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEs_even_fourierB_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameB ν (2 * m + 2) k = Real.lameEigenvalue ν k (lamePolyOddZero .scE)
      (lamePolyOddK .scE) m := by
    simp only [Real.lameB, lamePolyOddZero, lamePolyOddK]
    rw [show (!(2 * m + 2).bodd) = true by simp [Nat.bodd_mul],
      show (2 * m + 2 - 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .scE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.53: `Es^{2m+2}_ν(x, k²) = dn(x, k) ∑_p D_{2p+2} (trig)` for real `x`, with the
unweighted Fourier coefficients `D_{2p+2}`. -/
@[dlmf 29.6.E53]
theorem Real.lameEs_even_hasSum_fourierD
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ => Real.jacobiDnOfParameter x (k ^ 2) * (
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2) *
      Real.sin (((2 * p + 2 : ℕ) : ℝ) * Real.lamePhi x k))) (Real.lameEs ν (2 * m + 2) x k) := by
  intro x
  have hd := (Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1) x).ne'
  have hs := (hasSum_lameEs_sin (ν := ν) hk0 hk1 (2 * m + 2) false x).mul_left
    (Real.jacobiDnOfParameter x (k ^ 2))
  simp only [Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ _ hd] at hs
  have h2 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs
  · rw [← hasSum_nat_add_iff' 1] at h2
    convert h2 using 1
    · funext p
      simp [pow_succ, pow_mul, mul_add]
    · simp
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.54: `(β₀ - H)D₀ + α₀D₁ = 0` for the recurrence `D2`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E54]
theorem Real.lameEs_even_fourierD_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 2) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.D2.beta ν k 0 - H) * D 0 +
      LameRecurrence.D2.alpha ν k 0 * D 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw false (j := 2) (by simp [hb.1])
    (by rw [show (2 : ℝ) * (π / 2) = π by ring]; simp) hb.2
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.55: `γ_p D_{p-1} + (β_p - H)D_p + α_p D_{p+1} = 0`, `p ≥ 1`, for the recurrence `D2`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E55]
theorem Real.lameEs_even_fourierD_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    let H : ℝ := 2 * Real.lameB ν (2 * m + 2) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.D2.gamma ν k p * D (p - 1) +
      (LameRecurrence.D2.beta ν k p - H) * D p +
      LameRecurrence.D2.alpha ν k p * D (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)
  simp [Real.LameBoundary] at hb
  have key := integral_sin_lamePhi_recurrence hk hw false (j := ((2 * (q + 1) + 2 : ℕ) : ℝ))
    (by simp [hb.1])
    (by rw [show ((2 * (q + 1) + 2 : ℕ) : ℝ) * (π / 2) = ((q + 2 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]) hb.2
  rw [show ((2 * (q + 1) + 2 : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) + 2 : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) + 2 : ℕ) : ℝ) - 2 = ((2 * (q) + 2 : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameSinCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel]
  simp only [↓reduceIte, Bool.false_eq_true] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.57: the normalization of the coefficients `D_{2p+2}` (both series converge). -/
@[dlmf 29.6.E57]
theorem Real.lameEs_even_fourierD_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    ∃ S T : ℝ, HasSum (fun p => D p ^ 2) S ∧
      HasSum (fun p => D p * D (p + 1)) T ∧
      (1 - k ^ 2 / 2) * S - k ^ 2 / 2 * T = 1 := by
  intro D
  have hk := modulus_sq_lt_one hk0 hk1
  have hE := continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 2)
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 2) false
    (g := fun x => Real.lameEs ν (2 * m + 2) x k * Real.jacobiDnOfParameter x (k ^ 2) ^ 2)
    (hE.mul ((Real.continuous_jacobiDnOfParameter hk).pow 2))
  simp only [Bool.false_eq_true, ↓reduceIte, integral_sin_lamePhi_mul_dn_sq hk hE] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
      Real.lameEs ν (2 * m + 2) t k /
      Real.jacobiDnOfParameter t (k ^ 2) *
          (Real.lameEs ν (2 * m + 2) t k * Real.jacobiDnOfParameter t (k ^ 2) ^ 2)) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEs ν (2 * m + 2) t k ^ 2 by
      congr 1; funext t; field_simp [(Real.jacobiDnOfParameter_pos hk t).ne'],
    Real.lameEs_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  have hCs : Summable fun p => |D p| := by
    have hs := summable_abs_lameSinCoeff hk0 hk1
      (contDiff_two_of_isLameSolution hk
          (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)).1)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).2.2.2.2)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).2.1)
      (fun x => (Real.lameEs_parity hk0 hk1 _ x).1) false
    refine (hs.comp_injective (fun a b hab => by simpa using hab :
      Function.Injective fun p : ℕ => 2 * p + 2)).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun p => ?_
    simp only [Function.comp, D, pow_mul, pow_succ]; norm_num
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2
  · rw [← hasSum_nat_add_iff' 1] at h3
    obtain ⟨S, T, hS, hT, hST⟩ := lame_normalization_seq_identity hCs k 1 0 (by
      convert h3 using 1
      · funext p
        rcases p with _ | p
        · have hz : Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false 0 = 0 := by
            simp [Real.lameSinCoeff]
          simp only [D]; norm_num [pow_mul, pow_succ, hz]; field_simp
        · have e : Int.natAbs (((2 * (p + 1 + 1) + 0 : ℕ) : ℤ) - 2) = 2 * p + 2 := by omega
          simp only [D, e]; norm_num [pow_mul, pow_succ]
          rw [show 2 * (p + 1) + 2 = 2 * (p + 1 + 1) by ring]
          simp only [show ¬ (2 * (p + 1 + 1) ≤ 1) by omega, ↓reduceIte]
          field_simp
      · simp [Real.lameSinCoeff])
    exact ⟨S, T, by simpa using hS, hT, by linear_combination hST⟩
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_mul, pow_succ, this]

/-- DLMF 29.6.58: positivity (`-d(Es/dn)/dz` at `z = K`). -/
@[dlmf 29.6.E58]
theorem Real.lameEs_even_fourierD_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    ∃ S, HasSum (fun p => ((2 * p + 2 : ℕ) : ℝ) * D p) S ∧ 0 < S := by
  intro D
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 (2 * m + 2)
  have hsol := (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m + 2)).1
  have hs := hasSum_mul_lameSinCoeff hk0 hk1 hsol (fun x => (hpar x).2.2.2.2)
    (fun x => (hpar x).2.1) (fun x => (hpar x).1) false
  have hK : Real.lameEs ν (2 * m + 2) (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
    have := (hpar (Real.completeEllipticKOfParameter (k ^ 2))).2.1
    rw [show 2 * Real.completeEllipticKOfParameter (k ^ 2) -
        Real.completeEllipticKOfParameter (k ^ 2) =
      Real.completeEllipticKOfParameter (k ^ 2) by ring] at this
    linarith
  have hpos := deriv_phiTransform_pos hk hsol.differentiable hK
    (Real.lameEs_deriv_K_neg (ν := ν) hk0 hk1 _) false
  refine ⟨_, ?_, hpos⟩
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs
  · rw [← hasSum_nat_add_iff' 1] at h3
    convert h3 using 1
    · funext p
      simp only [D, pow_succ, pow_mul]; norm_num
      rw [show 2 * (p + 1) = 2 * p + 2 by ring]; ring
    · simp
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

/-- DLMF 29.6.59: `D_{p+1}/D_p → k²/(1 + k')²` unless `ν = 2 * n + 3` with `m ≤ n`. -/
@[dlmf 29.6.E59]
theorem Real.lameEs_even_fourierD_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    (∀ n : ℕ, ν = ((2 * n + 3 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => D (p + 1) / D p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEs_even_fourierD_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEs_even_fourierD_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameSinCoeff_le hk (continuous_lameEs (ν := ν) hk0 hk1 (2 * m + 2)) false
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEs_even_fourierD_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameB ν (2 * m + 2) k = Real.lameEigenvalue ν k (lamePolyOddZero .scdE)
      (lamePolyOddK .scdE) m := by
    simp only [Real.lameB, lamePolyOddZero, lamePolyOddK]
    rw [show (!(2 * m + 2).bodd) = true by simp [Nat.bodd_mul],
      show (2 * m + 2 - 1) / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .scdE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.60: `∑ BD = (4/π) ∫₀^K (Es^{2m+2}_ν)² dx`. -/
@[dlmf 29.6.E60]
theorem Real.lameEs_even_fourier_parseval
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let B : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k true (2 * p + 2)
    let D : ℕ → ℝ := fun p =>
      Real.lameSinCoeff (fun x => Real.lameEs ν (2 * m + 2) x k) k false (2 * p + 2)
    HasSum (fun p => B p * D p)
      (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.lameEs ν (2 * m + 2) x k ^ 2) := by
  intro B D
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEs_sin_integral (ν := ν) hk0 hk1 (2 * m + 2) true
    (g := fun x => Real.lameEs ν (2 * m + 2) x k) (continuous_lameEs hk0 hk1 _)
  simp only [↓reduceIte, div_one, integral_sin_lamePhi_mul] at h
  have h2 := h.mul_left (4 / π)
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2
  · rw [← hasSum_nat_add_iff' 1] at h3
    convert h3 using 1
    · funext p
      simp only [B, D, pow_succ, pow_mul]; norm_num
      rw [show 2 * (p + 1) = 2 * p + 2 by ring]
      field_simp
    · simp only [Real.lameSinCoeff]; norm_num
      congr 1; funext t; ring
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_succ, pow_mul, this]

end DLMF.Lame

end
end
