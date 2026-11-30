/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.FourierExistence
public import DLMF.Lame.Polynomials.Eigenvalues
import DLMF.Lame.FourierSeries.CoefficientRatios
import DLMF.Lame.Eigenvalues
import DLMF.Lame.Existence
import DLMF.Elliptic.Basic.Jacobi

/-!
# Fourier series of Lamé functions

The Fourier series of `Ec` and `Es` from the `C²` theory.

## Main results

* `hasSum_lameEc_cos`, `hasSum_lameEs_sin`: the cosine series of `Ec^m_ν / ρ` and the sine
  series of `Es^m_ν / ρ` in `φ`.
* `hasSum_lameEc_cos_integral`, `hasSum_lameEs_sin_integral`: termwise integration of these
  series against a continuous function.
* `lame_normalization_seq_identity`: the sequence identity behind the normalizations 29.6.12,
  29.6.27, 29.6.42 and 29.6.57.

-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set

open scoped Real Topology

noncomputable section

namespace DLMF.Lame

variable {ν k : ℝ}

/-- `φ(K) = π/2 - am(K, k) = 0`. -/
theorem lamePhi_K (hk0 : 0 < k) (hk1 : k < 1) :
    Real.lamePhi (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
  rw [Real.lamePhi, Real.jacobiAmOfParameter_completeEllipticKOfParameter
      (modulus_sq_lt_one hk0 hk1), sub_self]

/-! ### Fourier series from the `C²` theory (helpers) -/

/-- Reindexing a series supported on the residue class `r` mod `2`. -/
lemma hasSum_two_mul_add_of_mod_two {f : ℕ → ℝ} {a : ℝ} (r : ℕ)
    (h0 : ∀ j, j % 2 ≠ r → f j = 0) (h : HasSum f a) : HasSum (fun p => f (2 * p + r)) a := by
  have hg : Function.Injective fun p : ℕ => 2 * p + r := fun a b hab => by simp at hab; omega
  refine (hg.hasSum_iff fun j hj => h0 j fun hjr => hj ⟨j / 2, ?_⟩).2 h
  simp only; omega

/-- `(-1)^j = 1` iff `j` is even, and `(-1)^j = -1` iff `j` is odd (in `ℝ`). -/
lemma neg_one_pow_eq_iff_mod_two (j : ℕ) : ((-1 : ℝ) ^ j = 1 ↔ j % 2 = 0) ∧
    ((-1 : ℝ) ^ j = -1 ↔ j % 2 = 1) := by
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_one_pow, Nat.even_iff.1 h]; norm_num
  · rw [h.neg_one_pow, Nat.odd_iff.1 h]; norm_num

/-- The cosine series of `Ec^m_ν / ρ` in `φ` (all indices, with the parity factor). -/
lemma hasSum_lameEc_cos (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) (weighted : Bool)
    (x : ℝ) :
    HasSum (fun j : ℕ => (if j = 0 then 1 / 2 else 1) *
      ((1 + (-1) ^ m * (-1) ^ j) / 2 *
        Real.lameCosCoeff (fun x => Real.lameEc ν m x k) k weighted j) *
        Real.cos (j * Real.lamePhi x k))
      (Real.lameEc ν m x k / (if weighted then 1 else Real.jacobiDnOfParameter x (k ^ 2))) :=
  hasSum_lameCosCoeff hk0 hk1
    (contDiff_two_of_isLameSolution (modulus_sq_lt_one hk0 hk1)
        (Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 m).1)
    (fun x => (Real.lameEc_parity hk0 hk1 m x).2.2.2.2)
    (fun x => (Real.lameEc_parity hk0 hk1 m x).2.1)
    (fun x => (Real.lameEc_parity hk0 hk1 m x).1) weighted x

/-- The sine series of `Es^m_ν / ρ` in `φ` (all indices, with the parity factor). -/
lemma hasSum_lameEs_sin (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) (weighted : Bool)
    (x : ℝ) :
    HasSum (fun j : ℕ => ((1 - (-1) ^ (m + 1) * (-1) ^ j) / 2 *
        Real.lameSinCoeff (fun x => Real.lameEs ν m x k) k weighted j) *
        Real.sin (j * Real.lamePhi x k))
      (Real.lameEs ν m x k / (if weighted then 1 else Real.jacobiDnOfParameter x (k ^ 2))) :=
  hasSum_lameSinCoeff hk0 hk1
    (contDiff_two_of_isLameSolution (modulus_sq_lt_one hk0 hk1)
        (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 m).1)
    (fun x => (Real.lameEs_parity hk0 hk1 m x).2.2.2.2)
    (fun x => (Real.lameEs_parity hk0 hk1 m x).2.1)
    (fun x => (Real.lameEs_parity hk0 hk1 m x).1) weighted x

/-- For `k² < 1`, `x ↦ cos(j φ(x))` is continuous, `φ = π/2 - am(x, k)`. -/
private lemma continuous_cos_mul_lamePhi (hk : k ^ 2 < 1) (j : ℕ) :
    Continuous fun t => Real.cos (j * Real.lamePhi t k) :=
  Real.continuous_cos.comp (continuous_const.mul
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_lamePhi hk t).continuousAt))

/-- For `k² < 1`, `x ↦ sin(j φ(x))` is continuous, `φ = π/2 - am(x, k)`. -/
private lemma continuous_sin_mul_lamePhi (hk : k ^ 2 < 1) (j : ℕ) :
    Continuous fun t => Real.sin (j * Real.lamePhi t k) :=
  Real.continuous_sin.comp (continuous_const.mul
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_lamePhi hk t).continuousAt))

/-- Termwise integration of the cosine series of `Ec^m_ν / ρ` against a continuous `g`. -/
lemma hasSum_lameEc_cos_integral (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ)
    (weighted : Bool) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun j : ℕ => (if j = 0 then 1 / 2 else 1) *
      ((1 + (-1) ^ m * (-1) ^ j) / 2 *
        Real.lameCosCoeff (fun x => Real.lameEc ν m x k) k weighted j) *
        ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
            Real.cos (j * Real.lamePhi t k) * g t)
      (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
        Real.lameEc ν m t k /
            (if weighted then 1 else Real.jacobiDnOfParameter t (k ^ 2)) * g t) := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEc_parity (ν := ν) hk0 hk1 m
  exact hasSum_integral_mul_of_summable_abs (summable_abs_lameCosCoeff hk0 hk1
    (contDiff_two_of_isLameSolution hk (Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 m).1)
    (fun x => (hpar x).2.2.2.2) (fun x => (hpar x).2.1) (fun x => (hpar x).1) weighted)
    (continuous_cos_mul_lamePhi hk) (fun _ _ => Real.abs_cos_le_one _) hg
    (fun t => hasSum_lameEc_cos hk0 hk1 m weighted t) _ _

/-- Termwise integration of the sine series of `Es^m_ν / ρ` against a continuous `g`. -/
lemma hasSum_lameEs_sin_integral (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ)
    (weighted : Bool) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun j : ℕ => ((1 - (-1) ^ (m + 1) * (-1) ^ j) / 2 *
        Real.lameSinCoeff (fun x => Real.lameEs ν m x k) k weighted j) *
        ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
            Real.sin (j * Real.lamePhi t k) * g t)
      (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
        Real.lameEs ν m t k /
            (if weighted then 1 else Real.jacobiDnOfParameter t (k ^ 2)) * g t) := by
  have hk := modulus_sq_lt_one hk0 hk1
  have hpar := Real.lameEs_parity (ν := ν) hk0 hk1 m
  exact hasSum_integral_mul_of_summable_abs (summable_abs_lameSinCoeff hk0 hk1
    (contDiff_two_of_isLameSolution hk (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 m).1)
    (fun x => (hpar x).2.2.2.2) (fun x => (hpar x).2.1) (fun x => (hpar x).1) weighted)
    (continuous_sin_mul_lamePhi hk) (fun _ _ => Real.abs_sin_le_one _) hg
    (fun t => hasSum_lameEs_sin hk0 hk1 m weighted t) _ _

/-- `∫₀^K cos(jφ) w dn = (π/4) A_j`. -/
lemma integral_cos_lamePhi_mul_dn (w : ℝ → ℝ) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.cos (j * Real.lamePhi t k) *
      (w t * Real.jacobiDnOfParameter t (k ^ 2)) = π / 4 * Real.lameCosCoeff w k true j := by
  rw [Real.lameCosCoeff, ← mul_assoc, show π / 4 * (4 / π) = 1 by field_simp, one_mul]
  congr 1; funext t; simp only [↓reduceIte]; ring

/-- `∫₀^K cos(jφ) w = (π/4) C_j`. -/
lemma integral_cos_lamePhi_mul (w : ℝ → ℝ) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
        Real.cos (j * Real.lamePhi t k) * w t =
      π / 4 * Real.lameCosCoeff w k false j := by
  rw [Real.lameCosCoeff, ← mul_assoc, show π / 4 * (4 / π) = 1 by field_simp, one_mul]
  congr 1; funext t; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- `∫₀^K sin(jφ) w dn = (π/4) B_j`. -/
lemma integral_sin_lamePhi_mul_dn (w : ℝ → ℝ) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.sin (j * Real.lamePhi t k) *
      (w t * Real.jacobiDnOfParameter t (k ^ 2)) = π / 4 * Real.lameSinCoeff w k true j := by
  rw [Real.lameSinCoeff, ← mul_assoc, show π / 4 * (4 / π) = 1 by field_simp, one_mul]
  congr 1; funext t; simp only [↓reduceIte]; ring

/-- `∫₀^K sin(jφ) w = (π/4) D_j`. -/
lemma integral_sin_lamePhi_mul (w : ℝ → ℝ) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
        Real.sin (j * Real.lamePhi t k) * w t =
      π / 4 * Real.lameSinCoeff w k false j := by
  rw [Real.lameSinCoeff, ← mul_assoc, show π / 4 * (4 / π) = 1 by field_simp, one_mul]
  congr 1; funext t; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- For `0 < k < 1`, the Lamé function `x ↦ Ec^m_ν(x, k²)` is continuous. -/
lemma continuous_lameEc (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    Continuous fun x => Real.lameEc ν m x k :=
  (Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 m).1.differentiable.continuous

/-- For `ν ≥ -1/2`, `0 < k < 1`, the Lamé function `x ↦ Es^m_ν(x, k²)` is continuous. -/
lemma continuous_lameEs (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    Continuous fun x => Real.lameEs ν m x k :=
  (Real.lameEs_isLameEigenfunction (ν := ν) hk0 hk1 m).1.differentiable.continuous

/-- The sequence identity behind the normalizations 29.6.12, 29.6.27, 29.6.42, 29.6.57. -/
lemma lame_normalization_seq_identity {C : ℕ → ℝ} (hC : Summable fun p => |C p|) (k e a : ℝ)
    (h : HasSum (fun p => (if p = 0 then e else 1) * C p *
      ((1 - k ^ 2 / 2) * C p - k ^ 2 / 4 * (C (p + 1) + if p = 0 then a else C (p - 1)))) 1) :
    ∃ S T : ℝ, HasSum (fun p => (if p = 0 then e else 1) * C p ^ 2) S ∧
      HasSum (fun p => C p * C (p + 1)) T ∧
      (1 - k ^ 2 / 2) * S - k ^ 2 / 4 * (2 * T + e * C 0 * a - (1 - e) * C 0 * C 1) = 1 := by
  have hC' : Summable C := hC.of_abs
  obtain ⟨M, hM⟩ : ∃ M, ∀ p, |C p| ≤ M := ⟨_, fun p => hC.le_tsum p (fun _ _ => abs_nonneg _)⟩
  have hprod : ∀ g : ℕ → ℕ, Summable fun p => C p * C (g p) := fun g =>
    Summable.of_norm_bounded (hC.mul_right M) fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hsq : Summable fun p => (if p = 0 then e else 1) * C p ^ 2 := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa [sq] using (summable_nat_add_iff 1).2 (hprod id)
  obtain ⟨T, hT⟩ := hprod (· + 1)
  refine ⟨_, T, hsq.hasSum, hT, ?_⟩
  have h1 : HasSum (fun p => (if p = 0 then e else 1) * C p * C (p + 1))
      (T - (1 - e) * C 0 * C 1) := by
    convert hT.sub (hasSum_ite_eq 0 ((1 - e) * C 0 * C 1)) using 1
    funext p; split_ifs with hp <;> simp [hp]; ring
  have h2 : HasSum (fun p => (if p = 0 then e else 1) * C p *
      (if p = 0 then a else C (p - 1))) (T + e * C 0 * a) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ite_true, add_sub_cancel_right,
      Nat.add_one_ne_zero, ite_false, one_mul, add_tsub_cancel_right]
    convert hT using 1; funext p; ring
  have h3 := ((hsq.hasSum.mul_left (1 - k ^ 2 / 2)).sub
    ((h1.add h2).mul_left (k ^ 2 / 4)))
  have := h.unique (by convert h3 using 1; funext p; ring)
  linear_combination -this

/-- `cos(|j - 2| φ) = cos((j - 2) φ)`. -/
private lemma cos_natAbs_sub_two_mul (j : ℕ) (φ : ℝ) :
    Real.cos (((Int.natAbs ((j : ℤ) - 2) : ℕ) : ℝ) * φ) = Real.cos (((j : ℝ) - 2) * φ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
  rcases abs_choice ((j : ℝ) - 2) with h | h <;> rw [h]
  rw [neg_mul, Real.cos_neg]

/-- `sin(|j - 2| φ) = ± sin((j - 2) φ)`. -/
private lemma sin_natAbs_sub_two_mul (j : ℕ) (φ : ℝ) :
    (if j < 2 then -1 else 1) * Real.sin (((Int.natAbs ((j : ℤ) - 2) : ℕ) : ℝ) * φ) =
      Real.sin (((j : ℝ) - 2) * φ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
  split_ifs with hj
  · rw [abs_of_neg (by linarith [show (j : ℝ) < 2 by exact_mod_cast hj])]
    simp only [neg_mul, Real.sin_neg, one_mul, neg_neg]
  · rw [abs_of_nonneg (by linarith [show (2 : ℝ) ≤ j by exact_mod_cast not_lt.1 hj]),
      one_mul]

/-- `∫₀^K cos(jφ) w dn² = (π/4)((1 - k²/2) C_j - (k²/4)(C_{j+2} + C_{|j-2|}))`. -/
lemma integral_cos_lamePhi_mul_dn_sq (hk : k ^ 2 < 1) {w : ℝ → ℝ} (hw : Continuous w) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.cos (j * Real.lamePhi t k) *
      (w t * Real.jacobiDnOfParameter t (k ^ 2) ^ 2) =
      π / 4 * ((1 - k ^ 2 / 2) * Real.lameCosCoeff w k false j - k ^ 2 / 4 *
        (Real.lameCosCoeff w k false (j + 2) +
          Real.lameCosCoeff w k false (Int.natAbs ((j : ℤ) - 2)))) := by
  have hi : ∀ i : ℕ, IntervalIntegrable (fun t => Real.cos (i * Real.lamePhi t k) * w t)
      MeasureTheory.volume 0 (Real.completeEllipticKOfParameter (k ^ 2)) := fun i =>
    ((continuous_cos_mul_lamePhi hk i).mul hw).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun t => (1 - k ^ 2 / 2) *
      (Real.cos (j * Real.lamePhi t k) * w t) - k ^ 2 / 4 *
      (Real.cos ((↑(j + 2) : ℝ) * Real.lamePhi t k) * w t + (Real.cos
        ((↑(Int.natAbs ((j : ℤ) - 2)) : ℝ) * Real.lamePhi t k) * w t))) fun t _ => ?_]
  · rw [intervalIntegral.integral_sub ((hi _).const_mul _)
      (((hi _).add ((hi _))).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi _) (hi _),
      integral_cos_lamePhi_mul, integral_cos_lamePhi_mul, integral_cos_lamePhi_mul]
    ring
  simp only
  have hd := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk t
  rw [cos_natAbs_sub_two_mul, ← cos_lamePhi] at *
  have e1 : Real.cos (((j + 2 : ℕ) : ℝ) * Real.lamePhi t k) = Real.cos (j * Real.lamePhi t k) *
      Real.cos (2 * Real.lamePhi t k) - Real.sin (j * Real.lamePhi t k) *
        Real.sin (2 * Real.lamePhi t k) := by rw [← Real.cos_add]; push_cast; ring_nf
  have e2 : Real.cos (((j : ℝ) - 2) * Real.lamePhi t k) = Real.cos (j * Real.lamePhi t k) *
      Real.cos (2 * Real.lamePhi t k) + Real.sin (j * Real.lamePhi t k) *
        Real.sin (2 * Real.lamePhi t k) := by rw [← Real.cos_sub]; ring_nf
  rw [e1, e2, Real.cos_two_mul]
  linear_combination (Real.cos (j * Real.lamePhi t k) * w t) * hd

/-- `∫₀^K sin(jφ) w dn² = (π/4)((1 - k²/2) D_j - (k²/4)(D_{j+2} ± D_{|j-2|}))`. -/
lemma integral_sin_lamePhi_mul_dn_sq (hk : k ^ 2 < 1) {w : ℝ → ℝ} (hw : Continuous w) (j : ℕ) :
    ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.sin (j * Real.lamePhi t k) *
      (w t * Real.jacobiDnOfParameter t (k ^ 2) ^ 2) =
      π / 4 * ((1 - k ^ 2 / 2) * Real.lameSinCoeff w k false j - k ^ 2 / 4 *
        (Real.lameSinCoeff w k false (j + 2) + (if j < 2 then -1 else 1) *
          Real.lameSinCoeff w k false (Int.natAbs ((j : ℤ) - 2)))) := by
  have hi : ∀ i : ℕ, IntervalIntegrable (fun t => Real.sin (i * Real.lamePhi t k) * w t)
      MeasureTheory.volume 0 (Real.completeEllipticKOfParameter (k ^ 2)) := fun i =>
    ((continuous_sin_mul_lamePhi hk i).mul hw).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun t => (1 - k ^ 2 / 2) *
      (Real.sin (j * Real.lamePhi t k) * w t) - k ^ 2 / 4 *
      (Real.sin ((↑(j + 2) : ℝ) * Real.lamePhi t k) * w t + (if j < 2 then -1 else 1) * (Real.sin
        ((↑(Int.natAbs ((j : ℤ) - 2)) : ℝ) * Real.lamePhi t k) * w t))) fun t _ => ?_]
  · rw [intervalIntegral.integral_sub ((hi _).const_mul _)
      (((hi _).add (((hi _).const_mul _))).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi _) ((hi _).const_mul _),
      intervalIntegral.integral_const_mul, integral_sin_lamePhi_mul, integral_sin_lamePhi_mul,
      integral_sin_lamePhi_mul]
    ring
  simp only
  have hd := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk t
  have hs := sin_natAbs_sub_two_mul j (Real.lamePhi t k)
  rw [← cos_lamePhi] at hd
  have e1 : Real.sin (((j + 2 : ℕ) : ℝ) * Real.lamePhi t k) = Real.sin (j * Real.lamePhi t k) *
      Real.cos (2 * Real.lamePhi t k) + Real.cos (j * Real.lamePhi t k) *
        Real.sin (2 * Real.lamePhi t k) := by rw [← Real.sin_add]; push_cast; ring_nf
  have e2 : Real.sin (((j : ℝ) - 2) * Real.lamePhi t k) = Real.sin (j * Real.lamePhi t k) *
      Real.cos (2 * Real.lamePhi t k) - Real.cos (j * Real.lamePhi t k) *
        Real.sin (2 * Real.lamePhi t k) := by rw [← Real.sin_sub]; ring_nf
  rw [e2] at hs; rw [e1]; rw [Real.cos_two_mul] at hs ⊢
  linear_combination (Real.sin (j * Real.lamePhi t k) * w t) * hd + k ^ 2 / 4 * w t * hs

/-- A real solution of Lamé's equation is `C³`. -/
private lemma contDiff_three_of_isLameSolution {h : ℝ} {w : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w) : ContDiff ℝ 3 w := by
  have hdd : deriv (deriv w) =
      fun x => -(h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) * w x :=
    funext fun x => (hw.hasDerivAt_deriv x).deriv
  have hsn : ContDiff ℝ 1 fun x => Real.jacobiSnOfParameter x (k ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (Real.hasDerivAt_jacobiSnOfParameter hk x).differentiableAt, ?_⟩
    rw [show deriv (fun x => Real.jacobiSnOfParameter x (k ^ 2)) =
      fun x => Real.jacobiCnOfParameter x (k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) from
      funext fun x => (Real.hasDerivAt_jacobiSnOfParameter hk x).deriv]
    exact (continuous_iff_continuousAt.2 fun x =>
      (Real.hasDerivAt_jacobiCnOfParameter hk x).continuousAt).mul
      (continuous_iff_continuousAt.2 fun x =>
          (Real.hasDerivAt_jacobiDnOfParameter hk x).continuousAt)
  have hw1 : ContDiff ℝ 1 w := (contDiff_two_of_isLameSolution hk hw).of_le (by norm_num)
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hw.differentiable, by simp, ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hw.hasDerivAt_deriv x).differentiableAt, by simp, ?_⟩
  rw [hdd]
  exact ((contDiff_const.sub (contDiff_const.mul (hsn.pow 2))).neg).mul hw1

/-- For `k² < 1`, the incomplete elliptic integral `ψ ↦ F(ψ, k)` is `C³`. -/
private lemma contDiff_three_incompleteEllipticFOfParameter (hk : k ^ 2 < 1) :
    ContDiff ℝ 3 (fun ψ => Real.incompleteEllipticFOfParameter ψ (k ^ 2)) := by
  have hd : deriv (fun ψ => Real.incompleteEllipticFOfParameter ψ (k ^ 2)) =
      fun ψ => (1 - k ^ 2 * Real.sin ψ ^ 2) ^ (-(1 / 2) : ℝ) :=
    funext fun ψ => (Real.hasDerivAt_incompleteEllipticFOfParameter hk ψ).deriv
  have hpos : ∀ ψ, 0 < 1 - k ^ 2 * Real.sin ψ ^ 2 := fun ψ => by
    have := Real.sin_sq_le_one ψ
    nlinarith [sq_nonneg k, sq_nonneg (Real.sin ψ)]
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun ψ => (Real.hasDerivAt_incompleteEllipticFOfParameter hk
      ψ).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.pow 2))).rpow_const_of_ne
    fun ψ => (hpos ψ).ne'

/-- For `k² < 1`, the weight `ρ(φ)` (`1` or `(1 - k² cos²φ)^{1/2}`) is `C³`. -/
private lemma contDiff_three_fourierWeight (hk : k ^ 2 < 1) (weighted : Bool) :
    ContDiff ℝ 3 (fourierWeight k weighted) := by
  unfold fourierWeight; cases weighted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.pow 2))).rpow_const_of_ne
      fun φ => (one_sub_sq_mul_cos_sq_pos hk φ).ne'
  · simpa using contDiff_const

/-- If `w` is `C³` then so is `φ ↦ w(F(π/2 - φ, k))/ρ(φ)`, for `k² < 1`. -/
private lemma contDiff_three_phiTransform (hk : k ^ 2 < 1) {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (weighted : Bool) : ContDiff ℝ 3 (phiTransform w k weighted) :=
  (hw.comp ((contDiff_three_incompleteEllipticFOfParameter hk).comp
      (contDiff_const.sub contDiff_id))).div
    (contDiff_three_fourierWeight hk weighted) fun φ => (fourierWeight_pos hk weighted φ).ne'

/-- Termwise differentiation at `φ = 0` of the sine series of a Lamé solution with
`w(2K - x) = -w(x)`: `∑ j b_j = F'(0)`. -/
lemma hasSum_mul_lameSinCoeff (hk0 : 0 < k) (hk1 : k < 1) {h : ℝ} {w : ℝ → ℝ}
    (hw : Real.IsLameSolution h ν k w)
    (h4 : ∀ x, w (x + 4 * Real.completeEllipticKOfParameter (k ^ 2)) = w x)
    (hσ : ∀ x, w (2 * Real.completeEllipticKOfParameter (k ^ 2) - x) = -w x) {δ : ℝ}
    (hδ : ∀ x, w (-x) = δ * w x) (weighted : Bool) :
    HasSum (fun j : ℕ => (j : ℝ) * ((1 - δ * (-1) ^ j) / 2 * Real.lameSinCoeff w k weighted j))
      (deriv (phiTransform w k weighted) 0) := by
  have hk := modulus_sq_lt_one hk0 hk1
  set F := phiTransform w k weighted with hFdef
  have hF3 := contDiff_three_phiTransform hk (contDiff_three_of_isLameSolution hk hw) weighted
  have hF1 : Differentiable ℝ F := hF3.differentiable (by norm_num)
  have hG : ContDiff ℝ 2 (deriv F) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv] at hF3
    exact hF3.2.2
  have hσ' : ∀ x, w (2 * Real.completeEllipticKOfParameter (k ^ 2) - x) = -1 * w x := fun x => by
    rw [hσ, neg_one_mul]
  have hodd : ∀ t, F (-t) = -F t := fun t => by
    rw [hFdef, phiTransform_neg hk hσ', neg_one_mul]
  have hper : Function.Periodic F (2 * π) := phiTransform_periodic hk h4
  have hev : ∀ t, deriv F (-t) = deriv F t := fun t => by
    have h1 : deriv (fun s => F (-s)) t = -deriv F (-t) := deriv_comp_neg F t
    have h2 : deriv (fun s => -F s) t = -deriv F t := by
      simp
    rw [show (fun s => F (-s)) = fun s => -F s from funext hodd, h2] at h1
    linarith
  have hperd : Function.Periodic (deriv F) (2 * π) := fun x => by
    have := deriv_comp_add_const (f := F) (a := 2 * π) (x := x)
    rwa [show (fun x => F (x + 2 * π)) = F from funext hper, eq_comm] at this
  have hs := hasSum_cos_series_of_even hG hperd hev 0
  have hF0 : F 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  have hFπ : F π = 0 := by
    have h1 := hodd π
    rw [show -π = π - 2 * π by ring, hper.sub_eq] at h1
    linarith
  have hcoef : ∀ n : ℕ, 2 / π * ∫ t in (0 : ℝ)..π, deriv F t * Real.cos (n * t) =
      n * (2 / π * ∫ t in (0 : ℝ)..π, F t * Real.sin (n * t)) := fun n => by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
      (u := fun t => Real.cos (n * t)) (v := F) (u' := fun t => -(n * Real.sin (n * t)))
      (v' := deriv F)
      (fun t _ => by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (n : ℝ)).cos)
      (fun t _ => (hF1 t).hasDerivAt)
      ((by fun_prop : Continuous fun t => -(n * Real.sin (n * t))).intervalIntegrable _ _)
      ((hG.continuous).intervalIntegrable _ _)
    rw [hF0, hFπ] at hibp
    rw [show (∫ t in (0 : ℝ)..π, deriv F t * Real.cos (n * t)) =
      ∫ t in (0 : ℝ)..π, Real.cos (n * t) * deriv F t by congr 1; funext t; ring, hibp]
    simp only [mul_zero, sub_zero, zero_sub]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  convert hs using 1
  funext n
  rw [hcoef, lameSinCoeff_eq_integral hk0 hk1 (contDiff_two_of_isLameSolution hk hw) hδ weighted n]
  split_ifs with hn
  · simp [hn]
  · simp [hFdef]

/-- `F'(0) > 0` for `F = w(x(φ))/ρ(φ)` when `w(K) = 0` and `w'(K) < 0`. -/
lemma deriv_phiTransform_pos (hk : k ^ 2 < 1) {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hK : w (Real.completeEllipticKOfParameter (k ^ 2)) = 0)
        (hd : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) < 0)
    (weighted : Bool) : 0 < deriv (phiTransform w k weighted) 0 := by
  set c := (1 - k ^ 2 * Real.sin (π / 2 - 0) ^ 2) ^ (-(1 / 2) : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by
    have := Real.sin_sq_le_one (π / 2 - 0)
    nlinarith [sq_nonneg k, sq_nonneg (Real.sin (π / 2 - 0))]) _
  have hg : HasDerivAt
      (fun φ => Real.incompleteEllipticFOfParameter (π / 2 - φ) (k ^ 2)) (c * -1) 0 :=
    (Real.hasDerivAt_incompleteEllipticFOfParameter hk (π / 2 - 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_sub (π / 2))
  have hg0 : Real.incompleteEllipticFOfParameter (π / 2 - 0) (k ^ 2) =
      Real.completeEllipticKOfParameter (k ^ 2) := by
    rw [sub_zero, Real.incompleteEllipticFOfParameter_pi_div_two]
  have hwg := (hw (Real.incompleteEllipticFOfParameter (π / 2 - 0)
      (k ^ 2))).hasDerivAt.comp (0 : ℝ) hg
  have hρ := ((contDiff_three_fourierWeight hk weighted).differentiable (by norm_num) 0).hasDerivAt
  have hρ0 := fourierWeight_pos hk weighted 0
  have hdiv := hwg.div hρ hρ0.ne'
  have e := hdiv.deriv
  change deriv (phiTransform w k weighted) 0 = _ at e
  rw [e]
  simp only [Function.comp]
  rw [hg0, hK, zero_mul, sub_zero]
  exact div_pos (mul_pos (by nlinarith) hρ0) (by positivity)

end DLMF.Lame
end
end
