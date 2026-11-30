/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Polynomials.Basic
import DLMF.Lame.Polynomials.Basis
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.ModulusInversion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial operators for Lamé solutions

Lamé polynomial eigenvectors solve the differential equation after the substitution
`s = sn(z, k)`. The Chebyshev series satisfy the type-indexed three-term recurrence
of DLMF §§29.12 and 29.15, including the truncation boundary.

## Main results

* `lameSnOperator`.
* `lamePolynomialCoeff_recurrence_row_complex`.
* `lamePolynomialE_isLameSolutionOn`.
* `exists_lameSnOperator_eq_zero`.
-/

public noncomputable section

open Polynomial Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set
open scoped Topology
open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

namespace DLMF.Lame

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- The value at `s` of the operator `(1-s²)(1-k²s²)G'' - s M G' + (N + h - λk²s²) G`. -/
@[expose]
def lameSnOperator (k h lam M N : ℂ) (G : ℂ[X]) (s : ℂ) : ℂ :=
  (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) * (derivative (derivative G)).eval s -
    s * M * (derivative G).eval s + (N + h - lam * k ^ 2 * s ^ 2) * G.eval s

/-- The defining formula of `lameSnOperator`. -/
theorem lameSnOperator_def (k h lam M N : ℂ) (G : ℂ[X]) (s : ℂ) :
    lameSnOperator k h lam M N G s =
      (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) * (derivative (derivative G)).eval s -
        s * M * (derivative G).eval s + (N + h - lam * k ^ 2 * s ^ 2) * G.eval s := rfl

/-- Evaluated Chebyshev identities used for the operator. -/
private lemma chebyshevT_eval_identities (j : ℤ) (s : ℂ) :
    (1 - s ^ 2) * (derivative (derivative (Chebyshev.T ℂ j))).eval s =
        s * (derivative (Chebyshev.T ℂ j)).eval s - (j : ℂ) ^ 2 * (Chebyshev.T ℂ j).eval s ∧
      (1 - s ^ 2) * (derivative (Chebyshev.T ℂ j)).eval s =
        (j : ℂ) * ((Chebyshev.T ℂ (j - 1)).eval s - s * (Chebyshev.T ℂ j).eval s) ∧
      ∀ m : ℤ, (Chebyshev.T ℂ (m + 2)).eval s =
        2 * s * (Chebyshev.T ℂ (m + 1)).eval s - (Chebyshev.T ℂ m).eval s := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · have h := congrArg (eval s)
      (Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℂ) j)
    simp only [Function.iterate_succ, Function.comp_apply] at h
    simpa [eval_mul, eval_sub, eval_pow, eval_X] using h
  · have h := congrArg (eval s)
      (Chebyshev.one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℂ) (j - 1))
    simp only [sub_add_cancel] at h
    simpa [eval_mul, eval_sub, eval_pow, eval_X] using h
  · simp [eval_mul, eval_sub, eval_X]

/-- Evaluated Chebyshev identities for `U_j`. -/
private lemma chebyshevU_eval_identities (j : ℤ) (s : ℂ) :
    (1 - s ^ 2) * (derivative (derivative (Chebyshev.U ℂ j))).eval s =
        3 * s * (derivative (Chebyshev.U ℂ j)).eval s -
          ((j : ℂ) + 2) * j * (Chebyshev.U ℂ j).eval s ∧
      ((j : ℂ) + 1) * (Chebyshev.T ℂ (j + 1)).eval s =
        s * (Chebyshev.U ℂ j).eval s - (1 - s ^ 2) * (derivative (Chebyshev.U ℂ j)).eval s ∧
      (Chebyshev.T ℂ (j + 1)).eval s =
        (Chebyshev.U ℂ (j + 1)).eval s - s * (Chebyshev.U ℂ j).eval s ∧
      ∀ m : ℤ, (Chebyshev.U ℂ (m + 2)).eval s =
        2 * s * (Chebyshev.U ℂ (m + 1)).eval s - (Chebyshev.U ℂ m).eval s := by
  refine ⟨?_, ?_, ?_, fun m => ?_⟩
  · have h := congrArg (eval s)
      (Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℂ) j)
    simp only [Function.iterate_succ, Function.comp_apply] at h
    simpa [eval_mul, eval_sub, eval_pow, eval_X] using h
  · have h := congrArg (eval s) (Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℂ) j)
    simpa [eval_mul, eval_sub, eval_pow, eval_X] using h
  · have h := congrArg (eval s) (Chebyshev.T_eq_U_sub_X_mul_U ℂ (j + 1))
    simpa [eval_mul, eval_sub, eval_X] using h
  · simp [eval_mul, eval_sub, eval_X]

/-- Operator identity for `T_j` with prefactor `1`. -/
private lemma lameSnOperator_chebyshevT (k h lam s : ℂ) (j : ℤ) :
    lameSnOperator k h lam (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2) 0 (Chebyshev.T ℂ j) s =
      k ^ 2 * (j ^ 2 + j - lam) / 4 * (Chebyshev.T ℂ (j + 2)).eval s +
        (2 * h + j ^ 2 * k ^ 2 - 2 * j ^ 2 - k ^ 2 * lam) / 2 * (Chebyshev.T ℂ j).eval s +
        k ^ 2 * (j ^ 2 - j - lam) / 4 * (Chebyshev.T ℂ (j - 2)).eval s := by
  obtain ⟨H0, H1, R⟩ := chebyshevT_eval_identities j s
  have r0 := R (j - 2)
  have r1 := R (j - 1)
  have r2 := R j
  rw [show j - 2 + 2 = j by ring, show j - 2 + 1 = j - 1 by ring] at r0
  rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at r1
  unfold lameSnOperator
  linear_combination (1 - k ^ 2 * s ^ 2) * H0 + (-s * k ^ 2) * H1 +
    (-k ^ 2 * (j ^ 2 - j - lam) / 4) * r0 + (-s * k ^ 2 * (j ^ 2 + j - lam) / 2) * r1 +
    (-k ^ 2 * (j ^ 2 + j - lam) / 4) * r2

/-- Operator identity for `T_j` with prefactor `dn`. -/
private lemma lameSnOperator_chebyshevT_dn (k h lam s : ℂ) (j : ℤ) :
    lameSnOperator k h lam (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * k ^ 2 * (1 - s ^ 2))
        (-k ^ 2 * (1 - 2 * s ^ 2)) (Chebyshev.T ℂ j) s =
      k ^ 2 * (j ^ 2 + 3 * j - lam + 2) / 4 * (Chebyshev.T ℂ (j + 2)).eval s +
        (2 * h + j ^ 2 * k ^ 2 - 2 * j ^ 2 - k ^ 2 * lam) / 2 * (Chebyshev.T ℂ j).eval s +
        k ^ 2 * (j ^ 2 - 3 * j - lam + 2) / 4 * (Chebyshev.T ℂ (j - 2)).eval s := by
  obtain ⟨H0, H1, R⟩ := chebyshevT_eval_identities j s
  have r0 := R (j - 2)
  have r1 := R (j - 1)
  have r2 := R j
  rw [show j - 2 + 2 = j by ring, show j - 2 + 1 = j - 1 by ring] at r0
  rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at r1
  unfold lameSnOperator
  linear_combination (1 - k ^ 2 * s ^ 2) * H0 + (-3 * s * k ^ 2) * H1 +
    (-k ^ 2 * (j ^ 2 - 3 * j - lam + 2) / 4) * r0 +
    (-s * k ^ 2 * (j ^ 2 + 3 * j - lam + 2) / 2) * r1 +
    (-k ^ 2 * (j ^ 2 + 3 * j - lam + 2) / 4) * r2

/-- Operator identity for `U_j` with prefactor `cn`. -/
private lemma lameSnOperator_chebyshevU_cn (k h lam s : ℂ) (j : ℤ) :
    lameSnOperator k h lam (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * (1 - k ^ 2 * s ^ 2))
        (2 * k ^ 2 * s ^ 2 - 1) (Chebyshev.U ℂ j) s =
      k ^ 2 * (j ^ 2 + 3 * j - lam + 2) / 4 * (Chebyshev.U ℂ (j + 2)).eval s +
        (2 * h + j ^ 2 * k ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * lam + k ^ 2 - 2) / 2 *
          (Chebyshev.U ℂ j).eval s +
        k ^ 2 * (j ^ 2 + j - lam) / 4 * (Chebyshev.U ℂ (j - 2)).eval s := by
  obtain ⟨H0, H1, H2, R⟩ := chebyshevU_eval_identities j s
  have r0 := R (j - 2)
  have r1 := R (j - 1)
  have r2 := R j
  rw [show j - 2 + 2 = j by ring, show j - 2 + 1 = j - 1 by ring] at r0
  rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at r1
  unfold lameSnOperator
  linear_combination (1 - k ^ 2 * s ^ 2) * H0 + (-s * k ^ 2) * H1 + (s * k ^ 2 * (j + 1)) * H2 +
    (-k ^ 2 * (j ^ 2 + j - lam) / 4) * r0 + (-s * k ^ 2 * (j ^ 2 + j - lam) / 2) * r1 +
    (-k ^ 2 * (j ^ 2 + 3 * j - lam + 2) / 4) * r2

/-- Operator identity for `U_j` with prefactor `cn dn`. -/
private lemma lameSnOperator_chebyshevU_cn_dn (k h lam s : ℂ) (j : ℤ) :
    lameSnOperator k h lam (3 * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2))
        (4 * k ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2)) (Chebyshev.U ℂ j) s =
      k ^ 2 * (j ^ 2 + 5 * j - lam + 6) / 4 * (Chebyshev.U ℂ (j + 2)).eval s +
        (2 * h + j ^ 2 * k ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * lam + k ^ 2 - 2) / 2 *
          (Chebyshev.U ℂ j).eval s +
        k ^ 2 * (j ^ 2 - j - lam) / 4 * (Chebyshev.U ℂ (j - 2)).eval s := by
  obtain ⟨H0, H1, H2, R⟩ := chebyshevU_eval_identities j s
  have r0 := R (j - 2)
  have r1 := R (j - 1)
  have r2 := R j
  rw [show j - 2 + 2 = j by ring, show j - 2 + 1 = j - 1 by ring] at r0
  rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at r1
  unfold lameSnOperator
  linear_combination (1 - k ^ 2 * s ^ 2) * H0 + (-3 * s * k ^ 2) * H1 +
    (3 * s * k ^ 2 * (j + 1)) * H2 +
    (-k ^ 2 * (j ^ 2 - j - lam) / 4) * r0 + (-s * k ^ 2 * (j ^ 2 - j - lam) / 2) * r1 +
    (-k ^ 2 * (j ^ 2 + 5 * j - lam + 6) / 4) * r2

/-- First and second derivatives of `F(z) G(sn z)` at a regular point. -/
private lemma hasDerivAt_mul_eval_jacobiSn {k : ℂ} (hk : k ∈ jacobiModulusDomain) (F F1 : ℂ → ℂ)
    (F2 : ℂ) (G : ℂ[X])
    {z : ℂ} (hz : IsJacobiRegular .n z k)
    (hF : ∀ y, IsJacobiRegular .n y k → HasDerivAt F (F1 y) y) (hF1 : HasDerivAt F1 F2 z) :
    HasDerivAt (deriv fun z => F z * G.eval (jacobiSn z k))
      (F2 * G.eval (jacobiSn z k) +
        2 * F1 z * ((derivative G).eval (jacobiSn z k) * (jacobiCn z k * jacobiDn z k)) +
        F z * ((derivative (derivative G)).eval (jacobiSn z k) *
            (jacobiCn z k * jacobiDn z k) ^ 2 +
          (derivative G).eval (jacobiSn z k) *
            (-(jacobiSn z k * jacobiDn z k) * jacobiDn z k +
              jacobiCn z k * -(k ^ 2 * jacobiSn z k * jacobiCn z k)))) z := by
  have hE1 : ∀ y, IsJacobiRegular .n y k → HasDerivAt (fun z => F z * G.eval (jacobiSn z k))
      (F1 y * G.eval (jacobiSn y k) +
        F y * ((derivative G).eval (jacobiSn y k) * (jacobiCn y k * jacobiDn y k))) y :=
    fun y hy => (hF y hy).mul ((G.hasDerivAt _).comp y (hasDerivAt_jacobiSn hk hy))
  have hev : ∀ᶠ y in 𝓝 z, IsJacobiRegular .n y k := eventually_jacobiLetterTheta_ne_zero hk hz
  have hd : deriv (fun z => F z * G.eval (jacobiSn z k)) =ᶠ[𝓝 z] fun y =>
      F1 y * G.eval (jacobiSn y k) +
        F y * ((derivative G).eval (jacobiSn y k) * (jacobiCn y k * jacobiDn y k)) :=
    hev.mono fun y hy => (hE1 y hy).deriv
  have hs := hasDerivAt_jacobiSn hk hz
  have hc := hasDerivAt_jacobiCn hk hz
  have hdn := hasDerivAt_jacobiDn hk hz
  have hG := (G.hasDerivAt _).comp z hs
  have hG' := ((derivative G).hasDerivAt _).comp z hs
  have h := (hF1.mul hG).add ((hF z hz).mul (hG'.mul (hc.mul hdn)))
  refine (h.congr_of_eventuallyEq hd).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply]
  ring

/-- Lamé's equation for `F(z) G(sn z)` from the pointwise identity for its second derivative. -/
private lemma isLameSolutionOn_mul_eval_jacobiSn {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (F F1 F2 : ℂ → ℂ) (G : ℂ[X])
    (h ν : ℂ) (hF : ∀ y, IsJacobiRegular .n y k → HasDerivAt F (F1 y) y)
    (hF1 : ∀ y, IsJacobiRegular .n y k → HasDerivAt F1 (F2 y) y)
    (hval : ∀ y, IsJacobiRegular .n y k →
      F2 y * G.eval (jacobiSn y k) +
        2 * F1 y * ((derivative G).eval (jacobiSn y k) * (jacobiCn y k * jacobiDn y k)) +
        F y * ((derivative (derivative G)).eval (jacobiSn y k) *
            (jacobiCn y k * jacobiDn y k) ^ 2 +
          (derivative G).eval (jacobiSn y k) *
            (-(jacobiSn y k * jacobiDn y k) * jacobiDn y k +
              jacobiCn y k * -(k ^ 2 * jacobiSn y k * jacobiCn y k))) =
        -(h - ν * (ν + 1) * k ^ 2 * jacobiSn y k ^ 2) * (F y * G.eval (jacobiSn y k))) :
    IsLameSolutionOn h ν k (fun z => F z * G.eval (jacobiSn z k))
      {z | IsJacobiRegular .n z k} := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hF z hz).mul ((G.hasDerivAt _).comp z (hasDerivAt_jacobiSn hk hz))).differentiableAt
  · exact (hasDerivAt_mul_eval_jacobiSn hk F F1 (F2 z) G hz hF (hF1 z hz)).congr_deriv (hval z hz)

/-- The case of prefactor `1`. -/
private lemma isLameSolutionOn_of_lameSnOperator_one {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (G : ℂ[X]) (h ν : ℂ)
    (hop : ∀ s, lameSnOperator k h (ν * (ν + 1)) (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2) 0 G s = 0) :
    IsLameSolutionOn h ν k (fun z => 1 * G.eval (jacobiSn z k)) {z | IsJacobiRegular .n z k} := by
  refine isLameSolutionOn_mul_eval_jacobiSn hk (fun _ => 1) (fun _ => 0) (fun _ => 0) G h ν
    (fun y _ => hasDerivAt_const y 1) (fun y _ => hasDerivAt_const y 0) fun y hy => ?_
  obtain ⟨e1, e2⟩ := jacobi_sq_sum hk hy
  have := hop (jacobiSn y k)
  unfold lameSnOperator at this
  set s := jacobiSn y k; set c := jacobiCn y k; set d := jacobiDn y k
  set G0 := G.eval s; set G1 := (derivative G).eval s
  set G2 := (derivative (derivative G)).eval s
  linear_combination this + (-G1 * k ^ 2 * s + G2 * d ^ 2) * e1 + (-G1 * s - G2 * s ^ 2 + G2) * e2

/-- The case of prefactor `cn`. -/
private lemma isLameSolutionOn_of_lameSnOperator_cn {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (G : ℂ[X]) (h ν : ℂ)
    (hop : ∀ s, lameSnOperator k h (ν * (ν + 1))
      (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * (1 - k ^ 2 * s ^ 2))
      (2 * k ^ 2 * s ^ 2 - 1) G s = 0) :
    IsLameSolutionOn h ν k (fun z => jacobiCn z k * G.eval (jacobiSn z k))
      {z | IsJacobiRegular .n z k} := by
  refine isLameSolutionOn_mul_eval_jacobiSn hk (fun y => jacobiCn y k)
      (fun y => -(jacobiSn y k * jacobiDn y k))
    (fun y => -(jacobiCn y k * jacobiDn y k * jacobiDn y k +
      jacobiSn y k * -(k ^ 2 * jacobiSn y k * jacobiCn y k))) G h ν
    (fun y hy => hasDerivAt_jacobiCn hk hy)
    (fun y hy => ((hasDerivAt_jacobiSn hk hy).mul (hasDerivAt_jacobiDn hk hy)).neg)
    fun y hy => ?_
  obtain ⟨e1, e2⟩ := jacobi_sq_sum hk hy
  have := hop (jacobiSn y k)
  unfold lameSnOperator at this
  set s := jacobiSn y k; set c := jacobiCn y k; set d := jacobiDn y k
  set G0 := G.eval s; set G1 := (derivative G).eval s
  set G2 := (derivative (derivative G)).eval s
  linear_combination c * this + (-c * (G1 * k ^ 2 * s - G2 * d ^ 2)) * e1 +
    (-c * (G0 + 3 * G1 * s + G2 * s ^ 2 - G2)) * e2

/-- The case of prefactor `dn`. -/
private lemma isLameSolutionOn_of_lameSnOperator_dn {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (G : ℂ[X]) (h ν : ℂ)
    (hop : ∀ s, lameSnOperator k h (ν * (ν + 1))
      (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * k ^ 2 * (1 - s ^ 2)) (-k ^ 2 * (1 - 2 * s ^ 2)) G s =
        0) :
    IsLameSolutionOn h ν k (fun z => jacobiDn z k * G.eval (jacobiSn z k))
      {z | IsJacobiRegular .n z k} := by
  refine isLameSolutionOn_mul_eval_jacobiSn hk (fun y => jacobiDn y k)
    (fun y => -(k ^ 2 * jacobiSn y k * jacobiCn y k))
    (fun y => -(k ^ 2 * (jacobiCn y k * jacobiDn y k) * jacobiCn y k +
      k ^ 2 * jacobiSn y k * -(jacobiSn y k * jacobiDn y k))) G h ν
    (fun y hy => hasDerivAt_jacobiDn hk hy)
    (fun y hy => (((hasDerivAt_jacobiSn hk hy).const_mul (k ^ 2)).mul
      (hasDerivAt_jacobiCn hk hy)).neg.congr_deriv (by ring))
    fun y hy => ?_
  obtain ⟨e1, e2⟩ := jacobi_sq_sum hk hy
  have := hop (jacobiSn y k)
  unfold lameSnOperator at this
  set s := jacobiSn y k; set c := jacobiCn y k; set d := jacobiDn y k
  set G0 := G.eval s; set G1 := (derivative G).eval s
  set G2 := (derivative (derivative G)).eval s
  linear_combination d * this + (-d * (G0 * k ^ 2 + 3 * G1 * k ^ 2 * s - G2 * d ^ 2)) * e1 +
    (-d * (G1 * s + G2 * s ^ 2 - G2)) * e2

/-- The case of prefactor `cn dn`. -/
private lemma isLameSolutionOn_of_lameSnOperator_cn_dn {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (G : ℂ[X]) (h ν : ℂ)
    (hop : ∀ s, lameSnOperator k h (ν * (ν + 1)) (3 * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2))
      (4 * k ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2)) G s = 0) :
    IsLameSolutionOn h ν k (fun z => jacobiCn z k * jacobiDn z k * G.eval (jacobiSn z k))
      {z | IsJacobiRegular .n z k} := by
  refine isLameSolutionOn_mul_eval_jacobiSn hk (fun y => jacobiCn y k * jacobiDn y k)
    (fun y => -(jacobiSn y k * jacobiDn y k) * jacobiDn y k +
      jacobiCn y k * -(k ^ 2 * jacobiSn y k * jacobiCn y k))
    (fun y => -(jacobiCn y k * jacobiDn y k * jacobiDn y k +
        jacobiSn y k * -(k ^ 2 * jacobiSn y k * jacobiCn y k)) * jacobiDn y k +
      -(jacobiSn y k * jacobiDn y k) * -(k ^ 2 * jacobiSn y k * jacobiCn y k) +
      (-(jacobiSn y k * jacobiDn y k) * -(k ^ 2 * jacobiSn y k * jacobiCn y k) +
        jacobiCn y k * -(k ^ 2 * (jacobiCn y k * jacobiDn y k * jacobiCn y k +
          jacobiSn y k * -(jacobiSn y k * jacobiDn y k))))) G h ν
    (fun y hy => (hasDerivAt_jacobiCn hk hy).mul (hasDerivAt_jacobiDn hk hy))
    (fun y hy => by
      have hs := hasDerivAt_jacobiSn hk hy
      have hc := hasDerivAt_jacobiCn hk hy
      have hd := hasDerivAt_jacobiDn hk hy
      exact ((hs.mul hd).neg.mul hd).add (hc.mul (((hs.const_mul (k ^ 2)).mul hc).neg))
        |>.congr_deriv
        (by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    fun y hy => ?_
  obtain ⟨e1, e2⟩ := jacobi_sq_sum hk hy
  have := hop (jacobiSn y k)
  unfold lameSnOperator at this
  set s := jacobiSn y k; set c := jacobiCn y k; set d := jacobiDn y k
  set G0 := G.eval s; set G1 := (derivative G).eval s
  set G2 := (derivative (derivative G)).eval s
  linear_combination c * d * this +
    (-c * d * (G0 * k ^ 2 + 3 * G1 * k ^ 2 * s - G2 * d ^ 2)) * e1 +
    (-c * d * (G0 + 3 * G1 * s + G2 * s ^ 2 - G2)) * e2

/-- The operator value is linear in the polynomial. -/
private lemma lameSnOperator_sum (k h lam M N s : ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (P : ℕ → ℂ[X]) :
    lameSnOperator k h lam M N (∑ p ∈ S, C (c p) * P p) s =
      ∑ p ∈ S, c p * lameSnOperator k h lam M N (P p) s := by
  unfold lameSnOperator
  simp only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Regrouping a three-term action by basis index. -/
private lemma sum_three_term_regroup (N : ℕ) (c A B E Y : ℕ → ℂ) (Yn : ℂ) (hN : c N = 0)
    (hN1 : c (N + 1) = 0) :
    ∑ p ∈ Finset.range (N + 1),
        c p * (A p * Y (p + 1) + B p * Y p + E p * (if p = 0 then Yn else Y (p - 1))) =
      c 0 * E 0 * Yn + ∑ q ∈ Finset.range (N + 1),
        ((if q = 0 then 0 else c (q - 1) * A (q - 1)) + c q * B q + c (q + 1) * E (q + 1)) *
          Y q := by
  have e1 : ∑ p ∈ Finset.range (N + 1), c p * A p * Y (p + 1) =
      ∑ q ∈ Finset.range (N + 1), (if q = 0 then 0 else c (q - 1) * A (q - 1)) * Y q := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ N, hN]
    simp
  have e3 : ∑ p ∈ Finset.range (N + 1), c p * E p * (if p = 0 then Yn else Y (p - 1)) =
      c 0 * E 0 * Yn + ∑ q ∈ Finset.range (N + 1), c (q + 1) * E (q + 1) * Y q := by
    rw [Finset.sum_range_succ' _ N, Finset.sum_range_succ _ N, hN1]
    simp [add_comm]
  have : ∀ p, c p * (A p * Y (p + 1) + B p * Y p + E p * (if p = 0 then Yn else Y (p - 1))) =
      c p * A p * Y (p + 1) + c p * B p * Y p +
        c p * E p * (if p = 0 then Yn else Y (p - 1)) := fun p => by ring
  simp only [this, Finset.sum_add_distrib, e1, e3, add_mul]
  ring

/-- The operator applied to a Chebyshev series `∑ c_p P_{2p+δ}`. -/
private lemma lameSnOperator_chebyshev_sum (k h lam M N s : ℂ) (P : ℤ → ℂ[X]) (δ : ℕ)
    (a b e : ℂ → ℂ)
    (hkind : ∀ j : ℤ, lameSnOperator k h lam M N (P j) s =
      a j * (P (j + 2)).eval s + b j * (P j).eval s + e j * (P (j - 2)).eval s)
    (n : ℕ) (c : ℕ → ℂ) (hc : ∀ p, n < p → c p = 0) :
    lameSnOperator k h lam M N (∑ p ∈ Finset.range (n + 1), C (c p) * P ((2 * p + δ : ℕ) : ℤ)) s =
      c 0 * e δ * (P ((δ : ℤ) - 2)).eval s + ∑ q ∈ Finset.range (n + 2),
        ((if q = 0 then 0 else c (q - 1) * a ((2 * (q - 1) + δ : ℕ) : ℂ)) +
          c q * b ((2 * q + δ : ℕ) : ℂ) + c (q + 1) * e ((2 * (q + 1) + δ : ℕ) : ℂ)) *
          (P ((2 * q + δ : ℕ) : ℤ)).eval s := by
  rw [lameSnOperator_sum]
  have hext : ∑ p ∈ Finset.range (n + 1), c p * lameSnOperator k h lam M N
      (P ((2 * p + δ : ℕ) : ℤ)) s = ∑ p ∈ Finset.range (n + 1 + 1), c p *
        (a ((2 * p + δ : ℕ) : ℂ) * (P ((2 * (p + 1) + δ : ℕ) : ℤ)).eval s +
          b ((2 * p + δ : ℕ) : ℂ) * (P ((2 * p + δ : ℕ) : ℤ)).eval s +
          e ((2 * p + δ : ℕ) : ℂ) * (if p = 0 then (P ((δ : ℤ) - 2)).eval s
            else (P ((2 * (p - 1) + δ : ℕ) : ℤ)).eval s)) := by
    rw [Finset.sum_range_succ _ (n + 1), hc (n + 1) (by omega), zero_mul, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hkind]
    congr 1
    have h1 : (((2 * p + δ : ℕ) : ℤ) : ℂ) = ((2 * p + δ : ℕ) : ℂ) := by push_cast; ring
    have h2 : ((2 * p + δ : ℕ) : ℤ) + 2 = ((2 * (p + 1) + δ : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
    congr 2
    rcases p with _ | p
    · simp
    · simp only [show p + 1 ≠ 0 by omega, ite_false, show p + 1 - 1 = p by omega]
      congr 3; push_cast; ring
  rw [hext, sum_three_term_regroup (n + 1) c _ _ _ (fun q => (P ((2 * q + δ : ℕ) : ℤ)).eval s) _
    (hc (n + 1) (by omega)) (hc (n + 2) (by omega))]
  simp

/-- Vanishing of a regrouped sum from its first two coefficients and the rest. -/
private lemma sum_range_eq_zero_of_head (n : ℕ) (r Y : ℕ → ℂ) (X0 : ℂ)
    (h01 : X0 + r 0 * Y 0 + r 1 * Y 1 = 0)
    (hq : ∀ q, r (q + 2) = 0) : X0 + ∑ q ∈ Finset.range (n + 2), r q * Y q = 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [hq, zero_mul, Finset.sum_const_zero, zero_add]
  linear_combination h01

section TridiagonalRows
open Matrix

/-- The last row `γ_n v_{n-1} + β_n v_n = H v_n` of `M v = H v` for the forward-recursion vector
`v`, when `H` is an eigenvalue of the matrix 29.15.2. -/
private lemma lameRecurrenceVector_last_row {r : LameRecurrence} {ν k H : ℝ} {n : ℕ}
    (hpos : ∀ p < n, 0 < r.alpha ν k p * r.gamma ν k (p + 1))
    (hH : (lameMatrix r ν k n).charpoly.eval H = 0) :
    (if n = 0 then 0 else r.gamma ν k n * lameRecurrenceVector r ν k H (n - 1)) +
      (r.beta ν k n - H) * lameRecurrenceVector r ν k H n = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff] at hH
  obtain ⟨u, hu0, hu⟩ := hH
  have hMu : lameMatrix r ν k n *ᵥ u = H • u := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply] at hu
    rw [← hu]; funext i; simp [mulVec_diagonal]
  set U := vecExtendZero u with hU
  have hα : ∀ p < n, r.alpha ν k p ≠ 0 := fun p hp h0 => by
    have := hpos p hp; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have hrow : ∀ p ≤ n, r.alpha ν k p * U (p + 1) + r.beta ν k p * U p +
      (if p = 0 then 0 else r.gamma ν k p * U (p - 1)) = H * U p := by
    intro p hp
    have h1 := congrFun hMu ⟨p, by omega⟩
    have h2 := tridiagMatrix_mulVec_apply (r.alpha ν k) (r.beta ν k) (r.gamma ν k) u
        (p := p) (by omega)
    rw [show lameMatrix r ν k n = tridiagMatrix (r.alpha ν k) (r.beta ν k) (r.gamma ν k) n
      from rfl, h2] at h1
    rw [h1]
    simp [hU, vecExtendZero, show p < n + 1 by omega]
  have hU0 : U 0 ≠ 0 := by
    intro h0
    refine hu0 (eigenvector_eq_zero_of_head_eq_zero (A := lameMatrix r ν k n) (μ := H) ?_ ?_ hMu ?_)
    · intro i j hij
      simp [lameMatrix, show ¬ (j : ℕ) = i + 1 by omega, show ¬ (j : ℕ) = i by omega,
        show ¬ (j : ℕ) + 1 = i by omega]
    · intro i j hij
      simp only [lameMatrix, of_apply, hij, ite_true]
      exact hα i (by omega)
    · simpa [hU, vecExtendZero] using h0
  have hfw : ∀ p ≤ n, U p = U 0 * lameRecurrenceVector r ν k H p := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rcases p with _ | p
      · rw [lameRecurrenceVector_zero, mul_one]
      · have hr := hrow p (by omega)
        rw [lameRecurrenceVector_succ]
        rw [ih p (by omega) (by omega)] at hr
        have hap := hα p (by omega)
        rw [eq_comm, mul_div_assoc', div_eq_iff hap]
        rcases p with _ | p
        · simp only [ite_true] at hr ⊢
          linear_combination -hr
        · simp only [show p + 1 ≠ 0 by omega, ite_false, show p + 1 - 1 = p by omega] at hr ⊢
          rw [ih p (by omega) (by omega)] at hr
          linear_combination -hr
  have hr := hrow n le_rfl
  have hn1 : U (n + 1) = 0 := by simp [hU, vecExtendZero]
  rw [hn1, hfw n le_rfl] at hr
  refine (mul_eq_zero.mp (?_ : U 0 * _ = 0)).resolve_left hU0
  rcases n with _ | n
  · simp only [ite_true] at hr ⊢
    linear_combination hr
  · simp only [show n + 1 ≠ 0 by omega, ite_false, show n + 1 - 1 = n by omega] at hr ⊢
    rw [hfw n (by omega)] at hr
    linear_combination hr

/-- The interior rows of `M v = H v` for the forward-recursion vector. -/
private lemma lameRecurrenceVector_row (r : LameRecurrence) (ν k H : ℝ) {q : ℕ}
    (hα : r.alpha ν k q ≠ 0) :
    (if q = 0 then 0 else r.gamma ν k q * lameRecurrenceVector r ν k H (q - 1)) +
      (r.beta ν k q - H) * lameRecurrenceVector r ν k H q +
      r.alpha ν k q * lameRecurrenceVector r ν k H (q + 1) = 0 := by
  rw [lameRecurrenceVector_succ, mul_div_cancel₀ _ hα]
  split_ifs <;> ring

/-- `γ_{n+1} = 0` at the order `ν = t.order n`. -/
private lemma lamePolynomialType_gamma_succ_eq_zero (t : LamePolynomialType) (n : ℕ) (k : ℝ) :
    t.recurrence.gamma (t.order n) k (n + 1) = 0 := by
  cases t <;> simp only
                [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.gamma] <;>
    push_cast <;> ring

/-- The coefficients `c_p` (extended by `0`) satisfy every row
`γ_q c_{q-1} + (β_q - H) c_q + α_q c_{q+1} = 0` of the recurrence, `q ≥ 0`. -/
private lemma lamePolynomialCoeff_recurrence_row {k : ℝ} (hk0 : 0 < k)
    (t : LamePolynomialType) {n m : ℕ}
    (hm : m ≤ n) (q : ℕ) :
    (if q = 0 then 0 else t.recurrence.gamma (t.order n) k q *
        lamePolynomialCoeff t n m k (q - 1)) +
      (t.recurrence.beta (t.order n) k q - lamePolynomialH t n m k) *
          lamePolynomialCoeff t n m k q +
      t.recurrence.alpha (t.order n) k q * lamePolynomialCoeff t n m k (q + 1) = 0 := by
  set v := lameRecurrenceVector t.recurrence (t.order n) k (lamePolynomialH t n m k)
  set κ := (if t.signForm n v < 0 then -1 else 1) / Real.sqrt (t.normForm k n v)
  have hc : ∀ p, lamePolynomialCoeff t n m k p = if p ≤ n then κ * v p else 0 := fun p => by
    simp only [lamePolynomialCoeff, κ, v]
    split_ifs <;> ring
  have hpos := lamePolynomialType_alpha_mul_gamma_pos hk0 t n
  rcases lt_trichotomy q n with hq | hq | hq
  · have hα : t.recurrence.alpha (t.order n) k q ≠ 0 := fun h0 => by
      have := hpos q hq; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    have := lameRecurrenceVector_row t.recurrence (t.order n) k (lamePolynomialH t n m k) hα
    rw [hc, hc, hc]
    simp only [show q ≤ n by omega, show q + 1 ≤ n by omega, show q - 1 ≤ n by omega, ite_true]
    split_ifs at this ⊢ <;> linear_combination κ * this
  · subst hq
    have := lameRecurrenceVector_last_row hpos (eval_lamePolynomialH_charpoly hk0 t hm)
    rw [hc, hc, hc]
    simp only [le_refl, show q - 1 ≤ q by omega, show ¬ q + 1 ≤ q by omega, ite_true,
      ite_false, mul_zero, add_zero]
    split_ifs at this ⊢ <;> linear_combination κ * this
  · rw [hc, hc, hc]
    simp only [show ¬ q ≤ n by omega, show ¬ q + 1 ≤ n by omega, ite_false, mul_zero,
      add_zero]
    rcases eq_or_lt_of_le (show n + 1 ≤ q by omega) with h | h
    · subst h
      simp [lamePolynomialType_gamma_succ_eq_zero]
    · simp [show ¬ q - 1 ≤ n by omega]

/-- Coefficients beyond the truncation index of any Lamé polynomial vanish. -/
theorem lamePolynomialCoeff_eq_zero_of_lt (t : LamePolynomialType) (n m : ℕ) (k : ℝ)
    {p : ℕ} (hp : n < p) : lamePolynomialCoeff t n m k p = 0 := by
  simp [lamePolynomialCoeff, show ¬ p ≤ n by omega]

/-- The complex coefficient vector satisfies every row of the Lamé recurrence,
including the zero extension beyond its truncation index. -/
theorem lamePolynomialCoeff_recurrence_row_complex {k : ℝ} (hk0 : 0 < k)
    (t : LamePolynomialType) {n m : ℕ} (hm : m ≤ n) (q : ℕ) :
    (if q = 0 then (0 : ℂ) else (t.recurrence.gamma (t.order n) k q : ℂ) *
        (lamePolynomialCoeff t n m k (q - 1) : ℂ)) +
      ((t.recurrence.beta (t.order n) k q : ℂ) - lamePolynomialH t n m k) *
        (lamePolynomialCoeff t n m k q : ℂ) +
      (t.recurrence.alpha (t.order n) k q : ℂ) *
        (lamePolynomialCoeff t n m k (q + 1) : ℂ) = 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ))
    (lamePolynomialCoeff_recurrence_row hk0 t hm q)
  simpa only [apply_ite, ofReal_zero, ofReal_add, ofReal_sub, ofReal_mul] using h

end TridiagonalRows
/-- Composition of `lameSnOperator_chebyshev_sum` and `sum_range_eq_zero_of_head`. -/
private lemma lameSnOperator_chebyshev_sum_eq_zero (k h lam M N s : ℂ) (P : ℤ → ℂ[X]) (δ : ℕ)
    (a b e : ℂ → ℂ)
    (hkind : ∀ j : ℤ, lameSnOperator k h lam M N (P j) s =
      a j * (P (j + 2)).eval s + b j * (P j).eval s + e j * (P (j - 2)).eval s)
    (n : ℕ) (c : ℕ → ℂ) (hc : ∀ p, n < p → c p = 0)
    (h01 : c 0 * e δ * (P ((δ : ℤ) - 2)).eval s +
      (c 0 * b δ + c 1 * e (2 + δ)) * (P δ).eval s +
      (c 0 * a δ + c 1 * b (2 + δ) + c 2 * e (4 + δ)) * (P ((2 + δ : ℕ) : ℤ)).eval s = 0)
    (hq : ∀ q : ℕ, c (q + 1) * a ((2 * (q + 1) + δ : ℕ) : ℂ) +
      c (q + 2) * b ((2 * (q + 2) + δ : ℕ) : ℂ) + c (q + 3) * e ((2 * (q + 3) + δ : ℕ) : ℂ) = 0) :
    lameSnOperator k h lam M N (∑ p ∈ Finset.range (n + 1), C (c p) * P ((2 * p + δ : ℕ) : ℤ)) s =
      0 := by
  rw [lameSnOperator_chebyshev_sum k h lam M N s P δ a b e hkind n c hc]
  refine sum_range_eq_zero_of_head n _ (fun q => (P ((2 * q + δ : ℕ) : ℤ)).eval s) _ ?_ fun q => ?_
  · simp only [ite_true, mul_zero, zero_add, Nat.cast_add, one_ne_zero, ite_false,
      Nat.sub_self]
    convert h01 using 3; push_cast; ring_nf
  · simp only [show q + 2 ≠ 0 by omega, ite_false, show q + 2 - 1 = q + 1 by omega,
      show q + 2 + 1 = q + 3 by omega]
    exact hq q

/-- The operator annihilates the Chebyshev series of type `uE`. -/
private lemma lameSnOperator_uE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .uE n m k + LamePolynomialType.order .uE n *
        (LamePolynomialType.order .uE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .uE n : ℂ) * ((LamePolynomialType.order .uE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2) 0
      (∑ p ∈ Finset.range (n + 1), C ((lamePolynomialCoeff .uE n m k p : ℂ) *
        (if p = 0 then 1 / 2 else 1)) * Chebyshev.T ℂ ((2 * p + 0 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .uE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .uE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .uE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 0
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + j - _) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 - k ^ 2 * _) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - j - _) / 4) (fun j => lameSnOperator_chebyshevT k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_sub, neg_mul, zero_add, mul_one, sub_add_cancel, one_pow, one_div, sub_self, mul_neg,
      Int.reduceNeg, Chebyshev.T_neg, add_zero, sub_zero, Chebyshev.T_zero, eval_one] at R0 R1 ⊢
    linear_combination (-1/4 : ℂ) * R0 +
      (-1/2 * (Chebyshev.T ℂ 2).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    simp only [mul_one, add_zero] at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `sE`. -/
private lemma lameSnOperator_sE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .sE n m k + LamePolynomialType.order .sE n *
        (LamePolynomialType.order .sE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .sE n : ℂ) * ((LamePolynomialType.order .sE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2) 0
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .sE n m k p : ℂ) *
        Chebyshev.T ℂ ((2 * p + 1 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .sE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .sE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .sE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 1
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + j - _) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 - k ^ 2 * _) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - j - _) / 4) (fun j => lameSnOperator_chebyshevT k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [zero_add, mul_zero, sub_zero, add_zero, mul_one, one_pow, sub_self, zero_sub,
      mul_neg, Int.reduceNeg, Chebyshev.T_neg, Chebyshev.T_one, eval_X, one_mul] at R0 R1 ⊢
    linear_combination (-1/2 * s) * R0 + (-1/2 * (Chebyshev.T ℂ 3).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `cE`. -/
private lemma lameSnOperator_cE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .cE n m k + LamePolynomialType.order .cE n *
        (LamePolynomialType.order .cE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .cE n : ℂ) * ((LamePolynomialType.order .cE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * (1 - k ^ 2 * s ^ 2)) (2 * (k : ℂ) ^ 2 * s ^ 2 - 1)
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .cE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 0 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .cE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .cE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .cE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 0
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 3 * j - _ + 2) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * _ +
      k ^ 2 - 2) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 + j - _) / 4)
        (fun j => lameSnOperator_chebyshevU_cn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [zero_add, mul_zero, sub_zero, add_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, mul_neg, Int.reduceNeg, Chebyshev.U_neg_two, eval_neg,
      eval_one, zero_mul, Chebyshev.U_zero] at R0 R1 ⊢
    linear_combination (-1/2 : ℂ) * R0 + (-1/2 * (Chebyshev.U ℂ 2).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    simp only [add_zero] at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `dE`. -/
private lemma lameSnOperator_dE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .dE n m k + LamePolynomialType.order .dE n *
        (LamePolynomialType.order .dE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .dE n : ℂ) * ((LamePolynomialType.order .dE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * k ^ 2 * (1 - s ^ 2))
      (-(k : ℂ) ^ 2 * (1 - 2 * s ^ 2))
      (∑ p ∈ Finset.range (n + 1), C ((lamePolynomialCoeff .dE n m k p : ℂ) *
        (if p = 0 then 1 / 2 else 1)) * Chebyshev.T ℂ ((2 * p + 0 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .dE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .dE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .dE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 0
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 3 * j - _ + 2) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 - k ^ 2 * _) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - 3 * j - _ + 2) / 4)
        (fun j => lameSnOperator_chebyshevT_dn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_sub, neg_mul, zero_add, mul_one, one_pow, one_div, sub_self, Int.reduceNeg,
      Chebyshev.T_neg, add_zero, sub_zero, Chebyshev.T_zero, eval_one] at R0 R1 ⊢
    linear_combination (-1/4 : ℂ) * R0 + (-1/2 * (Chebyshev.T ℂ 2).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    simp only [mul_one, add_zero] at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `scE`. -/
private lemma lameSnOperator_scE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .scE n m k + LamePolynomialType.order .scE n *
        (LamePolynomialType.order .scE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .scE n : ℂ) * ((LamePolynomialType.order .scE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * (1 - k ^ 2 * s ^ 2)) (2 * (k : ℂ) ^ 2 * s ^ 2 - 1)
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .scE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 1 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .scE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .scE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .scE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 1
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 3 * j - _ + 2) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * _ +
      k ^ 2 - 2) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 + j - _) / 4)
        (fun j => lameSnOperator_chebyshevU_cn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [mul_zero, zero_add, sub_zero, add_zero, mul_one, add_sub_cancel_right, one_pow,
      Int.reduceNeg, Chebyshev.U_neg_one, eval_zero, one_mul, Chebyshev.U_one, eval_mul, eval_ofNat,
      eval_X] at R0 R1 ⊢
    linear_combination (-1/2 * (2 * s)) * R0 + (-1/2 * (Chebyshev.U ℂ 3).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `sdE`. -/
private lemma lameSnOperator_sdE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .sdE n m k + LamePolynomialType.order .sdE n *
        (LamePolynomialType.order .sdE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .sdE n : ℂ) * ((LamePolynomialType.order .sdE n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2 + 2 * k ^ 2 * (1 - s ^ 2))
      (-(k : ℂ) ^ 2 * (1 - 2 * s ^ 2))
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .sdE n m k p : ℂ) *
        Chebyshev.T ℂ ((2 * p + 1 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .sdE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .sdE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .sdE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 1
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 3 * j - _ + 2) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 - k ^ 2 * _) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - 3 * j - _ + 2) / 4)
        (fun j => lameSnOperator_chebyshevT_dn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [zero_add, mul_zero, sub_zero, add_zero, mul_one, add_sub_cancel_right, one_pow,
      Int.reduceNeg, Chebyshev.T_neg, Chebyshev.T_one, eval_X, one_mul] at R0 R1 ⊢
    linear_combination (-1/2 * s) * R0 + (-1/2 * (Chebyshev.T ℂ 3).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `cdE`. -/
private lemma lameSnOperator_cdE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .cdE n m k + LamePolynomialType.order .cdE n *
        (LamePolynomialType.order .cdE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .cdE n : ℂ) * ((LamePolynomialType.order .cdE n : ℂ) + 1))
      (3 * (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2))
      (4 * (k : ℂ) ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2))
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .cdE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 0 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .cdE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .cdE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .cdE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 0
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 5 * j - _ + 6) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * _ +
      k ^ 2 - 2) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - j - _) / 4)
        (fun j => lameSnOperator_chebyshevU_cn_dn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [zero_add, mul_zero, sub_zero, add_zero, mul_one, add_sub_cancel_right, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, zero_sub, mul_neg, Int.reduceNeg,
      Chebyshev.U_neg_two, eval_neg, eval_one, zero_mul, Chebyshev.U_zero] at R0 R1 ⊢
    linear_combination (-1/2 : ℂ) * R0 + (-1/2 * (Chebyshev.U ℂ 2).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    simp only [add_zero] at R2 ⊢
    linear_combination (-1/2) * R2

/-- The operator annihilates the Chebyshev series of type `scdE`. -/
private lemma lameSnOperator_scdE_eq_zero {k : ℝ} (hk0 : 0 < k) {n m : ℕ} (hm : m ≤ n) (s : ℂ) :
    lameSnOperator k ((lamePolynomialH .scdE n m k + LamePolynomialType.order .scdE n *
        (LamePolynomialType.order .scdE n + 1) * k ^ 2) / 2)
      ((LamePolynomialType.order .scdE n : ℂ) * ((LamePolynomialType.order .scdE n : ℂ) + 1))
      (3 * (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2))
      (4 * (k : ℂ) ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2))
      (∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .scdE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 1 : ℕ) : ℤ)) s = 0 := by
  have R : ∀ q, _ := fun q =>
      lamePolynomialCoeff_recurrence_row_complex hk0 .scdE hm q
  have hc : ∀ p, n < p → lamePolynomialCoeff .scdE n m k p = 0 :=
    fun _ hp => lamePolynomialCoeff_eq_zero_of_lt .scdE n m k hp
  refine lameSnOperator_chebyshev_sum_eq_zero _ _ _ _ _ s _ 1
      (fun j => (k : ℂ) ^ 2 * (j ^ 2 + 5 * j - _ + 6) / 4)
    (fun j => (2 * _ + j ^ 2 * (k : ℂ) ^ 2 - 2 * j ^ 2 + 2 * j * k ^ 2 - 4 * j - k ^ 2 * _ +
      k ^ 2 - 2) / 2)
    (fun j => (k : ℂ) ^ 2 * (j ^ 2 - j - _) / 4)
        (fun j => lameSnOperator_chebyshevU_cn_dn k _ _ s j) n _
    (fun p hp => by simp [hc p hp]) ?_ fun q => ?_
  · have R0 := R 0
    have R1 := R 1
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma] at R0 R1
    simp only [LamePolynomialType.order]
    push_cast at R0 R1 ⊢
    simp only [mul_zero, zero_add, sub_zero, add_zero, mul_one, one_pow, sub_self, zero_sub,
      mul_neg, Int.reduceNeg, Chebyshev.U_neg_one, eval_zero, one_mul, Chebyshev.U_one, eval_mul,
      eval_ofNat, eval_X] at R0 R1 ⊢
    linear_combination (-1/2 * (2 * s)) * R0 + (-1/2 * (Chebyshev.U ℂ 3).eval s) * R1
  · have R2 := R (q + 2)
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order, LameRecurrence.alpha,
      LameRecurrence.beta, LameRecurrence.gamma, show q + 2 + 1 = q + 3 by omega] at R2
    simp only [LamePolynomialType.order]
    push_cast at R2 ⊢
    linear_combination (-1/2) * R2

/-- Rewrites `lamePolynomialE` as prefactor times a polynomial in `sn`. -/
macro "lame_poly_eq_tac" : tactic => `(tactic| (
  simp only [lamePolynomialE, LamePolynomialType.prefactor, LamePolynomialType.basis,
      eval_finsetSum, eval_mul,
    eval_C, add_zero]
  try (congr 1; exact Finset.sum_congr rfl fun p _ => by ring)))

/-- The Lamé polynomials solve Lamé's equation 29.2.1 with `ν = t.order n` and
`h = ½(H_m + ν(ν+1)k²)`, at every point where `sn` is regular. -/
theorem lamePolynomialE_isLameSolutionOn {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType)
    {n m : ℕ} (hm : m ≤ n) :
    IsLameSolutionOn ((lamePolynomialH t n m k + t.order n * (t.order n + 1) * k ^ 2) / 2)
      (t.order n) k (fun z => lamePolynomialE t n m z k) {z | IsJacobiRegular .n z k} := by
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  cases t
  · convert isLameSolutionOn_of_lameSnOperator_one hk _ _ _
        (lameSnOperator_uE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_one hk _ _ _
        (lameSnOperator_sE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_cn hk _ _ _
        (lameSnOperator_cE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_dn hk _ _ _
        (lameSnOperator_dE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_cn hk _ _ _
        (lameSnOperator_scE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_dn hk _ _ _
        (lameSnOperator_sdE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_cn_dn hk _ _ _
        (lameSnOperator_cdE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac
  · convert isLameSolutionOn_of_lameSnOperator_cn_dn hk _ _ _
        (lameSnOperator_scdE_eq_zero hk0 hm) using 2 with z
    lame_poly_eq_tac

/-- Lamé's equation for the Chebyshev series of type `t` as a polynomial `G` in `s = sn`:
the operator `(1-s²)(1-k²s²)G'' - sMG' + (N + h - ν(ν+1)k²s²)G` annihilates `G`, with
`M = 1 + k² - 2k²s² + 2σ'(1 - k²s²) + 2τ'k²(1 - s²)`, where `σ' = 1` for the types with a
factor `cn` and `τ' = 1` for the types with a factor `dn` (and `0` otherwise). -/
theorem exists_lameSnOperator_eq_zero {k : ℝ} (hk0 : 0 < k) (t : LamePolynomialType) {n m : ℕ}
    (hm : m ≤ n) {G : ℂ[X]}
    (hG : ∀ s : ℂ, G.eval s =
      ∑ p ∈ Finset.range (n + 1), (lamePolynomialCoeff t n m k p : ℂ) * t.basis p s) :
    ∃ N : ℂ → ℂ, ∀ s : ℂ, lameSnOperator k ((lamePolynomialH t n m k + t.order n *
        (t.order n + 1) * k ^ 2) / 2) ((t.order n : ℂ) * ((t.order n : ℂ) + 1))
      (1 + (k : ℂ) ^ 2 - 2 * k ^ 2 * s ^ 2 +
        (if t = .cE ∨ t = .scE ∨ t = .cdE ∨ t = .scdE then 2 * (1 - k ^ 2 * s ^ 2) else 0) +
        (if t = .dE ∨ t = .sdE ∨ t = .cdE ∨ t = .scdE then 2 * k ^ 2 * (1 - s ^ 2) else 0))
      (N s) G s = 0 := by
  cases t
  · refine ⟨fun s => 0, fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1),
        C ((lamePolynomialCoeff .uE n m k p : ℂ) * (if p = 0 then 1 / 2 else 1)) *
        Chebyshev.T ℂ ((2 * p + 0 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C, Nat.add_zero]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    convert lameSnOperator_uE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => 0, fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .sE n m k p : ℂ) *
        Chebyshev.T ℂ ((2 * p + 1 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C]
    rw [e]
    convert lameSnOperator_sE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => 2 * (k : ℂ) ^ 2 * s ^ 2 - 1, fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .cE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 0 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C, Nat.add_zero]
    rw [e]
    convert lameSnOperator_cE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => -(k : ℂ) ^ 2 * (1 - 2 * s ^ 2), fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1),
        C ((lamePolynomialCoeff .dE n m k p : ℂ) * (if p = 0 then 1 / 2 else 1)) *
        Chebyshev.T ℂ ((2 * p + 0 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C, Nat.add_zero]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    convert lameSnOperator_dE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => 2 * (k : ℂ) ^ 2 * s ^ 2 - 1, fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .scE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 1 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C]
    rw [e]
    convert lameSnOperator_scE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => -(k : ℂ) ^ 2 * (1 - 2 * s ^ 2), fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .sdE n m k p : ℂ) *
        Chebyshev.T ℂ ((2 * p + 1 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C]
    rw [e]
    convert lameSnOperator_sdE_eq_zero hk0 hm s using 2
    simp
  · refine ⟨fun s => 4 * (k : ℂ) ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2), fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .cdE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 0 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C, Nat.add_zero]
    rw [e]
    convert lameSnOperator_cdE_eq_zero hk0 hm s using 2
    simp; ring
  · refine ⟨fun s => 4 * (k : ℂ) ^ 2 * s ^ 2 - (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2), fun s => ?_⟩
    have e : G = ∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff .scdE n m k p : ℂ) *
        Chebyshev.U ℂ ((2 * p + 1 : ℕ) : ℤ) := by
      refine Polynomial.funext fun s => ?_
      rw [hG]
      simp only [LamePolynomialType.basis, eval_finsetSum, eval_mul, eval_C]
    rw [e]
    convert lameSnOperator_scdE_eq_zero hk0 hm s using 2
    simp; ring

end DLMF.Lame
