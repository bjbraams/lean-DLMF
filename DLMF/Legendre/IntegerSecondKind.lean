/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Legendre.Neumann
import DLMF.Legendre.FirstKindProperties
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.Recurrences
import DLMF.Legendre.SecondKind
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.Integer
import DLMF.Legendre.Series
import DLMFMathlib.Analysis.Integral.PrincipalValue
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Basic.Properties

/-!
# Integer-degree second-kind Legendre functions and their polynomial part

Temme, *Special Functions* (1996), Chapter 8, equations (8.24)–(8.33),
pages 200–202. The explicit polynomial identities have no branch restriction;
Neumann's integral uses the maximal ordinary integer-degree domain, the complement
of the real interval `[-1,1]`. On the interval its symmetric principal value is Ferrers Q.
The polynomial convolution reuses the proved DLMF 14.7.4 identity.
Legendre's differential operator determines the expansion in lower degrees.
Differentiable subtraction
gives real-axis divided-difference integrability; Mathlib’s almost-everywhere integral congruence
extends its polynomial recurrence across the removable point. The generic principal-value
subtraction theorem identifies the Ferrers boundary value. Integer parity extends
Neumann's slit-plane representation to the full complement of the orthogonality interval.
-/

public noncomputable section

open Complex Filter Set Finset
open scoped Real Topology

namespace DLMF.Legendre

/-- The convolution expression for Temme's `W_{n-1}`, using the canonical polynomial part.
Temme (8.25)–(8.28). -/
theorem legendreQPoly_eval_eq_convolution (n : ℕ) (z : ℂ) :
    (legendreQPoly n).eval z = ∑ k ∈ Icc 1 n,
      DLMF.OrthogonalPolynomials.legendrePolynomialP (k - 1) z *
        DLMF.OrthogonalPolynomials.legendrePolynomialP (n - k) z / (k : ℂ) := by
  rw [legendreQPoly_convolution]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  · intro j _ k _ he
    omega
  · intro k hk
    have hk := Finset.mem_Icc.mp hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have hc : (n : ℂ) - j - 1 = ((n - (j + 1) : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring_nf
    rw [hc, GeneratingSeries.legendreP_nat_eq_legendrePolynomialP,
      GeneratingSeries.legendreP_nat_eq_legendrePolynomialP, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]

namespace SecondKindPolynomial

open DLMF.OrthogonalPolynomials Polynomial

/-- Legendre polynomial with coefficients extended to the complex numbers. -/
private abbrev firstKind (n : ℕ) : Polynomial ℂ := (legendrePolynomial n).map ofRealHom

/-- Evaluate the complexified Legendre polynomial. -/
private lemma firstKind_eval (n : ℕ) (z : ℂ) :
    (firstKind n).eval z = legendrePolynomialP n z :=
  (legendrePolynomialP_eq_eval n z).symm

/-- Identify polynomial evaluation with the Legendre function of the first kind. -/
private lemma firstKind_function (n : ℕ) : (fun z => (firstKind n).eval z) =
    legendrePolynomialP n := funext (firstKind_eval n)

/-- Evaluation of the polynomial derivative gives the analytic derivative. -/
private lemma derivative_eval (p : Polynomial ℂ) :
    (fun z => p.derivative.eval z) = deriv (fun z => p.eval z) :=
  funext fun z => (Polynomial.hasDerivAt p z).deriv.symm

/-- Evaluation of the iterated polynomial derivative gives the second derivative. -/
private lemma derivative_derivative_eval (p : Polynomial ℂ) :
    (fun z => p.derivative.derivative.eval z) = deriv (deriv (fun z => p.eval z)) := by
  rw [derivative_eval, derivative_eval]

/-- The parameter a is the Legendre eigenvalue n(n+1). -/
private def operator (a : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  (1 - X ^ 2) * p.derivative.derivative - C 2 * X * p.derivative + C a * p

/-- Evaluate the polynomial Legendre operator in terms of analytic derivatives. -/
private lemma operator_eval (a : ℂ) (p : Polynomial ℂ) (z : ℂ) :
    (operator a p).eval z =
      (1 - z ^ 2) * deriv (deriv (fun w => p.eval w)) z -
        2 * z * deriv (fun w => p.eval w) z + a * p.eval z := by
  simp only [operator, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C]
  rw [congrFun (derivative_derivative_eval p) z, congrFun (derivative_eval p) z]

/-- The polynomial Legendre operator preserves subtraction. -/
private lemma operator_sub (a : ℂ) (p q : Polynomial ℂ) :
    operator a (p - q) = operator a p - operator a q := by
  simp only [operator, derivative_sub]
  ring

/-- The polynomial Legendre operator preserves addition. -/
private lemma operator_add (a : ℂ) (p q : Polynomial ℂ) :
    operator a (p + q) = operator a p + operator a q := by
  simp only [operator, derivative_add]
  ring

/-- The polynomial Legendre operator commutes with finite sums. -/
private lemma operator_sum {ι : Type*} (a : ℂ) (s : Finset ι) (p : ι → Polynomial ℂ) :
    operator a (∑ k ∈ s, p k) = ∑ k ∈ s, operator a (p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [operator]
  | insert i s hi ih => rw [Finset.sum_insert hi, operator_add, ih, Finset.sum_insert hi]

/-- The polynomial Legendre operator commutes with constant factors. -/
private lemma operator_C_mul (a b : ℂ) (p : Polynomial ℂ) :
    operator a (C b * p) = C b * operator a p := by
  simp only [operator, derivative_C_mul]
  ring

/-- Legendre equation for the polynomial of the first kind. -/
private lemma firstKind_operator (n : ℕ) :
    operator ((n : ℂ) * (n + 1)) (firstKind n) = 0 := by
  apply Polynomial.funext
  intro z
  rw [operator_eval, firstKind_function, firstKind_eval, eval_zero]
  exact legendre_differential_equation n z

/-- Action of the Legendre operator on a first-kind polynomial at a general eigenvalue. -/
private lemma operator_firstKind (a : ℂ) (k : ℕ) :
    operator a (firstKind k) = C (a - k * (k + 1)) * firstKind k := by
  have h := firstKind_operator k
  rw [← sub_zero (operator a (firstKind k)), ← h]
  simp only [operator, map_sub]
  ring

/-- Coefficient of the derivative multiplied by the variable. -/
private lemma coeff_X_mul_derivative (p : Polynomial ℂ) (m : ℕ) :
    (X * p.derivative).coeff m = (m : ℂ) * p.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

/-- Coefficient of the second derivative multiplied by the squared variable. -/
private lemma coeff_X_sq_mul_derivative_derivative (p : Polynomial ℂ) (m : ℕ) :
    (X ^ 2 * p.derivative.derivative).coeff m =
      (m : ℂ) * ((m : ℂ) - 1) * p.coeff m := by
  have h : X ^ 2 * p.derivative.derivative =
      X * (X * p.derivative).derivative - X * p.derivative := by
    simp only [derivative_mul, derivative_X, one_mul]
    ring
  rw [h, coeff_sub, coeff_X_mul_derivative, coeff_X_mul_derivative]
  ring

/-- Top-degree coefficient of the Legendre operator. -/
private lemma operator_coeff_natDegree (a : ℂ) (p : Polynomial ℂ) :
    (operator a p).coeff p.natDegree =
      (a - (p.natDegree : ℂ) * (p.natDegree + 1)) * p.leadingCoeff := by
  have h₀ : p.derivative.derivative.coeff p.natDegree = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul,
      zero_mul]
  simp only [operator, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul, h₀,
    coeff_X_mul_derivative, coeff_X_sq_mul_derivative_derivative, coeff_natDegree]
  ring

/-- Distinct natural degrees in increasing order have distinct eigenvalues. -/
private lemma eigenvalue_ne_of_lt {k n : ℕ} (h : k < n) :
    (n : ℂ) * (n + 1) - k * (k + 1) ≠ 0 := by
  rw [show (n : ℂ) * (n + 1) - k * (k + 1) = ((n : ℂ) - k) * (n + k + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne')) (by
    exact_mod_cast (show n + k + 1 ≠ 0 by omega))

/-- A polynomial solution below the prescribed degree must vanish. -/
private lemma eq_zero_of_operator_eq_zero {n : ℕ} {p : Polynomial ℂ}
    (hdeg : p.natDegree < n) (h : operator ((n : ℂ) * (n + 1)) p = 0) : p = 0 := by
  by_contra hp
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff p.natDegree) h
  rw [operator_coeff_natDegree, coeff_zero] at hc
  exact mul_ne_zero (eigenvalue_ne_of_lt hdeg) (leadingCoeff_ne_zero.mpr hp) hc

/-- Degree bound for the complex first-kind polynomial. -/
private lemma firstKind_natDegree_le (n : ℕ) : (firstKind n).natDegree ≤ n := by
  unfold firstKind legendrePolynomial
  apply natDegree_map_le.trans
  have hm : (((shiftedLegendre n).map (Int.castRingHom ℝ))).natDegree ≤ n :=
    natDegree_map_le.trans (by simp)
  have ha : (C (1 / 2 : ℝ) * (1 - X) : Polynomial ℝ).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul hm ha).trans (by simp))

/-- Degree bound for the polynomial part of the second-kind function. -/
private lemma secondKind_natDegree_le (n : ℕ) : (legendreQPoly n).natDegree ≤ n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [legendreQPoly]
    | 1, _ => simp [legendreQPoly]
    | n + 2, ih =>
      have h₀ := ih n (by omega)
      have h₁ := ih (n + 1) (by omega)
      simp only [legendreQPoly]
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · rw [mul_assoc]
        apply (natDegree_C_mul_le _ _).trans
        apply natDegree_mul_le.trans
        rw [natDegree_X]
        omega
      · exact (natDegree_C_mul_le _ _).trans (by omega)

/-- Principal exterior domain obtained by translating the slit plane by one. -/
private def exterior : Set ℂ := {z | z - 1 ∈ slitPlane}

/-- The exterior domain is open. -/
private lemma isOpen_exterior : IsOpen exterior := Complex.isOpen_setOf_sub_one_mem_slitPlane

/-- The exterior domain contains infinitely many points. -/
private lemma exterior_infinite : exterior.Infinite := by
  refine ((Ioi_infinite (1 : ℝ)).image ofReal_injective.injOn).mono ?_
  rintro z ⟨x, hx, rfl⟩
  left
  simpa using (sub_pos.mpr hx : 0 < x - 1)

/-- The leading coefficient of the Legendre equation is nonzero on the exterior. -/
private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ exterior) : 1 - z ^ 2 ≠ 0 := by
  rw [show 1 - z ^ 2 = -((z - 1) * (z + 1)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (slitPlane_ne_zero hz) (slitPlane_ne_zero (by
    simpa only [add_comm] using one_add_mem_slitPlane_of_sub_one hz)))

/-- Derivative identity for successive first-kind polynomials. -/
private lemma derivative_firstKind_succ (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    (1 - z ^ 2) * deriv (legendrePolynomialP (n + 1)) z =
      ((n : ℂ) + 1) * (legendrePolynomialP n z - z * legendrePolynomialP (n + 1) z) := by
  have hz' := one_add_mem_slitPlane_of_sub_one hz
  have he : legendreP ((n : ℂ) + 1) =ᶠ[𝓝 z] legendrePolynomialP (n + 1) := by
    filter_upwards [isOpen_one_add_mem_slitPlane.mem_nhds hz'] with w hw
    simpa only [Nat.cast_add, Nat.cast_one] using legendreP_nat (n + 1) hw
  have h := legendreP_deriv_recurrence ((n : ℂ) + 1) hz'
  rw [he.deriv_eq, he.eq_of_nhds, add_sub_cancel_right, legendreP_nat n hz'] at h
  exact h

/-- Difference identity for derivatives of first-kind polynomials. -/
private lemma derivative_firstKind_sub (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    deriv (legendrePolynomialP (n + 2)) z - deriv (legendrePolynomialP n) z =
      (2 * (n : ℂ) + 3) * legendrePolynomialP (n + 1) z := by
  apply mul_left_cancel₀ (one_sub_sq_ne_zero hz)
  cases n with
  | zero =>
    have h := derivative_firstKind_succ 1 hz
    have hr := legendrePolynomialP_recurrence 0 z
    have h₀ : deriv (legendrePolynomialP 0) z = 0 := by
      have hh : legendrePolynomialP 0 = fun _ => (1 : ℂ) := funext legendrePolynomialP_zero
      rw [hh, deriv_const]
    rw [h₀]
    simp only [Nat.cast_zero, zero_add, Nat.reduceAdd, legendrePolynomialP_zero,
      legendrePolynomialP_one] at h hr ⊢
    linear_combination h - z * hr
  | succ n =>
    have h := derivative_firstKind_succ (n + 2) hz
    have g := derivative_firstKind_succ n hz
    have hr := legendrePolynomialP_recurrence (n + 1) z
    have gr := legendrePolynomialP_recurrence n z
    push_cast at h hr ⊢
    linear_combination h - g - z * hr - gr

/-- Parity-dependent coefficient in the first-kind derivative expansion. -/
private def derivativeWeight (n k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) * (1 - (-1 : ℂ) ^ (n + k))

/-- Period-two identity for the derivative weight. -/
private lemma derivativeWeight_add_two (n k : ℕ) :
    derivativeWeight (n + 2) k = derivativeWeight n k := by
  rw [derivativeWeight, derivativeWeight, show n + 2 + k = n + k + 2 by omega, pow_add]
  norm_num

/-- The derivative expansion has no diagonal term. -/
private lemma derivativeWeight_self (n : ℕ) : derivativeWeight n n = 0 := by
  rw [derivativeWeight, ← two_mul n, pow_mul]
  norm_num

/-- Derivative weight for neighboring degrees. -/
private lemma derivativeWeight_succ (n : ℕ) :
    derivativeWeight (n + 2) (n + 1) = 2 * (2 * (n : ℂ) + 3) := by
  rw [derivativeWeight, show n + 2 + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]
  push_cast
  norm_num
  ring

/-- Pointwise Legendre expansion of the derivative. -/
private lemma firstKind_derivative_sum_eval (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    2 * deriv (legendrePolynomialP n) z =
      ∑ k ∈ range n, derivativeWeight n k * legendrePolynomialP k z := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : legendrePolynomialP 0 = fun _ => (1 : ℂ) := funext legendrePolynomialP_zero
    simp [h]
  | one =>
    have h : legendrePolynomialP 1 = id := funext legendrePolynomialP_one
    norm_num [h, derivativeWeight, legendrePolynomialP_zero]
  | more n h₀ _ =>
    rw [sum_range_succ, sum_range_succ, derivativeWeight_succ]
    simp only [derivativeWeight_add_two, derivativeWeight_self, zero_mul, add_zero, ← h₀]
    linear_combination 2 * derivative_firstKind_sub n hz

/-- Polynomial identity for the Legendre expansion of the derivative. -/
private lemma firstKind_derivative_sum (n : ℕ) :
    C 2 * (firstKind n).derivative =
      ∑ k ∈ range n, C (derivativeWeight n k) * firstKind k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply exterior_infinite.mono
  intro z hz
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C,
    congrFun (derivative_eval (firstKind n)) z, firstKind_eval]
  have hh := congrFun (derivative_eval (firstKind n)) z
  change (firstKind n).derivative.eval z = _ at hh
  rw [firstKind_function] at hh
  simpa only [hh] using firstKind_derivative_sum_eval n hz

/-- Principal logarithmic kernel in the second-kind representation. -/
private def logKernel (z : ℂ) : ℂ := 1 / 2 * log ((z + 1) / (z - 1))

/-- Derivative of the logarithmic kernel on the exterior. -/
private lemma hasDerivAt_logKernel {z : ℂ} (hz : z ∈ exterior) :
    HasDerivAt logKernel (1 / (1 - z ^ 2)) z := hasDerivAt_legendreQ_zero hz

/-- Second derivative of the logarithmic kernel on the exterior. -/
private lemma hasDerivAt_logKernel_deriv {z : ℂ} (hz : z ∈ exterior) :
    HasDerivAt (deriv logKernel) (2 * z / (1 - z ^ 2) ^ 2) z := by
  have hn := one_sub_sq_ne_zero hz
  have h : HasDerivAt (fun w : ℂ => 1 - w ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_sub 1
  have h' := (hasDerivAt_const z (1 : ℂ)).div h hn
  refine (h'.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_exterior.mem_nhds hz] with w hw
  exact (hasDerivAt_logKernel hw).deriv

/-- Evaluate the inhomogeneous equation for the second-kind polynomial part. -/
private lemma secondKind_operator_eval (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    (operator ((n : ℂ) * (n + 1)) (legendreQPoly n)).eval z =
      (C 2 * (firstKind n).derivative).eval z := by
  let P := legendrePolynomialP n
  let Q := legendreQ (n : ℂ)
  let R (w : ℂ) := (legendreQPoly n).eval w
  have hQ (w : ℂ) (hw : w ∈ exterior) : Q w = P w * logKernel w - R w := by
    have h := legendreQ_nat n hw
    rw [legendreP_nat n (one_add_mem_slitPlane_of_sub_one hw), legendreQ_zero hw] at h
    exact h
  have hP (w : ℂ) : AnalyticAt ℂ P w := by
    change AnalyticAt ℂ (legendrePolynomialP n) w
    rw [← firstKind_function]
    exact (Polynomial.differentiable (firstKind n)).analyticAt w
  have hR (w : ℂ) : AnalyticAt ℂ R w := (Polynomial.differentiable (legendreQPoly n)).analyticAt w
  have hQ₁ (w : ℂ) (hw : w ∈ exterior) :
      deriv Q w = deriv P w * logKernel w + P w * deriv logKernel w - deriv R w := by
    have he : Q =ᶠ[𝓝 w] fun v => P v * logKernel v - R v :=
      (isOpen_exterior.eventually_mem hw).mono fun v hv => hQ v hv
    have h := (((hP w).differentiableAt.hasDerivAt).mul
      (hasDerivAt_logKernel hw)).sub (hR w).differentiableAt.hasDerivAt
    rw [he.deriv_eq]
    change deriv (P * logKernel - R) w = _
    rw [h.deriv, (hasDerivAt_logKernel hw).deriv]
  have hQ₂ : deriv (deriv Q) z =
      deriv (deriv P) z * logKernel z + 2 * deriv P z * deriv logKernel z +
        P z * (2 * z / (1 - z ^ 2) ^ 2) - deriv (deriv R) z := by
    have he : deriv Q =ᶠ[𝓝 z] fun w =>
        deriv P w * logKernel w + P w * deriv logKernel w - deriv R w :=
      (isOpen_exterior.eventually_mem hz).mono fun w hw => hQ₁ w hw
    have hlog := (hasDerivAt_logKernel hz).deriv
    have h₁ := (hP z).deriv.differentiableAt.hasDerivAt.mul (hasDerivAt_logKernel hz)
    have h₂ := (hP z).differentiableAt.hasDerivAt.mul (hasDerivAt_logKernel_deriv hz)
    have h₃ := (hR z).deriv.differentiableAt.hasDerivAt
    rw [he.deriv_eq]
    change deriv (deriv P * logKernel + P * deriv logKernel - deriv R) z = _
    rw [((h₁.add h₂).sub h₃).deriv, hlog]
    ring
  have he := legendreQ_ode (n : ℂ) hz
  rw [show (legendreQ (n : ℂ)) = Q from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    hQ₂, hQ₁ z hz, hQ z hz, (hasDerivAt_logKernel hz).deriv] at he
  have ep : (1 - z ^ 2) * deriv (deriv P) z - 2 * z * deriv P z +
      (n : ℂ) * (n + 1) * P z = 0 := legendre_differential_equation n z
  have hp := congrFun (derivative_eval (firstKind n)) z
  change (firstKind n).derivative.eval z = _ at hp
  rw [firstKind_function] at hp
  rw [operator_eval, eval_mul, eval_C, hp]
  change (1 - z ^ 2) * deriv (deriv R) z - 2 * z * deriv R z +
    (n : ℂ) * (n + 1) * R z = 2 * deriv P z
  have hn := one_sub_sq_ne_zero hz
  linear_combination (norm := skip) logKernel z * ep - he
  field_simp [hn]; ring

/-- Polynomial identity for the second-kind inhomogeneous equation. -/
private lemma secondKind_operator (n : ℕ) :
    operator ((n : ℂ) * (n + 1)) (legendreQPoly n) = C 2 * (firstKind n).derivative :=
  Polynomial.eq_of_infinite_eval_eq _ _
    (exterior_infinite.mono fun _ hz => secondKind_operator_eval n hz)

/-- Derivative weight divided by the eigenvalue gap. -/
private def expansionCoefficient (n k : ℕ) : ℂ :=
  derivativeWeight n k / (((n - k : ℕ) : ℂ) * ((n + k + 1 : ℕ) : ℂ))

/-- Candidate first-kind expansion of the second-kind polynomial part. -/
private def expansion (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ range n, C (expansionCoefficient n k) * firstKind k

/-- Degree bound for the candidate expansion. -/
private lemma expansion_natDegree_le (n : ℕ) : (expansion n).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans ((firstKind_natDegree_le k).trans (by
    have := Finset.mem_range.mp hk
    omega))

/-- Apply the polynomial Legendre operator termwise to the candidate expansion. -/
private lemma expansion_operator (n : ℕ) :
    operator ((n : ℂ) * (n + 1)) (expansion n) = C 2 * (firstKind n).derivative := by
  rw [expansion, operator_sum, firstKind_derivative_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [operator_C_mul, operator_firstKind, ← mul_assoc, ← map_mul]
  congr 2
  have he : (((n - k : ℕ) : ℂ) * ((n + k + 1 : ℕ) : ℂ)) =
      (n : ℂ) * (n + 1) - k * (k + 1) := by
    push_cast [Nat.cast_sub hkn.le]
    ring
  rw [expansionCoefficient, he, div_mul_cancel₀ _ (eigenvalue_ne_of_lt hkn)]

/-- Identify the second-kind polynomial part by uniqueness. -/
private lemma secondKind_eq_expansion (n : ℕ) :
    legendreQPoly n = expansion n := by
  cases n with
  | zero => simp [legendreQPoly, expansion]
  | succ n =>
    apply sub_eq_zero.mp
    apply eq_zero_of_operator_eq_zero (n := n + 1)
    · apply (natDegree_sub_le _ _).trans_lt
      exact (max_le (secondKind_natDegree_le _) (expansion_natDegree_le _)).trans_lt (by omega)
    · rw [operator_sub, secondKind_operator, expansion_operator, sub_self]

end SecondKindPolynomial

/-- The expansion of the polynomial part in lower Legendre polynomials.
Temme (8.29)–(8.32). -/
theorem legendreQPoly_eval_eq_legendre_sum (n : ℕ) (z : ℂ) :
    (legendreQPoly n).eval z = ∑ k ∈ range n,
      ((2 * k + 1 : ℕ) : ℂ) * (1 - (-1 : ℂ) ^ (n + k)) /
        (((n - k : ℕ) : ℂ) * ((n + k + 1 : ℕ) : ℂ)) *
          DLMF.OrthogonalPolynomials.legendrePolynomialP k z := by
  rw [SecondKindPolynomial.secondKind_eq_expansion]
  simp only [SecondKindPolynomial.expansion, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, SecondKindPolynomial.firstKind_eval,
    SecondKindPolynomial.expansionCoefficient, SecondKindPolynomial.derivativeWeight]

/-- Neumann's kernel is integrable throughout the complement of the closed real interval.
Temme (8.33). -/
theorem intervalIntegrable_neumann_kernel (n : ℕ) {z : ℂ}
    (hz : z ∉ ofReal '' Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ =>
      DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t))
        MeasureTheory.volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
  have hne : z - (t : ℂ) ≠ 0 := by
    intro he
    exact hz ⟨t, ht', (sub_eq_zero.mp he).symm⟩
  exact ((differentiable_legendrePolynomialP n).continuous.continuousAt.comp
    continuous_ofReal.continuousAt).continuousWithinAt.div
      (continuousWithinAt_const.sub continuous_ofReal.continuousWithinAt) hne

/-- Integer-degree second-kind Legendre functions have parity `(-1)^(n+1)`. The
identity also respects the totalized value at zero and every complex argument. -/
theorem legendreQ_nat_neg (n : ℕ) (z : ℂ) :
    legendreQ n (-z) = (-1 : ℂ) ^ (n + 1) * legendreQ n z := by
  have hpow (w : ℂ) : w ^ (-((n : ℂ) + 1)) = (w ^ (n + 1))⁻¹ := by
    rw [Complex.cpow_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
  have hs : ((-1 : ℂ) ^ (n + 1))⁻¹ = (-1 : ℂ) ^ (n + 1) := by
    simp only [← inv_pow, inv_neg, inv_one]
  unfold legendreQ
  rw [hpow (-z), hpow z, neg_sq, neg_pow, mul_inv_rev, hs]
  ring

/-- Neumann's representation on the full natural integer-degree domain.
Temme (8.33). -/
theorem legendreQ_nat_eq_neumann_integral (n : ℕ) {z : ℂ}
    (hz : z ∉ ofReal '' Icc (-1 : ℝ) 1) :
    legendreQ n z = (1 / 2 : ℂ) *
      ∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t) := by
  by_cases hs : z - 1 ∈ slitPlane
  · exact legendreQ_nat_eq_integral n hs
  have hs' : -z - 1 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    simp only [sub_re, sub_im, one_re, one_im, sub_zero] at hs
    push Not at hs
    left
    have hzlt : z.re < -1 := by
      by_contra hn
      have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hs.2]
      exact hz ⟨z.re, ⟨by linarith, by linarith [hs.1]⟩, he⟩
    simp only [sub_re, neg_re, one_re]
    linarith
  have hparity (t : ℝ) :
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (-(t : ℂ)) =
        (-1 : ℂ) ^ n * DLMF.OrthogonalPolynomials.legendrePolynomialP n t := by
    simpa only [DLMF.OrthogonalPolynomials.legendrePolynomialP] using
      DLMF.OrthogonalPolynomials.jacobi_reflection (by norm_num) (by norm_num) n (t : ℂ)
  have hreflect :
      (∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t)) =
      (-1 : ℂ) ^ (n + 1) * ∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t) := by
    have he := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ => DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t))
    simp only [neg_neg] at he
    rw [← he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [ofReal_neg, hparity, pow_succ]
    have hd : -z - -(t : ℂ) = -(z - t) := by ring
    rw [hd, div_neg]
    ring
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (-1 : ℂ) ≠ 0))
  calc
    (-1 : ℂ) ^ (n + 1) * legendreQ n z = legendreQ n (-z) := (legendreQ_nat_neg n z).symm
    _ = 1 / 2 * ∫ t in (-1 : ℝ)..1,
      DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t) :=
        legendreQ_nat_eq_integral n hs'
    _ = _ := by rw [hreflect]; ring

section NeumannPrincipalValue

open MeasureTheory Polynomial DLMF.OrthogonalPolynomials

/-- The Legendre divided difference is interval integrable with its totalized value zero
at the removable point. -/
theorem intervalIntegrable_legendrePolynomialP_sub_div (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t)) volume (-1) 1 := by
  have hf : IntegrableOn (fun t : ℝ => legendrePolynomialP n t) (Icc (-1) 1) :=
    ContinuousOn.integrableOn_Icc
      (((differentiable_legendrePolynomialP n).continuous.comp continuous_ofReal).continuousOn)
  have hd : DifferentiableAt ℝ (fun t : ℝ => legendrePolynomialP n t) x :=
    ((differentiable_legendrePolynomialP n).restrictScalars ℝ).differentiableAt.comp x
      Complex.differentiable_ofReal.differentiableAt
  have hi := pv_integrableOn_sub_of_differentiableAt hf hd
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
  apply hi.congr
  exact ae_of_all _ fun t => by
    dsimp only
    rw [← sub_div, show (t : ℂ) - x = -((x : ℂ) - t) by ring, div_neg]
    ring
/-- The polynomial part equals the divided-difference integral at every real argument.
Its value at the single removable point does not affect the integral. -/
theorem legendreQPoly_eval_ofReal_eq_integral (n : ℕ) (x : ℝ) :
    (legendreQPoly n).eval (x : ℂ) = (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t) := by
  have hne : ∀ᵐ t : ℝ, (x : ℂ) - t ≠ 0 := by
    have hae : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
    filter_upwards [hae] with t ht
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.symm)
  have hI (k : ℕ) := intervalIntegrable_legendrePolynomialP_sub_div k x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [legendreQPoly, legendrePolynomialP_zero]
    | 1, _ =>
      have heq : (∫ t in (-1 : ℝ)..1,
          (legendrePolynomialP 1 x - legendrePolynomialP 1 t) / ((x : ℂ) - t)) =
          ∫ _ in (-1 : ℝ)..1, (1 : ℂ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hne] with t ht _
        simp only [legendrePolynomialP_one]
        exact div_self ht
      rw [legendreQPoly, eval_one, heq]
      norm_num
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hLc : Continuous fun t : ℝ => legendrePolynomialP (n + 1) (t : ℂ) :=
        (differentiable_legendrePolynomialP _).continuous.comp continuous_ofReal
      have hrec : ∀ᵐ t : ℝ,
          (legendrePolynomialP (n + 2) x - legendrePolynomialP (n + 2) t) / ((x : ℂ) - t) =
            ((2 * n + 3) * ((x : ℂ) * ((legendrePolynomialP (n + 1) x -
                legendrePolynomialP (n + 1) t) / ((x : ℂ) - t)) +
              legendrePolynomialP (n + 1) t) - (n + 1)
                  * ((legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t))) /
              (n + 2) := by
        filter_upwards [hne] with t ht
        have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
        have rx := legendrePolynomialP_recurrence n (x : ℂ)
        have rt := legendrePolynomialP_recurrence n (t : ℂ)
        field_simp
        linear_combination rx - rt
      rw [intervalIntegral.integral_congr_ae (hrec.mono fun _ ht _ => ht),
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub ((((hI (n + 1)).const_mul x).add
          (hLc.intervalIntegrable _ _)).const_mul _) ((hI n).const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hI (n + 1)).const_mul x)
          (hLc.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_legendrePolynomialP_succ]
      simp only [legendreQPoly, eval_mul, eval_sub, eval_C, eval_X]
      rw [h1, h0]
      have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      field_simp
      ring

/-- The symmetric principal value of Neumann's integral is Ferrers Q on the cut.
Temme (8.33) and its cut interpretation. -/
theorem tendsto_neumann_principalValue_ferrersQ (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => (1 / 2 : ℂ) *
      ((∫ t in (-1 : ℝ)..(x - ε),
          DLMF.OrthogonalPolynomials.legendrePolynomialP n t / ((x : ℂ) - t)) +
        ∫ t in (x + ε)..(1 : ℝ),
          DLMF.OrthogonalPolynomials.legendrePolynomialP n t / ((x : ℂ) - t)))
      (𝓝[>] 0) (𝓝 (ferrersQ n 0 x)) := by
  have hf : IntegrableOn (fun t : ℝ => legendrePolynomialP n t) (Icc (-1) 1) :=
    ContinuousOn.integrableOn_Icc
      (((differentiable_legendrePolynomialP n).continuous.comp continuous_ofReal).continuousOn)
  have hd : DifferentiableAt ℝ (fun t : ℝ => legendrePolynomialP n t) x :=
    ((differentiable_legendrePolynomialP n).restrictScalars ℝ).differentiableAt.comp x
      Complex.differentiable_ofReal.differentiableAt
  have h := (pv_tendsto_div_sub hx.1 hx.2 hf hd).const_mul (-1 / 2 : ℂ)
  simp only [sub_neg_eq_add] at h
  have hregular : (∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) =
      2 * (legendreQPoly n).eval (x : ℂ) := by
    have heq : (fun t : ℝ =>
        (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) =
        fun t : ℝ => (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t) := by
      funext t
      rw [show legendrePolynomialP n t - legendrePolynomialP n x =
        -(legendrePolynomialP n x - legendrePolynomialP n t) by ring,
        show (t : ℂ) - x = -((x : ℂ) - t) by ring, neg_div_neg_eq]
    rw [heq]
    linear_combination -2 * legendreQPoly_eval_ofReal_eq_integral n x
  have hlog : log ((1 + x) / (1 - x) : ℂ) = -(Real.log ((1 - x) / (x + 1)) : ℂ) := by
    have hreal : (1 + x) / (1 - x) = ((1 - x) / (x + 1))⁻¹ := by field_simp; ring
    calc
      _ = (Real.log ((1 + x) / (1 - x)) : ℂ) := by
        simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_one] using
          (Complex.ofReal_log (show 0 ≤ (1 + x) / (1 - x) from
            (div_pos (by linarith [hx.1]) (by linarith [hx.2])).le)).symm
      _ = _ := by rw [hreal, Real.log_inv, Complex.ofReal_neg]
  have hvalue : (-1 / 2 : ℂ) * ((∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) +
      legendrePolynomialP n x * Real.log ((1 - x) / (x + 1))) = ferrersQ n 0 x := by
    rw [hregular, ferrersQ_nat_logarithm n hx, ferrersP_zero _ hx.1,
      GeneratingSeries.legendreP_nat_eq_legendrePolynomialP, hlog]
    ring
  rw [hvalue] at h
  apply h.congr'
  have hneg (u v : ℝ) : (∫ t in u..v, legendrePolynomialP n t / ((x : ℂ) - t)) =
      -(∫ t in u..v, legendrePolynomialP n t / ((t : ℂ) - x)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show (x : ℂ) - t = -((t : ℂ) - x) by ring, div_neg]
  filter_upwards [] with ε
  rw [hneg, hneg]
  ring

end NeumannPrincipalValue

end DLMF.Legendre
