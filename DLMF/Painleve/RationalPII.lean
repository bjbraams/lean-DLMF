/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Basic.Solutions
public import DLMF.Painleve.Rational
public import DLMF.Painleve.Basic.Equations
import DLMF.Painleve.Basic.Transformations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational solutions of Painlevé II (DLMF §32.8(ii))

The explicit rational solutions of `PII` (DLMF 32.8.1–32.8.4), the Yablonskii–Vorob'ev
polynomials of DLMF 32.8.7, and the bilinear invariant `yablonskiiVorobievQ_bilinear` of the
Yablonskii–Vorob'ev recurrence.


## Main results

* `painleveII_exists_rational_int`: `PII` has rational solutions for every integer `α`
  (DLMF §32.8(ii)).
* `painleveII_rational_one`, `painleveII_rational_two`, `painleveII_rational_three`,
  `painleveII_rational_four`: the explicit solutions DLMF 32.8.1–32.8.4.
* `yablonskiiVorobievQ_two`, …, `yablonskiiVorobievQ_six`: the polynomials of DLMF 32.8.7.
-/

public noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace DLMF.Painleve

/-! ## Bridge to Beals–Wong -/

/-- The symmetry `w ↦ -w`, `α ↦ -α` of DLMF's `PII`. -/
theorem isPainleveIIOn_neg {α : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveIIOn α w U) : IsPainleveIIOn (-α) (fun z => -w z) U := by
  rw [isPainleveIIOn_iff_isPIIOn] at h ⊢
  simpa using h.neg

/-- A polynomial quotient `p/q` solves `PII` with parameter `α` on the regular set of `q`
when the polynomial identity obtained by clearing `q³` holds. -/
private lemma isPainleveIIOn_rationalFn_of_identity {p q : ℂ[X]} {α : ℂ}
    (H : (derivative (derivative p) * q - p * derivative (derivative q)) * q -
        2 * derivative q * (derivative p * q - p * derivative q) =
      2 * p ^ 3 + X * p * q ^ 2 + C α * q ^ 3) :
    IsPainleveIIOn α (rationalFn p q) (polynomialDomain q) := by
  apply isODE2SolutionOn_of_hasDerivAt (isOpen_polynomialDomain q)
    (v := rationalFn (derivative p * q - p * derivative q) (q ^ 2))
  · intro z hz
    have h := hasDerivAt_rationalFn p q hz
    simpa [rationalFn, eval_sub, eval_mul, eval_pow] using h
  · intro z hz
    have hz' : (q ^ 2).eval z ≠ 0 := by simpa [eval_pow] using pow_ne_zero 2 hz
    refine (hasDerivAt_rationalFn _ _ hz').congr_deriv ?_
    have He := congrArg (eval z) H
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat] at He
    simp only [painleveIIRhs, rationalFn, eval_sub, eval_mul, eval_add, eval_pow,
      derivative_mul, derivative_sub, derivative_pow, eval_C, Nat.cast_ofNat]
    change q.eval z ≠ 0 at hz
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    linear_combination He

/-! ## `PII`: existence for integral parameters (§32.8(ii)) -/

/-- DLMF §32.8(ii): `PII` has rational solutions for every integral `α = n`, generated from the
seed `w(z; 0) = 0` by the Bäcklund transformations 32.7.1–32.7.2. The solution is a polynomial
quotient `p/q` with `q ≠ 0`, on the full regular set of `q`. Proved from the Beals–Wong
construction `exists_rational_solution_int`. -/
@[dlmf 32.8.ii]
theorem painleveII_exists_rational_int (n : ℤ) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ IsPainleveIIOn (n : ℂ) (rationalFn p q) (polynomialDomain q) := by
  obtain ⟨p, q, hq, h⟩ := exists_rational_solution_int (-n)
  exact ⟨p, q, hq, isPainleveIIOn_iff_isPIIOn.mpr (by simpa using h)⟩

/-- DLMF 32.8.1: `w(z; 1) = -1/z` solves `PII` with `α = 1` for `z ≠ 0`. -/
@[dlmf 32.8.E1]
theorem painleveII_rational_one :
    IsPainleveIIOn 1 (fun z => -1 / z) {z | z ≠ 0} := by
  have h := isPIIOn_recip (𝕜 := ℂ)
  have h' : IsPainleveIIOn (-1) (fun z : ℂ => z⁻¹) {z | z ≠ 0} :=
    isPainleveIIOn_iff_isPIIOn.mpr (by simpa using h)
  simpa [neg_div, one_div] using isPainleveIIOn_neg h'

/-! ## The Yablonskii–Vorob'ev polynomials (32.8.5–32.8.7) -/

/-- Polynomial differentiation of explicit polynomials. -/
local macro "poly_derivative_simp" : tactic =>
  `(tactic| (simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, derivative_one, derivative_zero, derivative_neg, map_natCast,
      mul_one, zero_mul, mul_zero, add_zero, zero_add, sub_zero]) <;>
    first | (norm_num; done) | (norm_num; ring) | ring)

/-- One step of the recurrence 32.8.6: if `Q_{n+1} Q_{n-1}` equals the right-hand side then
`yablonskiiVorobievQ (n + 2)` is that polynomial. -/
private lemma yablonskiiVorobievQ_add_two_eq_of_mul {n : ℕ} {R : ℂ[X]}
    (hn : yablonskiiVorobievQ n ≠ 0)
    (h : X * yablonskiiVorobievQ (n + 1) ^ 2 +
        C 4 * (derivative (yablonskiiVorobievQ (n + 1))) ^ 2 -
        C 4 * yablonskiiVorobievQ (n + 1) * derivative (derivative (yablonskiiVorobievQ (n + 1))) =
      R * yablonskiiVorobievQ n) :
    yablonskiiVorobievQ (n + 2) = R := by
  rw [yablonskiiVorobievQ, h, mul_div_cancel_right₀ _ hn]

/-- The constant polynomial `C 4` is the numeral `4`. -/
private lemma C_four_eq : (C 4 : ℂ[X]) = 4 := rfl

/-- DLMF 32.8.7: `Q₂(z) = z³ + 4`. -/
@[dlmf 32.8.E7]
theorem yablonskiiVorobievQ_two : yablonskiiVorobievQ 2 = X ^ 3 + 4 := by
  apply yablonskiiVorobievQ_add_two_eq_of_mul (n := 0) one_ne_zero
  simp only [yablonskiiVorobievQ, derivative_X, derivative_one, C_four_eq]
  ring

/-- DLMF 32.8.7: `Q₃(z) = z⁶ + 20z³ - 80`. -/
@[dlmf 32.8.E7]
theorem yablonskiiVorobievQ_three : yablonskiiVorobievQ 3 = X ^ 6 + 20 * X ^ 3 - 80 := by
  apply yablonskiiVorobievQ_add_two_eq_of_mul (n := 1) X_ne_zero
  have h1 : derivative (X ^ 3 + 4 : ℂ[X]) = 3 * X ^ 2 := by poly_derivative_simp
  have h2 : derivative (3 * X ^ 2 : ℂ[X]) = 6 * X := by poly_derivative_simp
  rw [yablonskiiVorobievQ_two, h1, h2, C_four_eq]
  simp only [yablonskiiVorobievQ]
  ring

/-- The polynomial `z³ + 4` is nonzero. -/
private lemma yablonskiiVorobievQ_two_poly_ne_zero : (X ^ 3 + 4 : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

/-- The polynomial `z⁶ + 20z³ - 80` is nonzero. -/
private lemma yablonskiiVorobievQ_three_poly_ne_zero : (X ^ 6 + 20 * X ^ 3 - 80 : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

/-- The polynomial `z¹⁰ + 60z⁷ + 11200z` is nonzero. -/
private lemma yablonskiiVorobievQ_four_poly_ne_zero :
    (X ^ 10 + 60 * X ^ 7 + 11200 * X : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 1) h
  norm_num at this

/-- The polynomial `z¹⁵ + 140z¹² + 2800z⁹ + 78400z⁶ - 3136000z³ - 6272000` is nonzero. -/
private lemma yablonskiiVorobievQ_five_poly_ne_zero :
    (X ^ 15 + 140 * X ^ 12 + 2800 * X ^ 9 + 78400 * X ^ 6 - 3136000 * X ^ 3 -
    6272000 : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

/-- DLMF 32.8.7: `Q₄(z) = z¹⁰ + 60z⁷ + 11200z`. -/
@[dlmf 32.8.E7]
theorem yablonskiiVorobievQ_four :
    yablonskiiVorobievQ 4 = X ^ 10 + 60 * X ^ 7 + 11200 * X := by
  apply yablonskiiVorobievQ_add_two_eq_of_mul (n := 2)
      (by rw [yablonskiiVorobievQ_two]; exact yablonskiiVorobievQ_two_poly_ne_zero)
  have h1 : derivative (X ^ 6 + 20 * X ^ 3 - 80 : ℂ[X]) = 6 * X ^ 5 + 60 * X ^ 2 :=
      by poly_derivative_simp
  have h2 : derivative (6 * X ^ 5 + 60 * X ^ 2 : ℂ[X]) = 30 * X ^ 4 + 120 * X :=
      by poly_derivative_simp
  rw [yablonskiiVorobievQ_three, yablonskiiVorobievQ_two, h1, h2, C_four_eq]
  ring

/-- DLMF 32.8.7: `Q₅(z) = z¹⁵ + 140z¹² + 2800z⁹ + 78400z⁶ - 3136000z³ - 6272000`. -/
@[dlmf 32.8.E7]
theorem yablonskiiVorobievQ_five :
    yablonskiiVorobievQ 5 = X ^ 15 + 140 * X ^ 12 + 2800 * X ^ 9 + 78400 * X ^ 6 -
      3136000 * X ^ 3 - 6272000 := by
  apply yablonskiiVorobievQ_add_two_eq_of_mul (n := 3)
      (by rw [yablonskiiVorobievQ_three]; exact yablonskiiVorobievQ_three_poly_ne_zero)
  have h1 : derivative (X ^ 10 + 60 * X ^ 7 + 11200 * X : ℂ[X]) =
      10 * X ^ 9 + 420 * X ^ 6 + 11200 := by poly_derivative_simp
  have h2 : derivative (10 * X ^ 9 + 420 * X ^ 6 + 11200 : ℂ[X]) =
      90 * X ^ 8 + 2520 * X ^ 5 := by poly_derivative_simp
  rw [yablonskiiVorobievQ_four, yablonskiiVorobievQ_three, h1, h2, C_four_eq]
  ring

/-- DLMF 32.8.7: `Q₆(z) = z²¹ + 280z¹⁸ + 18480z¹⁵ + 627200z¹² - 17248000z⁹ + 1448832000z⁶ +
19317760000z³ - 38635520000`. -/
@[dlmf 32.8.E7]
theorem yablonskiiVorobievQ_six :
    yablonskiiVorobievQ 6 = X ^ 21 + 280 * X ^ 18 + 18480 * X ^ 15 + 627200 * X ^ 12 -
      17248000 * X ^ 9 + 1448832000 * X ^ 6 + 19317760000 * X ^ 3 - 38635520000 := by
  apply yablonskiiVorobievQ_add_two_eq_of_mul (n := 4)
      (by rw [yablonskiiVorobievQ_four]; exact yablonskiiVorobievQ_four_poly_ne_zero)
  have h1 : derivative (X ^ 15 + 140 * X ^ 12 + 2800 * X ^ 9 + 78400 * X ^ 6 -
      3136000 * X ^ 3 - 6272000 : ℂ[X]) =
      15 * X ^ 14 + 1680 * X ^ 11 + 25200 * X ^ 8 + 470400 * X ^ 5 - 9408000 * X ^ 2 := by
    poly_derivative_simp
  have h2 : derivative (15 * X ^ 14 + 1680 * X ^ 11 + 25200 * X ^ 8 + 470400 * X ^ 5 -
      9408000 * X ^ 2 : ℂ[X]) =
      210 * X ^ 13 + 18480 * X ^ 10 + 201600 * X ^ 7 + 2352000 * X ^ 4 - 18816000 * X := by
    poly_derivative_simp
  rw [yablonskiiVorobievQ_five, yablonskiiVorobievQ_four, h1, h2, C_four_eq]
  ring

/-! ## Explicit rational solutions of `PII` (32.8.1–32.8.4) -/

/-- Equality on an open set transports DLMF's `PII`. -/
theorem isPainleveIIOn_congr {α : ℂ} {w w' : ℂ → ℂ} {U : Set ℂ} (h : IsPainleveIIOn α w U)
    (hU : IsOpen U) (he : EqOn w w' U) : IsPainleveIIOn α w' U :=
  isPainleveIIOn_iff_isPIIOn.mpr ((isPainleveIIOn_iff_isPIIOn.mp h).congr hU he)

/-- A difference of logarithmic derivatives `A₁/A - B₁/B` of polynomials (with `A₁` the
derivative of `A`, `A₂` that of `A₁`, `A₃` that of `A₂`, similarly for `B`) solves `PII` where
`AB ≠ 0`, given the polynomial identity obtained after clearing denominators. -/
lemma isPainleveIIOn_logDeriv_sub_of_identity {A B A1 A2 A3 B1 B2 B3 : ℂ[X]} {α : ℂ}
    (hA1 : derivative A = A1) (hA2 : derivative A1 = A2) (hA3 : derivative A2 = A3)
    (hB1 : derivative B = B1) (hB2 : derivative B1 = B2) (hB3 : derivative B2 = B3)
    (H : ((A3 * B + A2 * B1 - A1 * B2 - A * B3) * (A * B) -
          (A1 * B - A * B1) * (A2 * B + 2 * A1 * B1 + A * B2)) * (A * B) -
        2 * (A1 * B + A * B1) *
          ((A2 * B - A * B2) * (A * B) - (A1 * B - A * B1) * (A1 * B + A * B1)) =
      2 * (A1 * B - A * B1) ^ 3 + X * (A1 * B - A * B1) * (A * B) ^ 2 + C α * (A * B) ^ 3) :
    IsPainleveIIOn α (fun z => A1.eval z / A.eval z - B1.eval z / B.eval z)
      {z | A.eval z ≠ 0 ∧ B.eval z ≠ 0} := by
  set p := derivative A * B - A * derivative B
  set q := A * B
  have e1 : derivative p = A2 * B - A * B2 := by
    simp only [p, derivative_mul, derivative_sub, hA1, hA2, hB1, hB2]; ring
  have e2 : derivative (derivative p) = A3 * B + A2 * B1 - A1 * B2 - A * B3 := by
    rw [e1]; simp only [derivative_mul, derivative_sub, hA1, hA3, hB1, hB3]; ring
  have e3 : derivative q = A1 * B + A * B1 := by
    simp only [q, derivative_mul, hA1, hB1]
  have e4 : derivative (derivative q) = A2 * B + 2 * A1 * B1 + A * B2 := by
    rw [e3]; simp only [derivative_mul, derivative_add, hA1, hA2, hB1, hB2]; ring
  have hp : p = A1 * B - A * B1 := by simp only [p, hA1, hB1]
  have h := isPainleveIIOn_rationalFn_of_identity (p := p) (q := q) (α := α) (by
    rw [e2, e4, e1, e3, hp]; exact H)
  have hdom : polynomialDomain q = {z | A.eval z ≠ 0 ∧ B.eval z ≠ 0} := by
    ext z; simp [polynomialDomain, q, eval_mul]
  rw [hdom] at h
  refine isPainleveIIOn_congr h (hdom ▸ isOpen_polynomialDomain q) fun z hz => ?_
  obtain ⟨ha, hb⟩ := hz
  simp only [rationalFn, hp, q, eval_sub, eval_mul]
  field_simp

/-- The set where a complex polynomial does not vanish is open. -/
private lemma isOpen_setOf_eval_ne_zero (P : ℂ[X]) : IsOpen {z : ℂ | P.eval z ≠ 0} :=
  isOpen_ne_fun P.continuous continuous_const

/-- DLMF 32.8.2: `w(z; 2) = 1/z - 3z²/(z³ + 4)` solves `PII` with `α = 2` where
`z(z³ + 4) ≠ 0`. -/
@[dlmf 32.8.E2]
theorem painleveII_rational_two :
    IsPainleveIIOn 2 (fun z => 1 / z - 3 * z ^ 2 / (z ^ 3 + 4)) {z | z ≠ 0 ∧ z ^ 3 + 4 ≠ 0} := by
  have h := isPainleveIIOn_logDeriv_sub_of_identity (α := 2) (A := X) (B := X ^ 3 + 4)
      (A1 := 1) (A2 := 0)
    (A3 := 0) (B1 := 3 * X ^ 2) (B2 := 6 * X) (B3 := 6) (by poly_derivative_simp)
        (by poly_derivative_simp) (by poly_derivative_simp)
    (by poly_derivative_simp) (by poly_derivative_simp) (by poly_derivative_simp)
        (by rw [show (C 2 : ℂ[X]) = 2 from rfl]; ring)
  have hs : {z : ℂ | (X : ℂ[X]).eval z ≠ 0 ∧ (X ^ 3 + 4 : ℂ[X]).eval z ≠ 0} =
      {z | z ≠ 0 ∧ z ^ 3 + 4 ≠ 0} := by ext z; simp
  rw [hs] at h
  refine isPainleveIIOn_congr h ?_ fun z _ => ?_
  · rw [← hs]; exact (isOpen_setOf_eval_ne_zero _).inter (isOpen_setOf_eval_ne_zero _)
  · simp

/-- DLMF 32.8.3: `w(z; 3) = 3z²/(z³ + 4) - 6z²(z³ + 10)/(z⁶ + 20z³ - 80)` solves `PII` with
`α = 3` where the denominators do not vanish. -/
@[dlmf 32.8.E3]
theorem painleveII_rational_three :
    IsPainleveIIOn 3 (fun z => 3 * z ^ 2 / (z ^ 3 + 4) -
        6 * z ^ 2 * (z ^ 3 + 10) / (z ^ 6 + 20 * z ^ 3 - 80))
      {z | z ^ 3 + 4 ≠ 0 ∧ z ^ 6 + 20 * z ^ 3 - 80 ≠ 0} := by
  have h := isPainleveIIOn_logDeriv_sub_of_identity (α := 3) (A := X ^ 3 + 4)
      (B := X ^ 6 + 20 * X ^ 3 - 80)
    (A1 := 3 * X ^ 2) (A2 := 6 * X) (A3 := 6) (B1 := 6 * X ^ 5 + 60 * X ^ 2)
    (B2 := 30 * X ^ 4 + 120 * X) (B3 := 120 * X ^ 3 + 120) (by poly_derivative_simp)
        (by poly_derivative_simp) (by poly_derivative_simp)
    (by poly_derivative_simp) (by poly_derivative_simp) (by poly_derivative_simp)
        (by rw [show (C 3 : ℂ[X]) = 3 from rfl]; ring)
  have hs : {z : ℂ | (X ^ 3 + 4 : ℂ[X]).eval z ≠ 0 ∧
      (X ^ 6 + 20 * X ^ 3 - 80 : ℂ[X]).eval z ≠ 0} =
      {z | z ^ 3 + 4 ≠ 0 ∧ z ^ 6 + 20 * z ^ 3 - 80 ≠ 0} := by ext z; simp
  rw [hs] at h
  refine isPainleveIIOn_congr h ?_ fun z _ => ?_
  · rw [← hs]; exact (isOpen_setOf_eval_ne_zero _).inter (isOpen_setOf_eval_ne_zero _)
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_sub]
    ring

/-- DLMF 32.8.4: `w(z; 4) = -1/z + 6z²(z³ + 10)/(z⁶ + 20z³ - 80) - 9z⁵(z³ + 40)/(z⁹ + 60z⁶ +
11200)` solves `PII` with `α = 4` where the denominators do not vanish. -/
@[dlmf 32.8.E4]
theorem painleveII_rational_four :
    IsPainleveIIOn 4 (fun z => -1 / z + 6 * z ^ 2 * (z ^ 3 + 10) / (z ^ 6 + 20 * z ^ 3 - 80) -
        9 * z ^ 5 * (z ^ 3 + 40) / (z ^ 9 + 60 * z ^ 6 + 11200))
      {z | z ≠ 0 ∧ z ^ 6 + 20 * z ^ 3 - 80 ≠ 0 ∧ z ^ 9 + 60 * z ^ 6 + 11200 ≠ 0} := by
  have h := isPainleveIIOn_logDeriv_sub_of_identity (α := 4) (A := X ^ 6 + 20 * X ^ 3 - 80)
    (B := X ^ 10 + 60 * X ^ 7 + 11200 * X)
    (A1 := 6 * X ^ 5 + 60 * X ^ 2) (A2 := 30 * X ^ 4 + 120 * X) (A3 := 120 * X ^ 3 + 120)
    (B1 := 10 * X ^ 9 + 420 * X ^ 6 + 11200) (B2 := 90 * X ^ 8 + 2520 * X ^ 5)
    (B3 := 720 * X ^ 7 + 12600 * X ^ 4) (by poly_derivative_simp) (by poly_derivative_simp)
        (by poly_derivative_simp)
    (by poly_derivative_simp) (by poly_derivative_simp) (by poly_derivative_simp)
        (by rw [show (C 4 : ℂ[X]) = 4 from rfl]; ring)
  have hs : {z : ℂ | (X ^ 6 + 20 * X ^ 3 - 80 : ℂ[X]).eval z ≠ 0 ∧
      (X ^ 10 + 60 * X ^ 7 + 11200 * X : ℂ[X]).eval z ≠ 0} =
      {z | z ≠ 0 ∧ z ^ 6 + 20 * z ^ 3 - 80 ≠ 0 ∧ z ^ 9 + 60 * z ^ 6 + 11200 ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_sub]
    have : z ^ 10 + 60 * z ^ 7 + 11200 * z = z * (z ^ 9 + 60 * z ^ 6 + 11200) := by ring
    rw [this, mul_ne_zero_iff]
    tauto
  rw [hs] at h
  refine isPainleveIIOn_congr h ?_ fun z hz => ?_
  · rw [← hs]; exact (isOpen_setOf_eval_ne_zero _).inter (isOpen_setOf_eval_ne_zero _)
  · obtain ⟨h0, h1, h2⟩ := hz
    have h3 : z ^ 10 + 60 * z ^ 7 + 11200 * z ≠ 0 := by
      rw [show z ^ 10 + 60 * z ^ 7 + 11200 * z = z * (z ^ 9 + 60 * z ^ 6 + 11200) by ring]
      exact mul_ne_zero h0 h2
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_sub]
    rw [div_sub_div _ _ h1 h3, div_add_div _ _ h0 h1, div_sub_div _ _ (mul_ne_zero h0 h1) h2,
      div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero (mul_ne_zero h0 h1) h2)]
    ring

/-! ## Bilinear invariant of the Yablonskii–Vorob'ev polynomials -/

/-- A nonzero polynomial with only simple zeros divides every nonzero polynomial vanishing at
its zeros. -/
private lemma dvd_of_roots_simple {v N : ℂ[X]} (hv : v ≠ 0)
    (hs : ∀ c, v.eval c = 0 → (derivative v).eval c ≠ 0) (hN0 : N ≠ 0)
    (h : ∀ c, v.eval c = 0 → N.eval c = 0) : v ∣ N := by
  classical
  refine (IsAlgClosed.splits v).dvd_of_roots_le_roots hv ?_
  have hnd : v.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun c => by
    rw [count_roots]
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hv).mp hc
    exact hs c h0 h1
  rw [Multiset.le_iff_subset hnd]
  intro c hc
  rw [mem_roots hv] at hc
  exact (mem_roots hN0).mpr (h c hc)

/-- A nonzero solution `f` of the bilinear equation `D²(f·g) = 0` has only simple zeros
away from the zeros of `g`. -/
private lemma eval_derivative_ne_zero_of_bilinear {f g : ℂ[X]} (hf : f ≠ 0) {c : ℂ}
    (hg : g.eval c ≠ 0)
    (hD : derivative (derivative f) * g - 2 * derivative f * derivative g +
      f * derivative (derivative g) = 0) (h0 : f.eval c = 0) :
    (derivative f).eval c ≠ 0 := by
  intro h1
  set k := f.rootMultiplicity c with hk
  have hk2 : 1 < k := (one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨h0, h1⟩
  have hm1 : (derivative f).rootMultiplicity c = k - 1 := derivative_rootMultiplicity_of_root h0
  have hm2 : (derivative (derivative f)).rootMultiplicity c = k - 2 := by
    rw [derivative_rootMultiplicity_of_root h1, hm1]; omega
  have hf2 : derivative (derivative f) ≠ 0 := by
    intro h2
    have e1 := derivative_eq_zero.mp h2
    rw [eq_C_of_natDegree_eq_zero e1] at h1
    have hf1 : derivative f = 0 := by
      rw [eq_C_of_natDegree_eq_zero e1]; simpa using h1
    have e0 := derivative_eq_zero.mp hf1
    rw [eq_C_of_natDegree_eq_zero e0] at h0
    exact hf (by rw [eq_C_of_natDegree_eq_zero e0]; simpa using h0)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hdvd : (X - C c) ^ (k - 1) ∣ derivative (derivative f) * g := by
    have e : derivative (derivative f) * g =
        2 * derivative f * derivative g - f * derivative (derivative g) := by
      linear_combination hD
    rw [e]
    refine dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _)
      (dvd_mul_of_dvd_left ?_ _)
    · rw [← hm1]; exact pow_rootMultiplicity_dvd _ _
    · exact (pow_dvd_pow _ (Nat.sub_le k 1)).trans (pow_rootMultiplicity_dvd _ _)
  have hne := mul_ne_zero hf2 hg0
  have := (le_rootMultiplicity_iff hne).mpr hdvd
  rw [rootMultiplicity_mul hne, hm2, rootMultiplicity_eq_zero (by simpa using hg)] at this
  omega
/-- The bilinear equations propagate through one step of the Yablonskii–Vorob'ev recurrence:
with jets of `u`, `v`, `s` and `s v = z u² - 4 u u'' + 4 u'²`. -/
private lemma yablonskiiVorobiev_bilinear_step
    {u u1 u2 u3 u4 u5 v v1 v2 v3 v4 s s1 s2 s3 : ℂ[X]} {α : ℂ}
    (hu1 : derivative u = u1) (hu2 : derivative u1 = u2) (hu3 : derivative u2 = u3)
    (hu4 : derivative u3 = u4) (hu5 : derivative u4 = u5)
    (hv1 : derivative v = v1) (hv2 : derivative v1 = v2) (hv3 : derivative v2 = v3)
    (hv4 : derivative v3 = v4)
    (hs1 : derivative s = s1) (hs2 : derivative s1 = s2) (hs3 : derivative s2 = s3)
    (hv : v ≠ 0)
    (hR : s * v = X * u ^ 2 - 4 * u * u2 + 4 * u1 ^ 2)
    (hD : u2 * v - 2 * u1 * v1 + u * v2 = 0)
    (hE : v3 * u - 3 * v2 * u1 + 3 * v1 * u2 - v * u3 - X * (v1 * u - v * u1) = C α * v * u) :
    s2 * u - 2 * s1 * u1 + s * u2 = 0 ∧
      u3 * s - 3 * u2 * s1 + 3 * u1 * s2 - u * s3 - X * (u1 * s - u * s1) =
        C (α + 1) * u * s := by
  set a := C α with ha
  have hda : derivative a = 0 := derivative_C
  have hR0 : s * v - (X * u * u - 4 * u * u2 + 4 * u1 * u1) = 0 := by
    rw [hR]; ring
  have hD0 := hD
  have hE0 : v3 * u - 3 * v2 * u1 + 3 * v1 * u2 - v * u3 - X * (v1 * u - v * u1) - a * v * u = 0 :=
    sub_eq_zero.mpr hE
  have hR1 := congrArg derivative hR0
  have hR2 := congrArg derivative hR1
  have hR3 := congrArg derivative hR2
  have hD1 := congrArg derivative hD0
  have hD2 := congrArg derivative hD1
  have hD3 := congrArg derivative hD2
  have hE1 := congrArg derivative hE0
  have hE2 := congrArg derivative hE1
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X,
    derivative_ofNat, derivative_zero, derivative_one, hda, hu1, hu2, hu3, hu4, hu5, hv1, hv2, hv3,
    hv4, hs1, hs2, hs3] at hR1 hR2 hR3 hD1 hD2 hD3 hE1 hE2
  constructor
  · have h : v ^ 3 * (s2 * u - 2 * s1 * u1 + s * u2) = 0 := by
      linear_combination (u*v^2) * hR2 + (- 2*u1*v^2 - 2*u*v*v1) * hR1 + (u2*v^2 + 2*u*v1^2 - u*v*v2
          + 2*u1*v*v1) * hR0 + (- 2*v*u^2) * hD2 + (2*v1*u^2 + 6*u*u1*v) * hD1 + (- 4*v*u1^2 +
          v*X*u^2 - 4*u*u1*v1) * hD0 + (2*v*u^2) * hE1 + (- 2*v1*u^2 - 2*u*u1*v) * hE0
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hv)
  · have h : v ^ 4 * (u3 * s - 3 * u2 * s1 + 3 * u1 * s2 - u * s3 - X * (u1 * s - u * s1) -
        (a + 1) * u * s) = 0 := by
      linear_combination (- u*v^3) * hR3 + (3*u1*v^3 + 3*u*v1*v^2) * hR2 + (- 3*u2*v^3 + u*X*v^3 -
          6*u*v*v1^2 - 6*u1*v1*v^2 + 3*u*v2*v^2) * hR1 + (u3*v^3 - u*v^3 + 6*u*v1^3 + u*v3*v^2 -
          a*u*v^3 - u1*X*v^3 - 3*u1*v2*v^2 + 3*u2*v1*v^2 + 6*u1*v*v1^2 - u*v1*X*v^2 - 6*u*v*v1*v2) *
          hR0 + (2*u^2*v^2) * hD3 + (- 6*u*u1*v^2 - 6*v*v1*u^2) * hD2 + (6*u^2*v1^2 + 6*u1^2*v^2 -
          2*X*u^2*v^2 + 12*u*u1*v*v1) * hD1 + (- u^2*v^2 - 12*u*u1*v1^2 - 12*v*v1*u1^2 - 4*v*v3*u^2
          + 2*a*u^2*v^2 + 4*v*v1*X*u^2 + 12*u*u1*v*v2) * hD0 + (- 2*u^2*v^2) * hE2 + (2*u*u1*v^2 +
          6*v*v1*u^2) * hE1 + (- 6*u^2*v1^2 + 2*u1^2*v^2 + X*u^2*v^2 + 4*v*v2*u^2 - 8*u*u1*v*v1) *
          hE0
    rw [C_add, C_1, ← ha]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 hv))

/-- One step of the Yablonskii–Vorob'ev recurrence on the bilinear invariant. -/
lemma yablonskiiVorobiev_invariant_step {u v : ℂ[X]} {α : ℂ} (hv : v.Monic) (hu : u.Monic)
    (hsv : ∀ c, v.eval c = 0 → (derivative v).eval c ≠ 0)
    (hsu : ∀ c, u.eval c = 0 → (derivative u).eval c ≠ 0)
    (hD : derivative (derivative u) * v - 2 * derivative u * derivative v +
      u * derivative (derivative v) = 0)
    (hE : derivative (derivative (derivative v)) * u -
        3 * derivative (derivative v) * derivative u +
        3 * derivative v * derivative (derivative u) - v * derivative (derivative (derivative u)) -
        X * (derivative v * u - v * derivative u) = C α * v * u) :
    let N := X * u ^ 2 + C 4 * (derivative u) ^ 2 - C 4 * u * derivative (derivative u)
    N / v * v = N ∧ (N / v).Monic ∧
      (∀ c, (N / v).eval c = 0 → (derivative (N / v)).eval c ≠ 0) ∧
      derivative (derivative (N / v)) * u - 2 * derivative (N / v) * derivative u +
        (N / v) * derivative (derivative u) = 0 ∧
      derivative (derivative (derivative u)) * (N / v) -
        3 * derivative (derivative u) * derivative (N / v) +
        3 * derivative u * derivative (derivative (N / v)) -
        u * derivative (derivative (derivative (N / v))) -
        X * (derivative u * (N / v) - u * derivative (N / v)) = C (α + 1) * u * (N / v) := by
  intro N
  have h4 : (C 4 : ℂ[X]) = 4 := rfl
  -- `N` is monic
  have hNm : N.Monic := by
    have e : N = X * u ^ 2 + (C 4 * (derivative u) ^ 2 - C 4 * u * derivative (derivative u)) := by
      simp only [N]; ring
    rw [e]
    have hp : (X * u ^ 2).Monic := monic_X.mul (hu.pow 2)
    refine hp.add_of_left (degree_lt_degree ?_)
    have hpd : (X * u ^ 2).natDegree = 2 * u.natDegree + 1 := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hu.ne_zero), natDegree_X, natDegree_pow]; ring
    have h1 := natDegree_derivative_le u
    have h2 := natDegree_derivative_le (derivative u)
    have hq : (C 4 * (derivative u) ^ 2 - C 4 * u * derivative (derivative u)).natDegree ≤
        2 * u.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
        omega
      · rw [mul_assoc]
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        omega
    omega
  -- exactness: `v ∣ N`
  have hdvd : v ∣ N := by
    refine dvd_of_roots_simple hv.ne_zero hsv hNm.ne_zero fun c hc => ?_
    have hD1 := congrArg derivative hD
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_ofNat, derivative_zero,
      zero_mul, zero_add] at hD1
    have e0 := congrArg (eval c) hD
    have e1 := congrArg (eval c) hD1
    have e2 := congrArg (eval c) hE
    simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_X, eval_C, eval_zero, hc] at e0 e1 e2
    have hA := hsv c hc
    simp only [N, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    have : (derivative v).eval c * (c * u.eval c ^ 2 + 4 * (derivative u).eval c ^ 2 -
        4 * u.eval c * (derivative (derivative u)).eval c) = 0 := by
      linear_combination (-2 * (derivative u).eval c) * e0 + (u.eval c) * e1 - (u.eval c) * e2
    exact (mul_eq_zero.mp this).resolve_left hA
  obtain ⟨s, hs⟩ := hdvd
  have hsN : N / v = s := by rw [hs]; exact mul_div_cancel_left₀ s hv.ne_zero
  rw [hsN]
  have hsm : s.Monic := hv.of_mul_monic_left (hs ▸ hNm)
  have hR : s * v = X * u ^ 2 - 4 * u * derivative (derivative u) + 4 * (derivative u) ^ 2 := by
    have : N = v * s := hs
    simp only [N, h4] at this
    linear_combination -this
  obtain ⟨hD', hE'⟩ :=
      yablonskiiVorobiev_bilinear_step (u := u) (v := v) (s := s) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl
    rfl rfl rfl hv.ne_zero hR hD hE
  refine ⟨by rw [mul_comm]; exact hs.symm, hsm, fun c hc => ?_, hD', hE'⟩
  by_cases huc : u.eval c = 0
  · have e := congrArg (eval c) hR
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat, hc, huc] at e
    have : (derivative u).eval c ^ 2 = 0 := by linear_combination -e / 4
    exact absurd (pow_eq_zero_iff two_ne_zero |>.mp this) (hsu c huc)
  · exact eval_derivative_ne_zero_of_bilinear hsm.ne_zero huc hD' hc

/-- The bilinear invariant of the Yablonskii–Vorob'ev polynomials. -/
lemma yablonskiiVorobievQ_bilinear (n : ℕ) :
    (yablonskiiVorobievQ n).Monic ∧ (yablonskiiVorobievQ (n + 1)).Monic ∧
      (∀ c, (yablonskiiVorobievQ n).eval c = 0 →
        (derivative (yablonskiiVorobievQ n)).eval c ≠ 0) ∧
      (∀ c, (yablonskiiVorobievQ (n + 1)).eval c = 0 →
        (derivative (yablonskiiVorobievQ (n + 1))).eval c ≠ 0) ∧
      derivative (derivative (yablonskiiVorobievQ (n + 1))) * yablonskiiVorobievQ n -
          2 * derivative (yablonskiiVorobievQ (n + 1)) * derivative (yablonskiiVorobievQ n) +
          yablonskiiVorobievQ (n + 1) * derivative (derivative (yablonskiiVorobievQ n)) = 0 ∧
      derivative (derivative (derivative (yablonskiiVorobievQ n))) *
            yablonskiiVorobievQ (n + 1) -
          3 * derivative (derivative (yablonskiiVorobievQ n)) *
            derivative (yablonskiiVorobievQ (n + 1)) +
          3 * derivative (yablonskiiVorobievQ n) *
            derivative (derivative (yablonskiiVorobievQ (n + 1))) -
          yablonskiiVorobievQ n *
            derivative (derivative (derivative (yablonskiiVorobievQ (n + 1)))) -
          X * (derivative (yablonskiiVorobievQ n) * yablonskiiVorobievQ (n + 1) -
            yablonskiiVorobievQ n * derivative (yablonskiiVorobievQ (n + 1))) =
        C ((n : ℂ) + 1) * yablonskiiVorobievQ n * yablonskiiVorobievQ (n + 1) := by
  induction n with
  | zero =>
    simp only [yablonskiiVorobievQ]
    refine ⟨monic_one, monic_X, fun c hc => by simp at hc, fun c _ => by simp, by simp, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨hv, hu, hsv, hsu, hD, hE⟩ := ih
    obtain ⟨-, hm, hs, hD', hE'⟩ := yablonskiiVorobiev_invariant_step hv hu hsv hsu hD hE
    have hQ : yablonskiiVorobievQ (n + 1 + 1) = (X * yablonskiiVorobievQ (n + 1) ^ 2 +
        C 4 * (derivative (yablonskiiVorobievQ (n + 1))) ^ 2 -
        C 4 * yablonskiiVorobievQ (n + 1) *
          derivative (derivative (yablonskiiVorobievQ (n + 1)))) / yablonskiiVorobievQ n := by
      rw [yablonskiiVorobievQ]
    rw [hQ]
    refine ⟨hu, hm, hsu, hs, hD', ?_⟩
    convert hE' using 3
    push_cast; ring

end DLMF.Painleve
