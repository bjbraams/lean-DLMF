/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.NumberTheory.EulerNumbers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.ZetaValues
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import DLMF.BernoulliEuler.PolynomialIntegrals

/-!
# Triple and quadruple sums of Bernoulli and Euler numbers

This file covers DLMF 24.14.8–24.14.10. DLMF's `Bₙ(t)`, `Eₙ(t)` on the real line are Mathlib's
`bernoulliFun n` and the project's `eulerFun n`; `Bₙ = _root_.bernoulli n` (Mathlib,
`B₁ = -1/2`), `Eₙ = eulerNumber n`. The integrals of §24.13 and the binomial convolutions
24.14.1–24.14.7 live in `DLMF.BernoulliEuler.PolynomialIntegrals`; the Hankel determinants
24.14.11–24.14.12 are in `DLMF.BernoulliEuler.BernoulliHankel` and
`DLMF.BernoulliEuler.EulerHankel`.

## Main results

* `sum_antidiagonal_bernoulli_triple`: the triple sum of `B₂ⱼ B₂ₖ B₂ₗ` (DLMF 24.14.8).
* `sum_antidiagonal_eulerNumber_triple`, `sum_antidiagonal_eulerNumber_triple'`: the triple sum
  of `E₂ⱼ E₂ₖ E₂ₗ` (DLMF 24.14.9), the primed form for every `n`.
* `sum_antidiagonal_bernoulli_quadruple`: the quadruple sum of Bernoulli numbers
  (DLMF 24.14.10).

## Implementation notes

The sums over `j + k + ℓ = n` (24.14.8, 24.14.9) and over positive `j + k + ℓ + m = n`
(24.14.10) run over `Finset.Nat.antidiagonalTuple`. They are proved with exponential generating
functions (`egf`): the generating functions `t/2 · coth(t/2)` and `sech t` satisfy polynomial
relations with their derivatives, obtained by `linear_combination` from the defining relation
after clearing the non-unit factor `eᵗ - 1` (or the unit `e²ᵗ + 1`).

## References

* NIST DLMF §§24.13, 24.14; Agoh and Dilcher (2011), Al-Salam and Carlitz (1959).
-/

public noncomputable section

open Polynomial Finset intervalIntegral MeasureTheory
open scoped Nat

namespace DLMF.BernoulliEuler

/-! ### Helpers for §24.14(ii) -/

/-- Sums over `j + k + ℓ = n` as iterated sums. -/
private lemma sum_antidiagonalTuple_three {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → ℕ → M) :
    ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n, F (v 0) (v 1) (v 2) =
      ∑ a ∈ range (n + 1), ∑ c ∈ range (n - a + 1), F a c (n - a - c) := by
  rw [Finset.sum_sigma' (range (n + 1)) (fun a => range (n - a + 1))
    (fun a c => F a c (n - a - c))]
  refine Finset.sum_nbij' (fun v => ⟨v 0, v 1⟩) (fun p => ![p.1, p.2, n - p.1 - p.2])
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_sigma, Finset.mem_range]
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
    constructor <;> omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  · intro v hv
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
    funext i; fin_cases i <;> simp; omega
  · intro p _; simp
  · intro v hv
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
    simp only
    congr 1; omega

/-- For a sequence `f` vanishing at odd indices, `∑_{k ≤ n/2} f(2k) = ∑_{j ≤ n} f(j)`. -/
private lemma sum_range_div_two_two_mul_eq_sum_range_of_odd {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → M) (hf : ∀ j, Odd j → f j = 0) :
    ∑ k ∈ range (n / 2 + 1), f (2 * k) = ∑ j ∈ range (n + 1), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n + 1), ← ih]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · obtain ⟨m, hm⟩ := he
      rw [show (n + 1) / 2 = n / 2 + 1 by omega, sum_range_succ,
        show 2 * (n / 2 + 1) = n + 1 by omega]
    · rw [hf _ ho, add_zero, show (n + 1) / 2 = n / 2 by obtain ⟨m, hm⟩ := ho; omega]

/-- Differences of exponential generating functions. -/
private lemma egf_sub {A : Type*} [CommRing A] [Algebra ℚ A] (a b : ℕ → A) :
    egf a - egf b = egf fun n => a n - b n := by
  ext n; simp only [map_sub, coeff_egf]; ring

/-- The triple binomial convolution of a sequence vanishing at odd indices, at an even index,
as a sum over `j + k + ℓ = n`. -/
private lemma sum_triple_binomialConv_two_mul_of_odd_eq_zero (b : ℕ → ℚ) (hb : ∀ j, Odd j → b j = 0)
    (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), ((2 * n).choose i : ℚ) * b i *
        ∑ j ∈ range (2 * n - i + 1), ((2 * n - i).choose j : ℚ) * b j * b (2 * n - i - j) =
      ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)!) : ℚ) *
          b (2 * v 0) * b (2 * v 1) * b (2 * v 2) := by
  rw [sum_antidiagonalTuple_three n (fun a c d => ((2 * n)! / ((2 * a)! * (2 * c)! *
    (2 * d)!) : ℚ) * b (2 * a) * b (2 * c) * b (2 * d))]
  rw [← sum_range_div_two_two_mul_eq_sum_range_of_odd (2 * n) _ (fun j hj => by simp [hb j hj])]
  rw [show 2 * n / 2 = n by omega]
  refine sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← sum_range_div_two_two_mul_eq_sum_range_of_odd (2 * n - 2 * a) _
    (fun j hj => by simp [hb j hj])]
  rw [show (2 * n - 2 * a) / 2 = n - a by omega, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hcn : c ≤ n - a := Nat.lt_succ_iff.mp (mem_range.mp hc)
  rw [show 2 * n - 2 * a - 2 * c = 2 * (n - a - c) by omega,
    Nat.cast_choose ℚ (show 2 * a ≤ 2 * n by omega),
    Nat.cast_choose ℚ (show 2 * c ≤ 2 * n - 2 * a by omega),
    show 2 * n - 2 * a - 2 * c = 2 * (n - a - c) by omega,
    show 2 * n - 2 * a = 2 * n - 2 * a by rfl]
  have h1 : ((2 * n - 2 * a)! : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * a)! : ℚ) ≠ 0 := by positivity
  have h3 : ((2 * c)! : ℚ) ≠ 0 := by positivity
  have h4 : ((2 * (n - a - c))! : ℚ) ≠ 0 := by positivity
  field_simp

/-- The derivative of the constant power series `2`. -/
private lemma derivative_two_eq_zero {A : Type*} [CommRing A] :
    PowerSeries.derivative (R := A) (2 : PowerSeries A) = 0 := by
  rw [show (2 : PowerSeries A) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
  exact PowerSeries.derivative_C

/-- Sums over `j + k + ℓ + m = n` as a sum over the first index and a triple sum. -/
private lemma sum_antidiagonalTuple_four {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ v ∈ Finset.Nat.antidiagonalTuple 4 n, F (v 0) (v 1) (v 2) (v 3) =
      ∑ a ∈ range (n + 1), ∑ w ∈ Finset.Nat.antidiagonalTuple 3 (n - a),
        F a (w 0) (w 1) (w 2) := by
  rw [Finset.sum_sigma' (range (n + 1)) (fun a => Finset.Nat.antidiagonalTuple 3 (n - a))
    (fun a w => F a (w 0) (w 1) (w 2))]
  refine Finset.sum_nbij' (fun v => ⟨v 0, ![v 1, v 2, v 3]⟩)
    (fun p => ![p.1, p.2 0, p.2 1, p.2 2]) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple,
      Fin.sum_univ_three, Fin.sum_univ_four] at hv ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple,
      Fin.sum_univ_three, Fin.sum_univ_four] at hp ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    omega
  · intro v _
    funext i; fin_cases i <;> rfl
  · intro p _
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i; fin_cases i <;> rfl
  · intro v _
    rfl

/-- The fourfold binomial convolution of a sequence vanishing at odd indices, at an even
index, as a sum over `j + k + ℓ + m = n`. -/
private lemma sum_quadruple_binomialConv_two_mul_of_odd_eq_zero (b : ℕ → ℚ)
    (hb : ∀ j, Odd j → b j = 0) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), ((2 * n).choose i : ℚ) * b i *
        ∑ j ∈ range (2 * n - i + 1), ((2 * n - i).choose j : ℚ) * b j *
          ∑ k ∈ range (2 * n - i - j + 1), ((2 * n - i - j).choose k : ℚ) * b k *
            b (2 * n - i - j - k) =
      ∑ v ∈ Finset.Nat.antidiagonalTuple 4 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)! * (2 * v 3)!) : ℚ) *
          b (2 * v 0) * b (2 * v 1) * b (2 * v 2) * b (2 * v 3) := by
  rw [sum_antidiagonalTuple_four n (fun a c d e => ((2 * n)! / ((2 * a)! * (2 * c)! *
    (2 * d)! * (2 * e)!) : ℚ) * b (2 * a) * b (2 * c) * b (2 * d) * b (2 * e))]
  rw [← sum_range_div_two_two_mul_eq_sum_range_of_odd (2 * n) _ (fun j hj => by simp [hb j hj])]
  rw [show 2 * n / 2 = n by omega]
  refine sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [show 2 * n - 2 * a = 2 * (n - a) by omega, sum_triple_binomialConv_two_mul_of_odd_eq_zero b hb
                                            (n - a), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_choose ℚ (show 2 * a ≤ 2 * n by omega),
    show 2 * n - 2 * a = 2 * (n - a) by omega]
  have h1 : ((2 * (n - a))! : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * a)! : ℚ) ≠ 0 := by positivity
  have h3 : ((2 * w 0)! : ℚ) ≠ 0 := by positivity
  have h4 : ((2 * w 1)! : ℚ) ≠ 0 := by positivity
  have h5 : ((2 * w 2)! : ℚ) ≠ 0 := by positivity
  field_simp

/-! ### §24.14(ii) Higher-order recurrence relations -/

/-- DLMF 24.14.8: for `n ≥ 2`, summing over `j + k + ℓ = n`,
`∑ (2n)!/((2j)!(2k)!(2ℓ)!) B₂ⱼ B₂ₖ B₂ₗ = (n-1)(2n-1) B₂ₙ + n(n - 1/2) B₂ₙ₋₂`. -/
@[dlmf 24.14.E8]
theorem sum_antidiagonal_bernoulli_triple {n : ℕ} (hn : 2 ≤ n) :
    ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)!) : ℚ) *
          _root_.bernoulli (2 * v 0) * _root_.bernoulli (2 * v 1) * _root_.bernoulli (2 * v 2) =
      (n - 1) * (2 * n - 1) * _root_.bernoulli (2 * n) +
        n * (n - 1 / 2) * _root_.bernoulli (2 * n - 2) := by
  set b : ℕ → ℚ := fun m => if m = 1 then 0 else _root_.bernoulli m
  set f := egf b
  set E := PowerSeries.exp ℚ
  set X : PowerSeries ℚ := PowerSeries.X
  have hB : egf (fun m => (_root_.bernoulli m : ℚ)) * (E - 1) = X := by
    have := egf_aeval_bernoulli_mul_exp_sub_one (0 : ℚ)
    simp only [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at this
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_zero,
      PowerSeries.rescale_zero, E, X] using this
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have hf : 2 * f = 2 * egf (fun m => (_root_.bernoulli m : ℚ)) + X := by
    ext m
    rw [map_add, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_egf,
      coeff_egf]
    rcases m with _ | _ | m <;> norm_num [b, X, PowerSeries.coeff_X]
  have r0 : 2 * f * (E - 1) = X * (E + 1) := by
    rw [hf, add_mul, mul_assoc, hB]
    ring
  set D := PowerSeries.derivative (R := ℚ)
  have hDE : D E = E := PowerSeries.derivative_exp ℚ
  have hDX : D X = 1 := PowerSeries.derivative_X
  have hD2 : D 2 = 0 := derivative_two_eq_zero
  have r1 := congrArg D r0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, hDE, hDX, D.map_one_eq_zero,
    hD2, add_zero, mul_zero, sub_zero, mul_one] at r1
  have r2 := congrArg D r1
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, hDE, hDX, D.map_one_eq_zero,
    hD2, add_zero, mul_zero, sub_zero, mul_one] at r2
  have key3 : (8 * f ^ 3 * (E - 1) * (E - 1)) * (E - 1) =
      ((8 * f - 8 * (X * D f) + 4 * (X * (X * D (D f))) + 2 * (X * (X * f))) * (E - 1) *
        (E - 1)) * (E - 1) := by
    linear_combination ((E - 1) * (-2 * E * X ^ 2 + E * X * (2 * f) - 4 * E * X + E * (2 * f) ^ 2
      - 4 * E + X * (2 * f) - (2 * f) ^ 2 + 4)) * r0 +
      (4 * X * (E - 1) * (E * X + E - 1)) * r1 - (2 * X ^ 2 * (E - 1) ^ 2) * r2
  have key := eq_of_mul_exp_sub_one_eq (eq_of_mul_exp_sub_one_eq (eq_of_mul_exp_sub_one_eq key3))
  simp only [f, D, X, pow_three, egf_mul, derivative_egf, X_mul_egf] at key
  have hc := congrArg (PowerSeries.coeff (2 * n)) key
  simp only [show (8 : PowerSeries ℚ) = PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm,
    show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm, h2,
    map_add, map_sub, PowerSeries.coeff_C_mul, coeff_egf, Algebra.algebraMap_self,
    RingHom.id_apply] at hc
  have hf : ((2 * n)! : ℚ) ≠ 0 := by positivity
  have hc' := congrArg (fun t => ((2 * n)! : ℚ) * t / 8) hc
  simp only [mul_add, mul_sub, add_div, sub_div] at hc'
  simp only [← mul_assoc, mul_comm _ ((2 * n)! : ℚ)⁻¹, inv_mul_cancel₀ hf, one_mul] at hc'
  rw [show 2 * n - 1 - 1 + 1 + 1 = 2 * n by omega, show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n - 1 - 1 = 2 * n - 2 by omega] at hc'
  have hbodd : ∀ j, Odd j → b j = 0 := by
    intro j hj
    by_cases h1 : j = 1
    · simp [b, h1]
    · simp only [b, h1, ite_false]
      exact bernoulli_eq_zero_of_odd hj (by obtain ⟨k, hk⟩ := hj; omega)
  have hbe : ∀ k, b (2 * k) = _root_.bernoulli (2 * k) := fun k => by
    simp only [b, show 2 * k ≠ 1 by omega, ite_false]
  rw [sum_triple_binomialConv_two_mul_of_odd_eq_zero b hbodd n, show 2 * n - 2 = 2 * (n - 1) by
      omega] at hc'
  simp only [hbe] at hc'
  rw [show 2 * n - 2 = 2 * (n - 1) by omega]
  push_cast [show 1 ≤ 2 * n by omega] at hc'
  linear_combination hc'

/-- DLMF 24.14.9 for every `n`: summing over `j + k + ℓ = n`,
`∑ (2n)!/((2j)!(2k)!(2ℓ)!) E₂ⱼ E₂ₖ E₂ₗ = (E₂ₙ - E₂ₙ₊₂)/2`. This is stronger than DLMF, which
assumes `n ≥ 2`. -/
@[dlmf 24.14.E9 "stronger than DLMF: every n, DLMF assumes n ≥ 2"]
theorem sum_antidiagonal_eulerNumber_triple' {n : ℕ} :
    ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)!) : ℚ) *
          eulerNumber (2 * v 0) * eulerNumber (2 * v 1) * eulerNumber (2 * v 2) =
      (eulerNumber (2 * n) - eulerNumber (2 * n + 2)) / 2 := by
  set F := egf fun N => eulerNumber N
  have hE2 : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 := by
    rw [PowerSeries.exp_pow_eq_rescale_exp]; norm_num
  have r0 : F * (PowerSeries.exp ℚ ^ 2 + 1) = 2 * PowerSeries.exp ℚ := by
    have := congrArg (PowerSeries.rescale (2 : ℚ)) (egf_aeval_euler_mul_exp_add_one (1 / 2 : ℚ))
    simp only [map_mul, map_add, map_one, hE2, PowerSeries.rescale_rescale, map_ofNat,
      rescale_egf] at this
    rw [show (1 / 2 : ℚ) * 2 = 1 by norm_num, PowerSeries.rescale_one] at this
    convert this using 2
    simp only [F]; congr 1
  set D := PowerSeries.derivative (R := ℚ)
  have hDE : D (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := PowerSeries.derivative_exp ℚ
  have hDE2 : D (PowerSeries.exp ℚ ^ 2) = 2 * PowerSeries.exp ℚ ^ 2 := by
    rw [pow_two, Derivation.leibniz, hDE, smul_eq_mul]; ring
  have hD2 : D 2 = 0 := derivative_two_eq_zero
  have r1 := congrArg D r0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, hDE, hDE2, D.map_one_eq_zero,
    hD2, add_zero, mul_zero] at r1
  have r2 := congrArg D r1
  simp only [Derivation.leibniz, smul_eq_mul, map_add, hDE, hDE2, D.map_one_eq_zero,
    hD2, add_zero, mul_zero] at r2
  set E := PowerSeries.exp ℚ
  set w := E ^ 2 + 1
  have key : 2 * F ^ 3 = F - D (D F) := by
    have hw : IsUnit w := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [w, E]
    apply (hw.pow 3).mul_left_injective
    simp only
    linear_combination (2 * ((F * w) ^ 2 + 2 * E * (F * w) + 4 * E ^ 2) - w ^ 2 +
      (8 * E ^ 4 - 4 * E ^ 2 * w)) * r0 + (-4 * E ^ 2 * w) * r1 + w ^ 2 * r2
  rw [pow_three, egf_mul, egf_mul, derivative_egf, derivative_egf,
    egf_sub] at key
  have hc := congrArg (PowerSeries.coeff (2 * n)) key
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, coeff_egf, coeff_egf] at hc
  have hf : ((2 * n)! : ℚ) ≠ 0 := by positivity
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  rw [← sum_triple_binomialConv_two_mul_of_odd_eq_zero _ (fun j hj => eulerNumber_eq_zero_of_odd hj)
      n]
  have hc' := congrArg (fun t => ((2 * n)! : ℚ) * t / 2) hc
  simp only [← mul_assoc, mul_comm _ (2 : ℚ)] at hc'
  rw [mul_assoc 2, mul_inv_cancel₀ hf, mul_one] at hc'
  linear_combination hc'

/-- DLMF 24.14.9: for `n ≥ 2`, summing over `j + k + ℓ = n`,
`∑ (2n)!/((2j)!(2k)!(2ℓ)!) E₂ⱼ E₂ₖ E₂ₗ = (E₂ₙ - E₂ₙ₊₂)/2`. -/
@[dlmf 24.14.E9]
theorem sum_antidiagonal_eulerNumber_triple {n : ℕ} (_hn : 2 ≤ n) :
    ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)!) : ℚ) *
          eulerNumber (2 * v 0) * eulerNumber (2 * v 1) * eulerNumber (2 * v 2) =
      (eulerNumber (2 * n) - eulerNumber (2 * n + 2)) / 2 :=
  sum_antidiagonal_eulerNumber_triple'

/-- DLMF 24.14.10: for `n ≥ 4`, summing over positive `j + k + ℓ + m = n`,
`∑ (2n)!/((2j)!(2k)!(2ℓ)!(2m)!) B₂ⱼ B₂ₖ B₂ₗ B₂ₘ = -(2n+3 choose 3) B₂ₙ - (4/3) n²(2n-1) B₂ₙ₋₂`. -/
@[dlmf 24.14.E10]
theorem sum_antidiagonal_bernoulli_quadruple {n : ℕ} (hn : 4 ≤ n) :
    ∑ v ∈ (Finset.Nat.antidiagonalTuple 4 n).filter (fun v => ∀ i, 0 < v i),
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)! * (2 * v 3)!) : ℚ) *
          _root_.bernoulli (2 * v 0) * _root_.bernoulli (2 * v 1) * _root_.bernoulli (2 * v 2) *
            _root_.bernoulli (2 * v 3) =
      -((2 * n + 3).choose 3 : ℚ) * _root_.bernoulli (2 * n) -
        4 / 3 * n ^ 2 * (2 * n - 1) * _root_.bernoulli (2 * n - 2) := by
  set b : ℕ → ℚ := fun m => if m = 1 then 0 else _root_.bernoulli m
  set c : ℕ → ℚ := fun m => if m ≤ 1 then 0 else _root_.bernoulli m
  set f := egf b
  set C := egf c
  set E := PowerSeries.exp ℚ
  set X : PowerSeries ℚ := PowerSeries.X
  have hB : egf (fun m => (_root_.bernoulli m : ℚ)) * (E - 1) = X := by
    have := egf_aeval_bernoulli_mul_exp_sub_one (0 : ℚ)
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_zero,
      PowerSeries.rescale_zero, E, X] using this
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have hf : 2 * f = 2 * egf (fun m => (_root_.bernoulli m : ℚ)) + X := by
    ext m
    rw [map_add, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_egf,
      coeff_egf]
    rcases m with _ | _ | m <;> norm_num [b, X, PowerSeries.coeff_X]
  have hcf : 2 * C = 2 * f - 2 := by
    ext m
    rw [map_sub, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_egf,
      coeff_egf, PowerSeries.coeff_C]
    rcases m with _ | _ | m <;> norm_num [b, c]
  have r0 : 2 * f * (E - 1) = X * (E + 1) := by
    rw [hf, add_mul, mul_assoc, hB]
    ring
  set D := PowerSeries.derivative (R := ℚ)
  have hDE : D E = E := PowerSeries.derivative_exp ℚ
  have hDX : D X = 1 := PowerSeries.derivative_X
  have hD2 : D 2 = 0 := derivative_two_eq_zero
  have r1 := congrArg D r0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, hDE, hDX, D.map_one_eq_zero,
    hD2, add_zero, mul_zero, sub_zero, mul_one] at r1
  have r2 := congrArg D r1
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, hDE, hDX, D.map_one_eq_zero,
    hD2, add_zero, mul_zero, sub_zero, mul_one] at r2
  have r3 := congrArg D r2
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, hDE, hDX, D.map_one_eq_zero,
    hD2, add_zero, mul_zero, sub_zero, mul_one] at r3
  have key4 : (48 * C ^ 4 * (E - 1) * (E - 1) * (E - 1)) * (E - 1) =
      ((-48 * f - 144 * (X * D f) - 72 * (X * (X * D (D f))) -
        8 * (X * (X * (X * D (D (D f))))) - 32 * (X * (X * f)) - 16 * (X * (X * (X * D f))) +
        48 + 72 * X ^ 2 + 3 * X ^ 4) * (E - 1) * (E - 1) * (E - 1)) * (E - 1) := by
    linear_combination
      ((E - 1) * (-9 * E ^ 2 * X ^ 3 + 3 * E ^ 2 * X ^ 2 * (2 * f) + 28 * E ^ 2 * X ^ 2 +
        3 * E ^ 2 * X * (2 * f) ^ 2 - 24 * E ^ 2 * X * (2 * f) + 3 * E ^ 2 * (2 * f) ^ 3 -
        24 * E ^ 2 * (2 * f) ^ 2 + 72 * E ^ 2 * (2 * f) - 72 * E ^ 2 + 6 * E * X ^ 2 * (2 * f) -
        44 * E * X ^ 2 + 72 * E * X - 6 * E * (2 * f) ^ 3 + 48 * E * (2 * f) ^ 2 -
        144 * E * (2 * f) + 144 * E - 3 * X ^ 3 + 3 * X ^ 2 * (2 * f) - 8 * X ^ 2 -
        3 * X * (2 * f) ^ 2 + 24 * X * (2 * f) - 72 * X + 3 * (2 * f) ^ 3 - 24 * (2 * f) ^ 2 +
        72 * (2 * f) - 72)) * r0 +
      (4 * X * (E - 1) * (5 * E ^ 2 * X ^ 2 - 18 * E ^ 2 * X + 18 * E ^ 2 - E * X ^ 2 +
        18 * E * X - 36 * E + 2 * X ^ 2 + 18)) * r1 +
      (-12 * X ^ 2 * (E - 1) ^ 2 * (E * X - 3 * E + 3)) * r2 +
      (4 * X ^ 3 * (E - 1) ^ 3) * r3 +
      (3 * ((2 * C) ^ 3 + (2 * C) ^ 2 * (2 * f - 2) + (2 * C) * (2 * f - 2) ^ 2 +
        (2 * f - 2) ^ 3) * (E - 1) ^ 4) * hcf
  have key := eq_of_mul_exp_sub_one_eq (eq_of_mul_exp_sub_one_eq (eq_of_mul_exp_sub_one_eq
    (eq_of_mul_exp_sub_one_eq key4)))
  rw [show C ^ 4 = C * (C * (C * C)) by ring] at key
  simp only [C, f, D, X, egf_mul, derivative_egf, X_mul_egf] at key
  have hc := congrArg (PowerSeries.coeff (2 * n)) key
  have hC : ∀ k : ℕ, [k.AtLeastTwo] →
      (OfNat.ofNat k : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat k : ℚ) :=
    fun k _ => (map_ofNat PowerSeries.C k).symm
  simp only [hC, neg_mul, map_add, map_sub, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C, PowerSeries.coeff_X_pow, coeff_egf, Algebra.algebraMap_self,
    RingHom.id_apply, show 2 * n ≠ 0 by omega, show 2 * n ≠ 2 by omega,
    show 2 * n ≠ 4 by omega, ite_false, mul_zero, add_zero] at hc
  rw [show 2 * n - 1 - 1 - 1 + 1 + 1 + 1 = 2 * n by omega,
    show 2 * n - 1 - 1 - 1 + 1 = 2 * n - 2 by omega,
    show 2 * n - 1 - 1 + 1 + 1 = 2 * n by omega, show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n - 1 - 1 = 2 * n - 2 by omega] at hc
  have hcodd : ∀ j, Odd j → c j = 0 := by
    intro j hj
    by_cases h1 : j ≤ 1
    · simp [c, h1]
    · simp only [c, h1, ite_false]
      exact bernoulli_eq_zero_of_odd hj (by omega)
  rw [sum_quadruple_binomialConv_two_mul_of_odd_eq_zero c hcodd n] at hc
  have hb2 : b (2 * n) = _root_.bernoulli (2 * n) := by
    simp only [b, show ¬ 2 * n = 1 by omega, ite_false]
  have hb2' : b (2 * n - 2) = _root_.bernoulli (2 * n - 2) := by
    simp only [b, show ¬ 2 * n - 2 = 1 by omega, ite_false]
  rw [hb2, hb2'] at hc
  have hfil : ∑ v ∈ (Finset.Nat.antidiagonalTuple 4 n).filter (fun v => ∀ i, 0 < v i),
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)! * (2 * v 3)!) : ℚ) *
          _root_.bernoulli (2 * v 0) * _root_.bernoulli (2 * v 1) * _root_.bernoulli (2 * v 2) *
            _root_.bernoulli (2 * v 3) =
      ∑ v ∈ Finset.Nat.antidiagonalTuple 4 n,
        ((2 * n)! / ((2 * v 0)! * (2 * v 1)! * (2 * v 2)! * (2 * v 3)!) : ℚ) *
          c (2 * v 0) * c (2 * v 1) * c (2 * v 2) * c (2 * v 3) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · have hc' : ∀ i, c (2 * v i) = _root_.bernoulli (2 * v i) := fun i => by
        simp only [c, show ¬ 2 * v i ≤ 1 by have := h i; omega, ite_false]
      rw [hc', hc', hc', hc']
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hi0 : c (2 * v i) = 0 := by simp [show v i = 0 by omega, c]
      fin_cases i
      all_goals (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi0
                 simp [hi0])
  rw [hfil]
  have hch : ((2 * n + 3).choose 3 : ℚ) = (2 * n + 3) * (2 * n + 2) * (2 * n + 1) / 6 := by
    rw [Nat.cast_choose ℚ (by omega : 3 ≤ 2 * n + 3), show 2 * n + 3 - 3 = 2 * n by omega]
    simp [Nat.factorial_succ]
    field_simp
    ring
  have hf0 : ((2 * n)! : ℚ) ≠ 0 := by positivity
  have hc' := congrArg (fun t => ((2 * n)! : ℚ) * t / 48) hc
  simp only [mul_sub, mul_neg, sub_div, neg_div] at hc'
  simp only [← mul_assoc, mul_comm _ ((2 * n)! : ℚ)⁻¹, inv_mul_cancel₀ hf0, one_mul] at hc'
  push_cast [show 1 ≤ 2 * n by omega, show 2 ≤ 2 * n by omega] at hc'
  rw [hch]
  linear_combination hc'

end DLMF.BernoulliEuler
