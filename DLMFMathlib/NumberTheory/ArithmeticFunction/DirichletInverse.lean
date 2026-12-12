/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Multiplicativity of Dirichlet inverses

`mul_apply_prime_pow` evaluates a Dirichlet product at a power of a prime.
`multiplicativeOfPrimePow` extends the values on positive powers of primes by multiplicativity.
Over a commutative semiring, `IsMultiplicative.of_mul_eq_one` shows that a Dirichlet inverse
of a multiplicative function is multiplicative whenever the inverse exists.
-/

public noncomputable section

open Finset

namespace ArithmeticFunction

/-- Dirichlet convolution at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    (f * g) (p ^ e) = ∑ i ∈ range (e + 1), f (p ^ i) * g (p ^ (e - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

/-- The multiplicative function with prescribed values `h(p^e)` at positive powers of primes. -/
@[expose]
def multiplicativeOfPrimePow {R : Type*} [CommMonoidWithZero R] (h : ℕ → R) :
    ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else ∏ p ∈ n.primeFactors, h (p ^ n.factorization p), by simp⟩

/-- The extension is zero at zero and takes the product of prime-power values elsewhere. -/
theorem multiplicativeOfPrimePow_def {R : Type*} [CommMonoidWithZero R] (h : ℕ → R) (n : ℕ) :
    multiplicativeOfPrimePow h n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, h (p ^ n.factorization p) := rfl

/-- Value of `multiplicativeOfPrimePow` at `n ≠ 0`. -/
lemma multiplicativeOfPrimePow_apply {R : Type*} [CommMonoidWithZero R] (h : ℕ → R) {n : ℕ}
    (hn : n ≠ 0) : multiplicativeOfPrimePow h n = ∏ p ∈ n.primeFactors,
        h (p ^ n.factorization p) := by
  simp [multiplicativeOfPrimePow, hn]

/-- `multiplicativeOfPrimePow h` is multiplicative. -/
lemma isMultiplicative_multiplicativeOfPrimePow {R : Type*}
    [CommMonoidWithZero R] (h : ℕ → R) :
    (multiplicativeOfPrimePow h).IsMultiplicative := by
  refine ⟨by simp [multiplicativeOfPrimePow_apply], fun {m n} hmn ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [multiplicativeOfPrimePow_apply h (mul_ne_zero hm hn), multiplicativeOfPrimePow_apply h hm,
    multiplicativeOfPrimePow_apply h hn, Nat.Coprime.primeFactors_mul hmn,
    prod_union hmn.disjoint_primeFactors, Nat.factorization_mul hm hn]
  congr 1
  · refine prod_congr rfl fun p hp ↦ ?_
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpn ↦
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        ((hmn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).eq_one_of_dvd hpn)
    rw [Finsupp.add_apply, h0, add_zero]
  · refine prod_congr rfl fun p hp ↦ ?_
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpm ↦
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        ((hmn.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).eq_one_of_dvd hpm)
    rw [Finsupp.add_apply, h0, zero_add]

/-- The Dirichlet inverse of a multiplicative function is multiplicative. -/
lemma IsMultiplicative.of_mul_eq_one {R : Type*} [CommSemiring R]
    {f h : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hh : f * h = 1) : h.IsMultiplicative := by
  set g := multiplicativeOfPrimePow (fun n ↦ h n) with hgdef
  have hg : g.IsMultiplicative := isMultiplicative_multiplicativeOfPrimePow _
  have hgpp : ∀ p e, p.Prime → g (p ^ e) = h (p ^ e) := by
    intro p e hp
    rcases e with _ | e
    · rw [pow_zero, hg.map_one]
      have := congrArg (fun F : ArithmeticFunction R ↦ F 1) hh
      simp only [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, sum_singleton, one_one,
        hf.map_one, one_mul] at this
      exact this.symm
    rw [hgdef, multiplicativeOfPrimePow_apply _ (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, prod_singleton,
      Nat.factorization_pow_self hp]
  have hfg : f * g = 1 := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hf.mul hg) _
      isMultiplicative_one).mpr fun p e hp ↦ ?_
    rw [← hh, mul_apply_prime_pow _ _ hp, mul_apply_prime_pow _ _ hp]
    exact sum_congr rfl fun i _ ↦ by rw [hgpp p _ hp]
  have : h = g := left_inv_eq_right_inv ((mul_comm h f).trans hh) hfg
  exact this.symm ▸ hg

end ArithmeticFunction
