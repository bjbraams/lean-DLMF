/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.Characters
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import TauCeti.NumberTheory.DirichletCharacter.LocalFactor
import TauCeti.NumberTheory.DirichletCharacter.OddPrimePower.Quadratic
import TauCeti.NumberTheory.MulChar.Real
public import DLMF.NumberTheory.DirichletCharacters

/-!
# Periodic arithmetic functions (DLMF §27.10)

Periodic arithmetic functions with their finite Fourier expansions, Ramanujan sums and Gauss
sums (§27.10). Dirichlet characters (DLMF §27.8) and the Legendre and Jacobi symbols (§27.9)
live in `DLMF.NumberTheory.DirichletCharacters`.

## Main definitions

DLMF's definitions of §§27.8 and 27.10 (`IsDirichletCharacterFn`, `IsPrimitiveByDivisors`,
`IsInducedModulus`, `IsPeriodicFn`, `ramanujanSum`, `dirichletGaussSum`, `GaussSumSeparable`) are in
the foundational module `DLMF.NumberTheory.Basic.Characters`, with the bridges
`DirichletCharacter.isDirichletCharacterFn`, `principalCharacter_apply` and
`dirichletGaussSum_eq_gaussSum`.
* `divisorConvolutionSum`: the sums `s_k(n)` of DLMF 27.10.6.

## Main results

* `finiteFourier_expansion`: the finite Fourier series DLMF 27.10.2–27.10.3.
* `ramanujanSum_eq_sum_divisors`, `divisorConvolutionSum_fourier`: DLMF 27.10.5 and
  27.10.7–27.10.8.
* `dirichletGaussSum_primitive`, `isPrimitive_of_separable`,
  `dirichletCharacter_fourier`: Gauss sums of primitive characters (DLMF 27.10.11–27.10.12).

## Implementation notes

The exponentials `e^{2πimn/k}` of §27.10 are written `Complex.exp (2πi m n / k)`;
`ramanujanSum k n` is `c_k(n)` (27.10.4) and `dirichletGaussSum χ n` is `G(n, χ)` (27.10.9),
DLMF's sum over `m = 1, …, k`. Mathlib's `gaussSum χ ψ` sums over `ZMod k` with an additive
character `ψ`; `G(n, χ)` is `gaussSum χ (ZMod.stdAddChar.mulShift n)`.
-/

public noncomputable section

open Finset Complex ArithmeticFunction
open scoped ArithmeticFunction.Moebius Real

namespace DLMF.NumberTheory

/-- Group `1 ≤ m ≤ n` by `e = n/(m, n)`: `m = (n/e) r` with `1 ≤ r ≤ e`, `(r, e) = 1`. -/
private lemma sum_Icc_eq_sum_divisors_sum_coprime {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → M) :
    ∑ m ∈ Icc 1 n, F m =
      ∑ e ∈ n.divisors, ∑ r ∈ (Icc 1 e).filter (fun r ↦ r.Coprime e), F (n / e * r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_fiberwise_of_maps_to (g := fun m ↦ n / Nat.gcd m n) (t := n.divisors)
    (s := Icc 1 n) (f := F)]
  · refine sum_congr rfl fun e he ↦ ?_
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc; omega
      · exact h
    have hne : n / e = c := by rw [hc, Nat.mul_div_cancel_left _ he0]
    have hg : ∀ m, n / Nat.gcd m n = e → Nat.gcd m n = c := by
      intro m hm
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m n
      have hg0 := Nat.gcd_pos_of_pos_right m hn
      set g := Nat.gcd m n
      rw [ht, Nat.mul_div_cancel_left _ hg0] at hm
      rw [hm] at ht
      rw [ht, mul_comm] at hc
      exact Nat.eq_of_mul_eq_mul_left he0 hc
    rw [hne]
    symm
    refine sum_nbij' (fun r ↦ c * r) (fun m ↦ m / c) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_filter, mem_Icc] at hr
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · rw [hc, mul_comm e c]; exact Nat.mul_le_mul_left c hr.1.2
      · rw [hc, mul_comm e c, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hr.2, mul_one,
          Nat.mul_div_cancel_left _ hc0]
    · intro m hm
      rw [mem_filter, mem_Icc] at hm
      have hgc := hg m hm.2
      have hcm : c ∣ m := hgc ▸ Nat.gcd_dvd_left m n
      obtain ⟨t, rfl⟩ := hcm
      rw [mem_filter, mem_Icc, Nat.mul_div_cancel_left _ hc0]
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      refine ⟨⟨ht0, ?_⟩, ?_⟩
      · rw [hc, mul_comm e c] at hm
        exact Nat.le_of_mul_le_mul_left hm.1.2 hc0
      · rw [hc, mul_comm e c, Nat.gcd_mul_left] at hgc
        exact Nat.eq_of_mul_eq_mul_left hc0 (hgc.trans (mul_one c).symm)
    · intro r _
      exact Nat.mul_div_cancel_left _ hc0
    · intro m hm
      rw [mem_filter] at hm
      exact Nat.mul_div_cancel' ((hg m hm.2) ▸ Nat.gcd_dvd_left m n)
    · intro r _
      rfl
  · intro m _
    rw [Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hn.ne'⟩

/-- `∑_{m=1}^k e^{2πimn/k} = k` if `k ∣ n` and `0` otherwise. -/
private lemma sum_Icc_expFrac {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ m ∈ Icc 1 k, expFrac m n k = if k ∣ n then (k : ℂ) else 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set w := Complex.exp (2 * π * I * n / k) with hw
  have hterm : ∀ m : ℕ, expFrac m n k = w ^ m := by
    intro m
    rw [expFrac, hw, ← Complex.exp_nat_mul]
    congr 1; ring
  have hwk : w ^ k = 1 := by
    rw [← hterm, expFrac, show (2 * π * I * (k : ℕ) * n / k : ℂ) = (n : ℂ) * (2 * π * I) by
      field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  simp_rw [hterm]
  have hshift : ∑ m ∈ Icc 1 k, w ^ m = w * ∑ j ∈ range k, w ^ j := by
    rw [mul_sum]
    rw [show Icc 1 k = (range k).map ⟨(· + 1), add_left_injective 1⟩ by
      ext m; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega]
    rw [sum_map]
    exact sum_congr rfl fun j _ ↦ by simp [pow_succ']
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have hw1 : w = 1 := by
      rw [hw, show (2 * π * I * ((k * t : ℕ) : ℂ) / k : ℂ) = (t : ℂ) * (2 * π * I) by
        push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I t
    simp [hw1]
  · have hw1 : w ≠ 1 := by
      intro hw1
      apply h
      have hprim := Complex.isPrimitiveRoot_exp k hk.ne'
      rw [← hprim.pow_eq_one_iff_dvd]
      rw [← hw1, hw, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [hshift, geom_sum_eq hw1, hwk, sub_self, zero_div, mul_zero]

/-- `f(n + kq) = f(n)` for `f` periodic mod `k`. -/
private lemma isPeriodicFn_apply_add_mul {α : Type*} {k : ℕ} {f : ℕ → α} (hf : IsPeriodicFn k f)
    {n : ℕ} (hn : 0 < n) (q : ℕ) : f (n + k * q) = f n := by
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, ← add_assoc, hf _ (by omega), ih]

/-- `e^{-2πimj/k} = e^{2πim(k-j)/k}` for `j ≤ k`. -/
private lemma exp_neg_eq_expFrac_sub {k : ℕ} (hk : 0 < k) (m j : ℕ) (hj : j ≤ k) :
    Complex.exp (-(2 * π * I * m * j / k)) = expFrac m (k - j) k := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [expFrac, Nat.cast_sub hj, show (2 * π * I * m * ((k : ℂ) - j) / k) =
    -(2 * π * I * m * j / k) + (m : ℂ) * (2 * π * I) by field_simp; ring, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `e(ma/k) e(mb/k) = e(m(a+b)/k)`. -/
private lemma expFrac_mul_expFrac (m a b k : ℕ) : expFrac m a k * expFrac m b k =
    expFrac m (a + b) k := by
  rw [expFrac, expFrac, expFrac, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `e(mn/k) = e(nm/k)`. -/
private lemma expFrac_comm (m n k : ℕ) : expFrac m n k = expFrac n m k := by
  rw [expFrac, expFrac]; congr 1; ring

/-- DLMF 27.10.2–27.10.3 (proof). -/
private lemma finiteFourierCoeff_expansion {k : ℕ} (hk : 0 < k) {f : ℕ → ℂ}
    (hf : IsPeriodicFn k f) :
    (∀ n : ℕ, 0 < n → f n = ∑ m ∈ Finset.Icc 1 k, finiteFourierCoeff k f m * expFrac m n k) ∧
      IsPeriodicFn k (finiteFourierCoeff k f) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun n hn ↦ ?_, fun m _ ↦ ?_⟩
  · simp only [finiteFourierCoeff]
    have e1 : ∀ m ∈ Icc 1 k, (k : ℂ)⁻¹ * (∑ j ∈ Icc 1 k, f j *
        Complex.exp (-(2 * π * I * m * j / k))) * expFrac m n k =
        (k : ℂ)⁻¹ * ∑ j ∈ Icc 1 k, f j * expFrac m (n + (k - j)) k := by
      intro m _
      rw [mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      rw [exp_neg_eq_expFrac_sub hk m j (mem_Icc.mp hj).2, mul_assoc,
          mul_comm (expFrac _ (k - j) _),
        expFrac_mul_expFrac]
    rw [sum_congr rfl e1, ← mul_sum, sum_comm]
    simp_rw [← mul_sum]
    have e2 : ∀ j ∈ Icc 1 k, f j * ∑ m ∈ Icc 1 k, expFrac m (n + (k - j)) k =
        f j * if k ∣ n + (k - j) then (k : ℂ) else 0 := by
      intro j _
      rw [sum_Icc_expFrac hk]
    rw [sum_congr rfl e2]
    set j₀ := (n - 1) % k + 1 with hj₀
    obtain ⟨q, hq⟩ : ∃ q, n = j₀ + k * q :=
      ⟨(n - 1) / k, by have := Nat.div_add_mod (n - 1) k; rw [hj₀]; omega⟩
    have hj₀k : j₀ ∈ Icc 1 k := by
      rw [mem_Icc, hj₀]; exact ⟨by omega, Nat.mod_lt _ hk⟩
    have hdiv : ∀ j ∈ Icc 1 k, (k ∣ n + (k - j) ↔ j = j₀) := by
      intro j hj
      rw [mem_Icc] at hj hj₀k
      constructor
      · rintro ⟨t, ht⟩
        rcases Nat.lt_or_ge t (q + 1) with h | h
        · have : k * t ≤ k * q := Nat.mul_le_mul_left k (by omega)
          omega
        · rcases h.lt_or_eq with h' | h'
          · have : k * (q + 2) ≤ k * t := Nat.mul_le_mul_left k (by omega)
            have e : k * (q + 2) = k * q + 2 * k := by ring
            omega
          · rw [← h', mul_add, mul_one] at ht
            omega
      · rintro rfl
        exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
    rw [sum_eq_single_of_mem j₀ hj₀k]
    · rw [ite_eq_left ((hdiv j₀ hj₀k).mpr rfl), hq, isPeriodicFn_apply_add_mul hf (by omega) q]
      field_simp
    · intro j hj hne
      rw [ite_eq_right (fun h ↦ hne ((hdiv j hj).mp h)), mul_zero]
  · simp only [finiteFourierCoeff]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk := (mem_Icc.mp hj).2
    rw [exp_neg_eq_expFrac_sub hk _ j hjk, exp_neg_eq_expFrac_sub hk _ j hjk]
    congr 1
    rw [expFrac_comm, ← expFrac_mul_expFrac, expFrac_comm _ m]
    have : expFrac (k - j) k k = 1 := by
      rw [expFrac, show (2 * π * I * ((k - j : ℕ) : ℂ) * k / k) = ((k - j : ℕ) : ℂ) * (2 * π * I) by
        field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    rw [this, mul_one]

/-- DLMF 27.10.2–27.10.3: a function periodic mod `k ≥ 1` is the finite Fourier series
`f(n) = ∑_{m=1}^k g(m) e^{2πimn/k}` with the coefficients 27.10.3, which are periodic mod `k`. -/
@[dlmf 27.10.E2, dlmf 27.10.E3]
theorem finiteFourier_expansion {k : ℕ} (hk : 0 < k) {f : ℕ → ℂ} (hf : IsPeriodicFn k f) :
    (∀ n : ℕ, 0 < n → f n = ∑ m ∈ Finset.Icc 1 k, finiteFourierCoeff k f m * expFrac m n k) ∧
      IsPeriodicFn k (finiteFourierCoeff k f) := by
  exact finiteFourierCoeff_expansion hk hf

/-- `c_k(n)` as a power sum over primitive roots (proof). -/
private lemma ramanujanSum_eq_sum_primitiveRoots_pow {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ramanujanSum k n = ∑ ζ ∈ primitiveRoots k ℂ, ζ ^ n := by
  have : NeZero k := ⟨hk.ne'⟩
  set ζ := Complex.exp (2 * π * I / k) with hζ
  have hprim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hpow : ∀ m : ℕ, ζ ^ m = Complex.exp (2 * π * I * m / k) := by
    intro m
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1; ring
  have hlt : ∀ m ∈ (Icc 1 k).filter (fun m ↦ m.Coprime k), 1 < k → m < k := by
    intro m hm hk1
    rw [mem_filter, mem_Icc] at hm
    rcases hm.1.2.lt_or_eq with h | h
    · exact h
    · rw [h, Nat.coprime_self] at hm; omega
  rw [ramanujanSum]
  refine sum_bij (fun m _ ↦ ζ ^ m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_filter] at hm
    rw [mem_primitiveRoots hk]
    exact (hprim.pow_iff_coprime hk m).mpr hm.2
  · intro m₁ hm₁ m₂ hm₂ h
    rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · exact hprim.pow_inj (hlt m₁ hm₁ hk1) (hlt m₂ hm₂ hk1) h
    · rw [mem_filter, mem_Icc] at hm₁ hm₂; omega
  · intro η hη
    rw [mem_primitiveRoots hk] at hη
    obtain ⟨i, hik, hi⟩ := hprim.eq_pow_of_pow_eq_one hη.pow_eq_one
    have hcop : i.Coprime k := (hprim.pow_iff_coprime hk i).mp (hi ▸ hη)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hk1 : k = 1 := by rwa [Nat.coprime_zero_left] at hcop
      refine ⟨1, ?_, ?_⟩
      · rw [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left k⟩
      · rw [← hi, pow_zero, pow_one]
        have := hprim.pow_eq_one
        rwa [hk1, pow_one] at this
    · exact ⟨i, by rw [mem_filter, mem_Icc]; exact ⟨⟨hi0, hik.le⟩, hcop⟩, hi⟩
  · intro m _
    rw [expFrac, ← pow_mul, hpow]
    congr 1
    push_cast; ring

/-- DLMF 27.10.5 (proof, by Möbius inversion). -/
private lemma ramanujanSum_eq_sum_divisors_gcd {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ramanujanSum k n = ∑ d ∈ (n.gcd k).divisors, (d : ℂ) * μ (k / d) := by
  have hS : ∀ K > 0, ∑ d ∈ K.divisors, ramanujanSum d n =
      (fun K ↦ if K ∣ n then (K : ℂ) else 0) K := by
    intro K hK
    simp only
    rw [← sum_Icc_expFrac hK n, sum_Icc_eq_sum_divisors_sum_coprime K]
    refine sum_congr rfl fun e he ↦ ?_
    rw [ramanujanSum]
    refine sum_congr rfl fun r _ ↦ ?_
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors he
    have hc0 : (c : ℂ) ≠ 0 := by
      have : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
      exact_mod_cast this
    have he0' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
    rw [hc, Nat.mul_div_cancel_left _ he0, expFrac, expFrac]
    congr 1
    push_cast
    field_simp
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).mp hS k hk
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b ↦ (μ a : ℂ) *
    (if b ∣ n then (b : ℂ) else 0))]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  have hfil : k.divisors.filter (fun d ↦ d ∣ n) = (n.gcd k).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, (Nat.gcd_pos_of_pos_right n hk).ne'⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hk.ne'⟩, h1⟩
  rw [hfil]
  exact sum_congr rfl fun d _ ↦ mul_comm _ _

/-- §27.10 after 27.10.4: `c_k(n)` is the sum of the `n`th powers of the primitive `k`th roots
of unity. -/
@[dlmf 27.10.E4]
theorem ramanujanSum_eq_sum_primitiveRoots {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ramanujanSum k n = ∑ ζ ∈ primitiveRoots k ℂ, ζ ^ n := by
  exact ramanujanSum_eq_sum_primitiveRoots_pow hk n

/-- DLMF 27.10.5: `c_k(n) = ∑_{d∣(n,k)} d μ(k/d)`. -/
@[dlmf 27.10.E5]
theorem ramanujanSum_eq_sum_divisors {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ramanujanSum k n = ∑ d ∈ (n.gcd k).divisors, (d : ℂ) * μ (k / d) := by
  exact ramanujanSum_eq_sum_divisors_gcd hk n

/-- DLMF 27.10.6: `s_k(n) = ∑_{d∣(n,k)} f(d) g(k/d)`. -/
@[expose,
  dlmf 27.10.E6]
def divisorConvolutionSum (f g : ℕ → ℂ) (k n : ℕ) : ℂ :=
  ∑ d ∈ (n.gcd k).divisors, f d * g (k / d)

/-- §27.10 after 27.10.6: `s_k(n)` is periodic in `n` mod `k`. -/
@[dlmf 27.10.E6]
theorem isPeriodicFn_divisorConvolutionSum (f g : ℕ → ℂ) (k : ℕ) :
    IsPeriodicFn k (divisorConvolutionSum f g k) := by
  intro n _
  simp only [divisorConvolutionSum, Nat.gcd_add_self_left]

/-- DLMF 27.10.7–27.10.8: `s_k(n) = ∑_{m=1}^k a_k(m) e^{2πimn/k}` with
`a_k(m) = ∑_{d∣(m,k)} g(d) f(k/d) d/k`. -/
@[dlmf 27.10.E7, dlmf 27.10.E8]
theorem divisorConvolutionSum_fourier (f g : ℕ → ℂ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    divisorConvolutionSum f g k n = ∑ m ∈ Finset.Icc 1 k,
      (∑ d ∈ (m.gcd k).divisors, g d * f (k / d) * d / k) * expFrac m n k := by
  -- swap the order of summation
  have hswap : ∑ m ∈ Finset.Icc 1 k, (∑ d ∈ (m.gcd k).divisors, g d * f (k / d) * d / k) *
      expFrac m n k = ∑ d ∈ k.divisors, ∑ m ∈ (Icc 1 k).filter (d ∣ ·),
        g d * f (k / d) * d / k * expFrac m n k := by
    simp_rw [sum_mul]
    refine sum_comm' fun m d ↦ ?_
    simp only [mem_Icc, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hm, ⟨hdm, hdk⟩, _⟩; exact ⟨⟨hm, hdm⟩, hdk, hk.ne'⟩
    · rintro ⟨⟨hm, hdm⟩, hdk, _⟩
      exact ⟨hm, ⟨hdm, hdk⟩, Nat.gcd_ne_zero_right hk.ne'⟩
  rw [hswap]
  -- inner sums
  have hinner : ∀ d ∈ k.divisors, ∑ m ∈ (Icc 1 k).filter (d ∣ ·),
      g d * f (k / d) * d / k * expFrac m n k =
        if (k / d) ∣ n then g d * f (k / d) else 0 := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨e, he⟩ := hdk
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at he; omega)
    have hke : k / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    rw [← mul_sum, hke]
    have hre : ∑ m ∈ (Icc 1 k).filter (d ∣ ·), expFrac m n k = ∑ j ∈ Icc 1 e, expFrac j n e := by
      refine sum_nbij' (fun m ↦ m / d) (fun j ↦ d * j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        obtain ⟨⟨h1, h2⟩, t, rfl⟩ := hm
        rw [Nat.mul_div_cancel_left _ hd0]
        refine ⟨by rcases Nat.eq_zero_or_pos t with h | h <;> [simp [h] at h1; exact h], ?_⟩
        rw [he] at h2; exact Nat.le_of_mul_le_mul_left h2 hd0
      · intro j hj
        simp only [mem_filter, mem_Icc] at hj ⊢
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d j⟩
        rw [he]; exact Nat.mul_le_mul_left d hj.2
      · intro m hm
        simp only [mem_filter] at hm
        exact Nat.mul_div_cancel' hm.2
      · intro j _; exact Nat.mul_div_cancel_left _ hd0
      · intro m hm
        simp only [mem_filter] at hm
        obtain ⟨t, rfl⟩ := hm.2
        rw [Nat.mul_div_cancel_left _ hd0, expFrac, expFrac, he]
        congr 1
        have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
        push_cast
        field_simp
    rw [hre, sum_Icc_expFrac he0]
    have hk' : (k : ℂ) = d * e := by rw [he]; push_cast; ring
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
    split_ifs
    · rw [hk']; field_simp
    · simp
  rw [sum_congr rfl hinner, ← sum_filter, divisorConvolutionSum]
  -- reindex `d ↦ k / d`
  refine sum_nbij' (fun e ↦ k / e) (fun d ↦ k / d) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff] at he
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd he.1.2, hk.ne'⟩, ?_⟩
    rw [Nat.div_div_self he.1.2 hk.ne']; exact he.1.1
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨⟨hd.2, Nat.div_dvd_of_dvd hd.1.1⟩, Nat.gcd_ne_zero_right hk.ne'⟩
  · intro e he
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff] at he
    exact Nat.div_div_self he.1.2 hk.ne'
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hk.ne'
  · intro e he
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff] at he
    rw [Nat.div_div_self he.1.2 hk.ne', mul_comm]

/-- Separability of Gauss sums (proof). -/
private lemma gaussSumSeparable_of_coprime_and_iff {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    (∀ n : ℕ, n.Coprime k → GaussSumSeparable χ n) ∧
      ((∀ n, GaussSumSeparable χ n) ↔ ∀ n : ℕ, n.gcd k ≠ 1 → dirichletGaussSum χ n = 0) := by
  have h1 : ∀ n : ℕ, n.Coprime k → GaussSumSeparable χ n := by
    intro n hn
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n k).mpr hn
    rw [GaussSumSeparable, dirichletGaussSum_eq_gaussSum, dirichletGaussSum_eq_gaussSum,
      Nat.cast_one, AddChar.mulShift_one, ← hu, gaussSum_mulShift_eq]
    congr 1
    exact (MulChar.star_apply' χ _).symm
  have h0 : ∀ n : ℕ, n.gcd k ≠ 1 → χ n = 0 := fun n hn ↦
    MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
  refine ⟨h1, fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · rw [h n, h0 n hn, _root_.map_zero, zero_mul]
  · by_cases hn : n.Coprime k
    · exact h1 n hn
    · rw [GaussSumSeparable, h n hn, h0 n hn, _root_.map_zero, zero_mul]

/-- §27.10 after 27.10.10: `G(n, χ)` is separable for `(n, k) = 1`, and it is separable for
every `n` iff `G(n, χ) = 0` whenever `(n, k) > 1`. -/
@[dlmf 27.10.E10]
theorem gaussSumSeparable_iff {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    (∀ n : ℕ, n.Coprime k → GaussSumSeparable χ n) ∧
      ((∀ n, GaussSumSeparable χ n) ↔ ∀ n : ℕ, n.gcd k ≠ 1 → dirichletGaussSum χ n = 0) := by
  exact gaussSumSeparable_of_coprime_and_iff χ

/-- For primitive `χ`, `G(n, χ) = χ̄(n) G(1, χ)` in Mathlib's normalization. -/
private lemma gaussSum_stdAddChar_mulShift_eq_conj_mul {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k}
    (hχ : χ.IsPrimitive) (a : ZMod k) :
    gaussSum χ ((ZMod.stdAddChar (N := k)).mulShift a) =
      starRingEnd ℂ (χ a) * gaussSum χ (ZMod.stdAddChar (N := k)) := by
  rw [gaussSum_mulShift_of_isPrimitive _ hχ a, ← MulChar.star_apply', Complex.star_def]

/-- `|G(1, χ)|² = k` for a primitive character `χ` mod `k`. -/
private lemma gaussSum_stdAddChar_mul_conj_of_isPrimitive {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k}
    (hχ : χ.IsPrimitive) :
    gaussSum χ (ZMod.stdAddChar (N := k)) * starRingEnd ℂ (gaussSum χ (ZMod.stdAddChar (N := k)))
      = k := by
  set ψ := ZMod.stdAddChar (N := k)
  set G := gaussSum χ ψ
  have hR : 0 < ringChar (ZMod k) := by
    rw [ZMod.ringChar_zmod_n]; exact Nat.pos_of_ne_zero (NeZero.ne k)
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar k
  set U : ℂ := ∑ a : ZMod k, χ a * starRingEnd ℂ (χ a)
  have hU : U ≠ 0 := by
    have hUr : U = ((∑ a : ZMod k, Complex.normSq (χ a) : ℝ) : ℂ) := by
      simp only [U, Complex.mul_conj, Complex.ofReal_sum]
    rw [hUr, Complex.ofReal_ne_zero]
    refine ne_of_gt (lt_of_lt_of_le ?_ (single_le_sum (f := fun a ↦ Complex.normSq (χ a))
      (fun a _ ↦ Complex.normSq_nonneg _) (mem_univ 1)))
    simp
  have hA : ∑ a : ZMod k, gaussSum χ (ψ.mulShift a) * starRingEnd ℂ (gaussSum χ (ψ.mulShift a))
      = U * (G * starRingEnd ℂ G) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [gaussSum_stdAddChar_mulShift_eq_conj_mul hχ a, map_mul, Complex.conj_conj]
    ring
  have hB : ∑ a : ZMod k, gaussSum χ (ψ.mulShift a) * starRingEnd ℂ (gaussSum χ (ψ.mulShift a))
      = k * U := by
    simp only [gaussSum, AddChar.mulShift_apply, map_sum, map_mul, AddChar.starComp_apply hR,
      AddChar.inv_apply, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [U, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    have : ∀ y : ZMod k, ∑ a : ZMod k, χ y * ψ (a * y) * (starRingEnd ℂ (χ x) * ψ (-(a * x))) =
        χ y * starRingEnd ℂ (χ x) * (if y - x = 0 then (k : ℂ) else 0) := by
      intro y
      have h := AddChar.sum_mulShift (y - x) hψ
      rw [ZMod.card] at h
      have h' : ∑ a : ZMod k, ψ (a * (y - x)) = if y - x = 0 then (k : ℂ) else 0 := by
        rw [h]; split_ifs <;> simp
      rw [← h', mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [this, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have h := hA.symm.trans hB
  rw [mul_comm (k : ℂ)] at h
  exact mul_left_cancel₀ hU h

/-- DLMF 27.10.11: for a primitive character `χ (mod k)`, `G(n, χ)` is separable for every
`n` and `|G(1, χ)|² = k`. -/
@[dlmf 27.10.E11]
theorem dirichletGaussSum_primitive {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hχ : χ.IsPrimitive) :
    (∀ n, GaussSumSeparable χ n) ∧ ‖dirichletGaussSum χ 1‖ ^ 2 = k := by
  have h1 : dirichletGaussSum χ 1 = gaussSum χ (ZMod.stdAddChar (N := k)) := by
    rw [dirichletGaussSum_eq_gaussSum, Nat.cast_one, AddChar.mulShift_one]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [GaussSumSeparable, dirichletGaussSum_eq_gaussSum,
        gaussSum_stdAddChar_mulShift_eq_conj_mul hχ, h1]
  · have h := gaussSum_stdAddChar_mul_conj_of_isPrimitive hχ
    rw [← h1, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h

/-- A character sum over `ZMod N` is a sum over the units. -/
private lemma sum_dirichletCharacter_mul_eq_sum_units {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (e : ZMod N → ℂ) :
    ∑ a : ZMod N, χ a * e a = ∑ u : (ZMod N)ˣ, χ u * e u := by
  classical
  have : ∑ u : (ZMod N)ˣ, χ u * e u =
      ∑ a ∈ (univ : Finset (ZMod N)ˣ).map ⟨Units.val, Units.val_injective⟩, χ a * e a := by
    rw [sum_map]; rfl
  rw [this]
  refine (sum_subset (subset_univ _) fun a _ ha ↦ ?_).symm
  have : ¬IsUnit a := by
    rintro ⟨u, rfl⟩
    exact ha (mem_map_of_mem _ (mem_univ u))
  rw [MulChar.map_nonunit _ this, zero_mul]

/-- `ψ_k(q a) = ψ_d(a mod d)` when `k = d q`. -/
private lemma stdAddChar_natCast_mul_eq_castHom {k d q : ℕ} [NeZero k] [NeZero d]
    (hkq : k = d * q) (hd : d ∣ k)
    (a : ZMod k) :
    ZMod.stdAddChar (N := k) ((q : ZMod k) * a) =
      ZMod.stdAddChar (N := d) (ZMod.castHom hd (ZMod d) a) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ZMod k) = a := ⟨a.val, by simp⟩
  have hq : (q : ZMod k) * (j : ZMod k) = ((q * j : ℤ) : ZMod k) := by
    push_cast; ring
  rw [hq, ZMod.stdAddChar_coe, map_intCast, ZMod.stdAddChar_coe]
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := right_ne_zero_of_mul (hkq ▸ NeZero.ne k)
    exact_mod_cast this
  have hk : (k : ℂ) = d * q := by exact_mod_cast hkq
  congr 1
  rw [hk]
  push_cast
  field_simp

/-- Sums over the units through a surjective hom: `∑_u g(f u) = #ker · ∑_v g v`. -/
private lemma sum_comp_surjective_monoidHom {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H]
    [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) (g : H → ℂ) :
    ∑ u, g (f u) = (#{u | f u = 1} : ℂ) * ∑ v, g v := by
  classical
  rw [Finset.sum_comp, mul_sum]
  have him : (univ : Finset G).image f = univ := by
    ext v; simp only [mem_image, mem_univ, true_and, iff_true]; exact hf v
  rw [him]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [nsmul_eq_mul]
  congr 2
  exact MonoidHom.card_fiber_eq_of_mem_range f (hf v) (hf 1)

/-- For `k = d q` with `d` the conductor, `G(q, χ) = #ker · G(1, χ*)`. -/
private lemma gaussSum_mulShift_eq_card_ker_mul_primitiveCharacter {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k)
    [NeZero χ.conductor] {q : ℕ} (hkq : k = χ.conductor * q) :
    gaussSum χ ((ZMod.stdAddChar (N := k)).mulShift (q : ZMod k)) =
      (#{u | ZMod.unitsMap χ.conductor_dvd_level u = 1} : ℂ) *
        gaussSum χ.primitiveCharacter (ZMod.stdAddChar (N := χ.conductor)) := by
  classical
  set hd := χ.conductor_dvd_level
  rw [gaussSum, gaussSum, sum_dirichletCharacter_mul_eq_sum_units,
      sum_dirichletCharacter_mul_eq_sum_units]
  have hterm : ∀ u : (ZMod k)ˣ, χ u * ((ZMod.stdAddChar (N := k)).mulShift (q : ZMod k)) u =
      (fun v : (ZMod χ.conductor)ˣ ↦ χ.primitiveCharacter v *
        ZMod.stdAddChar (N := χ.conductor) v) (ZMod.unitsMap hd u) := by
    intro u
    simp only [AddChar.mulShift_apply]
    rw [stdAddChar_natCast_mul_eq_castHom hkq hd]
    congr 1
    · conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
      rw [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        MulChar.coe_toUnitHom]
  rw [sum_congr rfl fun u _ ↦ hterm u]
  convert sum_comp_surjective_monoidHom _ (ZMod.unitsMap_surjective hd) _ using 1
  rfl

/-- §27.10 after 27.10.11 (proof). -/
private lemma isPrimitive_of_gaussSumSeparable {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (h : ∀ n, GaussSumSeparable χ n) : χ.IsPrimitive := by
  classical
  by_contra hnp
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨q, hkq⟩ := χ.conductor_dvd_level
  have hq1 : q ≠ 1 := by
    rintro rfl
    exact hnp (by rw [DirichletCharacter.isPrimitive_def]; omega)
  have hqk : q ∣ k := ⟨χ.conductor, by rw [mul_comm]; exact hkq⟩
  have hχq : χ q = 0 := by
    refine MulChar.map_nonunit _ ?_
    rw [ZMod.isUnit_iff_coprime, Nat.Coprime, Nat.gcd_eq_left hqk]
    exact hq1
  have h0 : dirichletGaussSum χ q = 0 := by
    rw [h q, hχq, _root_.map_zero, zero_mul]
  rw [dirichletGaussSum_eq_gaussSum,
      gaussSum_mulShift_eq_card_ker_mul_primitiveCharacter χ hkq] at h0
  have hc : (#{u | ZMod.unitsMap χ.conductor_dvd_level u = 1} : ℂ) ≠ 0 := by
    have : 0 < #{u | ZMod.unitsMap χ.conductor_dvd_level u = 1} :=
      card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast this.ne'
  have hG := gaussSum_stdAddChar_mul_conj_of_isPrimitive χ.primitiveCharacter_isPrimitive
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hc h1
  · rw [h1, zero_mul] at hG
    exact (NeZero.ne χ.conductor) (by exact_mod_cast hG.symm)

/-- §27.10 after 27.10.11: conversely, if `G(n, χ)` is separable for every `n`, then `χ` is
primitive. -/
@[dlmf 27.10]
theorem isPrimitive_of_separable {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (h : ∀ n, GaussSumSeparable χ n) : χ.IsPrimitive :=
  isPrimitive_of_gaussSumSeparable h

/-- DLMF 27.10.12: a primitive character has the finite Fourier expansion
`χ(n) = (G(1, χ)/k) ∑_{m=1}^k χ̄(m) e^{-2πimn/k}`. -/
@[dlmf 27.10.E12]
theorem dirichletCharacter_fourier {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ n = dirichletGaussSum χ 1 / k *
      ∑ m ∈ Finset.Icc 1 k, starRingEnd ℂ (χ m) * Complex.exp (-(2 * π * I * m * n / k)) := by
  have h1 : dirichletGaussSum χ 1 = gaussSum χ (ZMod.stdAddChar (N := k)) := by
    rw [dirichletGaussSum_eq_gaussSum, Nat.cast_one, AddChar.mulShift_one]
  have hsep : dirichletGaussSum χ n = starRingEnd ℂ (χ n) * dirichletGaussSum χ 1 := by
    rw [dirichletGaussSum_eq_gaussSum, gaussSum_stdAddChar_mulShift_eq_conj_mul hχ, h1]
  have hs : ∑ m ∈ Finset.Icc 1 k, starRingEnd ℂ (χ m) * Complex.exp (-(2 * π * I * m * n / k)) =
      starRingEnd ℂ (dirichletGaussSum χ n) := by
    rw [dirichletGaussSum, map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, expFrac, ← Complex.exp_conj]
    congr 2
    simp [map_div₀, Complex.conj_ofReal, map_ofNat]
    ring
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hG := gaussSum_stdAddChar_mul_conj_of_isPrimitive hχ
  rw [hs, hsep, map_mul, Complex.conj_conj, h1]
  field_simp
  linear_combination (-χ n) * hG

end DLMF.NumberTheory
