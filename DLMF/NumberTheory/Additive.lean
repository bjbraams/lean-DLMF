/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.GeneratingFunctions
import DLMF.NumberTheory.ThetaSquareLambert
import DLMF.NumberTheory.ThetaFourthPowerLambert
import DLMFMathlib.Analysis.Complex.ScalarSeries
import DLMFMathlib.RingTheory.PowerSeriesEvaluation
import Mathlib.NumberTheory.SumFourSquares

/-!
# Functions of additive number theory (DLMF §27.13)

Goldbach-type theorems (DLMF §27.13(ii)), Waring's problem (§27.13(iii)) and representations
of integers as sums of squares (§27.13(iv)).

## Main definitions

* `GoldbachConjecture`: Goldbach's conjecture, as a proposition.
* `IsWaringNumber`: `m` is admissible for the `k`th-power Waring problem (DLMF 27.13.1).
* `waringSmallG`, `waringBigG`: Waring's `g(k)` and `G(k)`.
* `HardyLittlewoodWaringConjecture`: the Hardy–Littlewood conjectures on `G(k)`, as a
  proposition.

## Main results

* `vinogradov_three_primes`, `chen_even`: the theorems of Vinogradov and Chen.
* `isWaringNumber_two_four`, `waringSmallG_two`: Lagrange's four-square theorem and `g(2) = 4`.
* `waring_hilbert`: Hilbert's theorem that `g(k)` exists.
* `waringSmallG_ge`, `waringSmallG_eq_of_le`, `waringSmallG_eq_of_rem`,
  `waring_rem_condition_eventually`: the lower bound DLMF 27.13.2 and the cases of equality.
* `waringSmallG_values`, `waringBigG_values`, `waringBigG_bounds`, `waringBigG_le_waringSmallG`,
  `waringBigG_lt`: known values and bounds for `g(k)` and `G(k)`.
* `waringBigG_two`, `isWaringNumber_four_fiftyThree`, `sixteen_le_waringBigG_four`: `G(2) = 4`,
  Liouville's bound `g(4) ≤ 53` and the lower bound `G(4) ≥ 16`.
* `jacobiThetaSeries_sq`, `jacobiThetaSeries_pow`, `jacobiThetaSeries_sq_divisors`: the
  generating functions DLMF 27.13.5, Mordell's formula and DLMF 27.13.6.
* `sumSquaresCount_two`, `sumSquaresCount_four`: Jacobi's formulas for `r₂(n)` (DLMF 27.13.7)
  and `r₄(n)`.

## Implementation notes

Waring's `g(k)` and `G(k)` are defined as infima of the admissible numbers of `k`th powers;
`sInf ∅ = 0` is only a junk value, and Hilbert's theorem shows that the sets are nonempty.
`sumSquaresCount k n` (DLMF 27.13.3) counts the `(x₁, …, x_k) ∈ ℤ^k` with
`x₁² + ⋯ + x_k² = n`. It and DLMF's `ϑ(x)` (`jacobiThetaSeries`, DLMF 27.13.4, also the project's
`θ₃(0, q)`) are defined in `DLMF.NumberTheory.Basic.GeneratingFunctions`, together with the
bridge `jacobiTheta_eq_jacobiThetaSeries` to Mathlib's `jacobiTheta`.

Goldbach's conjecture and the Hardy–Littlewood conjectures on `G(k)` are open: they are named
as propositions and not asserted. Lagrange's four-square theorem is Mathlib's
`Nat.sum_four_squares`.
-/

public noncomputable section

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega Real

namespace DLMF.NumberTheory

/-! ### §27.13(ii) Goldbach conjecture -/

/-- §27.13(ii): Goldbach's conjecture, every even integer `n > 4` is the sum of two odd primes
(an open problem; stated as a proposition only). -/
@[expose,
  dlmf 27.13.ii]
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ n = p + q

/-- §27.13(ii) (Vinogradov): every sufficiently large odd integer is the sum of three odd
primes. -/
@[dlmf 27.13.ii]
theorem vinogradov_three_primes :
    ∀ᶠ n : ℕ in atTop, Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  sorry

/-- §27.13(ii) (Chen): every sufficiently large even integer is the sum of a prime and a number
with at most two prime factors. -/
@[dlmf 27.13.ii]
theorem chen_even :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ Ω m ≤ 2 ∧ n = p + m := by
  sorry

/-! ### §27.13(iii) Waring's problem -/

/-- DLMF 27.13.1: every `n ≥ 1` is a sum `x₁^k + ⋯ + x_m^k` of `m` `k`th powers of
nonnegative integers. -/
@[expose,
  dlmf 27.13.E1]
def IsWaringNumber (k m : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ x : Fin m → ℕ, n = ∑ i, x i ^ k

/-- §27.13(iii): `g(k)`, the smallest `m` for which 27.13.1 is solvable for all `n ≥ 1`. -/
@[expose,
  dlmf 27.13.E1]
def waringSmallG (k : ℕ) : ℕ := sInf {m | IsWaringNumber k m}

/-- §27.13(iii): `G(k)`, the smallest `m` for which 27.13.1 is solvable for all sufficiently
large `n`. -/
@[expose,
  dlmf 27.13.E1]
def waringBigG (k : ℕ) : ℕ :=
  sInf {m | ∀ᶠ n : ℕ in atTop, ∃ x : Fin m → ℕ, n = ∑ i, x i ^ k}

/-- §27.13(iii) (Lagrange): every positive integer is a sum of four squares; Mathlib's
`Nat.sum_four_squares`. -/
@[dlmf 27.13.iii]
theorem isWaringNumber_two_four : IsWaringNumber 2 4 := by
  intro n _
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, h]⟩

/-- §27.13(iii) (Lagrange): `g(2) = 4`. -/
@[dlmf 27.13.iii]
theorem waringSmallG_two : waringSmallG 2 = 4 := by
  have h7 : ∀ m ≤ 3, ¬ IsWaringNumber 2 m := by
    intro m hm h
    obtain ⟨x, hx⟩ := h 7 (by norm_num)
    have hb : ∀ i, x i ≤ 2 := by
      intro i
      have : x i ^ 2 ≤ 7 := by
        rw [hx]
        exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      nlinarith
    interval_cases m
    · simp at hx
    · simp at hx
      have := hb 0; interval_cases (x 0) <;> omega
    · simp [Fin.sum_univ_succ] at hx
      have := hb 0; have := hb 1; interval_cases (x 0) <;> interval_cases (x 1) <;> omega
    · simp [Fin.sum_univ_succ] at hx
      have := hb 0; have := hb 1; have := hb 2
      interval_cases (x 0) <;> interval_cases (x 1) <;> interval_cases (x 2) <;> omega
  apply le_antisymm (Nat.sInf_le isWaringNumber_two_four)
  have hne : {m | IsWaringNumber 2 m}.Nonempty := ⟨4, isWaringNumber_two_four⟩
  by_contra hlt
  exact h7 _ (by omega) (Nat.sInf_mem hne)

/-- §27.13(iii) (Hilbert): `g(k)` exists for every `k ≥ 1`. -/
@[dlmf 27.13.iii]
theorem waring_hilbert (k : ℕ) (hk : 1 ≤ k) : ∃ m, IsWaringNumber k m := by
  sorry

/-- §27.13(iii): `g(3) = 9`, `g(4) = 19`, `g(5) = 37`, `g(6) = 73`, `g(7) = 143`, `g(8) = 279`. -/
@[dlmf 27.13.iii]
theorem waringSmallG_values :
    waringSmallG 3 = 9 ∧ waringSmallG 4 = 19 ∧ waringSmallG 5 = 37 ∧ waringSmallG 6 = 73 ∧
      waringSmallG 7 = 143 ∧ waringSmallG 8 = 279 := by
  sorry

/-- The arithmetic core of DLMF 27.13.2: if `n = q 2^k - 1` with `n < 3^k`, `q ≥ 1`, then every
representation of `n` as a sum of `m` `k`th powers has `m ≥ 2^k + q - 2`. -/
theorem le_card_of_sum_pow_eq_mul_two_pow_sub_one {k m q : ℕ} (hk : k ≠ 0) (hq : 1 ≤ q)
    (h3 : q * 2 ^ k - 1 < 3 ^ k) (x : Fin m → ℕ) (hx : q * 2 ^ k - 1 = ∑ i, x i ^ k) :
    2 ^ k + q - 2 ≤ m := by
  have hb : ∀ i, x i ≤ 2 := fun i ↦ by
    have : x i ^ k < 3 ^ k := lt_of_le_of_lt
      (hx ▸ single_le_sum (f := fun i ↦ x i ^ k) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) h3
    have := (Nat.pow_lt_pow_iff_left hk).mp this
    omega
  set A := ∑ i, if x i = 2 then 1 else 0
  set B := ∑ i, if x i = 1 then 1 else 0
  have hn : q * 2 ^ k - 1 = 2 ^ k * A + B := by
    rw [hx, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have := hb i
    interval_cases (x i) <;> simp [hk]
  have hm : A + B ≤ m := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ = m := by simp
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hA : A + 1 ≤ q := by
    have h1 : 2 ^ k * A ≤ q * 2 ^ k - 1 := by rw [hn]; exact Nat.le_add_right _ _
    have h2 : 2 ^ k * A < 2 ^ k * q := by
      rw [mul_comm (2 ^ k) q]; exact lt_of_le_of_lt h1 (Nat.sub_lt (by positivity) one_pos)
    exact Nat.lt_of_mul_lt_mul_left h2
  obtain ⟨r, rfl⟩ : ∃ r, q = A + 1 + r := ⟨q - (A + 1), by omega⟩
  have : (A + 1 + r) * 2 ^ k = 2 ^ k * A + 2 ^ k + 2 ^ k * r := by ring
  have : r ≤ 2 ^ k * r := Nat.le_mul_of_pos_left r hP
  omega

/-- DLMF 27.13.2: `g(k) ≥ 2^k + ⌊3^k/2^k⌋ - 2` for all `k ≥ 2`. -/
@[dlmf 27.13.E2]
theorem waringSmallG_ge (k : ℕ) (hk : 2 ≤ k) : 2 ^ k + 3 ^ k / 2 ^ k - 2 ≤ waringSmallG k := by
  have hne : {m | IsWaringNumber k m}.Nonempty := waring_hilbert k (by omega)
  have hmem : IsWaringNumber k (waringSmallG k) := Nat.sInf_mem hne
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq : 1 ≤ 3 ^ k / 2 ^ k :=
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.pow_le_pow_left (by norm_num) k)
  have hle : 3 ^ k / 2 ^ k * 2 ^ k ≤ 3 ^ k := Nat.div_mul_le_self _ _
  obtain ⟨x, hx⟩ := hmem (3 ^ k / 2 ^ k * 2 ^ k - 1) (by
    have : 2 ^ k ≤ 3 ^ k / 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_left _ hq
    omega)
  exact le_card_of_sum_pow_eq_mul_two_pow_sub_one (by omega) hq
    (by have : 0 < 3 ^ k := by positivity
        omega) x hx

/-- DLMF 27.13.2 for every `k`: `g(k) ≥ 2^k + ⌊3^k/2^k⌋ - 2`. This is stronger than DLMF,
which assumes `k ≥ 2`: at `k = 0` the left side is `0`, and at `k = 1` it is `1 = g(1)`. -/
@[dlmf 27.13.E2 "stronger than DLMF: all k, DLMF assumes k ≥ 2"]
theorem waringSmallG_ge' (k : ℕ) : 2 ^ k + 3 ^ k / 2 ^ k - 2 ≤ waringSmallG k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp
    · have hne : {m | IsWaringNumber 1 m}.Nonempty := ⟨1, fun n _ ↦ ⟨fun _ ↦ n, by simp⟩⟩
      have hmem : IsWaringNumber 1 (waringSmallG 1) := Nat.sInf_mem hne
      norm_num
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      obtain ⟨x, hx⟩ := (h0 ▸ hmem : IsWaringNumber 1 0) 1 le_rfl
      simp at hx
  · exact waringSmallG_ge k hk

/-- §27.13(iii) after 27.13.2: equality holds in 27.13.2 for `4 ≤ k ≤ 200000`. -/
@[dlmf 27.13.E2]
theorem waringSmallG_eq_of_le (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 200000) :
    waringSmallG k = 2 ^ k + 3 ^ k / 2 ^ k - 2 := by
  sorry

/-- §27.13(iii) after 27.13.2: if `3^k = q 2^k + r` with `0 < r < 2^k`, equality holds in
27.13.2 provided `r + q ≤ 2^k`. -/
@[dlmf 27.13.E2]
theorem waringSmallG_eq_of_rem (k : ℕ) (hk : 2 ≤ k) (h : 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k) :
    waringSmallG k = 2 ^ k + 3 ^ k / 2 ^ k - 2 := by
  sorry

/-- §27.13(iii) after 27.13.2 (Mahler): the condition `r + q ≤ 2^k` fails for at most finitely
many `k`. -/
@[dlmf 27.13.E2]
theorem waring_rem_condition_eventually :
    ∀ᶠ k : ℕ in atTop, 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k := by
  sorry

/-- §27.13(iii): `G(k) ≤ g(k)` (`k ≥ 1`). -/
@[dlmf 27.13.iii]
theorem waringBigG_le_waringSmallG (k : ℕ) (hk : 1 ≤ k) : waringBigG k ≤ waringSmallG k := by
  apply Nat.sInf_le
  have hne : {m | IsWaringNumber k m}.Nonempty := waring_hilbert k hk
  have hmem : IsWaringNumber k (waringSmallG k) := Nat.sInf_mem hne
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hmem n hn

/-- A sum of at most three squares is never `≡ 7 (mod 8)`. -/
theorem sum_sq_mod_eight_ne_seven {m : ℕ} (hm : m ≤ 3) (x : Fin m → ℕ) :
    (∑ i, x i ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  have h' : ((∑ i, x i ^ 2 : ℕ) : ZMod 8) = 7 := by
    rw [← ZMod.natCast_mod, h]; rfl
  push_cast at h'
  interval_cases m
  · exact key 0 0 0 (by simpa using h')
  · exact key (x 0) 0 0 (by simpa using h')
  · exact key (x 0) (x 1) 0 (by simpa [Fin.sum_univ_succ] using h')
  · exact key (x 0) (x 1) (x 2) (by simpa [Fin.sum_univ_succ, add_assoc] using h')

/-- §27.13(iii): `G(2) = 4`. -/
theorem waringBigG_two : waringBigG 2 = 4 := by
  have h4 : 4 ∈ {m | ∀ᶠ n : ℕ in atTop, ∃ x : Fin m → ℕ, n = ∑ i, x i ^ 2} :=
    Eventually.of_forall fun n ↦ by
      obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
      exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, h]⟩
  unfold waringBigG
  refine le_antisymm (Nat.sInf_le h4) ?_
  by_contra hlt
  have hmem := Nat.sInf_mem ⟨4, h4⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  obtain ⟨x, hx⟩ := hN (8 * N + 7) (by omega)
  exact sum_sq_mod_eight_ne_seven (by omega) x (by omega)

namespace WaringFour

/-- Representations add: if `a` is a sum of `m` and `b` a sum of `m'` `k`th powers, then `a + b`
is a sum of `m + m'` `k`th powers. -/
theorem exists_add {k m m' a b : ℕ} (ha : ∃ x : Fin m → ℕ, a = ∑ i, x i ^ k)
    (hb : ∃ x : Fin m' → ℕ, b = ∑ i, x i ^ k) :
    ∃ x : Fin (m + m') → ℕ, a + b = ∑ i, x i ^ k := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨Fin.append x y, by simp [Fin.sum_univ_add]⟩

/-- Liouville's identity: `6 (a² + b² + c² + d²)²` is a sum of twelve fourth powers. -/
theorem exists_six_mul_sq (n : ℕ) : ∃ x : Fin 12 → ℕ, 6 * n ^ 2 = ∑ i, x i ^ 4 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![a + b, (a - b : ℤ).natAbs, a + c, (a - c : ℤ).natAbs, a + d, (a - d : ℤ).natAbs,
    b + c, (b - c : ℤ).natAbs, b + d, (b - d : ℤ).natAbs, c + d, (c - d : ℤ).natAbs], ?_⟩
  apply Nat.cast_injective (R := ℤ)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  subst h
  push_cast
  simp only [(by decide : Even 4).pow_abs]
  ring

/-- `6 n` is a sum of `48` fourth powers. -/
theorem exists_six_mul (n : ℕ) : ∃ x : Fin 48 → ℕ, 6 * n = ∑ i, x i ^ 4 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  have h1 := exists_add (exists_add (exists_six_mul_sq a) (exists_six_mul_sq b))
    (exists_add (exists_six_mul_sq c) (exists_six_mul_sq d))
  rw [← h]
  convert h1 using 2
  ring

/-- `r ≤ 5` is a sum of five fourth powers. -/
theorem exists_le_five {r : ℕ} (hr : r ≤ 5) : ∃ x : Fin 5 → ℕ, r = ∑ i, x i ^ 4 :=
  ⟨fun i ↦ if (i : ℕ) < r then 1 else 0, by
    interval_cases r <;> decide⟩

end WaringFour

/-- Liouville: every positive integer is a sum of `53` fourth powers. -/
theorem isWaringNumber_four_fiftyThree : IsWaringNumber 4 53 := fun n _ ↦ by
  have := WaringFour.exists_add (WaringFour.exists_six_mul (n / 6))
    (WaringFour.exists_le_five (r := n % 6) (by omega))
  rwa [Nat.div_add_mod] at this

/-- A fourth power is `≡ 0` or `1 (mod 16)` according to parity. -/
theorem WaringFour.pow_four_mod_sixteen (x : ℕ) : x ^ 4 % 16 = x % 2 := by
  have h := Nat.pow_mod x 4 16
  have : x % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : x % 16 <;> simp_all <;> omega

/-- `31 · 16ᵐ` is not a sum of at most fifteen fourth powers. -/
theorem WaringFour.thirtyOne_mul_sixteen_pow_ne_sum (m : ℕ) {s : ℕ} (hs : s ≤ 15) :
    ∀ x : Fin s → ℕ, 31 * 16 ^ m ≠ ∑ i, x i ^ 4 := by
  induction m with
  | zero =>
    intro x hx
    have hb : ∀ i, x i ≤ 2 := fun i ↦ by
      have : x i ^ 4 ≤ 31 := by
        rw [pow_zero, mul_one] at hx
        rw [hx]
        exact single_le_sum (f := fun i ↦ x i ^ 4) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      by_contra h
      have : 3 ^ 4 ≤ x i ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    have hn : ∑ i, x i ^ 4 = 16 * ∑ i, (if x i = 2 then 1 else 0) +
        ∑ i, (if x i = 1 then 1 else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have := hb i
      interval_cases (x i) <;> simp
    have hm : ∑ i, (if x i = 2 then 1 else 0) + ∑ i, (if x i = 1 then 1 else 0) ≤ s := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _i : Fin s, 1 := sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = s := by simp
    omega
  | succ m ih =>
    intro x hx
    have hmod : (∑ i, x i ^ 4) % 16 = (∑ i, x i % 2) % 16 := by
      rw [sum_nat_mod, sum_congr rfl fun i _ ↦ pow_four_mod_sixteen (x i)]
    have hle : ∑ i, x i % 2 ≤ s := by
      calc ∑ i, x i % 2 ≤ ∑ _i : Fin s, 1 := sum_le_sum fun i _ ↦ by omega
        _ = s := by simp
    have h0 : ∑ i, x i % 2 = 0 := by
      rw [← hx, pow_succ] at hmod
      omega
    have heven : ∀ i, x i = 2 * (x i / 2) := fun i ↦ by
      have := (sum_eq_zero_iff.mp h0) i (mem_univ i)
      omega
    refine ih (fun i ↦ x i / 2) ?_
    have : ∑ i, x i ^ 4 = 16 * ∑ i, (x i / 2) ^ 4 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show x i ^ 4 = (2 * (x i / 2)) ^ 4 by rw [← heven i]]
      ring
    rw [pow_succ] at hx
    omega

/-- `G(4) ≥ 16`: the numbers `31 · 16ᵐ` need sixteen fourth powers. -/
theorem sixteen_le_waringBigG_four : 16 ≤ waringBigG 4 := by
  have h53 : 53 ∈ {m | ∀ᶠ n : ℕ in atTop, ∃ x : Fin m → ℕ, n = ∑ i, x i ^ 4} :=
    Eventually.of_forall fun n ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact ⟨0, by simp⟩
      · exact isWaringNumber_four_fiftyThree n hn
  unfold waringBigG
  by_contra hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.sInf_mem ⟨53, h53⟩)
  obtain ⟨x, hx⟩ := hN (31 * 16 ^ N) (by
    have := Nat.lt_pow_self (n := N) (by norm_num : 1 < 16)
    omega)
  exact WaringFour.thirtyOne_mul_sixteen_pow_ne_sum N (by omega) x hx

/-- §27.13(iii): `G(2) = 4` and `G(4) = 16`. -/
@[dlmf 27.13.iii]
theorem waringBigG_values : waringBigG 2 = 4 ∧ waringBigG 4 = 16 := by
  sorry

/-- §27.13(iii): `G(3) ≤ 7`, `G(5) ≤ 23`, `G(6) ≤ 36`, `G(7) ≤ 53`, `G(8) ≤ 73`. -/
@[dlmf 27.13.iii]
theorem waringBigG_bounds :
    waringBigG 3 ≤ 7 ∧ waringBigG 5 ≤ 23 ∧ waringBigG 6 ≤ 36 ∧ waringBigG 7 ≤ 53 ∧
      waringBigG 8 ≤ 73 := by
  sorry

/-- §27.13(iii): the Hardy–Littlewood conjectures `G(k) < 2k + 1` for `k` not a power of `2`
and `G(k) ≤ 4k` for `k` a power of `2` (open; stated as a proposition only). -/
@[expose,
  dlmf 27.13.iii]
def HardyLittlewoodWaringConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ((¬ ∃ j, k = 2 ^ j) → waringBigG k < 2 * k + 1) ∧
    ((∃ j, k = 2 ^ j) → waringBigG k ≤ 4 * k)

/-- §27.13(iii): `G(k) < c k ln k` for some constant `c`. -/
@[dlmf 27.13.iii]
theorem waringBigG_lt : ∃ c : ℝ, ∀ k : ℕ, 2 ≤ k → (waringBigG k : ℝ) < c * k * Real.log k := by
  sorry

/-! ### §27.13(iv) Representation by squares -/

section Helpers
open PowerSeries

/-- Sums over `I^{k+1}` split off the first coordinate. -/
private lemma sum_piFinset_succ_eq_sum_cons {k : ℕ} (I : Finset ℤ) (g : (Fin (k + 1) → ℤ) → ℤ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ I), g v =
      ∑ a ∈ I, ∑ w ∈ Fintype.piFinset (fun _ : Fin k ↦ I), g (Fin.cons a w) := by
  rw [← sum_product' (f := fun a w ↦ g (Fin.cons a w))]
  refine sum_nbij' (fun v ↦ (v 0, Fin.tail v)) (fun p ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Fintype.mem_piFinset] at hv
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨hv 0, fun i ↦ hv i.succ⟩
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro v _; simp
  · intro p _; simp
  · intro v _; simp

/-- The number of `v ∈ [-B, B]^k` with `∑ vᵢ² = m`. -/
@[expose]
def boxSquaresCount (k B : ℕ) (m : ℤ) : ℤ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin k ↦ Icc (-(B : ℤ)) B), if ∑ i, v i ^ 2 = m then 1 else 0

/-- `cnt₀(m) = [m = 0]`. -/
private lemma boxSquaresCount_zero (B : ℕ) (m : ℤ) : boxSquaresCount 0 B m = if 0 =
    m then 1 else 0 := by
  simp [boxSquaresCount]

/-- Recursion for the representation counts. -/
private lemma boxSquaresCount_succ (k B : ℕ) (m : ℤ) :
    boxSquaresCount (k + 1) B m = ∑ a ∈ Icc (-(B : ℤ)) B, boxSquaresCount k B (m - a ^ 2) := by
  rw [boxSquaresCount, sum_piFinset_succ_eq_sum_cons]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [boxSquaresCount]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  apply propext; constructor <;> intro h <;> linarith

/-- `r_k(n)` with any box `[-B, B]`, `B ≥ n`. -/
private lemma sumSquaresCount_eq_boxSquaresCount (k n B : ℕ) (hB : n ≤ B) :
    (sumSquaresCount k n : ℤ) = boxSquaresCount k B n := by
  rw [boxSquaresCount, sum_boole, sumSquaresCount]
  congr 1
  apply congrArg
  ext v
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i ↦ ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩, h2⟩
  · rintro ⟨_, h2⟩
    refine ⟨fun i ↦ ?_, h2⟩
    have hle : v i ^ 2 ≤ n := by
      rw [← h2]
      exact single_le_sum (f := fun j ↦ v j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
    have : |v i| ≤ v i ^ 2 := by
      rcases eq_or_ne (v i) 0 with h | h
      · simp [h]
      · rw [← sq_abs]; nlinarith [abs_pos.mpr h, Int.one_le_abs h]
    constructor <;> [linarith [neg_abs_le (v i)]; linarith [le_abs_self (v i)]]

/-- No representations of negative numbers. -/
private lemma boxSquaresCount_of_neg (k B : ℕ) {m : ℤ} (hm : m < 0) : boxSquaresCount
    k B m = 0 := by
  rw [boxSquaresCount]
  refine sum_eq_zero fun v _ ↦ ?_
  have : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have h : ∑ i, v i ^ 2 ≠ m := by intro h; linarith
  simp [h]

/-- `∑_{x ∈ ℤ} X^{x²}` as an integer power series (coefficients `r₁(n)`). -/
@[expose]
def thetaPowerSeries : PowerSeries ℤ := PowerSeries.mk fun n ↦ (sumSquaresCount 1 n : ℤ)

/-- The coefficients of `ϑ^k` are `r_k(n)` (formal identity). -/
private lemma coeff_thetaPowerSeries_pow (k n : ℕ) :
    coeff n (thetaPowerSeries ^ k) = sumSquaresCount k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one, sumSquaresCount_eq_boxSquaresCount 0 n n le_rfl, boxSquaresCount_zero]
    by_cases h : n = 0 <;> simp [h, eq_comm]
  | succ k ih =>
    rw [pow_succ, coeff_mul, sumSquaresCount_eq_boxSquaresCount (k + 1) n n le_rfl,
        boxSquaresCount_succ]
    have h1 : ∀ p ∈ antidiagonal n, coeff p.1 (thetaPowerSeries ^ k) * coeff p.2 thetaPowerSeries =
        ∑ a ∈ Icc (-(n : ℤ)) n, boxSquaresCount k n p.1 * (if (p.2 : ℤ) = a ^ 2 then 1 else 0) := by
      intro p hp
      have hp' := mem_antidiagonal.mp hp
      have hp1 : p.1 ≤ n := by omega
      have hp2 : p.2 ≤ n := by omega
      rw [ih, sumSquaresCount_eq_boxSquaresCount k p.1 n hp1, thetaPowerSeries, coeff_mk,
        sumSquaresCount_eq_boxSquaresCount 1 p.2 n hp2, boxSquaresCount_succ, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [boxSquaresCount_zero]
      congr 1
      by_cases h : (p.2 : ℤ) = a ^ 2
      · simp [h]
      · have : (0 : ℤ) ≠ p.2 - a ^ 2 := by omega
        simp [h, this]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only
    by_cases ha : a ^ 2 ≤ n
    · have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
      set t := (a ^ 2).toNat with ht
      have hta : (t : ℤ) = a ^ 2 := Int.toNat_of_nonneg ha0
      have htn : t ≤ n := by omega
      rw [sum_eq_single (n - t)]
      · have : ((n - (n - t) : ℕ) : ℤ) = a ^ 2 := by rw [Nat.sub_sub_self htn, hta]
        simp only [this, ite_true, mul_one]
        congr 1; push_cast [Nat.cast_sub htn]; omega
      · intro i hi hit
        rw [mem_range] at hi
        have : ((n - i : ℕ) : ℤ) ≠ a ^ 2 := by
          rw [← hta]; intro h; apply hit; omega
        simp [this]
      · intro h; exfalso; apply h; rw [mem_range]; omega
    · rw [boxSquaresCount_of_neg k n (by omega)]
      refine sum_eq_zero fun i hi ↦ ?_
      rw [mem_range] at hi
      have : ((n - i : ℕ) : ℤ) ≠ a ^ 2 := by omega
      simp [this]

open Classical in
/-- `r₁(n)`: `1` at `n = 0`, `2` at positive squares, `0` otherwise. -/
private lemma sumSquaresCount_one (n : ℕ) :
    (sumSquaresCount 1 n : ℤ) = if n = 0 then 1 else if ∃ m : ℕ, (m + 1) ^ 2 = n then 2 else 0 := by
  rw [sumSquaresCount_eq_boxSquaresCount 1 n n le_rfl, boxSquaresCount_succ]
  simp_rw [boxSquaresCount_zero]
  rw [sum_boole]
  have key : ∀ a : ℤ, (0 = (n : ℤ) - a ^ 2) ↔ a ^ 2 = n := fun a ↦ by
    constructor <;> intro h <;> linarith
  simp_rw [key]
  split_ifs with h0 hm
  · subst h0
    rw [show ((Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).filter fun a : ℤ ↦ a ^ 2 = ((0 : ℕ) : ℤ)) =
        {0} by
      ext a; simp only [mem_filter, mem_Icc, mem_singleton]; constructor
      · rintro ⟨_, h⟩; simpa using h
      · rintro rfl; simp]
    simp
  · obtain ⟨m, rfl⟩ := hm
    rw [show ((Icc (-(((m + 1) ^ 2 : ℕ) : ℤ)) (((m + 1) ^ 2 : ℕ) : ℤ)).filter
        fun a : ℤ ↦ a ^ 2 = (((m + 1) ^ 2 : ℕ) : ℤ)) = {((m + 1 : ℕ) : ℤ), -((m + 1 : ℕ) : ℤ)} by
      ext a; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      push_cast
      constructor
      · rintro ⟨_, h⟩; exact sq_eq_sq_iff_eq_or_eq_neg.mp h
      · rintro (rfl | rfl) <;> refine ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩]
    rw [card_insert_of_notMem (by simp; omega)]
    simp
  · rw [Finset.card_eq_zero.mpr]
    · simp
    rw [filter_eq_empty_iff]
    intro a _ ha
    apply hm
    refine ⟨a.natAbs - 1, ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha; omega
    have : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
    have h2 : ((a.natAbs : ℤ)) ^ 2 = n := by rw [Int.natAbs_sq]; exact ha
    have h3 : (a.natAbs - 1 + 1) = a.natAbs := by omega
    rw [h3]; exact_mod_cast h2

open Classical in
/-- `ϑ(x) = ∑ r₁(n) xⁿ` converges absolutely in the unit disc. -/
private lemma hasSumAt_thetaPowerSeries {x : ℂ} (hx : ‖x‖ < 1) :
    PowerSeries.HasSumAt thetaPowerSeries x (jacobiThetaSeries x) := by
  have hc : ∀ n, ((coeff n thetaPowerSeries : ℤ) : ℂ) * x ^ n =
      (if n = 0 then 1 else 0) +
        (if ∃ m : ℕ, (m + 1) ^ 2 = n then 2 * x ^ n else 0) := by
    intro n
    rw [thetaPowerSeries, coeff_mk, sumSquaresCount_one]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hm : ∃ m : ℕ, (m + 1) ^ 2 = n <;> simp [h0]
  have hb := PowerSeries.hasSumAt_of_bounded (P := thetaPowerSeries) (C := 2) (fun n ↦ by
    rw [algebraMap_int_eq, eq_intCast, Complex.norm_intCast, thetaPowerSeries, coeff_mk,
      sumSquaresCount_one]; split_ifs <;> norm_num) hx
  convert hb using 1
  rw [jacobiThetaSeries]
  symm
  refine HasSum.tsum_eq ?_
  simp only [algebraMap_int_eq, eq_intCast]
  simp_rw [hc]
  refine (hasSum_ite_eq 0 (1 : ℂ)).add ?_
  have hinj : Function.Injective fun m : ℕ ↦ (m + 1) ^ 2 := by
    intro a b h; simp only at h
    have := Nat.pow_left_injective (n := 2) (by norm_num) h; omega
  have hsumm : Summable fun m : ℕ ↦ x ^ ((m + 1) ^ 2) := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded fun m ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg x) hx.le (by nlinarith)
  rw [← hinj.hasSum_iff]
  · convert (hsumm.hasSum.mul_left 2) using 1
    funext m
    simp only [Function.comp_apply]
    simp
  · intro n hn
    have : ¬ ∃ m : ℕ, (m + 1) ^ 2 = n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
    simp [this]

end Helpers
/-- DLMF 27.13.5: `ϑ(x)² = 1 + ∑_{n≥1} r₂(n) xⁿ`, `|x| < 1`. -/
@[dlmf 27.13.E5]
theorem jacobiThetaSeries_sq {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (sumSquaresCount 2 (n + 1) : ℂ) * x ^ (n + 1))
      (jacobiThetaSeries x ^ 2 - 1) := by
  open PowerSeries in
  have h := (PowerSeries.HasSumAt.pow (hasSumAt_thetaPowerSeries hx) 2)
  simp only [PowerSeries.hasSumAt_int_iff, coeff_thetaPowerSeries_pow, Int.cast_natCast] at h
  have h0 : sumSquaresCount 2 0 = 1 := by rfl
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simpa [h0] using h1

/-- §27.13(iv) (Mordell): `r_k(n)` is the coefficient of `xⁿ` in `ϑ(x)^k`, `|x| < 1`. -/
@[dlmf 27.13.iv]
theorem jacobiThetaSeries_pow (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (sumSquaresCount k n : ℂ) * x ^ n) (jacobiThetaSeries x ^ k) := by
  open PowerSeries in
  have h := (PowerSeries.HasSumAt.pow (hasSumAt_thetaPowerSeries hx) k)
  simpa only [PowerSeries.hasSumAt_int_iff, coeff_thetaPowerSeries_pow, Int.cast_natCast] using h

/-- DLMF 27.13.6 (Jacobi): `ϑ(x)² = 1 + 4 ∑_{n≥1} (δ₁(n) - δ₃(n)) xⁿ`, with `δ_j(n)` the number of
divisors of `n` congruent to `j` mod 4. -/
@[dlmf 27.13.E6]
theorem jacobiThetaSeries_sq_divisors {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ 4 * ((((n + 1).divisors.filter (· % 4 = 1)).card : ℂ) -
        ((n + 1).divisors.filter (· % 4 = 3)).card) * x ^ (n + 1))
      (jacobiThetaSeries x ^ 2 - 1) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : jacobiThetaSeries 0 = 1 := by simp [jacobiThetaSeries]
    simp [h0]
  obtain ⟨A, hA1, hA2⟩ := exists_hasSum_lambert_divisors hx
  have hθ := (hasSum_jacobiThetaSeries_sq_lambert hx0 hx).unique (hA1.mul_left 4)
  rw [hθ]
  convert hA2.mul_left 4 using 2 with n
  ring

/-- DLMF 27.13.7 (Jacobi): `r₂(n) = 4(δ₁(n) - δ₃(n))`, `n ≥ 1`. -/
@[dlmf 27.13.E7]
theorem sumSquaresCount_two {n : ℕ} (hn : 1 ≤ n) :
    (sumSquaresCount 2 n : ℤ) =
      4 * (((n.divisors.filter (· % 4 = 1)).card : ℤ) - (n.divisors.filter (· % 4 = 3)).card) := by
  have key : ∀ (c : ℕ → ℂ), c 0 = 0 → ∀ z : ℂ,
      HasSum (fun m : ℕ ↦ c (m + 1) * z ^ (m + 1)) (jacobiThetaSeries z ^ 2 - 1) →
      HasSum (fun m : ℕ ↦ c m * z ^ m) (jacobiThetaSeries z ^ 2 - 1) := by
    intro c hc0 z h
    have h' := HasSum.zero_add (f := fun m ↦ c m * z ^ m) h
    rwa [hc0, zero_mul, zero_add] at h'
  have hcd := Complex.powerSeries_coefficients_unique
    (c := fun m ↦ if m = 0 then 0 else (sumSquaresCount 2 m : ℂ))
    (d := fun m ↦ if m = 0 then 0 else
      4 * (((m.divisors.filter (· % 4 = 1)).card : ℂ) - (m.divisors.filter (· % 4 = 3)).card))
    (f := fun z ↦ jacobiThetaSeries z ^ 2 - 1)
    (fun z hz ↦ key _ (by simp) z (by
      simp only [Nat.add_one_ne_zero, ↓reduceIte]; exact jacobiThetaSeries_sq hz))
    (fun z hz ↦ key _ (by simp) z (by
      simp only [Nat.add_one_ne_zero, ↓reduceIte]; exact jacobiThetaSeries_sq_divisors hz))
  have h := congrFun hcd n
  simp only [show n ≠ 0 by omega, ↓reduceIte] at h
  exact_mod_cast h

/-- §27.13(iv) after 27.13.7: `r₂(5) = 8`. -/
@[dlmf 27.13.E7]
theorem sumSquaresCount_two_five : sumSquaresCount 2 5 = 8 := by
  rfl

/-- The odd divisors of `2m` are the odd divisors of `m`. -/
private lemma filter_odd_divisors_two_mul (m : ℕ) :
    (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hm⟩, ho⟩
    have hc : Nat.Coprime d 2 := Nat.coprime_two_right.mpr ho
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd, by omega⟩, ho⟩
  · rintro ⟨⟨hd, hm⟩, ho⟩
    exact ⟨⟨hd.mul_left 2, by omega⟩, ho⟩

/-- `σ₁(2m) = ∑_{d ∣ m, d odd} d + 2σ₁(m)`. -/
private lemma sigma_two_mul (m : ℕ) :
    σ 1 (2 * m) = (∑ d ∈ m.divisors.filter Odd, d) + 2 * σ 1 m := by
  rw [sigma_one_apply, sigma_one_apply, ← sum_filter_add_sum_filter_not _ Odd,
    filter_odd_divisors_two_mul]
  congr 1
  have : (2 * m).divisors.filter (fun d => ¬ Odd d) =
      m.divisors.map ⟨(2 * ·), mul_right_injective₀ two_ne_zero⟩ := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Finset.mem_map, Function.Embedding.coeFn_mk,
      Nat.not_odd_iff_even]
    constructor
    · rintro ⟨⟨hd, hm⟩, ⟨e, rfl⟩⟩
      refine ⟨e, ⟨?_, by omega⟩, by ring⟩
      have : 2 * e ∣ 2 * m := by rwa [two_mul]
      exact Nat.dvd_of_mul_dvd_mul_left two_pos this
    · rintro ⟨e, ⟨he, hm⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul_left 2 he, by omega⟩, even_two_mul e⟩
  rw [this, sum_map, mul_sum]
  rfl

/-- For odd `m`, `σ₁(m)` is the sum of the odd divisors of `m`. -/
private lemma sigma_of_odd {m : ℕ} (hm : Odd m) :
    σ 1 m = ∑ d ∈ m.divisors.filter Odd, d := by
  rw [sigma_one_apply, filter_true_of_mem]
  intro d hd
  exact hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)

/-- §27.13(iv) (Jacobi): `r₄(n) = 8σ₁(n)` for odd `n`, and `r₄(n) = 24 ∑_{d∣n, d odd} d` for
even `n ≥ 2`. -/
@[dlmf 27.13.iv]
theorem sumSquaresCount_four {n : ℕ} (hn : 1 ≤ n) :
    (Odd n → sumSquaresCount 4 n = 8 * σ 1 n) ∧
      (Even n → sumSquaresCount 4 n = 24 * ∑ d ∈ n.divisors.filter Odd, d) := by
  have hcd := Complex.powerSeries_coefficients_unique
    (c := fun N => (sumSquaresCount 4 N : ℂ))
    (d := fun N => (if N = 0 then 1 else 0) + 8 * (σ 1 N : ℂ) -
        32 * (if 4 ∣ N then (σ 1 (N / 4) : ℂ) else 0))
    (f := fun z => jacobiThetaSeries z ^ 4)
    (fun z hz => jacobiThetaSeries_pow 4 hz) (fun z hz => hasSum_jacobiThetaSeries_pow_four hz)
  have h := congrFun hcd n
  simp only [show n ≠ 0 by omega, ↓reduceIte, zero_add] at h
  constructor
  · intro ho
    have h4 : ¬ 4 ∣ n := fun h4 => by
      obtain ⟨k, rfl⟩ := h4
      exact (Nat.not_even_iff_odd.mpr ho) ⟨2 * k, by ring⟩
    simp only [h4, ↓reduceIte, mul_zero, sub_zero] at h
    exact_mod_cast h
  · rintro ⟨m, rfl⟩
    rw [← two_mul] at h ⊢
    rw [filter_odd_divisors_two_mul]
    rcases Nat.even_or_odd m with ⟨l, rfl⟩ | hmo
    · rw [← two_mul] at h ⊢
      have h4 : 4 ∣ 2 * (2 * l) := ⟨l, by ring⟩
      rw [ite_eq_left h4, show 2 * (2 * l) / 4 = l by omega] at h
      rw [sigma_two_mul, sigma_two_mul, filter_odd_divisors_two_mul] at h
      rw [filter_odd_divisors_two_mul]
      have : (sumSquaresCount 4 (2 * (2 * l)) : ℂ) =
          ((24 * ∑ d ∈ l.divisors.filter Odd, d : ℕ) : ℂ) := by
        rw [h]; push_cast; ring
      exact_mod_cast this
    · have h4 : ¬ 4 ∣ 2 * m := fun ⟨k, hk⟩ => by
        obtain ⟨j, rfl⟩ := hmo; omega
      rw [ite_eq_right h4, sigma_two_mul, ← sigma_of_odd hmo] at h
      have : (sumSquaresCount 4 (2 * m) : ℂ) = ((24 * σ 1 m : ℕ) : ℂ) := by
        rw [h]; push_cast; ring
      rw [← sigma_of_odd hmo]
      exact_mod_cast this

end DLMF.NumberTheory
