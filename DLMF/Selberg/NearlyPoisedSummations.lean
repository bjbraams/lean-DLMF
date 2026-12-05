/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.GeneralizedHypergeometric.TerminatingUnitArgument
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nearly poised terminating 3F2 sums

Andrews, Askey and Roy, *Special Functions*, Theorem 8.9.1(b)–(e). Quotients
with removable parameter factors are canceled before specialization. At k=0
each sum is one. The first case, Theorem 8.9.1(a), is `DLMF.Selberg.nearly_poised_3F2`.

## Main results

* `nearly_poised_threeFTwo_second`, `nearly_poised_threeFTwo_third`,
  `nearly_poised_threeFTwo_fourth`, `nearly_poised_threeFTwo_fifth`: the terminating nearly
  poised `₃F₂(1)` sums of AAR Theorem 8.9.1(b)–(e).

## Proof

AAR derive these sums from Aomoto's integral. Here each summand is a polynomial of degree at
most three in the summation index `r` times the summand `t_r` of a terminating well-poised
Dixon series `₃F₂(-2k, b, c; 1 - b - 2k, 1 - c - 2k; 1)` (DLMF 16.4.5). The Dixon summands are
symmetric under `r ↦ 2k - r`, so the odd central moments vanish, and Gosper's certificate
`G_r = r (r - b - 2k)(r - c - 2k) t_r` gives the second central moment
`(b + c + k) ∑ (r - k)² t_r = k (b + k)(c + k) ∑ t_r`. Dixon's sum is extended from regular
lower parameters to the finite nonvanishing conditions, and the exceptional parameter values
of each moment identity are covered, by continuity in the parameters.
-/

public section

open DLMF.Hypergeometric Finset Filter Topology

namespace DLMF.Selberg.DixonMoments

/-- The well-poised parameter pair of a Dixon series, as a multiset. -/
theorem pochhammerProduct_pair (x y : ℂ) (n : ℕ) :
    pochhammerProduct {x, y} n = pochhammer x n * pochhammer y n := by
  simp [pochhammerProduct]

/-- The upper parameters of a terminating Dixon series, as a multiset. -/
theorem pochhammerProduct_triple (x y z : ℂ) (n : ℕ) :
    pochhammerProduct {x, y, z} n = pochhammer x n * pochhammer y n * pochhammer z n := by
  simp [pochhammerProduct, mul_assoc]

/-- The coefficient of a terminating `₃F₂`, unfolded. -/
theorem coeff_three_two (x y z u v : ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff {x, y, z} {u, v} n =
      pochhammer x n * pochhammer y n * pochhammer z n /
        (pochhammer u n * pochhammer v n * n.factorial) := by
  rw [generalizedHypergeometricCoeff, pochhammerProduct_triple, pochhammerProduct_pair]

/-- The terminating `₃F₂(1)` sum as a finite sum of coefficients. -/
theorem truncated_eq_sum (m : ℕ) (a b : Multiset ℂ) :
    generalizedHypergeometricTruncated m a b 1 =
      ∑ r ∈ range (m + 1), generalizedHypergeometricCoeff a b r := by
  simp [generalizedHypergeometricTruncated]

/-- Past the terminating index, the Dixon coefficient vanishes. -/
theorem dixonCoeff_succ_eq_zero (k : ℕ) (b c u v : ℂ) :
    generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {u, v} (2 * k + 1) = 0 := by
  rw [coeff_three_two]
  have : pochhammer (-((2 * k : ℕ) : ℂ)) (2 * k + 1) = 0 :=
    pochhammer_neg_nat_eq_zero (Nat.lt_succ_self _)
  push_cast at this
  simp [this]

/-- The ratio of consecutive Dixon coefficients, multiplied out. -/
theorem dixonCoeff_succ (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) {r : ℕ} (hr : r < 2 * k) :
    ((r : ℂ) + 1) * (1 - b - 2 * k + r) * (1 - c - 2 * k + r) *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k}
          (r + 1) =
      (-(2 * k : ℂ) + r) * (b + r) * (c + r) *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r := by
  have hb1 := pochhammer_ne_zero_of_le (show r + 1 ≤ 2 * k by omega) hb
  have hc1 := pochhammer_ne_zero_of_le (show r + 1 ≤ 2 * k by omega) hc
  have hb0 := pochhammer_ne_zero_of_le (show r ≤ 2 * k by omega) hb
  have hc0 := pochhammer_ne_zero_of_le (show r ≤ 2 * k by omega) hc
  rw [pochhammer_succ] at hb1 hc1
  have hf : ((r.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [coeff_three_two, coeff_three_two, pochhammer_succ, pochhammer_succ, pochhammer_succ,
    pochhammer_succ, pochhammer_succ, Nat.factorial_succ]
  push_cast
  have h1 : (1 - b - 2 * k + r) ≠ 0 := right_ne_zero_of_mul hb1
  have h2 : (1 - c - 2 * k + r) ≠ 0 := right_ne_zero_of_mul hc1
  have h3 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
  field_simp

/-- Gosper's certificate for the second moment of the terminating Dixon series:
`∑ᵣ ((b + c + k)(r - k)² - k(b + k)(c + k)) tᵣ = 0`. -/
theorem sum_dixonCoeff_sq_moment (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) :
    ∑ r ∈ range (2 * k + 1), ((b + c + k) * ((r : ℂ) - k) ^ 2 - k * (b + k) * (c + k)) *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r =
      0 := by
  set t := fun r : ℕ =>
    generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r
  set G := fun r : ℕ => (r : ℂ) * (r - b - 2 * k) * (r - c - 2 * k) * t r with hG
  have hstep : ∀ r ∈ range (2 * k + 1), G (r + 1) - G r =
      2 * (((b + c + k) * ((r : ℂ) - k) ^ 2 - k * (b + k) * (c + k)) * t r) := by
    intro r hr
    have hG1 : G (r + 1) = (-(2 * k : ℂ) + r) * (b + r) * (c + r) * t r := by
      rcases Nat.lt_or_ge r (2 * k) with h | h
      · simp only [hG]
        push_cast
        rw [← dixonCoeff_succ k b c hb hc h]
        ring
      · have hr' : r = 2 * k := by simp at hr; omega
        subst hr'
        simp only [hG, t, dixonCoeff_succ_eq_zero]
        push_cast
        ring
    rw [hG1]
    simp only [hG]
    ring
  have hsum := Finset.sum_range_sub G (2 * k + 1)
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum] at hsum
  have h0 : G (2 * k + 1) - G 0 = 0 := by
    simp only [hG, t, dixonCoeff_succ_eq_zero]
    simp
  rw [h0] at hsum
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hsum
  exact hsum

/-- Reflection of the well-poised pair: `(x)_{2k-j} (1-x-2k)_j = (x)_j (1-x-2k)_{2k-j}`. -/
theorem pochhammer_reflect_pair (k : ℕ) (x : ℂ) {j : ℕ} (hj : j ≤ 2 * k) :
    pochhammer x (2 * k - j) * pochhammer (1 - x - 2 * k) j =
      pochhammer x j * pochhammer (1 - x - 2 * k) (2 * k - j) := by
  have h1 := pochhammer_one_sub_sub_mul (x := x) hj
  have h2 := pochhammer_one_sub_sub_mul (x := 1 - x - 2 * k) hj
  have h3 := pochhammer_reflect x (2 * k)
  push_cast at h1 h2 h3
  rw [show 1 - (1 - x - 2 * k) - 2 * (k : ℂ) = x by ring] at h2
  have hs : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  rw [hs, one_mul] at h3
  rw [h3] at h2
  linear_combination h2 - h1

/-- The terminating well-poised Dixon coefficients of even length are symmetric:
`t_{2k-j} = t_j`. -/
theorem dixonCoeff_reflect (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) {j : ℕ} (hj : j ≤ 2 * k) :
    generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k}
        (2 * k - j) =
      generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} j := by
  have hm : (-(2 * k : ℂ)) = (-((2 * k : ℕ) : ℂ)) := by push_cast; ring
  rw [Multiset.insert_eq_cons (-(2 * k : ℂ)), hm, generalizedHypergeometricCoeff_terminating,
    generalizedHypergeometricCoeff_terminating, Nat.choose_symm hj, pochhammerProduct_pair,
    pochhammerProduct_pair, pochhammerProduct_pair, pochhammerProduct_pair]
  have eb := pochhammer_reflect_pair k b hj
  have ec := pochhammer_reflect_pair k c hj
  have hs : (-1 : ℂ) ^ (2 * k - j) = (-1) ^ j := by
    have h1 := pow_add (-1 : ℂ) (2 * k - j) j
    rw [Nat.sub_add_cancel hj, pow_mul, neg_one_sq, one_pow] at h1
    have h2 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (-(-1 : ℂ) ^ (2 * k - j)) * h2 - (-1 : ℂ) ^ j * h1
  have hb1 := pochhammer_ne_zero_of_le hj hb
  have hc1 := pochhammer_ne_zero_of_le hj hc
  have hb2 := pochhammer_ne_zero_of_le (Nat.sub_le (2 * k) j) hb
  have hc2 := pochhammer_ne_zero_of_le (Nat.sub_le (2 * k) j) hc
  rw [hs, div_eq_div_iff (mul_ne_zero hb2 hc2) (mul_ne_zero hb1 hc1)]
  linear_combination ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) *
    (pochhammer c (2 * k - j) * pochhammer (1 - c - 2 * k) j * eb +
      pochhammer b j * pochhammer (1 - b - 2 * k) (2 * k - j) * ec)

/-- Reflection `r ↦ 2k - r` of a weighted terminating Dixon sum. -/
theorem sum_mul_dixonCoeff_reflect (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) (f : ℂ → ℂ) :
    ∑ r ∈ range (2 * k + 1), f r *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r =
      ∑ r ∈ range (2 * k + 1), f (2 * k - r) *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 2 * k + 1 - 1 - j = 2 * k - j by omega, dixonCoeff_reflect k b c hb hc hj',
    Nat.cast_sub hj']
  push_cast
  ring_nf

/-- The odd moments of the terminating Dixon series about its center `k` vanish. -/
theorem sum_dixonCoeff_odd_moment (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) (p q : ℂ) :
    ∑ r ∈ range (2 * k + 1), (p * ((r : ℂ) - k) + q * ((r : ℂ) - k) ^ 3) *
        generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r =
      0 := by
  have h := sum_mul_dixonCoeff_reflect k b c hb hc fun x => p * (x - k) + q * (x - k) ^ 3
  have h2 : ∀ r : ℕ, (p * (2 * (k : ℂ) - r - k) + q * (2 * (k : ℂ) - r - k) ^ 3) =
      -(p * ((r : ℂ) - k) + q * ((r : ℂ) - k) ^ 3) := fun r => by ring
  simp only [h2, neg_mul, Finset.sum_neg_distrib] at h
  linear_combination h / 2

/-- A terminating `₃F₂(1)` sum is continuous in parameters that depend continuously on `z`,
where its lower Pochhammer symbols do not vanish. -/
theorem continuousAt_truncated_three_two {m : ℕ} {f₁ f₂ f₃ g₁ g₂ : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : ContinuousAt f₁ z₀) (h₂ : ContinuousAt f₂ z₀) (h₃ : ContinuousAt f₃ z₀)
    (k₁ : ContinuousAt g₁ z₀) (k₂ : ContinuousAt g₂ z₀) (hg₁ : pochhammer (g₁ z₀) m ≠ 0)
    (hg₂ : pochhammer (g₂ z₀) m ≠ 0) :
    ContinuousAt
      (fun z => generalizedHypergeometricTruncated m {f₁ z, f₂ z, f₃ z} {g₁ z, g₂ z} 1) z₀ := by
  simp only [truncated_eq_sum, coeff_three_two]
  have hp : ∀ (n : ℕ) {f : ℂ → ℂ}, ContinuousAt f z₀ →
      ContinuousAt (fun z => pochhammer (f z) n) z₀ := fun n f hf =>
    (Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf
  refine tendsto_finsetSum _ fun n hn => ?_
  have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  refine (((hp n h₁).mul (hp n h₂)).mul (hp n h₃)).div
    (((hp n k₁).mul (hp n k₂)).mul continuousAt_const) ?_
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact mul_ne_zero (mul_ne_zero (pochhammer_ne_zero_of_le hn' hg₁)
    (pochhammer_ne_zero_of_le hn' hg₂)) hf

/-- Two functions continuous at `z₀` that agree on a punctured neighborhood agree at `z₀`. -/
theorem eq_of_eventually_nhdsNE {f g : ℂ → ℂ} {z₀ : ℂ} (hf : ContinuousAt f z₀)
    (hg : ContinuousAt g z₀) (h : ∀ᶠ z in 𝓝[≠] z₀, f z = g z) : f z₀ = g z₀ :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- Near any point, but away from it, `x - z` avoids the nonpositive integers. -/
theorem eventually_nhdsNE_sub_ne_neg_nat (x z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, ∀ n : ℕ, x - z ≠ -(n : ℂ) := by
  have hc : Continuous fun z : ℂ => x - z := by fun_prop
  by_cases h : ∀ n : ℕ, x - z₀ ≠ -(n : ℂ)
  · exact nhdsWithin_le_nhds ((isOpen_not_neg_nat.preimage hc).mem_nhds h)
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have ht : Tendsto (fun z : ℂ => x - z) (𝓝[≠] z₀) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hn]; exact (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz he
        rw [Set.mem_singleton_iff] at he
        exact hz (show z = z₀ by linear_combination hn - he)
    exact ht.eventually (eventually_nhdsWithin_ne_neg_nat n)

/-- Dixon's terminating even sum (DLMF 16.4.5) under the finite condition that the two lower
Pochhammer symbols of length `2k` do not vanish. -/
theorem dixon_even_of_pochhammer (k : ℕ) (b c : ℂ) (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0)
    (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) :
    generalizedHypergeometricTruncated (2 * k) {-(2 * k : ℂ), b, c}
        {1 - b - 2 * k, 1 - c - 2 * k} 1 =
      (2 * k).factorial * pochhammer (b + c + k) k /
        (k.factorial * pochhammer (b + k) k * pochhammer (c + k) k) := by
  have hrb : pochhammer (1 - b - 2 * k) (2 * k) = pochhammer b k * pochhammer (b + k) k := by
    have h := pochhammer_reflect b (2 * k)
    push_cast at h
    rw [h, two_mul, pochhammer_add, pow_add, ← mul_pow]
    simp
  have hrc : pochhammer (1 - c - 2 * k) (2 * k) = pochhammer c k * pochhammer (c + k) k := by
    have h := pochhammer_reflect c (2 * k)
    push_cast at h
    rw [h, two_mul, pochhammer_add, pow_add, ← mul_pow]
    simp
  have hbk : pochhammer (b + k) k ≠ 0 := right_ne_zero_of_mul (hrb ▸ hb)
  have hck : pochhammer (c + k) k ≠ 0 := right_ne_zero_of_mul (hrc ▸ hc)
  have hp : ∀ (n : ℕ) (f : ℂ → ℂ), ContinuousAt f 0 →
      ContinuousAt (fun z => pochhammer (f z) n) 0 := fun n f hf =>
    (Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf
  have key := eq_of_eventually_nhdsNE (z₀ := 0)
    (f := fun z => generalizedHypergeometricTruncated (2 * k) {-(2 * k : ℂ), b + z, c + z}
        {1 - (b + z) - 2 * k, 1 - (c + z) - 2 * k} 1)
    (g := fun z => (2 * k).factorial * pochhammer (b + z + (c + z) + k) k /
        (k.factorial * pochhammer (b + z + k) k * pochhammer (c + z + k) k))
    (continuousAt_truncated_three_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by simpa using hb) (by simpa using hc))
    (by
      have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      refine ContinuousAt.div (continuousAt_const.mul
        (hp k (fun z => b + z + (c + z) + k) (by fun_prop))) ((continuousAt_const.mul
          (hp k (fun z => b + z + k) (by fun_prop))).mul
          (hp k (fun z => c + z + k) (by fun_prop))) ?_
      have h := mul_ne_zero (mul_ne_zero hf hbk) hck
      rwa [← add_zero b, ← add_zero c] at h)
    (by
      filter_upwards [eventually_nhdsNE_sub_ne_neg_nat (1 - b - 2 * k) 0,
        eventually_nhdsNE_sub_ne_neg_nat (1 - c - 2 * k) 0] with z hzb hzc
      refine (generalizedHypergeometric_dixon_terminating_even k (b + z) (c + z) ?_).trans ?_
      · intro x hx n
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show 1 - (b + z) - 2 * (k : ℂ) = 1 - b - 2 * k - z by ring]; exact hzb n
        · rw [show 1 - (c + z) - 2 * (k : ℂ) = 1 - c - 2 * k - z by ring]; exact hzc n
      · rfl)
  simpa using key

/-- Moments of a finite family `t` whose odd central moments vanish and whose second central
moment satisfies `B · M₂ = G · M₀`: the polynomial moments `∑ᵣ p(r) tᵣ` for `p` of degree at most
three, multiplied by `B`. -/
theorem sum_cubic_mul_of_moments (n : ℕ) (k B G : ℂ) (t : ℕ → ℂ)
    (hodd : ∀ p q : ℂ, ∑ r ∈ range n, (p * ((r : ℂ) - k) + q * ((r : ℂ) - k) ^ 3) * t r = 0)
    (hsq : ∑ r ∈ range n, (B * ((r : ℂ) - k) ^ 2 - G) * t r = 0) (A C E F H : ℂ) :
    B * ∑ r ∈ range n, (F * (A + r) * (C + r) * (E + r) + H * (A + r) * (C + r)) * t r =
      (B * (F * (A + k) * (C + k) * (E + k) + H * (A + k) * (C + k)) +
          (F * (A + C + E + 3 * k) + H) * G) * ∑ r ∈ range n, t r := by
  have h1 := hodd (B * (F * ((A + k) * (C + k) + (A + k) * (E + k) + (C + k) * (E + k)) +
    H * (A + C + 2 * k))) (B * F)
  have key : ∑ r ∈ range n,
      (B * ((F * (A + r) * (C + r) * (E + r) + H * (A + r) * (C + r)) * t r) -
        (B * (F * (A + k) * (C + k) * (E + k) + H * (A + k) * (C + k)) +
          (F * (A + C + E + 3 * k) + H) * G) * t r) =
      ∑ r ∈ range n, ((B * (F * ((A + k) * (C + k) + (A + k) * (E + k) + (C + k) * (E + k)) +
        H * (A + C + 2 * k)) * ((r : ℂ) - k) + B * F * ((r : ℂ) - k) ^ 3) * t r +
        (F * (A + C + E + 3 * k) + H) * ((B * ((r : ℂ) - k) ^ 2 - G) * t r)) :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum, hsq, mul_zero, add_zero,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_eq_zero] at key
  exact key

/-- A family whose first central moment vanishes: `∑ᵣ (A + r) tᵣ = (A + k) ∑ᵣ tᵣ`. -/
theorem sum_linear_mul_of_moments (n : ℕ) (k : ℂ) (t : ℕ → ℂ)
    (hodd : ∀ p q : ℂ, ∑ r ∈ range n, (p * ((r : ℂ) - k) + q * ((r : ℂ) - k) ^ 3) * t r = 0)
    (A : ℂ) :
    ∑ r ∈ range n, (A + r) * t r = (A + k) * ∑ r ∈ range n, t r := by
  have h1 := hodd 1 0
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The odd central moments of the terminating Dixon series vanish (any odd cubic weight). -/
theorem dixon_odd (k : ℕ) (b c : ℂ)
    (hb : pochhammer (1 - b - 2 * k) (2 * k) ≠ 0) (hc : pochhammer (1 - c - 2 * k) (2 * k) ≠ 0) :
    ∀ p q : ℂ, ∑ r ∈ range (2 * k + 1), (p * ((r : ℂ) - k) + q * ((r : ℂ) - k) ^ 3) *
      generalizedHypergeometricCoeff {-(2 * k : ℂ), b, c} {1 - b - 2 * k, 1 - c - 2 * k} r = 0 :=
  sum_dixonCoeff_odd_moment k b c hb hc

/-- Shifting an upper parameter: `z · t(…, z + 1) = (z + r) · t(…, z)`. -/
theorem coeff_upper_shift (x y z u v : ℂ) (r : ℕ) :
    z * generalizedHypergeometricCoeff {x, y, z + 1} {u, v} r =
      (z + r) * generalizedHypergeometricCoeff {x, y, z} {u, v} r := by
  rw [coeff_three_two, coeff_three_two, mul_div_assoc', mul_div_assoc']
  congr 1
  have h := (pochhammer_succ_left z r).symm.trans (pochhammer_succ z r)
  linear_combination pochhammer x r * pochhammer y r * h

/-- `(1 - x - 2k)_{2k} = (x)_k (x + k)_k`. -/
theorem pochhammer_one_sub_sub_two_mul (x : ℂ) (k : ℕ) :
    pochhammer (1 - x - 2 * k) (2 * k) = pochhammer x k * pochhammer (x + k) k := by
  have h := pochhammer_reflect x (2 * k)
  push_cast at h
  rw [h, two_mul, pochhammer_add, pow_add, ← mul_pow]
  simp

/-- `(-y - k)_k = (-1)^k (y + 1)_k`. -/
theorem pochhammer_neg_sub (y : ℂ) (k : ℕ) :
    pochhammer (-y - k) k = (-1) ^ k * pochhammer (y + 1) k := by
  rw [← pochhammer_reflect]
  ring_nf

/-- `(x)_k = (x)_{k-1} (x + k - 1)` for `k ≥ 1`. -/
theorem pochhammer_eq_pred_mul {k : ℕ} (hk : 0 < k) (x : ℂ) :
    pochhammer x k = pochhammer x (k - 1) * (x + k - 1) := by
  conv_lhs => rw [show k = k - 1 + 1 by omega]
  rw [pochhammer_succ, Nat.cast_sub hk]
  push_cast
  ring

/-- Shifting a lower parameter: `(w + r) · t(…; w + 1) = w · t(…; w)`, where `(w)_r` and
`(w + 1)_r` do not vanish. -/
theorem coeff_lower_shift (x y z u w : ℂ) (r : ℕ) (hw : pochhammer w r ≠ 0)
    (hw1 : pochhammer (w + 1) r ≠ 0) :
    (w + r) * generalizedHypergeometricCoeff {x, y, z} {u, w + 1} r =
      w * generalizedHypergeometricCoeff {x, y, z} {u, w} r := by
  rw [coeff_three_two, coeff_three_two]
  rcases eq_or_ne (pochhammer u r) 0 with hu | hu
  · simp [hu]
  have hf : ((r.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have h := (pochhammer_succ_left w r).symm.trans (pochhammer_succ w r)
  field_simp
  linear_combination -(pochhammer x r * pochhammer y r * pochhammer z r) * h

/-- Away from `z₀`, a punctured neighborhood of `z₀` avoids any given point. -/
theorem eventually_nhdsNE_ne (w z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, z ≠ w := by
  rcases eq_or_ne z₀ w with rfl | h
  · exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

/-- Nonvanishing of `(f z)_n` is an open condition in `z`, for continuous `f`. -/
theorem eventually_pochhammer_ne_zero {f : ℂ → ℂ} (hf : Continuous f) {z₀ : ℂ} {n : ℕ}
    (h : pochhammer (f z₀) n ≠ 0) : ∀ᶠ z in 𝓝 z₀, pochhammer (f z) n ≠ 0 :=
  ((Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf.continuousAt).eventually_ne h

/-- Shifting the middle upper parameter: `y · t(x, y + 1, z) = (y + r) · t(x, y, z)`. -/
theorem coeff_upper_shift_mid (x y z u v : ℂ) (r : ℕ) :
    y * generalizedHypergeometricCoeff {x, y + 1, z} {u, v} r =
      (y + r) * generalizedHypergeometricCoeff {x, y, z} {u, v} r := by
  rw [coeff_three_two, coeff_three_two, mul_div_assoc', mul_div_assoc']
  congr 1
  have h := (pochhammer_succ_left y r).symm.trans (pochhammer_succ y r)
  linear_combination pochhammer x r * pochhammer z r * h

/-- `(x + 1)_k = (x)_k (x + k) / x` for `x ≠ 0`. -/
theorem pochhammer_add_one_eq_div {x : ℂ} (hx : x ≠ 0) (k : ℕ) :
    pochhammer (x + 1) k = pochhammer x k * (x + k) / x := by
  rw [eq_div_iff hx, ← pochhammer_succ, pochhammer_succ_left, mul_comm]


/-- AAR Theorem 8.9.1(d) away from `α + β = -2k`, from Dixon's sum and the first moment. -/
theorem nearly_poised_fourth_of_ne (α β : ℂ) {k : ℕ} (hk : 0 < k)
    (hb : pochhammer (1 - α - 2 * k) (2 * k) ≠ 0)
    (hab : pochhammer (α + β) (2 * k) ≠ 0) (hgen : α + β + 2 * k ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α, -α - β - 2 * k} {1 - α - 2 * k, α + β} 1 =
      pochhammer α k * pochhammer (β + 1) k * ((2 * k).factorial : ℂ) /
        (pochhammer (α + β) k * k.factorial * pochhammer α (2 * k)) := by
  have hab1 : pochhammer (α + β + 1) (2 * k) ≠ 0 := by
    have h := (pochhammer_succ_left (α + β) (2 * k)).symm.trans (pochhammer_succ _ _)
    push_cast at h
    exact right_ne_zero_of_mul (h ▸ mul_ne_zero hab hgen)
  have hc : pochhammer (1 - (-α - β - 2 * k) - 2 * k) (2 * k) ≠ 0 := by
    rwa [show 1 - (-α - β - 2 * k) - 2 * (k : ℂ) = α + β + 1 by ring]
  have hD := dixon_even_of_pochhammer k α (-α - β - 2 * k) hb hc
  rw [truncated_eq_sum] at hD
  have hsum := sum_linear_mul_of_moments (2 * k + 1) k _
    (dixon_odd k α (-α - β - 2 * k) hb hc) (α + β)
  rw [hD, show (1 - (-α - β - 2 * k) - 2 * (k : ℂ)) = α + β + 1 by ring] at hsum
  have hterm : ∀ r ∈ range (2 * k + 1), (α + β + r) *
      generalizedHypergeometricCoeff {-(2 * k : ℂ), α, -α - β - 2 * k}
        {1 - α - 2 * k, α + β + 1} r =
      (α + β) * generalizedHypergeometricCoeff {-(2 * k : ℂ), α, -α - β - 2 * k}
        {1 - α - 2 * k, α + β} r := fun r hr => by
    have hr' : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact coeff_lower_shift _ _ _ _ _ r (pochhammer_ne_zero_of_le hr' hab)
      (pochhammer_ne_zero_of_le hr' hab1)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← truncated_eq_sum] at hsum
  have e1 : pochhammer (α + (-α - β - 2 * k) + k) k = (-1) ^ k * pochhammer (β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e2 : pochhammer (-α - β - 2 * k + k) k = (-1) ^ k * pochhammer (α + β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e3 : pochhammer α (2 * k) = pochhammer α k * pochhammer (α + k) k := by
    rw [two_mul, pochhammer_add]
  have e4 : (α + β) * pochhammer (α + β + 1) k = pochhammer (α + β) k * (α + β + k) :=
    (pochhammer_succ_left _ _).symm.trans (pochhammer_succ _ _)
  have hneg : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hαk : pochhammer α k * pochhammer (α + k) k ≠ 0 := by
    rwa [← pochhammer_one_sub_sub_two_mul]
  have hαk1 := left_ne_zero_of_mul hαk
  have hαk2 := right_ne_zero_of_mul hαk
  have hab0 : α + β ≠ 0 := by
    have := pochhammer_ne_zero_of_le (show 1 ≤ 2 * k by omega) hab
    rwa [pochhammer_one] at this
  have habk : pochhammer (α + β) k ≠ 0 := pochhammer_ne_zero_of_le (by omega) hab
  have habk1 : pochhammer (α + β + 1) k ≠ 0 := pochhammer_ne_zero_of_le (by omega) hab1
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [e1, e2] at hsum
  rw [e3]
  apply mul_left_cancel₀ hab0
  rw [hsum]
  field_simp
  linear_combination -(((2 * k).factorial : ℂ) * pochhammer (β + 1) k) * e4

/-- AAR Theorem 8.9.1(c) away from `β = -k`, from Dixon's sum and its first two moments. -/
theorem nearly_poised_third_of_ne (α β : ℂ) {k : ℕ} (hk : 0 < k)
    (hb : pochhammer (1 - α - 2 * k) (2 * k) ≠ 0)
    (hab1 : pochhammer (α + β + 1) (2 * k) ≠ 0) (hgen : β + k ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 1} 1 =
      pochhammer (α + 1) k * pochhammer β k * ((2 * k).factorial : ℂ) /
        (pochhammer (α + β + 1) (k - 1) * k.factorial *
          pochhammer α (2 * k) * (α + β + 2 * k)) := by
  have hc : pochhammer (1 - (-α - β - 2 * k) - 2 * k) (2 * k) ≠ 0 := by
    rwa [show 1 - (-α - β - 2 * k) - 2 * (k : ℂ) = α + β + 1 by ring]
  have hD := dixon_even_of_pochhammer k α (-α - β - 2 * k) hb hc
  rw [truncated_eq_sum] at hD
  have hsum := sum_cubic_mul_of_moments (2 * k + 1) k _ _ _
    (dixon_odd k α (-α - β - 2 * k) hb hc) (sum_dixonCoeff_sq_moment k α _ hb hc) α
    (-α - β - 2 * k) 0 0 1
  rw [hD, show (1 - (-α - β - 2 * k) - 2 * (k : ℂ)) = α + β + 1 by ring] at hsum
  have hterm : ∀ r ∈ range (2 * k + 1), (0 * (α + r) * (-α - β - 2 * k + r) * (0 + r) +
      1 * (α + r) * (-α - β - 2 * k + r)) *
      generalizedHypergeometricCoeff {-(2 * k : ℂ), α, -α - β - 2 * k}
        {1 - α - 2 * k, α + β + 1} r =
      α * (-α - β - 2 * k) * generalizedHypergeometricCoeff
        {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 1} r := fun r _ => by
    rw [show (1 - α - β - 2 * k : ℂ) = (-α - β - 2 * k) + 1 by ring, mul_assoc α,
      coeff_upper_shift, mul_left_comm, coeff_upper_shift_mid]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← truncated_eq_sum] at hsum
  have e1 : pochhammer (α + (-α - β - 2 * k) + k) k = (-1) ^ k * pochhammer (β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e2 : pochhammer (-α - β - 2 * k + k) k = (-1) ^ k * pochhammer (α + β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e3 : pochhammer α (2 * k) = pochhammer α k * pochhammer (α + k) k := by
    rw [two_mul, pochhammer_add]
  have e4 : pochhammer (α + β + 1) k = pochhammer (α + β + 1) (k - 1) * (α + β + k) := by
    rw [pochhammer_eq_pred_mul hk]; ring
  have hneg : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hαk : pochhammer α k * pochhammer (α + k) k ≠ 0 := by
    rwa [← pochhammer_one_sub_sub_two_mul]
  have hαk1 := left_ne_zero_of_mul hαk
  have hαk2 := right_ne_zero_of_mul hαk
  have hα0 : α ≠ 0 := by
    have := pochhammer_ne_zero_of_le (show 1 ≤ k by omega) hαk1
    rwa [pochhammer_one] at this
  have hk1 : pochhammer (α + β + 1) (k - 1) ≠ 0 := pochhammer_ne_zero_of_le (by omega) hab1
  have hk2 : α + β + k ≠ 0 := by
    have := pochhammer_ne_zero_of_le (show k ≤ 2 * k by omega) hab1
    rw [e4] at this
    exact right_ne_zero_of_mul this
  have hk3 : α + β + 2 * k ≠ 0 := by
    rw [pochhammer_eq_pred_mul (by omega)] at hab1
    exact fun h => right_ne_zero_of_mul hab1 (by push_cast; linear_combination h)
  have hcc : (-α - β - 2 * k) ≠ 0 := fun h => hk3 (by linear_combination -h)
  have hB : α + (-α - β - 2 * k) + k ≠ 0 := fun h => hgen (by linear_combination -h)
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hβ : pochhammer β k = β * pochhammer (β + 1) k / (β + k) := by
    rw [eq_div_iff hgen, ← pochhammer_succ, pochhammer_succ_left]
  rw [e1, e2, e4] at hsum
  rw [e3, hβ, pochhammer_add_one_eq_div hα0]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hB hα0) hcc)
  rw [mul_assoc, mul_assoc, ← mul_assoc α, hsum]
  field_simp
  ring

/-- AAR Theorem 8.9.1(e) away from `β = -k - 1`, from Dixon's sum and its first three moments. -/
theorem nearly_poised_fifth_of_ne (α β : ℂ) {k : ℕ} (hk : 0 < k)
    (hb : pochhammer (1 - α - 2 * k) (2 * k) ≠ 0)
    (hab2 : pochhammer (α + β + 2) (2 * k) ≠ 0) (hgen : β + k + 1 ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 2} 1 =
      pochhammer (α + 1) k * pochhammer (β + 1) k * ((2 * k).factorial : ℂ) *
        (α + β) * pochhammer (α + β + k + 1) (k - 1) /
        (k.factorial * pochhammer α (2 * k) * pochhammer (α + β + 2) (2 * k)) := by
  set c₄ : ℂ := -α - β - 2 * k - 1 with hc₄
  have hc : pochhammer (1 - c₄ - 2 * k) (2 * k) ≠ 0 := by
    rwa [show 1 - c₄ - 2 * (k : ℂ) = α + β + 2 by rw [hc₄]; ring]
  have hD := dixon_even_of_pochhammer k α c₄ hb hc
  rw [truncated_eq_sum] at hD
  have hsum := sum_cubic_mul_of_moments (2 * k + 1) k _ _ _
    (dixon_odd k α c₄ hb hc) (sum_dixonCoeff_sq_moment k α _ hb hc) α c₄ (c₄ + 1) 1 0
  rw [hD, show (1 - c₄ - 2 * (k : ℂ)) = α + β + 2 by rw [hc₄]; ring] at hsum
  have hterm : ∀ r ∈ range (2 * k + 1), (1 * (α + r) * (c₄ + r) * (c₄ + 1 + r) +
      0 * (α + r) * (c₄ + r)) *
      generalizedHypergeometricCoeff {-(2 * k : ℂ), α, c₄} {1 - α - 2 * k, α + β + 2} r =
      α * c₄ * (c₄ + 1) * generalizedHypergeometricCoeff
        {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 2} r := fun r _ => by
    rw [show (1 - α - β - 2 * k : ℂ) = c₄ + 1 + 1 by rw [hc₄]; ring]
    have s1 := coeff_upper_shift (-(2 * k : ℂ)) (α + 1) (c₄ + 1) (1 - α - 2 * k) (α + β + 2) r
    have s2 := coeff_upper_shift (-(2 * k : ℂ)) (α + 1) c₄ (1 - α - 2 * k) (α + β + 2) r
    have s3 := coeff_upper_shift_mid (-(2 * k : ℂ)) α c₄ (1 - α - 2 * k) (α + β + 2) r
    linear_combination (-(α * c₄)) * s1 - α * (c₄ + 1 + r) * s2 - (c₄ + 1 + r) * (c₄ + r) * s3
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← truncated_eq_sum] at hsum
  set x : ℂ := α + β + k + 1 with hx
  have e1 : pochhammer (α + c₄ + k) k = (-1) ^ k * pochhammer (β + 2) k := by
    rw [show α + c₄ + k = -(β + 1) - k by rw [hc₄]; ring, pochhammer_neg_sub,
      show β + 1 + 1 = β + 2 by ring]
  have e2 : pochhammer (c₄ + k) k = (-1) ^ k * pochhammer (α + β + 2) k := by
    rw [show c₄ + k = -(α + β + 1) - k by rw [hc₄]; ring, pochhammer_neg_sub,
      show α + β + 1 + 1 = α + β + 2 by ring]
  have e3 : pochhammer α (2 * k) = pochhammer α k * pochhammer (α + k) k := by
    rw [two_mul, pochhammer_add]
  have e4 : pochhammer (α + β + 2) (2 * k) =
      pochhammer (α + β + 2) (k - 1) * pochhammer x (k + 1) := by
    rw [show 2 * k = (k - 1) + (k + 1) by omega, pochhammer_add, hx, Nat.cast_sub hk]
    push_cast; ring_nf
  have e5 : pochhammer x (k + 1) = x * pochhammer (x + 1) k := pochhammer_succ_left _ _
  have e6 : pochhammer x (k + 1) = pochhammer x (k - 1) * (x + k - 1) * (x + k) := by
    rw [pochhammer_succ, pochhammer_eq_pred_mul hk]
  have e7 : pochhammer (α + β + 2) k = pochhammer (α + β + 2) (k - 1) * x := by
    rw [pochhammer_eq_pred_mul hk, hx]; ring
  have hneg : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hαk : pochhammer α k * pochhammer (α + k) k ≠ 0 := by
    rwa [← pochhammer_one_sub_sub_two_mul]
  have hαk1 := left_ne_zero_of_mul hαk
  have hαk2 := right_ne_zero_of_mul hαk
  have hα0 : α ≠ 0 := by
    have := pochhammer_ne_zero_of_le (show 1 ≤ k by omega) hαk1
    rwa [pochhammer_one] at this
  rw [e4] at hab2
  have hP := left_ne_zero_of_mul hab2
  have hX := right_ne_zero_of_mul hab2
  have hx0 : x ≠ 0 := by rw [e5] at hX; exact left_ne_zero_of_mul hX
  have hX1 : pochhammer (x + 1) k ≠ 0 := by rw [e5] at hX; exact right_ne_zero_of_mul hX
  rw [e6] at hX
  have hxk := right_ne_zero_of_mul hX
  have hxk1 := right_ne_zero_of_mul (left_ne_zero_of_mul hX)
  have hxm := left_ne_zero_of_mul (left_ne_zero_of_mul hX)
  have hcc : c₄ ≠ 0 := fun h => hxk (by rw [hx]; rw [hc₄] at h; linear_combination -h)
  have hcc1 : c₄ + 1 ≠ 0 := fun h => hxk1 (by rw [hx]; rw [hc₄] at h; linear_combination -h)
  have hB : α + c₄ + k ≠ 0 := fun h => hgen (by rw [hc₄] at h; linear_combination -h)
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hβ : pochhammer (β + 1) k = (β + 1) * pochhammer (β + 2) k / (β + k + 1) := by
    rw [eq_div_iff hgen, show β + k + 1 = β + 1 + k by ring, ← pochhammer_succ,
      pochhammer_succ_left]
    ring_nf
  have hX2 : pochhammer (α + β + 2 + k) k =
      pochhammer x (k - 1) * (x + k - 1) * (x + k) / x := by
    rw [eq_div_iff hx0, ← e6, e5, hx]; ring_nf
  rw [e1, e2, e7] at hsum
  generalize generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 2} 1 = T at hsum ⊢
  rw [e3, hβ, pochhammer_add_one_eq_div hα0, e4, e6]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hB hα0) hcc) hcc1)
  rw [show (α + c₄ + k) * α * c₄ * (c₄ + 1) * T = (α + c₄ + k) * (α * c₄ * (c₄ + 1) * T) by ring,
    hsum]
  clear_value x c₄
  subst hx hc₄
  field_simp
  ring
end DLMF.Selberg.DixonMoments

namespace DLMF.Selberg

open DixonMoments

/-- The second nearly poised finite sum, including a zero value of α+β by cancellation.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.9.1(b), p. 429. -/
theorem nearly_poised_threeFTwo_second (α β : ℂ) (k : ℕ)
    (h₁ : ∀ j ≤ 2 * k, pochhammer (1 - α - 2 * k) j ≠ 0)
    (h₂ : ∀ j ≤ 2 * k, pochhammer (α + β + 1) j ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 1} 1 =
      if k = 0 then 1 else
        pochhammer α k * pochhammer (β + 1) k * ((2 * k).factorial : ℂ) /
          (pochhammer (α + β + 1) (k - 1) * k.factorial *
            pochhammer α (2 * k) * (α + β + 2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_zero]
  simp only [hk.ne', ↓reduceIte]
  have hb : pochhammer (1 - α - 2 * k) (2 * k) ≠ 0 := h₁ _ le_rfl
  have hc : pochhammer (1 - (-α - β - 2 * k) - 2 * k) (2 * k) ≠ 0 := by
    rw [show 1 - (-α - β - 2 * k) - 2 * (k : ℂ) = α + β + 1 by ring]; exact h₂ _ le_rfl
  have hD := dixon_even_of_pochhammer k α (-α - β - 2 * k) hb hc
  rw [truncated_eq_sum] at hD
  have hsum := sum_linear_mul_of_moments (2 * k + 1) k _
    (dixon_odd k α (-α - β - 2 * k) hb hc) (-α - β - 2 * k)
  rw [hD] at hsum
  simp_rw [← coeff_upper_shift] at hsum
  rw [show (-α - β - 2 * (k : ℂ)) + 1 = 1 - α - β - 2 * k by ring,
    show (1 - (-α - β - 2 * (k : ℂ)) - 2 * k) = α + β + 1 by ring, ← Finset.mul_sum,
    ← truncated_eq_sum] at hsum
  have e1 : pochhammer (α + (-α - β - 2 * k) + k) k = (-1) ^ k * pochhammer (β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e2 : pochhammer (-α - β - 2 * k + k) k = (-1) ^ k * pochhammer (α + β + 1) k := by
    rw [← pochhammer_neg_sub]; ring_nf
  have e3 : pochhammer α (2 * k) = pochhammer α k * pochhammer (α + k) k := by
    rw [two_mul, pochhammer_add]
  have e4 : pochhammer (α + β + 1) k = pochhammer (α + β + 1) (k - 1) * (α + β + k) := by
    rw [pochhammer_eq_pred_mul hk]; ring
  have hneg : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hαk : pochhammer α k * pochhammer (α + k) k ≠ 0 := by
    rwa [← pochhammer_one_sub_sub_two_mul]
  have hk1 : pochhammer (α + β + 1) (k - 1) ≠ 0 := h₂ _ (by omega)
  have hk2 : α + β + k ≠ 0 := by
    have := h₂ k (by omega)
    rw [e4] at this
    exact right_ne_zero_of_mul this
  have hk3 : α + β + 2 * k ≠ 0 := by
    have := h₂ (2 * k) le_rfl
    rw [pochhammer_eq_pred_mul (by omega)] at this
    exact fun h => right_ne_zero_of_mul this (by push_cast; linear_combination h)
  have hcc : (-α - β - 2 * k) ≠ 0 := fun h => hk3 (by linear_combination -h)
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [e1, e2, e4] at hsum
  rw [e3]
  have hαk1 := left_ne_zero_of_mul hαk
  have hαk2 := right_ne_zero_of_mul hαk
  apply mul_left_cancel₀ hcc
  rw [hsum]
  field_simp
  ring

/-- The third nearly poised finite sum, with the removable α+β factor canceled.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.9.1(c), p. 429. -/
theorem nearly_poised_threeFTwo_third (α β : ℂ) (k : ℕ)
    (h₁ : ∀ j ≤ 2 * k, pochhammer (1 - α - 2 * k) j ≠ 0)
    (h₂ : ∀ j ≤ 2 * k, pochhammer (α + β + 1) j ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 1} 1 =
      if k = 0 then 1 else
        pochhammer (α + 1) k * pochhammer β k * ((2 * k).factorial : ℂ) /
          (pochhammer (α + β + 1) (k - 1) * k.factorial *
            pochhammer α (2 * k) * (α + β + 2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_zero]
  simp only [hk.ne', ↓reduceIte]
  have hb := h₁ _ le_rfl
  have hab := h₂ _ le_rfl
  have hp : ∀ (n : ℕ) (f : ℂ → ℂ), ContinuousAt f β →
      ContinuousAt (fun z => pochhammer (f z) n) β := fun n f hf =>
    (Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf
  have hα2 : pochhammer α (2 * k) ≠ 0 := by
    rw [two_mul, pochhammer_add, ← pochhammer_one_sub_sub_two_mul]; exact hb
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk1 : pochhammer (α + β + 1) (k - 1) ≠ 0 := h₂ _ (by omega)
  have hk3 : α + β + 2 * k ≠ 0 := by
    have := hab
    rw [pochhammer_eq_pred_mul (by omega)] at this
    exact fun h => right_ne_zero_of_mul this (by push_cast; linear_combination h)
  refine eq_of_eventually_nhdsNE
    (f := fun z => generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - z - 2 * k} {1 - α - 2 * k, α + z + 1} 1)
    (g := fun z => pochhammer (α + 1) k * pochhammer z k * ((2 * k).factorial : ℂ) /
        (pochhammer (α + z + 1) (k - 1) * k.factorial * pochhammer α (2 * k) * (α + z + 2 * k)))
    (continuousAt_truncated_three_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) hb hab) ?_ ?_
  · exact ((continuousAt_const.mul (hp k (fun z => z) (by fun_prop))).mul
      continuousAt_const).div ((((hp (k - 1) (fun z => α + z + 1) (by fun_prop)).mul
        continuousAt_const).mul continuousAt_const).mul (by fun_prop))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hk1 hf) hα2) hk3)
  · filter_upwards [nhdsWithin_le_nhds (eventually_pochhammer_ne_zero (f := fun z => α + z + 1)
      (by fun_prop) hab), eventually_nhdsNE_ne (-k) β] with z hz1 hz2
    exact nearly_poised_third_of_ne α z hk hb hz1 fun h => hz2 (by linear_combination h)

/-- The fourth nearly poised terminating sum. Andrews–Askey–Roy,
*Special Functions*, Theorem 8.9.1(d), p. 429. -/
theorem nearly_poised_threeFTwo_fourth (α β : ℂ) (k : ℕ)
    (h₁ : ∀ j ≤ 2 * k, pochhammer (1 - α - 2 * k) j ≠ 0)
    (h₂ : ∀ j ≤ 2 * k, pochhammer (α + β) j ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α, -α - β - 2 * k} {1 - α - 2 * k, α + β} 1 =
      pochhammer α k * pochhammer (β + 1) k * ((2 * k).factorial : ℂ) /
        (pochhammer (α + β) k * k.factorial * pochhammer α (2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_zero]
  have hb := h₁ _ le_rfl
  have hab := h₂ _ le_rfl
  have hp : ∀ (n : ℕ) (f : ℂ → ℂ), ContinuousAt f β →
      ContinuousAt (fun z => pochhammer (f z) n) β := fun n f hf =>
    (Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf
  have habk : pochhammer (α + β) k ≠ 0 := pochhammer_ne_zero_of_le (by omega) hab
  have hα2 : pochhammer α (2 * k) ≠ 0 := by
    rw [two_mul, pochhammer_add, ← pochhammer_one_sub_sub_two_mul]; exact hb
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine eq_of_eventually_nhdsNE
    (f := fun z => generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α, -α - z - 2 * k} {1 - α - 2 * k, α + z} 1)
    (g := fun z => pochhammer α k * pochhammer (z + 1) k * ((2 * k).factorial : ℂ) /
        (pochhammer (α + z) k * k.factorial * pochhammer α (2 * k)))
    (continuousAt_truncated_three_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) hb hab) ?_ ?_
  · exact ((continuousAt_const.mul (hp k (fun z => z + 1) (by fun_prop))).mul
      continuousAt_const).div (((hp k (fun z => α + z) (by fun_prop)).mul
        continuousAt_const).mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero habk hf) hα2)
  · filter_upwards [nhdsWithin_le_nhds (eventually_pochhammer_ne_zero (f := fun z => α + z)
      (by fun_prop) hab),
      eventually_nhdsNE_ne (-α - 2 * k) β] with z hz1 hz2
    exact nearly_poised_fourth_of_ne α z hk hb hz1 fun h => hz2 (by linear_combination h)

/-- The fifth nearly poised finite sum, after canceling its overlapping rising factorials.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.9.1(e), p. 429. -/
theorem nearly_poised_threeFTwo_fifth (α β : ℂ) (k : ℕ)
    (h₁ : ∀ j ≤ 2 * k, pochhammer (1 - α - 2 * k) j ≠ 0)
    (h₂ : ∀ j ≤ 2 * k, pochhammer (α + β + 2) j ≠ 0) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - β - 2 * k} {1 - α - 2 * k, α + β + 2} 1 =
      if k = 0 then 1 else
        pochhammer (α + 1) k * pochhammer (β + 1) k * ((2 * k).factorial : ℂ) *
          (α + β) * pochhammer (α + β + k + 1) (k - 1) /
          (k.factorial * pochhammer α (2 * k) * pochhammer (α + β + 2) (2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_zero]
  simp only [hk.ne', ↓reduceIte]
  have hb := h₁ _ le_rfl
  have hab := h₂ _ le_rfl
  have hp : ∀ (n : ℕ) (f : ℂ → ℂ), ContinuousAt f β →
      ContinuousAt (fun z => pochhammer (f z) n) β := fun n f hf =>
    (Polynomial.continuous (ascPochhammer ℂ n)).continuousAt.comp hf
  have hα2 : pochhammer α (2 * k) ≠ 0 := by
    rw [two_mul, pochhammer_add, ← pochhammer_one_sub_sub_two_mul]; exact hb
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine eq_of_eventually_nhdsNE
    (f := fun z => generalizedHypergeometricTruncated (2 * k)
      {-(2 * k : ℂ), α + 1, 1 - α - z - 2 * k} {1 - α - 2 * k, α + z + 2} 1)
    (g := fun z => pochhammer (α + 1) k * pochhammer (z + 1) k * ((2 * k).factorial : ℂ) *
        (α + z) * pochhammer (α + z + k + 1) (k - 1) /
        (k.factorial * pochhammer α (2 * k) * pochhammer (α + z + 2) (2 * k)))
    (continuousAt_truncated_three_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) hb hab) ?_ ?_
  · exact ((((continuousAt_const.mul (hp k (fun z => z + 1) (by fun_prop))).mul
      continuousAt_const).mul (by fun_prop)).mul
        (hp (k - 1) (fun z => α + z + k + 1) (by fun_prop))).div
      ((continuousAt_const.mul continuousAt_const).mul
        (hp (2 * k) (fun z => α + z + 2) (by fun_prop)))
      (mul_ne_zero (mul_ne_zero hf hα2) hab)
  · filter_upwards [nhdsWithin_le_nhds (eventually_pochhammer_ne_zero (f := fun z => α + z + 2)
      (by fun_prop) hab), eventually_nhdsNE_ne (-k - 1) β] with z hz1 hz2
    exact nearly_poised_fifth_of_ne α z hk hb hz1 fun h => hz2 (by linear_combination h)

end DLMF.Selberg
