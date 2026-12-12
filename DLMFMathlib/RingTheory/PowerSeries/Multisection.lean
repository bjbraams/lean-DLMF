/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Multisection of formal power series

For `f = ∑ aₙ Xⁿ` and `0 ≤ j < p`, the `j`-th `p`-multisection of `f` is `∑ₙ a_{pn+j} Xⁿ`. Every
power series is the sum `f = ∑_{j<p} Xʲ · expand p (multisection p j f)` of its multisections,
and the multisections are linear over series in `Xᵖ`. The file also records that `expand p` is
injective, that `rescale z` fixes series in `Xᵖ` when `zᵖ = 1`, and that `rescale` and `expand`
preserve infinite products in the pi topology.

## Main definitions

* `PowerSeries.multisection p j f`: the series `∑ₙ a_{pn+j} Xⁿ`.

## Main results

* `PowerSeries.eq_sum_multisection`: `f = ∑_{j<p} Xʲ · expand p (multisection p j f)`.
* `PowerSeries.multisection_mul_expand`: `multisection p j (f · expand p h) =
  multisection p j f · h` for `j < p`.
* `PowerSeries.expand_injective`, `PowerSeries.rescale_expand_of_pow_eq_one`.
* `PowerSeries.WithPiTopology.hasProd_rescale`, `PowerSeries.WithPiTopology.hasProd_expand`.
-/

public section

noncomputable section

open Finset

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The `j`-th `p`-multisection `∑ₙ a_{pn+j} Xⁿ` of `f = ∑ aₙ Xⁿ`. -/
def multisection (p j : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (p * n + j) f

/-- The coefficients of `multisection p j f`. -/
@[simp]
theorem coeff_multisection (p j n : ℕ) (f : R⟦X⟧) :
    coeff n (multisection p j f) = coeff (p * n + j) f := by
  simp [multisection]

/-- `multisection p j` is additive. -/
theorem multisection_add (p j : ℕ) (f g : R⟦X⟧) :
    multisection p j (f + g) = multisection p j f + multisection p j g := by
  ext n; simp

/-- `multisection p j` commutes with finite sums. -/
theorem multisection_sum (p j : ℕ) (s : Finset ℕ) (f : ℕ → R⟦X⟧) :
    multisection p j (∑ i ∈ s, f i) = ∑ i ∈ s, multisection p j (f i) := by
  ext n; simp [map_sum]

/-- Coefficients of `Xⁱ · expand p h`. -/
theorem coeff_X_pow_mul_expand (p : ℕ) [NeZero p] (i m : ℕ) (h : R⟦X⟧) :
    coeff m (X ^ i * expand p (NeZero.ne p) h) =
      if i ≤ m ∧ p ∣ m - i then coeff ((m - i) / p) h else 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  by_cases hi : i ≤ m
  · by_cases hp : p ∣ m - i
    · obtain ⟨c, hc⟩ := hp
      simp [hi, hc, coeff_expand_mul, Nat.mul_div_cancel_left c (Nat.pos_of_neZero p)]
    · simp [hi, hp, coeff_expand_of_not_dvd _ _ _ hp]
  · simp [hi]

/-- `multisection p j (Xⁱ · expand p h) = X^{i/p} h` if `i ≡ j (mod p)`, and `0` otherwise
(`j < p`). -/
theorem multisection_X_pow_mul_expand {p j : ℕ} [NeZero p] (hj : j < p) (i : ℕ) (h : R⟦X⟧) :
    multisection p j (X ^ i * expand p (NeZero.ne p) h) =
      if i % p = j then X ^ (i / p) * h else 0 := by
  have hi := Nat.div_add_mod i p
  ext n
  rw [coeff_multisection, coeff_X_pow_mul_expand]
  split_ifs with h1 h2 h2
  · have hq : i / p ≤ n := by
      by_contra hq
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (not_le.mp hq))
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
    have e : p * n + j - i = p * d := by rw [hd, Nat.mul_add]; omega
    rw [coeff_X_pow_mul', ite_eq_left hq, e, Nat.mul_div_cancel_left d (Nat.pos_of_neZero p),
      show n - i / p = d by omega]
  · exfalso
    obtain ⟨hle, hd⟩ := h1
    have hm := (Nat.modEq_iff_dvd' hle).mpr hd
    rw [Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hm
    exact h2 hm
  · rw [coeff_X_pow_mul', ite_eq_right]
    intro hq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
    refine h1 ⟨?_, ⟨d, ?_⟩⟩
    · rw [hd, Nat.mul_add]; omega
    · rw [hd, Nat.mul_add]; omega
  · simp

/-- The `p`-dissection `f = ∑_{i<p} Xⁱ · expand p (multisection p i f)`. -/
theorem eq_sum_multisection (p : ℕ) [NeZero p] (f : R⟦X⟧) :
    f = ∑ i ∈ range p, X ^ i * expand p (NeZero.ne p) (multisection p i f) := by
  ext m
  have hm := Nat.div_add_mod m p
  have hlt := Nat.mod_lt m (Nat.pos_of_neZero p)
  rw [map_sum, Finset.sum_eq_single (m % p)]
  · rw [coeff_X_pow_mul_expand, ite_eq_left ⟨Nat.mod_le _ _, ⟨m / p, by omega⟩⟩,
      coeff_multisection, show m - m % p = p * (m / p) by omega,
      Nat.mul_div_cancel_left _ (Nat.pos_of_neZero p), hm]
  · intro i hi hne
    simp only [mem_range] at hi
    rw [coeff_X_pow_mul_expand, ite_eq_right]
    rintro ⟨h1, h2⟩
    have := (Nat.modEq_iff_dvd' h1).mpr h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
    exact hne this
  · intro h; simp at h; omega

/-- `multisection p j (f · expand p h) = multisection p j f · h` for `j < p`. -/
theorem multisection_mul_expand {p j : ℕ} [NeZero p] (hj : j < p) (f h : R⟦X⟧) :
    multisection p j (f * expand p (NeZero.ne p) h) = multisection p j f * h := by
  conv_lhs => rw [eq_sum_multisection p f]
  rw [sum_mul, multisection_sum, Finset.sum_eq_single j]
  · rw [mul_assoc, ← map_mul, multisection_X_pow_mul_expand hj,
      ite_eq_left (Nat.mod_eq_of_lt hj), Nat.div_eq_of_lt hj, pow_zero, one_mul]
  · intro i hi hne
    simp only [mem_range] at hi
    rw [mul_assoc, ← map_mul, multisection_X_pow_mul_expand hj, ite_eq_right]
    rw [Nat.mod_eq_of_lt hi]; exact hne
  · intro h; simp at h; omega

/-- `expand p` is injective. -/
theorem expand_injective (p : ℕ) [NeZero p] :
    Function.Injective (expand p (NeZero.ne p) : R⟦X⟧ → R⟦X⟧) := by
  intro a b h
  ext n
  have := congrArg (coeff (p * n)) h
  simpa [coeff_expand_mul] using this

/-- `rescale z` fixes series in `Xᵖ` when `zᵖ = 1`. -/
theorem rescale_expand_of_pow_eq_one (p : ℕ) [NeZero p] {z : R} (hz : z ^ p = 1) (h : R⟦X⟧) :
    rescale z (expand p (NeZero.ne p) h) = expand p (NeZero.ne p) h := by
  ext n
  rw [coeff_rescale]
  by_cases hp : p ∣ n
  · obtain ⟨m, rfl⟩ := hp
    rw [pow_mul, hz, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hp, mul_zero]

namespace WithPiTopology

variable [TopologicalSpace R] [IsTopologicalRing R]

open scoped PowerSeries.WithPiTopology

/-- A ring endomorphism of `R⟦X⟧` acting on each coefficient as a multiple of one coefficient
maps infinite products to infinite products (pi topology). -/
theorem hasProd_map_of_coeff (F : R⟦X⟧ →+* R⟦X⟧)
    (hF : ∀ n, ∃ m c, ∀ x, coeff n (F x) = c * coeff m x) {f : ℕ → R⟦X⟧} {a : R⟦X⟧}
    (h : HasProd f a) : HasProd (fun i => F (f i)) (F a) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => by
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro n
    obtain ⟨m, c, hc⟩ := hF n
    simp only [hc]
    exact ((continuous_coeff R m).tendsto x).const_mul c
  exact h.map F hc

/-- `rescale z` preserves infinite products in the pi topology. -/
theorem hasProd_rescale (z : R) {f : ℕ → R⟦X⟧} {a : R⟦X⟧} (h : HasProd f a) :
    HasProd (fun i => rescale z (f i)) (rescale z a) :=
  hasProd_map_of_coeff _ (fun n => ⟨n, z ^ n, fun x => coeff_rescale x z n⟩) h

/-- `expand p` preserves infinite products in the pi topology. -/
theorem hasProd_expand (p : ℕ) [NeZero p] {f : ℕ → R⟦X⟧} {a : R⟦X⟧} (h : HasProd f a) :
    HasProd (fun i => expand p (NeZero.ne p) (f i)) (expand p (NeZero.ne p) a) := by
  refine hasProd_map_of_coeff (expand p (NeZero.ne p)).toRingHom (fun n => ?_) h
  by_cases hp : p ∣ n
  · obtain ⟨m, rfl⟩ := hp
    exact ⟨m, 1, fun x => by simp [coeff_expand_mul]⟩
  · exact ⟨0, 0, fun x => by simp [coeff_expand_of_not_dvd _ _ _ hp]⟩

end WithPiTopology

end PowerSeries
