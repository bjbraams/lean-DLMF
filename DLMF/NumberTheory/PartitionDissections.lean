/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Partitions
import DLMF.NumberTheory.PartitionCongruences
import DLMF.NumberTheory.RamanujanCongruences
public import DLMFMathlib.RingTheory.PowerSeriesEvaluation
import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.RingTheory.PowerSeries.Expand
public import DLMF.NumberTheory.Basic.GeneratingFunctions
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ramanujan's dissections and the congruence modulo eleven

Ramanujan's five- and seven-dissections of the partition generating function and the
partition congruence modulo eleven (Andrews, Askey and Roy, *Special Functions*, §11.7). Here
`p(n)` is `DLMF.Partitions.partitionFunction n`, Euler's function `f(q) = ∏_{m ≥ 1} (1 - qᵐ)` is
`eulerReciprocal q`, and its formal counterpart in `ℤ⟦X⟧` is `pentagonalSeries ℤ`.

The analytic five-dissection is DLMF 27.14.15, `hasSum_partitionFunction_five` in
`DLMF.NumberTheory.Partitions`; the congruences modulo five and seven are
`DLMF.NumberTheory.RamanujanCongruences.five_dvd_card_partition` and
`DLMF.NumberTheory.RamanujanCongruences.seven_dvd_card_partition`.

## Main results

* `partitionPowerSeries_five_dissection`: the formal five-dissection
  `(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵` in `ℤ⟦X⟧`.
* `hasSum_partitionFunction_seven`, `partitionPowerSeries_seven_dissection`: the analytic and the
  formal seven-dissection.
* `eleven_dvd_card_partition`: `p(11n + 6) ≡ 0 (mod 11)`, derived from
  `DLMF.NumberTheory.ramanujan_mod_eleven`.
* `hasSumAt_mk_partitionFunction_mul_add`, `hasSumAt_expand`,
  `eulerFunction_ne_zero_of_norm_lt_one`: evaluation of the series `∑ p(an + b) xⁿ` and of
  expanded series in the unit disc, used to pass from the formal dissections to the analytic ones.
-/

public section

namespace DLMF.NumberTheory

open DLMF.Partitions PowerSeries Finset

/-! ### Evaluation of partition series (helpers) -/

section Helpers
open scoped PowerSeries.WithPiTopology

/-- Generating function of partitions with parts `≤ N` as a finite product. -/
theorem mk_card_restricted_le_eq_prod_geomSeriesOnMultiples (N : ℕ) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n (· ≤ N)).card : ℤ)) =
      ∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1) := by
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ N)]
  rw [tprod_eq_prod (s := range N) (fun i hi ↦ by
    simp at hi; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])]
  refine prod_congr rfl fun i hi ↦ ?_
  simp only [show i + 1 ≤ N by simp at hi; omega, ite_true]
  have h1 : (∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  have h2 := PowerSeries.geomSeriesOnMultiples_mul_one_sub_X_pow (Nat.succ_pos i)
  have hne : (1 - X ^ (i + 1) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp at this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- The coefficients `n ≤ N` of `∏_{m ≤ N} 1/(1 - Xᵐ)` are `p(n)`. -/
theorem coeff_prod_geomSeriesOnMultiples {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1)) = partitionFunction n := by
  rw [← mk_card_restricted_le_eq_prod_geomSeriesOnMultiples, coeff_mk, Nat.Partition.restricted]
  congr 1
  rw [Finset.filter_true_of_mem fun p _ i hi ↦ (Nat.Partition.le_of_mem_parts hi).trans hn]
  rfl

/-- `∏_{m ≤ N} (1 - tᵐ)⁻¹ ≤ exp(1/(1 - t)²)` for `0 ≤ t < 1`. -/
theorem prod_inv_one_sub_pow_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (N : ℕ) :
    ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ ≤ Real.exp (1 / (1 - t) ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  calc ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ ≤ ∏ i ∈ range N, Real.exp (t ^ i / (1 - t)) := by
        apply prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have : t ^ (i + 1) < 1 := pow_lt_one₀ ht0 ht (by omega)
          exact inv_nonneg.mpr (by linarith)
        · have hu : t ^ (i + 1) ≤ t := pow_le_of_le_one ht0 ht.le (by omega)
          have hd : 0 < 1 - t ^ (i + 1) := by linarith
          calc (1 - t ^ (i + 1))⁻¹ = t ^ (i + 1) / (1 - t ^ (i + 1)) + 1 := by
                field_simp; ring
            _ ≤ Real.exp (t ^ (i + 1) / (1 - t ^ (i + 1))) := Real.add_one_le_exp _
            _ ≤ Real.exp (t ^ i / (1 - t)) := by
                apply Real.exp_le_exp.mpr
                rw [div_le_div_iff₀ hd h1t]
                have : t ^ (i + 1) = t * t ^ i := by ring
                have hti : 0 ≤ t ^ i := pow_nonneg ht0 _
                have hti1 : t ^ (i + 1) ≤ t ^ i := pow_le_pow_of_le_one ht0 ht.le (by omega)
                nlinarith
    _ = Real.exp (∑ i ∈ range N, t ^ i / (1 - t)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - t) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← sum_div]
        have : ∑ i ∈ range N, t ^ i ≤ 1 / (1 - t) := by
          simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) ht0 ht
        calc (∑ i ∈ range N, t ^ i) / (1 - t) ≤ (1 / (1 - t)) / (1 - t) := by gcongr
          _ = 1 / (1 - t) ^ 2 := by field_simp

/-- `∑ p(n) tⁿ` converges for `0 ≤ t < 1`. -/
theorem summable_partitionFunction_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    Summable fun n ↦ (partitionFunction n : ℝ) * t ^ n := by
  refine summable_of_sum_range_le (c := Real.exp (1 / (1 - t) ^ 2))
    (fun n ↦ by positivity) fun N ↦ ?_
  set Q := ∏ i ∈ range N, PowerSeries.geomSeriesOnMultiples (i + 1)
  have hx : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht
  have hQ : PowerSeries.HasSumAt Q (t : ℂ) (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹) :=
    PowerSeries.HasSumAt.prod _ fun i _ ↦ PowerSeries.hasSumAt_geomSeriesOnMultiples
        (Nat.succ_pos i) hx
  have hre := Complex.hasSum_re (PowerSeries.hasSumAt_int_iff.mp hQ)
  have hv : (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹).re = ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ := by
    rw [show (∏ i ∈ range N, (1 - (t : ℂ) ^ (i + 1))⁻¹) =
      ((∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hv] at hre
  have hterm : ∀ n, ((((coeff n Q : ℤ) : ℂ) * (t : ℂ) ^ n)).re = ((coeff n Q : ℤ) : ℝ) * t ^ n := by
    intro n
    rw [show (((coeff n Q : ℤ) : ℂ) * (t : ℂ) ^ n) = ((((coeff n Q : ℤ) : ℝ) * t ^ n : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  simp only [hterm] at hre
  have hnn : ∀ n, 0 ≤ ((coeff n Q : ℤ) : ℝ) * t ^ n := by
    intro n
    have : coeff n Q = ((Nat.Partition.restricted n (· ≤ N)).card : ℤ) := by
      simp only [Q]; rw [← mk_card_restricted_le_eq_prod_geomSeriesOnMultiples, coeff_mk]
    rw [this]; positivity
  calc ∑ n ∈ range N, (partitionFunction n : ℝ) * t ^ n
      = ∑ n ∈ range N, ((coeff n Q : ℤ) : ℝ) * t ^ n := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [coeff_prod_geomSeriesOnMultiples (by simp at hn; omega)]; simp
    _ ≤ ∏ i ∈ range N, (1 - t ^ (i + 1))⁻¹ := sum_le_hasSum _ (fun n _ ↦ hnn n) hre
    _ ≤ _ := prod_inv_one_sub_pow_le_exp ht0 ht N

/-- Evaluation commutes with `expand`: if `P` has sum `s` at `x ^ p`, then `expand p P` has
sum `s` at `x`. -/
theorem hasSumAt_expand {p : ℕ} (hp : p ≠ 0) {P : PowerSeries ℤ} {x s : ℂ}
    (h : HasSumAt P (x ^ p) s) : HasSumAt (expand p hp P) x s := by
  rw [hasSumAt_iff] at h ⊢
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
  rw [← hinj.hasSum_iff fun n hn ↦ ?_]
  · convert h using 2 with n
    simp [coeff_expand_mul, pow_mul]
  · rw [coeff_expand_of_not_dvd p hp _ fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩]
    simp

/-- The series `∑ p(a n + b) xⁿ` converges absolutely for `‖x‖ < 1`, `a > 0`. -/
theorem hasSumAt_mk_partitionFunction_mul_add {a : ℕ} (ha : 0 < a) (b : ℕ) {x : ℂ}
    (hx : ‖x‖ < 1) :
    HasSumAt (PowerSeries.mk fun n ↦ (partitionFunction (a * n + b) : ℤ)) x
      (∑' n, (partitionFunction (a * n + b) : ℂ) * x ^ n) := by
  set t := ‖x‖
  set u : ℝ := max t (1 / 2)
  have hu0 : 0 < u := lt_max_of_lt_right (by norm_num)
  have hu1 : u < 1 := max_lt hx (by norm_num)
  set s : ℝ := u ^ (1 / (a : ℝ))
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hs1 : s < 1 := Real.rpow_lt_one hu0.le hu1 (by positivity)
  have hsa : s ^ a = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have hsum : Summable fun n ↦ (partitionFunction (a * n + b) : ℝ) * s ^ (a * n + b) :=
    (summable_partitionFunction_mul_pow hs0.le hs1).comp_injective fun m n h ↦
      Nat.eq_of_mul_eq_mul_left ha (by simpa using h)
  have hnorm : Summable fun n ↦ ‖((partitionFunction (a * n + b) : ℤ) : ℂ) * x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum.mul_right (s ^ b)⁻¹)
    rw [norm_mul, norm_pow, Complex.norm_intCast, Int.cast_natCast, Nat.abs_cast, pow_add,
      pow_mul, hsa, mul_assoc, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    gcongr
    exact le_max_left _ _
  rw [hasSumAt_int_iff]
  simp only [coeff_mk] at hnorm ⊢
  simpa using hnorm.of_norm.hasSum

/-- Formal identity `(∑ p(n) Xⁿ) ∏ (1 - Xᵐ) = 1` in `ℤ⟦X⟧`. -/
theorem mk_partitionFunction_mul_pentagonalSeries :
    (PowerSeries.mk fun n ↦ (partitionFunction n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ ↦ True)
  have h2 : (PowerSeries.mk fun n ↦ (partitionFunction n : ℤ)) = PowerSeries.mk fun n ↦
      ((Nat.Partition.restricted n (fun _ ↦ True)).card : ℤ) := by
    ext n; simp [Nat.Partition.restricted, partitionFunction]
  rw [h2, h1, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]
  simp only [ite_true]
  rw [← Multipliable.tprod_mul ?_ (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)]
  · convert tprod_one with i
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)

/-- Euler's function does not vanish in the unit disc. -/
theorem eulerFunction_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : eulerFunction x ≠ 0 := by
  have h := (hasSumAt_mk_partitionFunction_mul_add one_pos 0 hx).mul
    (RamanujanCongruences.hasSumAt_pentagonalSeries hx)
  simp only [one_mul, add_zero] at h
  rw [mk_partitionFunction_mul_pentagonalSeries] at h
  have h1 := h.unique (hasSumAt_one x)
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end Helpers

/-! ### Dissections of power series

The `p`-dissection operator and generic facts on infinite products in `ℂ⟦X⟧`, used by the
five- and seven-dissections below. -/

namespace Dissection

open DLMF.Partitions PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- The `j`-th component of the `p`-dissection: `∑ₙ a_{pn+j} Xⁿ` for `f = ∑ aₙ Xⁿ`. -/
private noncomputable def sect (p j : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (p * n + j) f

/-- The coefficients of `sect p j f`. -/
private theorem coeff_sect (p j n : ℕ) (f : R⟦X⟧) : coeff n (sect p j f) = coeff (p * n + j) f := by
  simp [sect]

/-- `sect p j` is additive. -/
private theorem sect_add (p j : ℕ) (f g : R⟦X⟧) : sect p j (f + g) = sect p j f + sect p j g := by
  ext n; simp [coeff_sect]

/-- `sect p j` commutes with finite sums. -/
private theorem sect_sum (p j : ℕ) (s : Finset ℕ) (f : ℕ → R⟦X⟧) :
    sect p j (∑ i ∈ s, f i) = ∑ i ∈ s, sect p j (f i) := by
  ext n; simp [coeff_sect, map_sum]

/-- Coefficients of `X^i · expand p h`. -/
private theorem coeff_X_pow_mul_expand (p : ℕ) [NeZero p] (i m : ℕ) (h : R⟦X⟧) :
    coeff m (X ^ i * expand p (NeZero.ne p) h) =
      if i ≤ m ∧ p ∣ m - i then coeff ((m - i) / p) h else 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  by_cases hi : i ≤ m
  · by_cases hp : p ∣ m - i
    · obtain ⟨c, hc⟩ := hp
      simp [hi, hc, coeff_expand_mul, Nat.mul_div_cancel_left c (Nat.pos_of_neZero p)]
    · simp [hi, hp, coeff_expand_of_not_dvd _ _ _ hp]
  · simp [hi]

/-- `sect j (X^i · expand p h) = X^{i/p} h` if `i ≡ j (mod p)`, else `0` (`j < p`). -/
private theorem sect_X_pow_mul_expand {p j : ℕ} [NeZero p] (hj : j < p) (i : ℕ) (h : R⟦X⟧) :
    sect p j (X ^ i * expand p (NeZero.ne p) h) =
      if i % p = j then X ^ (i / p) * h else 0 := by
  have hi := Nat.div_add_mod i p
  ext n
  rw [coeff_sect, coeff_X_pow_mul_expand]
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

/-- The `p`-dissection `f = ∑_{i<p} X^i · expand p (sect p i f)`. -/
private theorem eq_sum_sect (p : ℕ) [NeZero p] (f : R⟦X⟧) :
    f = ∑ i ∈ range p, X ^ i * expand p (NeZero.ne p) (sect p i f) := by
  ext m
  have hm := Nat.div_add_mod m p
  have hlt := Nat.mod_lt m (Nat.pos_of_neZero p)
  rw [map_sum, Finset.sum_eq_single (m % p)]
  · rw [coeff_X_pow_mul_expand, ite_eq_left ⟨Nat.mod_le _ _, ⟨m / p, by omega⟩⟩, coeff_sect,
      show m - m % p = p * (m / p) by omega, Nat.mul_div_cancel_left _ (Nat.pos_of_neZero p), hm]
  · intro i hi hne
    simp only [mem_range] at hi
    rw [coeff_X_pow_mul_expand, ite_eq_right]
    rintro ⟨h1, h2⟩
    have := (Nat.modEq_iff_dvd' h1).mpr h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
    exact hne this
  · intro h; simp at h; omega

/-- `sect p j (f · expand p h) = sect p j f · h`. -/
private theorem sect_mul_expand {p j : ℕ} [NeZero p] (hj : j < p) (f h : R⟦X⟧) :
    sect p j (f * expand p (NeZero.ne p) h) = sect p j f * h := by
  conv_lhs => rw [eq_sum_sect p f]
  rw [sum_mul, sect_sum, Finset.sum_eq_single j]
  · rw [mul_assoc, ← map_mul, sect_X_pow_mul_expand hj, ite_eq_left (Nat.mod_eq_of_lt hj),
      Nat.div_eq_of_lt hj, pow_zero, one_mul]
  · intro i hi hne
    simp only [mem_range] at hi
    rw [mul_assoc, ← map_mul, sect_X_pow_mul_expand hj, ite_eq_right]
    rw [Nat.mod_eq_of_lt hi]; exact hne
  · intro h; simp at h; omega

/-- `n ↦ n(n+1)/2` is injective. -/
private lemma injective_tri : Function.Injective fun n : ℕ => n * (n + 1) / 2 := by
  refine StrictMono.injective (strictMono_nat_of_lt_succ fun n => ?_)
  have h1 := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (n + 1)).two_dvd
  nlinarith

/-- Twice a triangular number. -/
private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- `expand p` is injective. -/
private theorem injective_expand {A : Type*} [CommRing A] (p : ℕ) [NeZero p] :
    Function.Injective (expand p (NeZero.ne p) : A⟦X⟧ → A⟦X⟧) := by
  intro a b h
  ext n
  have := congrArg (coeff (p * n)) h
  simpa [coeff_expand_mul] using this

/-- `rescale z` fixes series in `Xᵖ` when `zᵖ = 1`. -/
private theorem rescale_expand (p : ℕ) [NeZero p] {z : ℂ} (hz : z ^ p = 1) (h : ℂ⟦X⟧) :
    rescale z (expand p (NeZero.ne p) h) = expand p (NeZero.ne p) h := by
  ext n
  rw [coeff_rescale]
  by_cases hp : p ∣ n
  · obtain ⟨m, rfl⟩ := hp
    rw [pow_mul, hz, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hp, mul_zero]

/-- The integer pentagonal series maps to the complex one. -/
private theorem map_pentagonalSeries :
    PowerSeries.map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    simp
  · simp [coeff_pentagonalSeries_eq_zero ℤ h, coeff_pentagonalSeries_eq_zero ℂ h]

section Topology

open PowerSeries.WithPiTopology

/-- A ring endomorphism of `ℂ⟦X⟧` acting on each coefficient as a multiple of one coefficient
maps infinite products to infinite products (pi topology). -/
private theorem hasProd_map_of_coeff (F : ℂ⟦X⟧ →+* ℂ⟦X⟧)
    (hF : ∀ n, ∃ m c, ∀ x, coeff n (F x) = c * coeff m x) {f : ℕ → ℂ⟦X⟧} {a : ℂ⟦X⟧}
    (h : HasProd f a) : HasProd (fun i => F (f i)) (F a) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => by
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro n
    obtain ⟨m, c, hc⟩ := hF n
    simp only [hc]
    exact ((continuous_coeff ℂ m).tendsto x).const_mul c
  exact h.map F hc

/-- `rescale z` preserves infinite products in the pi topology. -/
private theorem hasProd_rescale (z : ℂ) {f : ℕ → ℂ⟦X⟧} {a : ℂ⟦X⟧} (h : HasProd f a) :
    HasProd (fun i => rescale z (f i)) (rescale z a) :=
  hasProd_map_of_coeff _ (fun n => ⟨n, z ^ n, fun x => coeff_rescale x z n⟩) h

/-- `expand p` preserves infinite products in the pi topology. -/
private theorem hasProd_expand (p : ℕ) [NeZero p] {f : ℕ → ℂ⟦X⟧} {a : ℂ⟦X⟧} (h : HasProd f a) :
    HasProd (fun i => expand p (NeZero.ne p) (f i)) (expand p (NeZero.ne p) a) := by
  refine hasProd_map_of_coeff (expand p (NeZero.ne p)).toRingHom (fun n => ?_) h
  by_cases hp : p ∣ n
  · obtain ⟨m, rfl⟩ := hp
    exact ⟨m, 1, fun x => by simp [coeff_expand_mul]⟩
  · exact ⟨0, 0, fun x => by simp [coeff_expand_of_not_dvd _ _ _ hp]⟩

/-- `E(Xᵖ) = ∏ (1 - X^{p(n+1)})` over `ℂ`. -/
private theorem hasProd_expand_pentagonal (p : ℕ) [NeZero p] :
    HasProd (fun n : ℕ => (1 - X ^ (p * (n + 1)) : ℂ⟦X⟧))
      (expand p (NeZero.ne p) (pentagonalSeries ℂ)) := by
  convert hasProd_expand p (hasProd_one_sub_X_pow ℂ) using 2 with n
  simp [expand_X, ← pow_mul]

end Topology

end Dissection

/-! ### The formal five-dissection (proof)

Route (Andrews–Askey–Roy §11.7 / Hirschhorn): dissect Euler's product
`E = U(X⁵) - X E(X²⁵) - X² V(X⁵)` (pentagonal numbers mod 5), get `U V = E(X⁵)²` from the class
`3 (mod 5)` of Jacobi's `E³`, compute the norm `∏_{ζ⁵=1} E(ζX)` once from the product formula and
once from the dissection, and invert `E` with the norm form. -/

namespace FiveDissection

open DLMF.Partitions PowerSeries Finset

open Dissection

/-! ### The five-dissection of Euler's product -/

/-- Residues of pentagonal numbers modulo 5. -/
private lemma zmod_pentagonal (a b : ZMod 5) (h : 2 * b = a * (3 * a - 1)) :
    b ≠ 3 ∧ b ≠ 4 ∧ (b = 1 → a = 1) := by
  revert a b; decide

/-- Pentagonal numbers are `≢ 3, 4 (mod 5)`, and `≡ 1` only for indices `≡ 1 (mod 5)`. -/
private lemma pentagonal_mod_five (k : ℤ) :
    pentagonal k % 5 ≠ 3 ∧ pentagonal k % 5 ≠ 4 ∧ (pentagonal k % 5 = 1 → k % 5 = 1) := by
  have h := congrArg (fun z : ℤ => (z : ZMod 5)) (two_mul_natCast_pentagonal k)
  push_cast at h
  obtain ⟨h3, h4, h1⟩ := zmod_pentagonal _ _ h
  refine ⟨fun e => h3 ?_, fun e => h4 ?_, fun e => ?_⟩
  · rw [← ZMod.natCast_mod, e]; rfl
  · rw [← ZMod.natCast_mod, e]; rfl
  · have := h1 (by rw [← ZMod.natCast_mod, e]; rfl)
    have h' : ((k : ZMod 5)) = ((1 : ℤ) : ZMod 5) := by simpa using this
    rw [ZMod.intCast_eq_intCast_iff'] at h'
    simpa using h'

/-- `pentagonal (1 - 5j) = 25 pentagonal j + 1`. -/
private lemma pentagonal_one_sub_five_mul (j : ℤ) :
    pentagonal (1 - 5 * j) = 25 * pentagonal j + 1 := by
  have h1 := two_mul_natCast_pentagonal (1 - 5 * j)
  have h2 := two_mul_natCast_pentagonal j
  have : 2 * (pentagonal (1 - 5 * j) : ℤ) = 2 * (25 * pentagonal j + 1) := by
    linear_combination h1 - 25 * h2
  omega

/-- The components of Euler's product in the classes `3, 4 (mod 5)` vanish. -/
private theorem sect_pentagonalSeries_eq_zero {j : ℕ} (hj : j = 3 ∨ j = 4) :
    sect 5 j (pentagonalSeries ℤ) = 0 := by
  ext n
  rw [coeff_sect, map_zero, coeff_pentagonalSeries_eq_zero ℤ]
  rintro ⟨k, hk⟩
  have := pentagonal_mod_five k
  rw [hk] at this
  omega

/-- The component of Euler's product in the class `1 (mod 5)` is `-f(X⁵)`. -/
private theorem sect_one_pentagonalSeries :
    sect 5 1 (pentagonalSeries ℤ) = -expand 5 (by norm_num) (pentagonalSeries ℤ) := by
  ext n
  rw [coeff_sect, map_neg]
  by_cases h : ∃ k, pentagonal k = 5 * n + 1
  · obtain ⟨k, hk⟩ := h
    have hk5 := (pentagonal_mod_five k).2.2 (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = 1 - 5 * j := ⟨(1 - k) / 5, by omega⟩
    rw [pentagonal_one_sub_five_mul] at hk
    obtain rfl : n = 5 * pentagonal j := by omega
    rw [← hk, ← pentagonal_one_sub_five_mul, coeff_pentagonalSeries_pentagonal, coeff_expand_mul,
      coeff_pentagonalSeries_pentagonal]
    have e : (1 - 5 * j).negOnePow = -j.negOnePow := by
      rw [show 1 - 5 * j = 2 * (-3 * j) + (j + 1) by ring, Int.negOnePow_add,
        Int.negOnePow_two_mul, one_mul, Int.negOnePow_succ]
    rw [e]; simp
  · push Not at h
    rw [coeff_pentagonalSeries_eq_zero ℤ (by rintro ⟨k, hk⟩; exact h k hk)]
    by_cases h5 : 5 ∣ n
    · obtain ⟨c, rfl⟩ := h5
      rw [coeff_expand_mul, coeff_pentagonalSeries_eq_zero ℤ, neg_zero]
      rintro ⟨j, hj⟩
      exact h (1 - 5 * j) (by rw [pentagonal_one_sub_five_mul, hj]; ring)
    · rw [coeff_expand_of_not_dvd _ _ _ h5, neg_zero]

/-! ### The class `3 (mod 5)` of Jacobi's series -/

/-- `T(5m + 2) = 25 T(m) + 3`. -/
private lemma tri_five_mul_add_two (m : ℕ) :
    (5 * m + 2) * (5 * m + 2 + 1) / 2 = 25 * (m * (m + 1) / 2) + 3 := by
  have h1 := two_mul_tri m
  have h2 := two_mul_tri (5 * m + 2)
  have : (5 * m + 2) * (5 * m + 2 + 1) = 25 * (m * (m + 1)) + 6 := by ring
  omega

/-- A residue computation in `ZMod 5` for triangular numbers. -/
private lemma zmod_tri (a b : ZMod 5) (h : 2 * b = a * (a + 1)) (hb : b = 3) : a = 2 := by
  revert a b; decide

/-- Triangular numbers `≡ 3 (mod 5)` have index `≡ 2 (mod 5)`. -/
private lemma tri_mod_five {a n : ℕ} (h : a * (a + 1) / 2 = 5 * n + 3) : a % 5 = 2 := by
  have h2 := two_mul_tri a
  rw [h] at h2
  have h' := congrArg (fun z : ℕ => (z : ZMod 5)) h2
  push_cast at h'
  have := zmod_tri _ _ h' (by rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, zero_add])
  rw [← ZMod.natCast_mod a 5] at this
  have h5 : a % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : a % 5 <;> simp_all <;> revert this <;> decide

open RamanujanCongruences in
/-- The class `3 (mod 5)` of Jacobi's series is `5 J(X⁵)`. -/
private theorem sect_three_jacobiCubeSeries :
    sect 5 3 jacobiCubeSeries = 5 * expand 5 (by norm_num) jacobiCubeSeries := by
  ext n
  rw [coeff_sect, show (5 : ℤ⟦X⟧) = C 5 by rfl, coeff_C_mul]
  simp only [jacobiCubeSeries]
  by_cases h : ∃ a, a * (a + 1) / 2 = 5 * n + 3
  · obtain ⟨a, ha⟩ := h
    have ha5 := tri_mod_five ha
    obtain ⟨m, rfl⟩ : ∃ m, a = 5 * m + 2 := ⟨a / 5, by omega⟩
    rw [tri_five_mul_add_two] at ha
    obtain rfl : n = 5 * (m * (m + 1) / 2) := by omega
    rw [coeff_expand_mul, coeff_mk, coeff_mk, ← ha, ← tri_five_mul_add_two,
      injective_tri.extend_apply, injective_tri.extend_apply]
    push_cast
    rw [pow_add, pow_mul]
    norm_num
    ring
  · push Not at h
    rw [coeff_mk, Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; exact h a ha)]
    by_cases h5 : 5 ∣ n
    · obtain ⟨c, rfl⟩ := h5
      rw [coeff_expand_mul, coeff_mk, Function.extend_apply']
      · simp
      rintro ⟨m, hm⟩
      exact h (5 * m + 2) (by rw [tri_five_mul_add_two, hm]; ring)
    · rw [coeff_expand_of_not_dvd _ _ _ h5, mul_zero]; rfl

/-! ### The relation `U V = G²` -/

local notation "E" => pentagonalSeries ℤ
local notation "e5" => expand 5 (by norm_num : (5 : ℕ) ≠ 0)

/-- Euler's product in dissected form `E = U(X⁵) - X G(X⁵) - X² V(X⁵)`, `G = E(X⁵)`. -/
private theorem pentagonalSeries_eq_dissection :
    E = e5 (sect 5 0 E) - X * e5 (e5 E) - X ^ 2 * e5 (-sect 5 2 E) := by
  conv_lhs => rw [eq_sum_sect 5 E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sect_one_pentagonalSeries,
    sect_pentagonalSeries_eq_zero (Or.inl rfl), sect_pentagonalSeries_eq_zero (Or.inr rfl),
    map_neg, map_zero]
  ring

/-- The constant coefficient of `E(X⁵)` is `1`; in particular `E(X⁵) ≠ 0`. -/
private theorem expand_pentagonalSeries_ne_zero : e5 E ≠ 0 := by
  intro h
  have := congrArg (coeff (5 * 0)) h
  rw [coeff_expand_mul, map_zero] at this
  have h0 := coeff_pentagonalSeries_pentagonal ℤ 0
  rw [show pentagonal 0 = 0 by simp [pentagonal_def]] at h0
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  simp [h0] at this

open RamanujanCongruences in
/-- `U V = G²`: from Jacobi's identity, comparing the classes `3 (mod 5)` of `E³`. -/
private theorem sect_zero_mul_sect_two :
    sect 5 0 E * -sect 5 2 E = e5 E ^ 2 := by
  have hE := pentagonalSeries_eq_dissection
  set U := sect 5 0 E
  set V := -sect 5 2 E
  set G := e5 E
  have h3 : E ^ 3 = X ^ 0 * e5 (U ^ 3) + X ^ 1 * e5 (-3 * G * U ^ 2) +
      X ^ 2 * e5 (3 * G ^ 2 * U - 3 * U ^ 2 * V) + X ^ 3 * e5 (-G ^ 3 + 6 * G * U * V) +
      X ^ 4 * e5 (-3 * G ^ 2 * V + 3 * U * V ^ 2) + X ^ 5 * e5 (-3 * G * V ^ 2) +
      X ^ 6 * e5 (-V ^ 3) := by
    rw [hE]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hs := congrArg (sect 5 3) h3
  simp only [sect_add, sect_X_pow_mul_expand (by norm_num : 3 < 5)] at hs
  norm_num at hs
  rw [pentagonalSeries_pow_three, sect_three_jacobiCubeSeries, ← pentagonalSeries_pow_three,
    map_pow] at hs
  have hG : G ≠ 0 := expand_pentagonalSeries_ne_zero
  have : G * (6 * (U * V - G ^ 2)) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hG
  · have h6 : (6 : ℤ⟦X⟧) ≠ 0 := by
      intro h6
      have := congrArg (coeff 0) h6
      rw [← map_ofNat (C (R := ℤ)) 6, coeff_C] at this
      simp at this
    linear_combination (mul_eq_zero.mp h).resolve_left h6

/-! ### From the norm identity to the five-dissection -/

/-- The five-dissection, assuming the norm identity `(U⁵ - 11 X G⁵ - X² V⁵) G = E⁶`. -/
private theorem five_dissection_of_norm
    (hN : (sect 5 0 E ^ 5 - 11 * X * e5 E ^ 5 - X ^ 2 * (-sect 5 2 E) ^ 5) * e5 E = E ^ 6) :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (5 * n + 4) : ℤ))) * E ^ 6 =
      5 * e5 E ^ 5 := by
  have hE := pentagonalSeries_eq_dissection
  have hUV := congrArg e5 sect_zero_mul_sect_two
  have hP := mk_partitionFunction_mul_pentagonalSeries
  set U := sect 5 0 E
  set V := -sect 5 2 E
  set G := e5 E
  set P := PowerSeries.mk fun n => (partitionFunction n : ℤ)
  simp only [map_mul, map_pow] at hUV
  have hS : sect 5 4 P = PowerSeries.mk (fun n : ℕ => (partitionFunction (5 * n + 4) : ℤ)) := by
    ext n; simp [P, coeff_sect]
  set Ñ := X ^ 0 * e5 (U ^ 4) + X ^ 1 * e5 (U ^ 3 * G) + X ^ 2 * e5 (2 * U ^ 2 * G ^ 2) +
    X ^ 3 * e5 (3 * U * G ^ 3) + X ^ 4 * e5 (5 * G ^ 4) + X ^ 5 * e5 (-3 * V * G ^ 3) +
    X ^ 6 * e5 (2 * V ^ 2 * G ^ 2) + X ^ 7 * e5 (-V ^ 3 * G) + X ^ 8 * e5 (V ^ 4) with hÑ
  have hN4 : sect 5 4 Ñ = 5 * G ^ 4 := by
    simp only [hÑ, sect_add, sect_X_pow_mul_expand (by norm_num : 4 < 5)]
    norm_num
  have hEN : E * Ñ = e5 (U ^ 5 - 11 * X * G ^ 5 - X ^ 2 * V ^ 5) := by
    simp only [hÑ, map_sub, map_mul, map_pow, map_neg, map_ofNat, expand_X]
    rw [hE]
    linear_combination (-X ^ 2 * (-X ^ 6 * e5 V ^ 3 + X ^ 5 * e5 G * e5 V ^ 2 -
      2 * X ^ 4 * e5 G ^ 2 * e5 V + 6 * X ^ 3 * e5 G ^ 3 + 2 * X ^ 2 * e5 G ^ 2 * e5 U +
      X * e5 G * e5 U ^ 2 + e5 U ^ 3)) * hUV
  have hPD : P * e5 (U ^ 5 - 11 * X * G ^ 5 - X ^ 2 * V ^ 5) = Ñ := by
    rw [← hEN, ← mul_assoc, hP, one_mul]
  have h4 := congrArg (sect 5 4) hPD
  rw [sect_mul_expand (by norm_num : 4 < 5), hN4] at h4
  rw [← hS, ← hN, ← mul_assoc, h4]
  ring

/-! ### The norm of Euler's product -/

section Norm

open PowerSeries.WithPiTopology

/-- `∏_{k<5} (1 - w^k Y) = 1 - Y⁵` for `w` a root of `1 + w + w² + w³ + w⁴`. -/
private theorem prod_one_sub_pow_mul {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (Y : A) :
    ∏ k ∈ range 5, (1 - w ^ k * Y) = 1 - Y ^ 5 := by
  simp only [prod_range_succ, prod_range_zero]
  linear_combination (-Y * (Y - 1) * (Y ^ 3 * w ^ 6 - Y ^ 3 * w ^ 5 + Y ^ 3 * w - Y ^ 3 -
    Y ^ 2 * w ^ 5 + Y ^ 2 * w - Y ^ 2 + Y * w ^ 3 + Y * w - Y - 1)) * hw

/-- The norm form `∏_{k<5} (u - w^k X g - w^{2k} X² v)`. -/
private theorem prod_norm_form {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (u g v X : A) :
    ∏ k ∈ range 5, (u - w ^ k * X * g - (w ^ k) ^ 2 * X ^ 2 * v) =
      u ^ 5 - (g ^ 5 + 5 * g ^ 3 * u * v + 5 * g * u ^ 2 * v ^ 2) * X ^ 5 - v ^ 5 * X ^ 10 := by
  simp only [prod_range_succ, prod_range_zero]
  linear_combination (
    X^10*v^5 + X^5*g^5 + 5*X^5*g^3*u*v + 5*X^5*g*u^2*v^2 - X^2*u^4*v - X*g*u^4
      + w^16*(-X^10*v^5 - X^9*g*v^4 + X^8*u*v^4) + w^15*(X^10*v^5 - X^8*g^2*v^3 - X^8*u*v^4
      + X^7*g*u*v^3) + w^14*(X^8*u*v^4 + X^7*g*u*v^3 - X^6*u^2*v^3) + w^13*(-X^8*g^2*v^3
      - X^8*u*v^4 - X^7*g^3*v^2 - X^7*g*u*v^3 + X^6*g^2*u*v^2 + X^6*u^2*v^3)
      + w^12*(X^8*u*v^4 + 2*X^7*g*u*v^3 + X^6*g^2*u*v^2 - X^6*u^2*v^3 - X^5*g*u^2*v^2)
      + w^11*(-X^10*v^5 - X^7*g^3*v^2 - X^7*g*u*v^3 + 2*X^6*g^2*u*v^2 + X^6*u^2*v^3
      - X^5*g*u^2*v^2) + w^10*(X^10*v^5 + X^7*g*u*v^3 - X^6*g^4*v - 2*X^6*g^2*u*v^2
      - 2*X^6*u^2*v^3 + X^5*g^3*u*v + X^4*u^3*v^2) + w^9*(X^7*g*u*v^3 + 2*X^6*g^2*u*v^2
      + X^6*u^2*v^3 + X^5*g^3*u*v - X^4*g^2*u^2*v - X^4*u^3*v^2) + w^8*(X^6*g^2*u*v^2
      - X^6*u^2*v^3 + X^5*g^3*u*v - X^5*g*u^2*v^2 - X^4*g^2*u^2*v + X^4*u^3*v^2)
      + w^7*(X^6*g^2*u*v^2 + X^6*u^2*v^3 + X^5*g^3*u*v - 2*X^4*g^2*u^2*v - X^4*u^3*v^2
      + X^3*g*u^3*v) + w^6*(-X^10*v^5 - X^6*u^2*v^3 - X^5*g^5 - 4*X^5*g^3*u*v
      - 5*X^5*g*u^2*v^2 + X^4*g^4*u + 2*X^4*g^2*u^2*v + 2*X^4*u^3*v^2 + X^3*g*u^3*v)
      + w^5*(X^10*v^5 + X^5*g^5 + 5*X^5*g^3*u*v + 4*X^5*g*u^2*v^2 - 2*X^4*g^2*u^2*v
      - X^4*u^3*v^2 - X^3*g^3*u^2 - X^3*g*u^3*v) + w^4*(-X^5*g*u^2*v^2 - X^4*g^2*u^2*v
      + X^4*u^3*v^2 + 2*X^3*g*u^3*v - X^2*u^4*v) + w^3*(-X^4*g^2*u^2*v - X^4*u^3*v^2
      - X^3*g^3*u^2 - X^3*g*u^3*v + X^2*g^2*u^3 + X^2*u^4*v) + w^2*(X^4*u^3*v^2
      + X^3*g*u^3*v - X^2*u^4*v) + w*(-X^10*v^5 - X^5*g^5 - 5*X^5*g^3*u*v - 5*X^5*g*u^2*v^2
      + X^3*g*u^3*v + X^2*g^2*u^3 + X^2*u^4*v)) * hw

local notation "Ec" => pentagonalSeries ℂ

/-- `∏_{k<5} (1 - (ζᵏX)ⁿ) = (1 - Xⁿ)⁵` if `5 ∣ n`, else `1 - X^{5n}`. -/
private theorem prod_rescale_one_sub_X_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (n : ℕ) :
    ∏ k ∈ range 5, rescale (ζ ^ k) (1 - X ^ (n + 1) : ℂ⟦X⟧) =
      if 5 ∣ n + 1 then (1 - X ^ (n + 1)) ^ 5 else 1 - X ^ (5 * (n + 1)) := by
  have hr : ∀ k : ℕ, rescale (ζ ^ k) (1 - X ^ (n + 1) : ℂ⟦X⟧) =
      1 - (C (ζ ^ (n + 1))) ^ k * X ^ (n + 1) := by
    intro k
    rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow, ← map_pow, ← pow_mul,
      ← pow_mul, mul_comm k]
  simp only [hr]
  split_ifs with h5
  · rw [(hζ.pow_eq_one_iff_dvd _).mpr h5, map_one]
    simp
  · rw [prod_one_sub_pow_mul, ← pow_mul, mul_comm]
    have hne : ζ ^ (n + 1) ≠ 1 := fun h => h5 ((hζ.pow_eq_one_iff_dvd _).mp h)
    have h5' : (ζ ^ (n + 1)) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have : (ζ ^ (n + 1) - 1) * ((ζ ^ (n + 1)) ^ 4 + (ζ ^ (n + 1)) ^ 3 + (ζ ^ (n + 1)) ^ 2 +
        ζ ^ (n + 1) + 1) = 0 := by linear_combination h5'
    have hc := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have := congrArg C hc
    simpa using this

/-- The norm `∏_{k<5} E(ζᵏ X)` of Euler's product: `N(E) E(X²⁵) = E(X⁵)⁶`. -/
private theorem norm_pentagonalSeries {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (∏ k ∈ range 5, rescale (ζ ^ k) Ec) * e5 (e5 Ec) = e5 Ec ^ 6 := by
  have h1 : HasProd (fun n : ℕ => ∏ k ∈ range 5, rescale (ζ ^ k) (1 - X ^ (n + 1)))
      (∏ k ∈ range 5, rescale (ζ ^ k) Ec) :=
    hasProd_prod fun k _ => hasProd_rescale _ (hasProd_one_sub_X_pow ℂ)
  have hterm := prod_rescale_one_sub_X_pow hζ
  simp only [hterm] at h1
  have hg : Function.Injective fun j : ℕ => 5 * j + 4 := fun a b h => by simp at h; omega
  have hoff : ∀ {f : ℕ → ℂ⟦X⟧} (x : ℕ), x ∉ Set.range (fun j : ℕ => 5 * j + 4) →
      (if 5 ∣ x + 1 then f x else 1) = 1 := by
    intro f x hx
    rw [ite_eq_right]
    rintro ⟨j, hj⟩
    exact hx ⟨j - 1, by simp only; omega⟩
  have hA : HasProd (fun n : ℕ => if 5 ∣ n + 1 then (1 - X ^ (5 * (n + 1)) : ℂ⟦X⟧) else 1)
      (e5 (e5 Ec)) := by
    refine (hg.hasProd_iff (f := fun n : ℕ => if 5 ∣ n + 1 then (1 - X ^ (5 * (n + 1)) : ℂ⟦X⟧)
      else 1) fun x hx => hoff (f := fun n : ℕ => (1 - X ^ (5 * (n + 1)) : ℂ⟦X⟧)) x hx).mp ?_
    refine (hasProd_expand 5 (hasProd_expand_pentagonal 5)).congr_fun fun j => ?_
    simp only [Function.comp_apply, show 5 ∣ 5 * j + 4 + 1 from ⟨j + 1, by ring⟩, ite_true,
      map_sub, map_one, map_pow, expand_X, ← pow_mul]
    ring_nf
  have hB : HasProd (fun n : ℕ => if 5 ∣ n + 1 then (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 5 else 1)
      (e5 Ec ^ 5) := by
    refine (hg.hasProd_iff (f := fun n : ℕ => if 5 ∣ n + 1 then (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 5
      else 1) fun x hx => hoff (f := fun n : ℕ => (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 5) x hx).mp ?_
    refine ((hasProd_expand_pentagonal 5).pow 5).congr_fun fun j => ?_
    simp only [Function.comp_apply, show 5 ∣ 5 * j + 4 + 1 from ⟨j + 1, by ring⟩, ite_true]
    ring_nf
  have hL := h1.mul hA
  have hR := (hasProd_expand_pentagonal 5).mul hB
  rw [show e5 Ec ^ 6 = e5 Ec * e5 Ec ^ 5 by ring]
  refine hL.unique (hR.congr_fun fun n => ?_)
  split_ifs <;> ring

end Norm

/-! ### The norm identity in `ℤ⟦X⟧` -/

/-- The norm identity `(U⁵ - 11 X G⁵ - X² V⁵) G = E⁶`. -/
private theorem norm_identity :
    (sect 5 0 E ^ 5 - 11 * X * e5 E ^ 5 - X ^ 2 * (-sect 5 2 E) ^ 5) * e5 E = E ^ 6 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hE := congrArg (PowerSeries.map (Int.castRingHom ℂ)) pentagonalSeries_eq_dissection
  have hUV := congrArg (fun f => expand 5 (by norm_num)
    (PowerSeries.map (Int.castRingHom ℂ) f)) sect_zero_mul_sect_two
  simp only [map_sub, map_mul, map_neg, map_pow, map_expand, map_X, map_pentagonalSeries]
    at hE hUV
  set φ := PowerSeries.map (Int.castRingHom ℂ)
  set a := expand 5 (by norm_num) (φ (sect 5 0 E))
  set v := -expand 5 (by norm_num) (φ (sect 5 2 E))
  set g := expand 5 (by norm_num) (expand 5 (by norm_num) (pentagonalSeries ℂ))
  have hw : (C ζ) ^ 4 + (C ζ) ^ 3 + (C ζ) ^ 2 + C ζ + 1 = (0 : ℂ⟦X⟧) := by
    have h5 := hζ.pow_eq_one
    have hne := hζ.ne_one (by norm_num)
    have : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination h5
    have hc := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    simpa using congrArg C hc
  have hres : ∀ k : ℕ, rescale (ζ ^ k) (pentagonalSeries ℂ) =
      a - (C ζ) ^ k * X * g - ((C ζ) ^ k) ^ 2 * X ^ 2 * v := by
    intro k
    have hz : (ζ ^ k) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hE]
    simp only [map_sub, map_mul, map_pow, map_neg, rescale_X, rescale_expand 5 hz, a, v, g]
    ring
  have hN := norm_pentagonalSeries hζ
  simp only [hres, prod_norm_form hw] at hN
  apply injective_expand 5
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_sub, map_mul, map_neg, map_pow, map_expand, map_X, map_pentagonalSeries,
    map_ofNat, expand_X]
  linear_combination hN + 5 * X ^ 5 * g ^ 2 * (a * v + 2 * g ^ 2) * hUV

end FiveDissection

/-! ### The formal seven-dissection (proof)

Route (Andrews–Askey–Roy §11.7 / Hirschhorn): dissect Euler's product
`E = U(X⁷) - X Y(X⁷) - X² E(X⁴⁹) + X⁵ Z(X⁷)` (pentagonal numbers mod 7), get four relations
between `U, Y, Z, G = E(X⁷)` from the classes `2, 4, 5, 6 (mod 7)` of Jacobi's `E³`, compute
the norm `∏_{ζ⁷=1} E(ζX)` once from the product formula and once from the dissection, and invert
`E` with the explicit cofactor of the norm form. -/

namespace SevenDissection

open DLMF.Partitions PowerSeries Finset Dissection

/-! ### The seven-dissection of Euler's product -/

/-- Residues of pentagonal numbers modulo 7. -/
private lemma zmod_pentagonal (a b : ZMod 7) (h : 2 * b = a * (3 * a - 1)) :
    b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 6 ∧ (b = 2 → a = 6) := by
  revert a b; decide

/-- Pentagonal numbers are `≢ 3, 4, 6 (mod 7)`, and `≡ 2` only for indices `≡ 6 (mod 7)`. -/
private lemma pentagonal_mod_seven (k : ℤ) :
    pentagonal k % 7 ≠ 3 ∧ pentagonal k % 7 ≠ 4 ∧ pentagonal k % 7 ≠ 6 ∧
      (pentagonal k % 7 = 2 → k % 7 = 6) := by
  have h := congrArg (fun z : ℤ => (z : ZMod 7)) (two_mul_natCast_pentagonal k)
  push_cast at h
  obtain ⟨h3, h4, h6, h2⟩ := zmod_pentagonal _ _ h
  refine ⟨fun e => h3 ?_, fun e => h4 ?_, fun e => h6 ?_, fun e => ?_⟩
  · rw [← ZMod.natCast_mod, e]; rfl
  · rw [← ZMod.natCast_mod, e]; rfl
  · rw [← ZMod.natCast_mod, e]; rfl
  · have := h2 (by rw [← ZMod.natCast_mod, e]; rfl)
    have h' : ((k : ZMod 7)) = ((6 : ℤ) : ZMod 7) := by simpa using this
    rw [ZMod.intCast_eq_intCast_iff'] at h'
    simpa using h'

/-- `pentagonal (7j - 1) = 49 pentagonal j + 2`. -/
private lemma pentagonal_seven_mul_sub_one (j : ℤ) :
    pentagonal (7 * j - 1) = 49 * pentagonal j + 2 := by
  have h1 := two_mul_natCast_pentagonal (7 * j - 1)
  have h2 := two_mul_natCast_pentagonal j
  have : 2 * (pentagonal (7 * j - 1) : ℤ) = 2 * (49 * pentagonal j + 2) := by
    linear_combination h1 - 49 * h2
  omega

/-- The components of Euler's product in the classes `3, 4, 6 (mod 7)` vanish. -/
private theorem sect_pentagonalSeries_eq_zero {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 6) :
    sect 7 j (pentagonalSeries ℤ) = 0 := by
  ext n
  rw [coeff_sect, map_zero, coeff_pentagonalSeries_eq_zero ℤ]
  rintro ⟨k, hk⟩
  have := pentagonal_mod_seven k
  rw [hk] at this
  omega

/-- The component of Euler's product in the class `2 (mod 7)` is `-f(X⁷)`. -/
private theorem sect_two_pentagonalSeries :
    sect 7 2 (pentagonalSeries ℤ) = -expand 7 (by norm_num) (pentagonalSeries ℤ) := by
  ext n
  rw [coeff_sect, map_neg]
  by_cases h : ∃ k, pentagonal k = 7 * n + 2
  · obtain ⟨k, hk⟩ := h
    have hk7 := (pentagonal_mod_seven k).2.2.2 (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = 7 * j - 1 := ⟨(k + 1) / 7, by omega⟩
    rw [pentagonal_seven_mul_sub_one] at hk
    obtain rfl : n = 7 * pentagonal j := by omega
    rw [← hk, ← pentagonal_seven_mul_sub_one, coeff_pentagonalSeries_pentagonal,
      coeff_expand_mul, coeff_pentagonalSeries_pentagonal]
    have e : (7 * j - 1).negOnePow = -j.negOnePow := by
      rw [show 7 * j - 1 = 2 * (3 * j - 1) + (j + 1) by ring, Int.negOnePow_add,
        Int.negOnePow_two_mul, one_mul, Int.negOnePow_succ]
    rw [e]; simp
  · push Not at h
    rw [coeff_pentagonalSeries_eq_zero ℤ (by rintro ⟨k, hk⟩; exact h k hk)]
    by_cases h7 : 7 ∣ n
    · obtain ⟨c, rfl⟩ := h7
      rw [coeff_expand_mul, coeff_pentagonalSeries_eq_zero ℤ, neg_zero]
      rintro ⟨j, hj⟩
      exact h (7 * j - 1) (by rw [pentagonal_seven_mul_sub_one, hj]; ring)
    · rw [coeff_expand_of_not_dvd _ _ _ h7, neg_zero]

/-! ### The classes of Jacobi's series modulo 7 -/

/-- `T(7m + 3) = 49 T(m) + 6`. -/
private lemma tri_seven_mul_add_three (m : ℕ) :
    (7 * m + 3) * (7 * m + 3 + 1) / 2 = 49 * (m * (m + 1) / 2) + 6 := by
  have h1 := two_mul_tri m
  have h2 := two_mul_tri (7 * m + 3)
  have : (7 * m + 3) * (7 * m + 3 + 1) = 49 * (m * (m + 1)) + 12 := by ring
  omega

/-- A residue computation in `ZMod 7` for triangular numbers. -/
private lemma zmod_tri (a b : ZMod 7) (h : 2 * b = a * (a + 1)) :
    b ≠ 2 ∧ b ≠ 4 ∧ b ≠ 5 ∧ (b = 6 → a = 3) := by
  revert a b; decide

/-- Residues of triangular numbers modulo 7. -/
private lemma tri_mod_seven (a : ℕ) :
    a * (a + 1) / 2 % 7 ≠ 2 ∧ a * (a + 1) / 2 % 7 ≠ 4 ∧ a * (a + 1) / 2 % 7 ≠ 5 ∧
      (a * (a + 1) / 2 % 7 = 6 → a % 7 = 3) := by
  have h' := congrArg (fun z : ℕ => (z : ZMod 7)) (two_mul_tri a)
  push_cast at h'
  obtain ⟨h2, h4, h5, h6⟩ := zmod_tri _ _ h'
  refine ⟨fun e => h2 ?_, fun e => h4 ?_, fun e => h5 ?_, fun e => ?_⟩
  · rw [← ZMod.natCast_mod, e]; rfl
  · rw [← ZMod.natCast_mod, e]; rfl
  · rw [← ZMod.natCast_mod, e]; rfl
  · have := h6 (by rw [← ZMod.natCast_mod, e]; rfl)
    rw [← ZMod.natCast_mod a 7] at this
    have h7 : a % 7 < 7 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : a % 7 <;> simp_all <;> revert this <;> decide

open RamanujanCongruences in
/-- The classes `2, 4, 5 (mod 7)` of Jacobi's series vanish. -/
private theorem sect_jacobiCubeSeries_eq_zero {j : ℕ} (hj : j = 2 ∨ j = 4 ∨ j = 5) :
    sect 7 j jacobiCubeSeries = 0 := by
  ext n
  rw [coeff_sect, map_zero]
  simp only [jacobiCubeSeries, coeff_mk]
  rw [Function.extend_apply']
  · rfl
  rintro ⟨a, ha⟩
  have := tri_mod_seven a
  rw [ha] at this
  omega

open RamanujanCongruences in
/-- The class `6 (mod 7)` of Jacobi's series is `-7 J(X⁷)`. -/
private theorem sect_six_jacobiCubeSeries :
    sect 7 6 jacobiCubeSeries = -7 * expand 7 (by norm_num) jacobiCubeSeries := by
  ext n
  rw [coeff_sect, show (-7 : ℤ⟦X⟧) = C (-7) by simp, coeff_C_mul]
  simp only [jacobiCubeSeries]
  by_cases h : ∃ a, a * (a + 1) / 2 = 7 * n + 6
  · obtain ⟨a, ha⟩ := h
    have ha7 := (tri_mod_seven a).2.2.2 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, a = 7 * m + 3 := ⟨a / 7, by omega⟩
    rw [tri_seven_mul_add_three] at ha
    obtain rfl : n = 7 * (m * (m + 1) / 2) := by omega
    rw [coeff_expand_mul, coeff_mk, coeff_mk, ← ha, ← tri_seven_mul_add_three,
      injective_tri.extend_apply, injective_tri.extend_apply]
    push_cast
    rw [pow_add, pow_mul]
    norm_num
    ring
  · push Not at h
    rw [coeff_mk, Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; exact h a ha)]
    by_cases h7 : 7 ∣ n
    · obtain ⟨c, rfl⟩ := h7
      rw [coeff_expand_mul, coeff_mk, Function.extend_apply']
      · simp
      rintro ⟨m, hm⟩
      exact h (7 * m + 3) (by rw [tri_seven_mul_add_three, hm]; ring)
    · rw [coeff_expand_of_not_dvd _ _ _ h7, mul_zero]; rfl

/-! ### Relations from Jacobi's identity -/

local notation "E" => pentagonalSeries ℤ
local notation "e7" => expand 7 (by norm_num : (7 : ℕ) ≠ 0)

/-- Euler's product in dissected form `E = U(X⁷) - X Y(X⁷) - X² E(X⁴⁹) + X⁵ Z(X⁷)`. -/
private theorem pentagonalSeries_eq_dissection :
    E = e7 (sect 7 0 E) - X * e7 (-sect 7 1 E) - X ^ 2 * e7 (e7 E) + X ^ 5 * e7 (sect 7 5 E) := by
  conv_lhs => rw [eq_sum_sect 7 E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sect_two_pentagonalSeries,
    sect_pentagonalSeries_eq_zero (Or.inl rfl), sect_pentagonalSeries_eq_zero (Or.inr (Or.inl rfl)),
    sect_pentagonalSeries_eq_zero (Or.inr (Or.inr rfl)), map_neg, map_zero]
  ring

/-- Cancelling a nonzero integer factor in `ℤ⟦X⟧`. -/
private theorem eq_zero_of_intCast_mul {c : ℤ} (hc : c ≠ 0) {f : ℤ⟦X⟧} (h : (c : ℤ⟦X⟧) * f = 0) :
    f = 0 := by
  refine (mul_eq_zero.mp h).resolve_left fun h0 => hc ?_
  have := congrArg (coeff 0) h0
  rw [← map_intCast (C (R := ℤ)), coeff_C] at this
  simpa using this

open RamanujanCongruences in
/-- The four relations between the components `U, Y, Z` and `G = E(X⁷)`. -/
private theorem dissection_relations :
    sect 7 0 E * (e7 E * sect 7 0 E - (-sect 7 1 E) ^ 2) - X * e7 E ^ 2 * sect 7 5 E = 0 ∧
    e7 E * (e7 E * sect 7 0 E - (-sect 7 1 E) ^ 2) - X * (-sect 7 1 E) * sect 7 5 E ^ 2 = 0 ∧
    sect 7 0 E ^ 2 * sect 7 5 E - e7 E ^ 2 * (-sect 7 1 E) - X * e7 E * sect 7 5 E ^ 2 = 0 ∧
    sect 7 0 E * (-sect 7 1 E) * sect 7 5 E = e7 E ^ 3 := by
  have hE := pentagonalSeries_eq_dissection
  set U := sect 7 0 E
  set Y := -sect 7 1 E
  set Z := sect 7 5 E
  set G := e7 E
  have h3 : E ^ 3 = X ^ 0 * e7 (U^3) +
      X ^ 1 * e7 (-3*U^2*Y) +
      X ^ 2 * e7 (-3*G*U^2 + 3*U*Y^2) +
      X ^ 3 * e7 (6*G*U*Y - Y^3) +
      X ^ 4 * e7 (3*G^2*U - 3*G*Y^2) +
      X ^ 5 * e7 (-3*G^2*Y + 3*U^2*Z) +
      X ^ 6 * e7 (-G^3 - 6*U*Y*Z) +
      X ^ 7 * e7 (-6*G*U*Z + 3*Y^2*Z) +
      X ^ 8 * e7 (6*G*Y*Z) +
      X ^ 9 * e7 (3*G^2*Z) +
      X ^ 10 * e7 (3*U*Z^2) +
      X ^ 11 * e7 (-3*Y*Z^2) +
      X ^ 12 * e7 (-3*G*Z^2) +
      X ^ 15 * e7 (Z^3) := by
    rw [hE]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hJ : E ^ 3 = jacobiCubeSeries := pentagonalSeries_pow_three
  have hs : ∀ j, j < 7 → sect 7 j (E ^ 3) = sect 7 j jacobiCubeSeries := fun j _ => by rw [hJ]
  have s2 := hs 2 (by norm_num)
  have s4 := hs 4 (by norm_num)
  have s5 := hs 5 (by norm_num)
  have s6 := hs 6 (by norm_num)
  rw [h3] at s2 s4 s5 s6
  simp only [sect_add, sect_X_pow_mul_expand (by norm_num : 2 < 7)] at s2
  simp only [sect_add, sect_X_pow_mul_expand (by norm_num : 4 < 7)] at s4
  simp only [sect_add, sect_X_pow_mul_expand (by norm_num : 5 < 7)] at s5
  simp only [sect_add, sect_X_pow_mul_expand (by norm_num : 6 < 7)] at s6
  norm_num at s2 s4 s5 s6
  rw [sect_jacobiCubeSeries_eq_zero (Or.inl rfl)] at s2
  rw [sect_jacobiCubeSeries_eq_zero (Or.inr (Or.inl rfl))] at s4
  rw [sect_jacobiCubeSeries_eq_zero (Or.inr (Or.inr rfl))] at s5
  rw [sect_six_jacobiCubeSeries, ← hJ, map_pow] at s6
  refine ⟨eq_zero_of_intCast_mul (c := -3) (by norm_num) ?_,
    eq_zero_of_intCast_mul (c := 3) (by norm_num) ?_,
    eq_zero_of_intCast_mul (c := 3) (by norm_num) ?_, ?_⟩
  · push_cast; linear_combination s2
  · push_cast; linear_combination s4
  · push_cast; linear_combination s5
  · have := eq_zero_of_intCast_mul (c := -6) (by norm_num) (f := U * Y * Z - G ^ 3)
      (by push_cast; linear_combination s6)
    linear_combination this

/-- The components of the cofactor `Ñ` of the seven-dissection. -/
private def mpoly {A : Type*} [CommRing A] (i : ℕ) (u y z g x : A) : A :=
  match i with
  | 0 => -2*g^4*x^2*y*z - 3*g^3*u^2*x*y + g^3*x^3*z^3 + 6*g^2*u^2*x^2*z^2 - 4*g^2*u*x*y^3 +
      5*g*u^4*x*z + 2*g*u*x^2*y^2*z^2 - g*x*y^5 + u^6 + 4*u^3*x*y^2*z - 2*u*x^3*y*z^4 +
      x^2*y^4*z^2
  | 1 => g^5*x^2*z + g^4*u^2*x + 3*g^3*u*x*y^2 + 2*g^2*u*x^2*y*z^2 + g^2*x*y^4 + g*u^3*x*y*z -
      2*g*u*x^3*z^4 - 3*g*x^2*y^3*z^2 + u^5*y - u^3*x^2*z^3 + 3*u^2*x*y^3*z + x^3*y^2*z^4
  | 2 => -2*g^4*u*x*y + 3*g^3*u*x^2*z^2 - g^3*x*y^3 + 4*g^2*u^3*x*z + 6*g^2*x^2*y^2*z^2 + g*u^5 +
      2*g*u^2*x*y^2*z - 5*g*x^3*y*z^4 + u^4*y^2 - 4*u^2*x^2*y*z^3 + 2*u*x*y^4*z + x^4*z^6
  | 3 => g^5*u*x + g^4*x*y^2 - 3*g^3*x^2*y*z^2 + 2*g^2*u^2*x*y*z + g^2*x^3*z^4 + 2*g*u^4*y +
      3*g*u^2*x^2*z^3 + g*u*x*y^3*z + u^4*x*z^2 + u^3*y^3 - 3*u*x^2*y^2*z^3 + x*y^5*z
  | 4 => -g^5*x*y + g^4*x^2*z^2 + 3*g^3*u^2*x*z + g^2*u^4 - 2*g^2*u*x*y^2*z + 3*g*u^3*y^2 +
      g*u*x^2*y*z^3 - 2*g*x*y^4*z + 3*u^3*x*y*z^2 + u^2*y^4 - u*x^3*z^5 + x^2*y^3*z^3
  | 5 => g^6*x + 8*g^3*u*x*y*z + 3*g^2*u^3*y - 3*g^2*u*x^2*z^3 + 3*g^2*x*y^3*z - 4*g*u^3*x*z^2 +
      4*g*u^2*y^3 - 4*g*x^2*y^2*z^3 - u^5*z - u^2*x*y^2*z^2 + u*y^5 + x^3*y*z^5
  | 6 => 2*g^4*u*x*z + g^3*u^3 + 3*g^3*x*y^2*z + 6*g^2*u^2*y^2 - 4*g^2*x^2*y*z^3 -
      2*g*u^2*x*y*z^2 + 5*g*u*y^4 + g*x^3*z^5 - 2*u^4*y*z + u^2*x^2*z^4 - 4*u*x*y^3*z^2 + y^6
  | _ => 0

/-- The norm form of the seven-dissection. -/
private def dForm {A : Type*} [CommRing A] (u y z g x : A) : A :=
  -g^7*x^2 - 14*g^4*u*x^2*y*z - 7*g^3*u^3*x*y + 7*g^3*u*x^3*z^3 - 7*g^3*x^2*y^3*z +
  14*g^2*u^3*x^2*z^2 - 14*g^2*u^2*x*y^3 + 14*g^2*x^3*y^2*z^3 + 7*g*u^5*x*z +
  7*g*u^2*x^2*y^2*z^2 - 7*g*u*x*y^5 - 7*g*x^4*y*z^5 + u^7 + 7*u^4*x*y^2*z -
  7*u^2*x^3*y*z^4 + 7*u*x^2*y^4*z^2 + x^5*z^7 - x*y^7

/-- The square root `E⁴/E(X⁷)⁴` of the norm form, as a polynomial. -/
private def sForm {A : Type*} [CommRing A] (u y z g x : A) : A :=
  -8*g^4*x + u^3*y - u*x^2*z^3 + x*y^3*z

/-- `L · Ñ = D` for the dissected form `L` of Euler's product (a polynomial identity). -/
private theorem mul_sum_mpoly {A : Type*} [CommRing A] (u y z g x : A) :
    (u - x * y - x ^ 2 * g + x ^ 5 * z) * ∑ i ∈ range 7, x ^ i * mpoly i u y z g (x ^ 7) =
      dForm u y z g (x ^ 7) := by
  simp only [sum_range_succ, sum_range_zero, mpoly, dForm]
  ring

/-- Ring homomorphisms commute with `mpoly`. -/
private theorem map_mpoly {A F : Type*} [CommRing A] [FunLike F A A] [RingHomClass F A A]
    (f : F) (i : ℕ) (u y z g x : A) :
    f (mpoly i u y z g x) = mpoly i (f u) (f y) (f z) (f g) (f x) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [mpoly, map_ofNat f]

/-- Ring homomorphisms commute with `dForm`. -/
private theorem map_dForm {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (u y z g x : A) :
    f (dForm u y z g x) = dForm (f u) (f y) (f z) (f g) (f x) := by
  simp [dForm, map_ofNat f]

/-- The class `5` component of `Ñ`, modulo the relations. -/
private theorem mpoly_five_eq {A : Type*} [CommRing A] {u y z g x : A}
    (h2 : u * (g * u - y ^ 2) - x * g ^ 2 * z = 0) (h4 : g * (g * u - y ^ 2) - x * y * z ^ 2 = 0)
    (h5 : u ^ 2 * z - g ^ 2 * y - x * g * z ^ 2 = 0) (h6 : u * y * z = g ^ 3) :
    mpoly 5 u y z g x = 7 * g ^ 2 * sForm u y z g x + 49 * x * g ^ 6 := by
  simp only [mpoly, sForm]
  linear_combination (-5*g*u*y + u*x*z^2 - y^3) * h2 + (5*g*x*y*z - x^2*z^3) * h4 +
    (-6*g*u*x*z - u^3) * h5 + (-8*g^3*x) * h6

/-- The norm form is a square modulo the relations: `D g = S²`. -/
private theorem dForm_mul_eq {A : Type*} [CommRing A] {u y z g x : A}
    (h2 : u * (g * u - y ^ 2) - x * g ^ 2 * z = 0) (h4 : g * (g * u - y ^ 2) - x * y * z ^ 2 = 0)
    (h5 : u ^ 2 * z - g ^ 2 * y - x * g * z ^ 2 = 0) (h6 : u * y * z = g ^ 3) :
    dForm u y z g x * g = sForm u y z g x ^ 2 := by
  simp only [dForm, sForm]
  linear_combination (22*g^3*u*x*y - 21*g^2*u*x^2*z^2 + 8*g^2*x*y^3 - 3*g*u^3*x*z
    - 7*g*x^2*y^2*z^2 + u^5 + 2*u^2*x*y^2*z - 2*x^3*y*z^4) * h2 + (-17*g^3*x^2*y*z
    + 10*g^2*x^3*z^3 + 5*g*u^2*x^2*z^2 - 2*u^4*x*z + x*y^5) * h4
    + (40*g^3*u*x^2*z + 13*g^2*u^3*x - x^4*z^5) * h5 + (65*g^5*x^2) * h6

/-- Constant coefficients: `U(0) = 1` and `Y(0) = 1`. -/
private theorem constantCoeff_sect :
    constantCoeff (sect 7 0 E) = 1 ∧ constantCoeff (-sect 7 1 E) = 1 ∧ constantCoeff E = 1 := by
  have h0 := coeff_pentagonalSeries_pentagonal ℤ 0
  have h1 := coeff_pentagonalSeries_pentagonal ℤ 1
  rw [show pentagonal 0 = 0 by simp [pentagonal_def]] at h0
  rw [show pentagonal 1 = 1 by simp [pentagonal_def]] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_sect, h0]; simp
  · rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_sect, h1]; simp
  · rw [← coeff_zero_eq_constantCoeff_apply, h0]; simp

/-- The seven-dissection, assuming the norm identity `D G = E⁸`. -/
private theorem seven_dissection_of_norm
    (hN : dForm (sect 7 0 E) (-sect 7 1 E) (sect 7 5 E) (e7 E) X * e7 E = E ^ 8) :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (7 * n + 5) : ℤ))) * E ^ 8 =
      7 * e7 E ^ 3 * E ^ 4 + 49 * X * e7 E ^ 7 := by
  have hE := pentagonalSeries_eq_dissection
  obtain ⟨h2, h4, h5, h6⟩ := dissection_relations
  have hP := mk_partitionFunction_mul_pentagonalSeries
  obtain ⟨hU0, hY0, hE0⟩ := constantCoeff_sect
  generalize sect 7 0 E = U at *
  generalize -sect 7 1 E = Y at *
  generalize sect 7 5 E = Z at *
  generalize e7 E = G at *
  have hS : sect 7 5 (PowerSeries.mk fun n => (partitionFunction n : ℤ)) =
      PowerSeries.mk (fun n : ℕ => (partitionFunction (7 * n + 5) : ℤ)) := by
    ext n; simp [coeff_sect]
  have hEN : E * ∑ i ∈ range 7, X ^ i * e7 (mpoly i U Y Z G X) = e7 (dForm U Y Z G X) := by
    simp only [map_mpoly, map_dForm, expand_X]
    rw [hE]
    exact mul_sum_mpoly _ _ _ _ _
  have h7 := congrArg (sect 7 5) (show (PowerSeries.mk fun n => (partitionFunction n : ℤ)) *
      e7 (dForm U Y Z G X) = ∑ i ∈ range 7, X ^ i * e7 (mpoly i U Y Z G X) by
    rw [← hEN, ← mul_assoc, hP, one_mul])
  rw [sect_mul_expand (by norm_num : 5 < 7), hS, sect_sum, Finset.sum_eq_single 5] at h7
  · rw [sect_X_pow_mul_expand (by norm_num : 5 < 7), ite_eq_left rfl] at h7
    simp only [show 5 / 7 = 0 from rfl, pow_zero, one_mul] at h7
    rw [mpoly_five_eq h2 h4 h5 h6] at h7
    have hSq := dForm_mul_eq (x := X) h2 h4 h5 h6
    -- `S = E⁴`
    have hS4 : sForm U Y Z G X = E ^ 4 := by
      have hsq : (sForm U Y Z G X - E ^ 4) * (sForm U Y Z G X + E ^ 4) = 0 := by
        linear_combination hSq.symm.trans hN
      refine sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right fun h => ?_)
      have := congrArg constantCoeff h
      simp only [sForm, map_add, map_sub, map_mul, map_pow, constantCoeff_X, hU0,
        hY0, hE0, map_zero] at this
      norm_num at this
    rw [← hN, ← mul_assoc, h7, hS4]
    ring
  · intro i hi hne
    simp only [mem_range] at hi
    rw [sect_X_pow_mul_expand (by norm_num : 5 < 7), ite_eq_right]
    rw [Nat.mod_eq_of_lt hi]; exact hne
  · intro h; simp at h

/-- The norm form `∏_{k<7} (u - wᵏ a - w^{2k} b + w^{5k} c)` (exponents reduced mod 7). -/
private theorem norm7 {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (u a b c : A) :
    (u - w ^ 0 * a - w ^ 0 * b + w ^ 0 * c) * (u - w ^ 1 * a - w ^ 2 * b + w ^ 5 * c) * (u - w
      ^ 2 * a - w ^ 4 * b + w ^ 3 * c) * (u - w ^ 3 * a - w ^ 6 * b + w ^ 1 * c) * (u - w ^ 4 *
      a - w ^ 1 * b + w ^ 6 * c) * (u - w ^ 5 * a - w ^ 3 * b + w ^ 4 * c) * (u - w ^ 6 * a - w
      ^ 5 * b + w ^ 2 * c) =
      -a^7 - 7*a^5*b*u + 7*a^4*c^2*u - 7*a^3*b^3*c - 14*a^3*b^2*u^2 + 14*a^2*b^2*c^3 +
      7*a^2*b*c^2*u^2 + 7*a^2*c*u^4 - 14*a*b^4*c*u - 7*a*b^3*u^3 - 7*a*b*c^5 - 7*a*c^4*u^2 - b^7
      + 7*b^3*c^3*u + 14*b^2*c^2*u^3 + 7*b*c*u^5 + c^7 + u^7 := by
  linear_combination (a^7 + 7*a^5*b*u - 7*a^4*c^2*u + 7*a^3*b^3*c + 14*a^3*b^2*u^2 - 14*a^2*b^2*c^3
      - 7*a^2*b*c^2*u^2 - 7*a^2*c*u^4 + 14*a*b^4*c*u + 7*a*b^3*u^3 + 7*a*b*c^5 + 7*a*c^4*u^2 - a*u^6
      + b^7 - 7*b^3*c^3*u - 14*b^2*c^2*u^3 - 7*b*c*u^5 - b*u^6 - c^7 + c*u^6 + w^26*(-a^3*b^2*c^2 -
      a^2*b^3*c^2 + a^2*b^2*c^3 + a^2*b^2*c^2*u) + w^25*(a^3*b^2*c^2 + a^3*b*c^3 + a^2*b^2*c^3 -
      a^2*b^2*c^2*u - a^2*b*c^4 - a^2*b*c^3*u - a*b^4*c^2 + 2*a*b^3*c^3 + a*b^3*c^2*u - a*b^2*c^4 -
      a*b^2*c^3*u) + w^24*(a^4*b^2*c - a^4*b*c^2 + a^3*b^3*c - 2*a^3*b^2*c^2 - a^3*b^2*c*u +
      a^3*b*c^2*u - a^2*b^2*c^3 + a^2*b*c^3*u + a*b^3*c^3 - a*b^2*c^4 + a*b*c^5 + a*b*c^4*u +
      b^4*c^3 - b^3*c^4 - b^3*c^3*u) + w^23*(-a^4*b^2*c - a^4*b*c^2 + a^3*b^3*c - 2*a^3*b^2*c^2 +
      a^3*b^2*c*u + 2*a^3*b*c^3 + a^3*b*c^2*u + 2*a^2*b^4*c - 3*a^2*b^3*c^2 - 2*a^2*b^3*c*u +
      3*a^2*b^2*c^3 + 2*a^2*b^2*c^2*u - a^2*b*c^3*u - 2*a*b^3*c^3 - a*b^3*c^2*u - a*b*c^5 -
      a*b*c^4*u - b^5*c^2 + b^4*c^2*u + b^3*c^3*u + b^2*c^5 + b^2*c^4*u) + w^22*(a^5*b*c +
      2*a^4*b^2*c + a^4*b*c^2 - a^4*b*c*u + a^4*c^3 - a^3*b^2*c^2 - a^3*b^2*c*u - a^3*b*c^2*u -
      a^3*c^4 - a^3*c^3*u - 3*a^2*b^3*c^2 + a^2*b^3*c*u + 4*a^2*b^2*c^3 + 3*a^2*b^2*c^2*u -
      a^2*b*c^4 - 2*a^2*b*c^3*u - a^2*b*c^2*u^2 + a*b^5*c - 2*a*b^4*c^2 - a*b^4*c*u + 4*a*b^3*c^3 +
      2*a*b^3*c^2*u - a*b^2*c^3*u + b^5*c^2 - b^4*c^2*u - b^3*c^3*u - b^2*c^5 - b^2*c^4*u) +
      w^21*(-a^5*c^2 - a^4*b^3 + a^4*b^2*c - 3*a^4*b*c^2 + a^4*c^2*u - a^3*b^4 + 3*a^3*b^3*c +
      a^3*b^3*u - 2*a^3*b^2*c^2 - 2*a^3*b^2*c*u + a^3*b*c^3 + a^3*b*c^2*u + a^3*c^3*u + 2*a^2*b^4*c
      - 2*a^2*b^3*c*u + a^2*b^2*c^2*u + a^2*b^2*c*u^2 - 2*a^2*b*c^4 + a^2*b*c^2*u^2 + a^2*c^5 +
      a^2*c^4*u + a*b^5*c - 2*a*b^4*c^2 - a*b^4*c*u + 2*a*b^3*c^2*u - 3*a*b^2*c^4 - 4*a*b^2*c^3*u -
      2*a*b^2*c^2*u^2 + a*b*c^5 + 2*a*b*c^4*u + a*b*c^3*u^2 - b^5*c^2 + b^4*c^2*u + b^3*c^3*u +
      b^2*c^5 + b^2*c^4*u) + w^20*(-a^5*b^2 + 3*a^4*b^2*c + a^4*b^2*u - a^4*b*c*u + a^4*c^3 +
      2*a^3*b^3*c - a^3*b^3*u - 4*a^3*b^2*c^2 - 3*a^3*b^2*c*u + 2*a^3*b*c^3 + 3*a^3*b*c^2*u +
      a^3*b*c*u^2 - a^3*c^4 - a^3*c^3*u - a^2*b^5 + a^2*b^4*c + a^2*b^4*u - 6*a^2*b^3*c^2 -
      2*a^2*b^3*c*u + a^2*b^2*c^3 + 5*a^2*b^2*c^2*u - 2*a^2*b*c^4 - 3*a^2*b*c^3*u - 2*a^2*b*c^2*u^2
      - a*b^4*c^2 + 3*a*b^3*c^3 + 6*a*b^3*c^2*u + a*b^3*c*u^2 + 2*a*b^2*c^4 - a*b^2*c^2*u^2 +
      2*a*b*c^5 + a*b*c^4*u + b^6*c - b^5*c*u + b^4*c^3 - b^3*c^4 - 4*b^3*c^3*u - b^3*c^2*u^2 +
      b^2*c^3*u^2 - b*c^6 - b*c^5*u) + w^19*(a^6*c + 2*a^5*b*c - a^5*c*u - a^4*b^3 + a^4*b^2*c +
      a^4*b^2*u - 3*a^4*b*c^2 - a^4*b*c*u - a^3*b^4 + 2*a^3*b^3*c + 2*a^3*b^3*u - 3*a^3*b^2*c^2 -
      3*a^3*b^2*c*u - a^3*b^2*u^2 + 4*a^3*b*c^3 + 5*a^3*b*c^2*u - 3*a^3*c^3*u - a^3*c^2*u^2 +
      3*a^2*b^4*c + a^2*b^3*c^2 - 4*a^2*b^3*c*u + 4*a^2*b^2*c^3 + 3*a^2*b^2*c^2*u + 2*a^2*b^2*c*u^2
      + a^2*b*c^4 - 4*a^2*b*c^3*u - a^2*b*c^2*u^2 + a^2*c^3*u^2 + a*b^5*c - 2*a*b^4*c^2 -
      3*a*b^4*c*u + a*b^3*c*u^2 - 6*a*b^2*c^4 - 7*a*b^2*c^3*u + 2*a*b*c^4*u + 2*a*b*c^3*u^2 - a*c^6
      - a*c^5*u - b^6*c - b^5*c^2 + b^5*c*u + 3*b^4*c^2*u - b^3*c^2*u^2 + b^2*c^5 + 3*b^2*c^4*u +
      b^2*c^3*u^2 + b*c^6 + b*c^5*u) + w^18*(-a^6*b - a^6*c - a^5*b^2 + a^5*b*u - a^5*c^2 + a^5*c*u
      - a^4*b^3 + a^4*b^2*c - a^4*b^2*u - a^4*b*c^2 - 4*a^4*b*c*u + a^4*c^3 + 2*a^4*c^2*u - a^3*b^4
      + 3*a^3*b^3*c + a^3*b^3*u - 2*a^3*b^2*c^2 - 5*a^3*b^2*c*u + a^3*b^2*u^2 + 5*a^3*b*c^2*u +
      4*a^3*b*c*u^2 - a^3*c^4 + a^3*c^3*u - a^2*b^5 - a^2*b^4*c + a^2*b^4*u - 6*a^2*b^3*c^2 -
      5*a^2*b^3*c*u - a^2*b^3*u^2 + 2*a^2*b^2*c^3 + 8*a^2*b^2*c^2*u + a^2*b^2*c*u^2 - 5*a^2*b*c^4 -
      4*a^2*b*c^3*u - 2*a^2*b*c^2*u^2 + a^2*c^5 + 3*a^2*c^4*u - a*b^6 + a*b^5*u + a*b^4*c^2 -
      a*b^4*c*u + 4*a*b^3*c^3 + 8*a*b^3*c^2*u + 2*a*b^3*c*u^2 + 3*a*b^2*c^4 - a*b^2*c^3*u -
      3*a*b^2*c^2*u^2 + a*b*c^5 + 3*a*b*c^4*u + a*c^6 - a*c^4*u^2 + b^6*c + b^5*c^2 - 2*b^5*c*u +
      b^4*c^3 - b^4*c^2*u + b^4*c*u^2 - b^3*c^4 - 3*b^3*c^3*u - b^2*c^5 - b^2*c^4*u - b*c^6 -
      2*b*c^5*u - b*c^4*u^2) + w^17*(a^6*c + 2*a^5*b*c + a^5*b*u - 2*a^5*c*u - a^4*b^3 + a^4*b^2*c +
      2*a^4*b^2*u - 3*a^4*b*c^2 - a^4*b*u^2 + a^4*c^2*u + a^4*c*u^2 - a^3*b^4 + 2*a^3*b^3*c +
      3*a^3*b^3*u - 3*a^3*b^2*c^2 - 3*a^3*b^2*c*u - a^3*b^2*u^2 + 4*a^3*b*c^3 + 5*a^3*b*c^2*u -
      2*a^3*b*c*u^2 - 4*a^3*c^3*u - a^3*c^2*u^2 + 3*a^2*b^4*c + a^2*b^4*u + a^2*b^3*c^2 -
      7*a^2*b^3*c*u - a^2*b^3*u^2 + 4*a^2*b^2*c^3 + 10*a^2*b^2*c^2*u + 6*a^2*b^2*c*u^2 + a^2*b*c^4 -
      6*a^2*b*c^3*u - 6*a^2*b*c^2*u^2 - a^2*b*c*u^3 + 2*a^2*c^3*u^2 + a*b^5*c - 2*a*b^4*c^2 -
      3*a*b^4*c*u - 6*a*b^2*c^4 - 6*a*b^2*c^3*u - 2*a*b^2*c^2*u^2 + a*b*c^3*u^2 + a*b*c^2*u^3 -
      a*c^6 + a*c^4*u^2 - b^6*c - b^5*c^2 + 4*b^4*c^2*u + b^4*c*u^2 - b^3*c^2*u^2 + b^2*c^5 +
      4*b^2*c^4*u + b^2*c^3*u^2 + b*c^6 - b*c^4*u^2) + w^16*(-a^5*b^2 + a^5*b*u - a^5*c*u +
      3*a^4*b^2*c + 3*a^4*b^2*u - 6*a^4*b*c*u - a^4*b*u^2 + a^4*c^3 + 2*a^4*c^2*u + a^4*c*u^2 +
      2*a^3*b^3*c + a^3*b^3*u - 4*a^3*b^2*c^2 - 9*a^3*b^2*c*u - a^3*b^2*u^2 + 2*a^3*b*c^3 +
      4*a^3*b*c^2*u + 4*a^3*b*c*u^2 - a^3*c^4 - 2*a^3*c^3*u - 2*a^3*c^2*u^2 - a^2*b^5 + a^2*b^4*c +
      4*a^2*b^4*u - 6*a^2*b^3*c^2 - 7*a^2*b^3*c*u - a^2*b^3*u^2 + a^2*b^2*c^3 + 7*a^2*b^2*c^2*u +
      4*a^2*b^2*c*u^2 - 2*a^2*b*c^4 - 5*a^2*b*c^3*u - a^2*b*c^2*u^2 + a^2*c^4*u + a^2*c^3*u^2 +
      a^2*c^2*u^3 + 2*a*b^5*u - a*b^4*c^2 - 3*a*b^4*c*u - 2*a*b^4*u^2 + 3*a*b^3*c^3 + 10*a*b^3*c^2*u
      + 5*a*b^3*c*u^2 + 2*a*b^2*c^4 - 7*a*b^2*c^3*u - 8*a*b^2*c^2*u^2 - 2*a*b^2*c*u^3 + 2*a*b*c^5 +
      6*a*b*c^4*u + 6*a*b*c^3*u^2 + a*b*c^2*u^3 - a*c^5*u - a*c^4*u^2 + b^6*c + b^4*c^3 -
      2*b^4*c^2*u - b^4*c*u^2 - b^3*c^4 - 2*b^3*c^3*u - b^3*c^2*u^2 - 2*b^2*c^4*u + b^2*c^3*u^2 +
      b^2*c^2*u^3 - b*c^6 + b*c^4*u^2) + w^15*(-a^7 + a^6*u - 3*a^5*b*u - a^5*c^2 - a^4*b^3 +
      a^4*b^2*c + 3*a^4*b^2*u - 3*a^4*b*c^2 - 4*a^4*b*c*u + a^4*b*u^2 + 6*a^4*c^2*u + a^4*c*u^2 -
      a^3*b^4 - 4*a^3*b^3*c + 4*a^3*b^3*u - 2*a^3*b^2*c^2 - 6*a^3*b^2*c*u - 6*a^3*b^2*u^2 +
      a^3*b*c^3 + 9*a^3*b*c^2*u + 5*a^3*b*c*u^2 + a^3*b*u^3 - a^3*c^3*u - 2*a^3*c^2*u^2 +
      2*a^2*b^4*c + 2*a^2*b^4*u - 4*a^2*b^3*c*u - a^2*b^3*u^2 + 14*a^2*b^2*c^3 + 11*a^2*b^2*c^2*u +
      5*a^2*b^2*c*u^2 + a^2*b^2*u^3 - 2*a^2*b*c^4 - 9*a^2*b*c^3*u - 6*a^2*b*c^2*u^2 - a^2*b*c*u^3 +
      a^2*c^5 + 4*a^2*c^4*u - a^2*c^2*u^3 + a*b^5*c - 2*a*b^4*c^2 - 11*a*b^4*c*u - a*b^4*u^2 +
      3*a*b^3*c^2*u + 8*a*b^3*c*u^2 - 3*a*b^2*c^4 - 7*a*b^2*c^3*u - 6*a*b^2*c^2*u^2 - 2*a*b^2*c*u^3
      - 6*a*b*c^5 + a*b*c^4*u + 5*a*b*c^3*u^2 + 2*a*b*c^2*u^3 - a*c^5*u - 3*a*c^4*u^2 - a*c^3*u^3 -
      b^7 + b^6*u - b^5*c^2 - b^5*c*u + 4*b^4*c^2*u + 3*b^4*c*u^2 + 2*b^3*c^3*u - 2*b^3*c^2*u^2 -
      b^3*c*u^3 + b^2*c^5 + 4*b^2*c^4*u + 2*b^2*c^3*u^2 + b^2*c^2*u^3 - b*c^5*u - 3*b*c^4*u^2 -
      b*c^3*u^3 + c^7 + c^6*u) + w^14*(a^7 + a^5*b*c + 5*a^5*b*u - a^5*c*u - a^5*u^2 + 2*a^4*b^2*c +
      2*a^4*b^2*u + a^4*b*c^2 - 3*a^4*b*c*u - 2*a^4*b*u^2 + a^4*c^3 - 3*a^4*c^2*u + a^4*c*u^2 +
      7*a^3*b^3*c + 4*a^3*b^3*u - a^3*b^2*c^2 - 9*a^3*b^2*c*u + 8*a^3*b*c^2*u + 6*a^3*b*c*u^2 -
      a^3*b*u^3 - a^3*c^4 - 4*a^3*c^3*u - 3*a^3*c^2*u^2 - 2*a^3*c*u^3 + a^2*b^4*u - 3*a^2*b^3*c^2 -
      5*a^2*b^3*c*u - 5*a^2*b^3*u^2 - 10*a^2*b^2*c^3 + 8*a^2*b^2*c^2*u + 9*a^2*b^2*c*u^2 +
      a^2*b^2*u^3 - a^2*b*c^4 - 6*a^2*b*c^3*u - 12*a^2*b*c^2*u^2 - 3*a^2*b*c*u^3 + 2*a^2*c^4*u +
      5*a^2*c^3*u^2 + 2*a^2*c^2*u^3 + a*b^5*c + a*b^5*u - 2*a*b^4*c^2 + 5*a*b^4*c*u + 4*a*b^3*c^3 +
      8*a*b^3*c^2*u + a*b^3*c*u^2 + a*b^3*u^3 - 3*a*b^2*c^3*u - 9*a*b^2*c^2*u^2 - 2*a*b^2*c*u^3 +
      7*a*b*c^5 + 5*a*b*c^4*u + 2*a*b*c^3*u^2 + a*b*c^2*u^3 - 2*a*c^5*u + b^7 + b^5*c^2 - 2*b^5*c*u
      - b^5*u^2 + b^4*c^2*u + b^4*c*u^2 - 8*b^3*c^3*u - 7*b^3*c^2*u^2 - b^3*c*u^3 - b^2*c^5 +
      b^2*c^4*u + 7*b^2*c^3*u^2 + 3*b^2*c^2*u^3 - 2*b*c^5*u - b*c^4*u^2 - b*c^3*u^3 - c^7 + c^5*u^2)
      + w^13*(a^5*b*u - a^5*c*u - a^4*b^2*c + 2*a^4*b^2*u - a^4*b*c^2 - 6*a^4*b*c*u - 3*a^4*b*u^2 +
      2*a^4*c^2*u + a^4*c*u^2 + a^3*b^3*c + 2*a^3*b^3*u - 2*a^3*b^2*c^2 - 6*a^3*b^2*c*u -
      4*a^3*b^2*u^2 + 2*a^3*b*c^3 + 5*a^3*b*c^2*u + 10*a^3*b*c*u^2 + 2*a^3*b*u^3 - a^3*c^3*u -
      4*a^3*c^2*u^2 + 2*a^2*b^4*c + 3*a^2*b^4*u - 3*a^2*b^3*c^2 - 8*a^2*b^3*c*u - 3*a^2*b^3*u^2 +
      3*a^2*b^2*c^3 + 7*a^2*b^2*c^2*u + 8*a^2*b^2*c*u^2 + a^2*b^2*u^3 - 5*a^2*b*c^3*u -
      9*a^2*b*c^2*u^2 - 4*a^2*b*c*u^3 + a^2*c^4*u + 4*a^2*c^3*u^2 + 3*a^2*c^2*u^3 + 2*a*b^5*u -
      4*a*b^4*c*u - 3*a*b^4*u^2 - 2*a*b^3*c^3 + 6*a*b^3*c^2*u + 7*a*b^3*c*u^2 + a*b^3*u^3 -
      9*a*b^2*c^3*u - 7*a*b^2*c^2*u^2 - a*b^2*c*u^3 - a*b*c^5 + 4*a*b*c^4*u + 11*a*b*c^3*u^2 +
      3*a*b*c^2*u^3 - a*c^5*u - 2*a*c^4*u^2 - a*c^3*u^3 - b^5*c^2 + b^5*c*u + b^4*c*u^2 + b^3*c^3*u
      - b^3*c^2*u^2 - 2*b^3*c*u^3 + b^2*c^5 + b^2*c^3*u^2 - b^2*c^2*u^3 + b*c^5*u - b*c^4*u^2 -
      2*b*c^3*u^3) + w^12*(a^5*b*u - a^5*c*u - a^5*u^2 + a^4*b^2*c + 2*a^4*b^2*u - a^4*b*c^2 +
      a^4*b*c*u - 3*a^4*b*u^2 + 2*a^4*c^2*u + 4*a^4*c*u^2 + a^4*u^3 + a^3*b^3*c + 2*a^3*b^3*u -
      2*a^3*b^2*c^2 - 4*a^3*b^2*c*u - 3*a^3*b^2*u^2 + 3*a^3*b*c^2*u + 3*a^3*b*c*u^2 + a^3*b*u^3 -
      3*a^3*c^3*u - 4*a^3*c^2*u^2 - 2*a^3*c*u^3 + a^2*b^4*u - 6*a^2*b^3*c*u - 3*a^2*b^3*u^2 -
      a^2*b^2*c^3 + 10*a^2*b^2*c^2*u + 15*a^2*b^2*c*u^2 + a^2*b^2*u^3 - 5*a^2*b*c^3*u -
      10*a^2*b*c^2*u^2 - 4*a^2*b*c*u^3 + a^2*c^4*u + 5*a^2*c^3*u^2 + a^2*c^2*u^3 - a*b^4*c*u -
      2*a*b^4*u^2 + a*b^3*c^3 + 2*a*b^3*c^2*u + 6*a*b^3*c*u^2 + a*b^3*u^3 - a*b^2*c^4 -
      2*a*b^2*c^3*u - 11*a*b^2*c^2*u^2 - 7*a*b^2*c*u^3 + a*b*c^5 + a*b*c^4*u + 3*a*b*c^3*u^2 +
      3*a*b*c^2*u^3 + a*b*c*u^4 + a*c^5*u - 2*a*c^4*u^2 - 2*a*c^3*u^3 - b^5*c*u - b^5*u^2 + b^4*c^3
      + 2*b^4*c^2*u + b^4*c*u^2 + b^4*u^3 - b^3*c^4 - 3*b^3*c^3*u - 2*b^3*c^2*u^2 + b^3*c*u^3 +
      2*b^2*c^4*u + 2*b^2*c^3*u^2 + 2*b^2*c^2*u^3 - b*c^5*u - b*c^4*u^2 + b*c^3*u^3 + c^5*u^2 +
      c^4*u^3) + w^11*(-a^4*b^2*u - 4*a^4*b*c*u - 2*a^4*b*u^2 + a^4*c*u^2 + a^3*b^2*c^2 -
      4*a^3*b^2*c*u - 5*a^3*b^2*u^2 + a^3*b*c^3 + 6*a^3*b*c^2*u + 9*a^3*b*c*u^2 + 3*a^3*b*u^3 -
      2*a^3*c^2*u^2 - 2*a^3*c*u^3 + a^2*b^4*u - 4*a^2*b^3*c*u - 8*a^2*b^3*u^2 + a^2*b^2*c^3 +
      5*a^2*b^2*c^2*u + 7*a^2*b^2*c*u^2 + 5*a^2*b^2*u^3 - a^2*b*c^4 - 3*a^2*b*c^3*u -
      11*a^2*b*c^2*u^2 - 5*a^2*b*c*u^3 - a^2*b*u^4 + a^2*c^4*u + a^2*c^3*u^2 + 3*a^2*c^2*u^3 +
      a^2*c*u^4 - a*b^4*c^2 - 3*a*b^4*c*u - 3*a*b^4*u^2 + 2*a*b^3*c^3 + 6*a*b^3*c^2*u +
      8*a*b^3*c*u^2 + 3*a*b^3*u^3 - a*b^2*c^4 - 4*a*b^2*c^3*u - 9*a*b^2*c^2*u^2 - 2*a*b^2*c*u^3 +
      2*a*b*c^4*u + 9*a*b*c^3*u^2 + 9*a*b*c^2*u^3 + a*b*c*u^4 - a*c^5*u - a*c^4*u^2 - a*c^3*u^3 -
      a*c^2*u^4 - b^5*c*u + b^4*c^2*u + 4*b^4*c*u^2 - 3*b^3*c^2*u^2 - 4*b^3*c*u^3 + b^2*c^4*u +
      3*b^2*c^3*u^2 + 2*b^2*c^2*u^3 + b^2*c*u^4 - b*c^5*u - 4*b*c^4*u^2 - 4*b*c^3*u^3 - b*c^2*u^4) +
      w^10*(-a^5*u^2 + a^4*b^2*u - 2*a^4*b*u^2 + a^4*c^2*u + 3*a^4*c*u^2 + a^4*u^3 + a^3*b^3*u -
      a^3*b^2*c^2 - 3*a^3*b^2*c*u - 3*a^3*b^2*u^2 + 2*a^3*b*c^2*u + 6*a^3*b*c*u^2 + a^3*b*u^3 -
      2*a^3*c^3*u - 4*a^3*c^2*u^2 - 2*a^3*c*u^3 - a^2*b^3*c^2 - 3*a^2*b^3*c*u - 2*a^2*b^3*u^2 +
      a^2*b^2*c^3 + 4*a^2*b^2*c^2*u + 12*a^2*b^2*c*u^2 + 3*a^2*b^2*u^3 - 4*a^2*b*c^3*u -
      7*a^2*b*c^2*u^2 - 5*a^2*b*c*u^3 + a^2*c^4*u + 4*a^2*c^3*u^2 + 2*a^2*c^2*u^3 - a*b^4*c*u -
      2*a*b^4*u^2 + 2*a*b^3*c^2*u + 7*a*b^3*c*u^2 + 3*a*b^3*u^3 - 3*a*b^2*c^3*u - 10*a*b^2*c^2*u^2 -
      11*a*b^2*c*u^3 - 2*a*b^2*u^4 + 2*a*b*c^4*u + 5*a*b*c^3*u^2 + 6*a*b*c^2*u^3 + 2*a*b*c*u^4 -
      3*a*c^4*u^2 - 3*a*c^3*u^3 - a*c^2*u^4 - b^5*u^2 + b^4*c^2*u + b^4*u^3 - 2*b^3*c^3*u -
      2*b^3*c^2*u^2 + b^2*c^4*u + 2*b^2*c^3*u^2 + 4*b^2*c^2*u^3 + b^2*c*u^4 - b*c^2*u^4 + c^5*u^2 +
      c^4*u^3) + w^9*(-a^4*b*c*u - 2*a^4*b*u^2 + a^4*u^3 - a^3*b^2*c*u - 3*a^3*b^2*u^2 +
      3*a^3*b*c^2*u + 7*a^3*b*c*u^2 + 4*a^3*b*u^3 - 3*a^3*c^2*u^2 - 2*a^3*c*u^3 - a^3*u^4 -
      a^2*b^3*c*u - 2*a^2*b^3*u^2 + 3*a^2*b^2*c^2*u + 6*a^2*b^2*c*u^2 + 3*a^2*b^2*u^3 -
      2*a^2*b*c^3*u - 12*a^2*b*c^2*u^2 - 8*a^2*b*c*u^3 - a^2*b*u^4 + 4*a^2*c^3*u^2 + 4*a^2*c^2*u^3 +
      a^2*c*u^4 - a*b^4*c*u - a*b^4*u^2 + 3*a*b^3*c^2*u + 5*a*b^3*c*u^2 + 3*a*b^3*u^3 -
      2*a*b^2*c^3*u - 4*a*b^2*c^2*u^2 - 6*a*b^2*c*u^3 - a*b^2*u^4 + 6*a*b*c^3*u^2 + 7*a*b*c^2*u^3 +
      2*a*b*c*u^4 - a*c^4*u^2 - 2*a*c^3*u^3 + b^4*c^2*u + 2*b^4*c*u^2 + b^4*u^3 - 2*b^3*c^3*u -
      2*b^3*c^2*u^2 - 5*b^3*c*u^3 - b^3*u^4 + b^2*c^4*u + 2*b^2*c^3*u^2 + 3*b^2*c^2*u^3 +
      2*b^2*c*u^4 - 2*b*c^4*u^2 - 5*b*c^3*u^3 - 2*b*c^2*u^4 + c^4*u^3 + c^3*u^4) + w^8*(-a^7 -
      7*a^5*b*u + a^4*b*u^2 + 7*a^4*c^2*u + 2*a^4*c*u^2 + a^4*u^3 - 7*a^3*b^3*c - a^3*b^2*c*u -
      14*a^3*b^2*u^2 - a^3*b*c^2*u + 4*a^3*b*c*u^2 + 4*a^3*b*u^3 - 4*a^3*c^2*u^2 - 3*a^3*c*u^3 -
      a^2*b^3*c*u - 2*a^2*b^3*u^2 + 14*a^2*b^2*c^3 + 2*a^2*b^2*c^2*u + 7*a^2*b^2*c*u^2 +
      8*a^2*b^2*u^3 + 2*a^2*b*c^2*u^2 - 9*a^2*b*c*u^3 - a^2*b*u^4 + 2*a^2*c^3*u^2 + 6*a^2*c^2*u^3 +
      4*a^2*c*u^4 - 14*a*b^4*c*u - a*b^4*u^2 + 2*a*b^3*c^2*u + 4*a*b^3*c*u^2 - 2*a*b^3*u^3 -
      3*a*b^2*c^3*u - 8*a*b^2*c^2*u^2 - 5*a*b^2*c*u^3 - 7*a*b*c^5 + a*b*c^4*u + 3*a*b*c^3*u^2 +
      5*a*b*c^2*u^3 + 3*a*b*c*u^4 - 7*a*c^4*u^2 - 5*a*c^3*u^3 - a*c^2*u^4 - b^7 + b^4*c*u^2 +
      b^4*u^3 + 7*b^3*c^3*u - 4*b^3*c^2*u^2 + 4*b^2*c^3*u^2 + 13*b^2*c^2*u^3 + 2*b^2*c*u^4 -
      b*c^4*u^2 - 2*b*c^2*u^4 + c^7 + c^4*u^3) + w^7*(a^7 + 7*a^5*b*u - a^4*b*u^2 - 7*a^4*c^2*u +
      7*a^3*b^3*c + 12*a^3*b^2*u^2 + a^3*b*c^2*u + 2*a^3*b*c*u^2 + 2*a^3*b*u^3 + a^3*c^2*u^2 -
      4*a^3*c*u^3 - a^3*u^4 - a^2*b^3*u^2 - 14*a^2*b^2*c^3 + a^2*b^2*c^2*u + 4*a^2*b^2*c*u^2 +
      2*a^2*b^2*u^3 - a^2*b*c^3*u - 10*a^2*b*c^2*u^2 - 9*a^2*b*c*u^3 - 4*a^2*b*u^4 + 4*a^2*c^2*u^3 +
      14*a*b^4*c*u + 3*a*b^3*c*u^2 + 7*a*b^3*u^3 - 5*a*b^2*c^2*u^2 - 7*a*b^2*c*u^3 - 3*a*b^2*u^4 +
      7*a*b*c^5 + 4*a*b*c^3*u^2 + 8*a*b*c^2*u^3 + 2*a*b*c*u^4 + 6*a*c^4*u^2 - 2*a*c^3*u^3 -
      4*a*c^2*u^4 + b^7 + b^4*c*u^2 - 7*b^3*c^3*u - 2*b^3*c^2*u^2 - 3*b^3*c*u^3 - b^3*u^4 +
      2*b^2*c^3*u^2 - 9*b^2*c^2*u^3 - 2*b^2*c*u^4 - b*c^4*u^2 - 3*b*c^3*u^3 + 2*b*c^2*u^4 - c^7 +
      c^3*u^4) + w^6*(a^4*u^3 + 2*a^3*b*u^3 - a^3*c^2*u^2 - 2*a^3*c*u^3 - a^3*u^4 + 2*a^2*b^2*c*u^2
      + 2*a^2*b^2*u^3 - 2*a^2*b*c^2*u^2 - 4*a^2*b*c*u^3 - 2*a^2*b*u^4 + a^2*c^3*u^2 + 2*a^2*c^2*u^3
      + 2*a^2*c*u^4 + 2*a*b^3*c*u^2 + 2*a*b^3*u^3 - 4*a*b^2*c^2*u^2 - 7*a*b^2*c*u^3 - 2*a*b^2*u^4 +
      a*b*c^3*u^2 + 5*a*b*c^2*u^3 + 5*a*b*c*u^4 + a*b*u^5 - a*c^3*u^3 - a*c^2*u^4 - a*c*u^5 +
      b^4*u^3 - b^3*c^2*u^2 - 3*b^3*c*u^3 - b^3*u^4 + b^2*c^3*u^2 + 5*b^2*c^2*u^3 + 3*b^2*c*u^4 -
      3*b*c^3*u^3 - 3*b*c^2*u^4 - b*c*u^5 + c^4*u^3 + c^3*u^4) + w^5*(a^3*b*c*u^2 - a^3*u^4 +
      a^2*b^2*c*u^2 + 2*a^2*b^2*u^3 - 2*a^2*b*c^2*u^2 - 3*a^2*b*c*u^3 - a^2*b*u^4 + a^2*c^2*u^3 +
      2*a^2*c*u^4 + a^2*u^5 + 2*a*b^3*u^3 - a*b^2*c^2*u^2 - 5*a*b^2*c*u^3 - 3*a*b^2*u^4 +
      a*b*c^3*u^2 + 5*a*b*c^2*u^3 + 4*a*b*c*u^4 - a*c^3*u^3 - 3*a*c^2*u^4 - a*c*u^5 - b^3*c*u^3 -
      b^3*u^4 + 2*b^2*c^2*u^3 + 3*b^2*c*u^4 + b^2*u^5 - b*c^3*u^3 - 3*b*c^2*u^4 - b*c*u^5 + c^3*u^4
      + c^2*u^5) + w^4*(a^3*b*u^3 - a^3*c*u^3 + a^2*b^2*u^3 - 3*a^2*b*c*u^3 - 3*a^2*b*u^4 +
      2*a^2*c^2*u^3 + a^2*c*u^4 - 2*a*b^2*c*u^3 - 2*a*b^2*u^4 + 3*a*b*c^2*u^3 + 4*a*b*c*u^4 +
      2*a*b*u^5 - a*c^3*u^3 - a*c^2*u^4 - b^3*c*u^3 + 2*b^2*c^2*u^3 + 2*b^2*c*u^4 - b*c^3*u^3 -
      2*b*c^2*u^4 - b*c*u^5) + w^3*(-a^3*u^4 - a^2*b*c*u^3 - a^2*b*u^4 + 2*a^2*c*u^4 + a^2*u^5 -
      a*b^2*c*u^3 - a*b^2*u^4 + a*b*c^2*u^3 + 3*a*b*c*u^4 - 2*a*c^2*u^4 - a*c*u^5 - b^3*u^4 +
      2*b^2*c*u^4 + b^2*u^5 - 2*b*c^2*u^4 - b*c*u^5 + c^3*u^4 + c^2*u^5) + w^2*(-a^2*b*u^4 +
      a^2*c*u^4 - a*b^2*u^4 + 3*a*b*c*u^4 + a*b*u^5 - a*c^2*u^4 - a*c*u^5 + b^2*c*u^4 - b*c^2*u^4 -
      b*c*u^5) + w*(-a^7 - 7*a^5*b*u + 7*a^4*c^2*u - 7*a^3*b^3*c - 14*a^3*b^2*u^2 + 14*a^2*b^2*c^3 +
      7*a^2*b*c^2*u^2 + 7*a^2*c*u^4 + a^2*u^5 - 14*a*b^4*c*u - 7*a*b^3*u^3 - 7*a*b*c^5 + 2*a*b*u^5 -
      7*a*c^4*u^2 - 2*a*c*u^5 - b^7 + 7*b^3*c^3*u + 14*b^2*c^2*u^3 + b^2*u^5 + 5*b*c*u^5 + c^7 +
      c^2*u^5)) * hw

/-- The norm form `∏_{k<7} (u - wᵏ a - (wᵏ)² b + (wᵏ)⁵ c)`. -/
private theorem prod_norm_form {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (u a b c : A) :
    ∏ k ∈ range 7, (u - w ^ k * a - (w ^ k) ^ 2 * b + (w ^ k) ^ 5 * c) =
      -a^7 - 7*a^5*b*u + 7*a^4*c^2*u - 7*a^3*b^3*c - 14*a^3*b^2*u^2 + 14*a^2*b^2*c^3 +
      7*a^2*b*c^2*u^2 + 7*a^2*c*u^4 - 14*a*b^4*c*u - 7*a*b^3*u^3 - 7*a*b*c^5 - 7*a*c^4*u^2 - b^7
      + 7*b^3*c^3*u + 14*b^2*c^2*u^3 + 7*b*c*u^5 + c^7 + u^7 := by
  have h7 : w ^ 7 = 1 := by linear_combination (w - 1) * hw
  rw [← norm7 hw]
  have hp : ∀ n m : ℕ, w ^ (n + 7 * m) = w ^ n := fun n m => by
    rw [pow_add, pow_mul, h7, one_pow, mul_one]
  simp only [prod_range_succ, prod_range_zero, one_mul, ← pow_mul, Nat.reduceMul]
  rw [show w ^ 8 = w ^ 1 from hp 1 1, show w ^ 10 = w ^ 3 from hp 3 1,
    show w ^ 12 = w ^ 5 from hp 5 1, show w ^ 15 = w ^ 1 from hp 1 2,
    show w ^ 20 = w ^ 6 from hp 6 2, show w ^ 25 = w ^ 4 from hp 4 3,
    show w ^ 30 = w ^ 2 from hp 2 4]

/-- `∏_{k<7} (1 - wᵏ Y) = 1 - Y⁷`. -/
private theorem prod_one_sub_pow_mul {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (Y : A) :
    ∏ k ∈ range 7, (1 - w ^ k * Y) = 1 - Y ^ 7 := by
  have := prod_norm_form hw 1 Y 0 0
  simp only [mul_zero, sub_zero, add_zero] at this
  rw [this]; ring

/-- The norm of the dissected form: `∏_{k<7} L(wᵏ X) = D(X⁷)`. -/
private theorem prod_dissected {A : Type*} [CommRing A] {w : A}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (u y z g x : A) :
    ∏ k ∈ range 7, (u - w ^ k * x * y - (w ^ k) ^ 2 * x ^ 2 * g + (w ^ k) ^ 5 * x ^ 5 * z) =
      dForm u y z g (x ^ 7) := by
  have := prod_norm_form hw u (x * y) (x ^ 2 * g) (x ^ 5 * z)
  rw [show (∏ k ∈ range 7, (u - w ^ k * x * y - (w ^ k) ^ 2 * x ^ 2 * g +
      (w ^ k) ^ 5 * x ^ 5 * z)) = ∏ k ∈ range 7, (u - w ^ k * (x * y) - (w ^ k) ^ 2 *
      (x ^ 2 * g) + (w ^ k) ^ 5 * (x ^ 5 * z)) from prod_congr rfl fun _ _ => by ring, this]
  simp only [dForm]
  ring

/-! ### The norm of Euler's product -/

section Norm

open PowerSeries.WithPiTopology

local notation "Ec" => pentagonalSeries ℂ

/-- `∏_{k<7} (1 - (ζᵏX)ⁿ) = (1 - Xⁿ)⁷` if `7 ∣ n`, else `1 - X^{7n}`. -/
private theorem prod_rescale_one_sub_X_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) (n : ℕ) :
    ∏ k ∈ range 7, rescale (ζ ^ k) (1 - X ^ (n + 1) : ℂ⟦X⟧) =
      if 7 ∣ n + 1 then (1 - X ^ (n + 1)) ^ 7 else 1 - X ^ (7 * (n + 1)) := by
  have hr : ∀ k : ℕ, rescale (ζ ^ k) (1 - X ^ (n + 1) : ℂ⟦X⟧) =
      1 - (C (ζ ^ (n + 1))) ^ k * X ^ (n + 1) := by
    intro k
    rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow, ← map_pow, ← pow_mul,
      ← pow_mul, mul_comm k]
  simp only [hr]
  split_ifs with h5
  · rw [(hζ.pow_eq_one_iff_dvd _).mpr h5, map_one]
    simp
  · rw [prod_one_sub_pow_mul, ← pow_mul, mul_comm]
    have hne : ζ ^ (n + 1) ≠ 1 := fun h => h5 ((hζ.pow_eq_one_iff_dvd _).mp h)
    have h5' : (ζ ^ (n + 1)) ^ 7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have : (ζ ^ (n + 1) - 1) * ((ζ ^ (n + 1)) ^ 6 + (ζ ^ (n + 1)) ^ 5 + (ζ ^ (n + 1)) ^ 4 +
        (ζ ^ (n + 1)) ^ 3 + (ζ ^ (n + 1)) ^ 2 + ζ ^ (n + 1) + 1) = 0 := by
      linear_combination h5'
    have hc := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have := congrArg C hc
    simpa using this

/-- The norm `∏_{k<7} E(ζᵏ X)` of Euler's product: `N(E) E(X⁴⁹) = E(X⁷)⁸`. -/
private theorem norm_pentagonalSeries {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    (∏ k ∈ range 7, rescale (ζ ^ k) Ec) * e7 (e7 Ec) = e7 Ec ^ 8 := by
  have h1 : HasProd (fun n : ℕ => ∏ k ∈ range 7, rescale (ζ ^ k) (1 - X ^ (n + 1)))
      (∏ k ∈ range 7, rescale (ζ ^ k) Ec) :=
    hasProd_prod fun k _ => hasProd_rescale _ (hasProd_one_sub_X_pow ℂ)
  have hterm := prod_rescale_one_sub_X_pow hζ
  simp only [hterm] at h1
  have hg : Function.Injective fun j : ℕ => 7 * j + 6 := fun a b h => by simp at h; omega
  have hoff : ∀ {f : ℕ → ℂ⟦X⟧} (x : ℕ), x ∉ Set.range (fun j : ℕ => 7 * j + 6) →
      (if 7 ∣ x + 1 then f x else 1) = 1 := by
    intro f x hx
    rw [ite_eq_right]
    rintro ⟨j, hj⟩
    exact hx ⟨j - 1, by simp only; omega⟩
  have hA : HasProd (fun n : ℕ => if 7 ∣ n + 1 then (1 - X ^ (7 * (n + 1)) : ℂ⟦X⟧) else 1)
      (e7 (e7 Ec)) := by
    refine (hg.hasProd_iff (f := fun n : ℕ => if 7 ∣ n + 1 then (1 - X ^ (7 * (n + 1)) : ℂ⟦X⟧)
      else 1) fun x hx => hoff (f := fun n : ℕ => (1 - X ^ (7 * (n + 1)) : ℂ⟦X⟧)) x hx).mp ?_
    refine (hasProd_expand 7 (hasProd_expand_pentagonal 7)).congr_fun fun j => ?_
    simp only [Function.comp_apply, show 7 ∣ 7 * j + 6 + 1 from ⟨j + 1, by ring⟩, ite_true,
      map_sub, map_one, map_pow, expand_X, ← pow_mul]
    ring_nf
  have hB : HasProd (fun n : ℕ => if 7 ∣ n + 1 then (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 7 else 1)
      (e7 Ec ^ 7) := by
    refine (hg.hasProd_iff (f := fun n : ℕ => if 7 ∣ n + 1 then (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 7
      else 1) fun x hx => hoff (f := fun n : ℕ => (1 - X ^ (n + 1) : ℂ⟦X⟧) ^ 7) x hx).mp ?_
    refine ((hasProd_expand_pentagonal 7).pow 7).congr_fun fun j => ?_
    simp only [Function.comp_apply, show 7 ∣ 7 * j + 6 + 1 from ⟨j + 1, by ring⟩, ite_true]
    ring_nf
  have hL := h1.mul hA
  have hR := (hasProd_expand_pentagonal 7).mul hB
  rw [show e7 Ec ^ 8 = e7 Ec * e7 Ec ^ 7 by ring]
  refine hL.unique (hR.congr_fun fun n => ?_)
  split_ifs <;> ring

end Norm

/-! ### The norm identity in `ℤ⟦X⟧` -/

/-- The norm identity `D G = E⁸`. -/
private theorem norm_identity :
    dForm (sect 7 0 E) (-sect 7 1 E) (sect 7 5 E) (e7 E) X * e7 E = E ^ 8 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hE := congrArg (PowerSeries.map (Int.castRingHom ℂ)) pentagonalSeries_eq_dissection
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_expand, map_X,
    map_pentagonalSeries] at hE
  set φ := PowerSeries.map (Int.castRingHom ℂ)
  set a := expand 7 (by norm_num) (φ (sect 7 0 E))
  set y := -expand 7 (by norm_num) (φ (sect 7 1 E))
  set z := expand 7 (by norm_num) (φ (sect 7 5 E))
  set g := expand 7 (by norm_num) (expand 7 (by norm_num) (pentagonalSeries ℂ))
  have hw : (C ζ) ^ 6 + (C ζ) ^ 5 + (C ζ) ^ 4 + (C ζ) ^ 3 + (C ζ) ^ 2 + C ζ + 1 =
      (0 : ℂ⟦X⟧) := by
    have h7 := hζ.pow_eq_one
    have hne := hζ.ne_one (by norm_num)
    have : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination h7
    have hc := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    simpa using congrArg C hc
  have hres : ∀ k : ℕ, rescale (ζ ^ k) (pentagonalSeries ℂ) =
      a - (C ζ) ^ k * X * y - ((C ζ) ^ k) ^ 2 * X ^ 2 * g + ((C ζ) ^ k) ^ 5 * X ^ 5 * z := by
    intro k
    have hz : (ζ ^ k) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hE]
    simp only [map_sub, map_mul, map_add, map_pow, map_neg, rescale_X, rescale_expand 7 hz,
      a, y, z, g]
    ring
  have hN := norm_pentagonalSeries hζ
  simp only [hres, prod_dissected hw] at hN
  apply injective_expand 7
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_mul, map_dForm, map_pow, map_neg, map_expand, map_X, map_pentagonalSeries,
    expand_X]
  exact hN

end SevenDissection

/-- The formal seven-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(7n + 5) Xⁿ) f(X)⁸ = 7 f(X⁷)³ f(X)⁴ + 49 X f(X⁷)⁷`, where `f(X) = pentagonalSeries ℤ`
(Andrews–Askey–Roy, §11.7). -/
theorem partitionPowerSeries_seven_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (7 * n + 5) : ℤ))) *
        pentagonalSeries ℤ ^ 8 =
      7 * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 3 * pentagonalSeries ℤ ^ 4 +
        49 * PowerSeries.X * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 7 :=
  SevenDissection.seven_dissection_of_norm SevenDissection.norm_identity

/-- Ramanujan's seven-dissection: for `|q| < 1`,
`∑_{n ≥ 0} p(7n + 5) qⁿ = 7 f(q⁷)³ / f(q)⁴ + 49 q f(q⁷)⁷ / f(q)⁸`, where `f` is Euler's function
`eulerReciprocal` (Andrews–Askey–Roy, §11.7). -/
theorem hasSum_partitionFunction_seven {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionFunction (7 * n + 5) : ℂ) * q ^ n)
      (7 * eulerReciprocal (q ^ 7) ^ 3 / eulerReciprocal q ^ 4 +
        49 * q * eulerReciprocal (q ^ 7) ^ 7 / eulerReciprocal q ^ 8) := by
  have hq7 : ‖q ^ 7‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hS := hasSumAt_mk_partitionFunction_mul_add (a := 7) (by norm_num) 5 hq
  have hf := RamanujanCongruences.hasSumAt_pentagonalSeries hq
  have hf7 := hasSumAt_expand (p := 7) (by decide)
    (RamanujanCongruences.hasSumAt_pentagonalSeries hq7)
  have hL := hS.mul (hf.pow 8)
  rw [partitionPowerSeries_seven_dissection] at hL
  have hR := ((((hasSumAt_C (7 : ℤ) q).mul (hf7.pow 3)).mul (hf.pow 4)).add
    (((hasSumAt_C (49 : ℤ) q).mul (hasSumAt_X q)).mul (hf7.pow 7)))
  simp only [map_ofNat, algebraMap_int_eq] at hR
  have hE := hL.unique hR
  have h0 := eulerFunction_ne_zero_of_norm_lt_one hq
  rw [(hasProd_eulerReciprocal hq).2, (hasProd_eulerReciprocal hq7).2]
  rw [hasSumAt_int_iff] at hS
  simp only [coeff_mk] at hS
  convert hS using 1
  field_simp
  linear_combination hE.symm

/-- Ramanujan's partition congruence `p(11n + 6) ≡ 0 (mod 11)` (Andrews–Askey–Roy, §11.7;
DLMF §27.14(v)). -/
theorem eleven_dvd_card_partition (n : ℕ) : 11 ∣ partitionFunction (11 * n + 6) :=
  ramanujan_mod_eleven n

/-- The formal five-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵`, where `f(X) = pentagonalSeries ℤ` (Andrews–Askey–Roy,
§11.7). Evaluated at `|x| < 1` it gives DLMF 27.14.15 (`hasSum_partitionFunction_five`). -/
theorem partitionPowerSeries_five_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (5 * n + 4) : ℤ))) *
      pentagonalSeries ℤ ^ 6 =
        5 * (PowerSeries.expand 5 (by decide) (pentagonalSeries ℤ)) ^ 5 :=
  FiveDissection.five_dissection_of_norm FiveDissection.norm_identity

end DLMF.NumberTheory
