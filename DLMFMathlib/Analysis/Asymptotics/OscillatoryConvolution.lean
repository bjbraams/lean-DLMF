/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Two boundary waves of an oscillatory Cauchy product

Over any complete normed field, two coefficient sequences with absolutely summable
errors from constants have a Cauchy product asymptotic consisting of two unit-modulus
waves. Their boundary coefficients are the convergent error series plus the corresponding
geometric boundary terms. Mathlib’s absolute Cauchy-product theorem makes the product
of the two errors summable; its terms therefore tend to zero.

The two frequencies must be distinct. Each frequency may equal one, and either limiting
constant may vanish. Coincident frequencies instead give a resonant linear factor and
are excluded from this two-wave formula. The assertion is a limit in the degree, with no
additional uniformity in the frequencies claimed.
-/

public noncomputable section
open Filter Finset
open scoped Topology

namespace Asymptotics
/-- Distinct unit-modulus waves give the two boundary terms of a Cauchy product when
both coefficient sequences have absolutely summable deviations from constants. -/
theorem tendsto_oscillatory_convolution_sub_boundary_terms {K : Type*}
    [NormedField K] [CompleteSpace K]
    {a b : ℕ → K} {A B u v : K} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (ha : Summable (fun k => ‖a k - A‖)) (hb : Summable (fun k => ‖b k - B‖)) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ range (n + 1), a k * b (n - k) * u ^ k * v ^ (n - k)) -
      v ^ n * (B * (A / (1 - u / v) + ∑' k : ℕ, (a k - A) * (u / v) ^ k)) -
      u ^ n * (A * (B / (1 - v / u) + ∑' k : ℕ, (b k - B) * (v / u) ^ k)))
      atTop (𝓝 0) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have huvnorm : ‖u / v‖ = 1 := by rw [norm_div, hu, hv, div_self one_ne_zero]
  have hvunorm : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_self one_ne_zero]
  have ha' : Summable (fun k => (a k - A) * (u / v) ^ k) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow, huvnorm, one_pow, mul_one] using ha
  have hb' : Summable (fun k => (b k - B) * (v / u) ^ k) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow, hvunorm, one_pow, mul_one] using hb
  have hau : Summable (fun k => ‖(a k - A) * u ^ k‖) := by
    simpa only [norm_mul, norm_pow, hu, one_pow, mul_one] using ha
  have hbv : Summable (fun k => ‖(b k - B) * v ^ k‖) := by
    simpa only [norm_mul, norm_pow, hv, one_pow, mul_one] using hb
  have hconv :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hau hbv).of_norm.tendsto_atTop_zero
  have hconv' : Tendsto (fun n : ℕ => ∑ k ∈ range (n + 1),
      ((a k - A) * u ^ k) * ((b (n - k) - B) * v ^ (n - k))) atTop (𝓝 0) := by
    simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using hconv
  have hunit {w : K} (hw : ‖w‖ = 1) {e : ℕ → K} (he : Tendsto e atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => w ^ n * e n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul, norm_pow, hw, one_pow, one_mul, norm_zero] using he.norm
  have haerr : Tendsto (fun n : ℕ => v ^ n * (B *
      ((∑ k ∈ range (n + 1), (a k - A) * (u / v) ^ k) -
        ∑' k : ℕ, (a k - A) * (u / v) ^ k))) atTop (𝓝 0) := by
    apply hunit hv
    simpa only [mul_zero, sub_self, Function.comp_def] using
      ((ha'.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
        (∑' k : ℕ, (a k - A) * (u / v) ^ k)).const_mul B
  have hberr : Tendsto (fun n : ℕ => u ^ n * (A *
      ((∑ k ∈ range (n + 1), (b k - B) * (v / u) ^ k) -
        ∑' k : ℕ, (b k - B) * (v / u) ^ k))) atTop (𝓝 0) := by
    apply hunit hu
    simpa only [mul_zero, sub_self, Function.comp_def] using
      ((hb'.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
        (∑' k : ℕ, (b k - B) * (v / u) ^ k)).const_mul A
  have hpow (x y : K) (hy : y ≠ 0) {n k : ℕ} (hk : k ≤ n) :
      x ^ k * y ^ (n - k) = y ^ n * (x / y) ^ k := by
    rw [pow_sub₀ y hy hk, div_pow]
    ring
  have hdecomp (n : ℕ) :
      (∑ k ∈ range (n + 1), a k * b (n - k) * u ^ k * v ^ (n - k)) =
      A * B * (v ^ n / (1 - u / v) + u ^ n / (1 - v / u)) +
      v ^ n * B * (∑ k ∈ range (n + 1), (a k - A) * (u / v) ^ k) +
      u ^ n * A * (∑ k ∈ range (n + 1), (b k - B) * (v / u) ^ k) +
      ∑ k ∈ range (n + 1), ((a k - A) * u ^ k) * ((b (n - k) - B) * v ^ (n - k)) := by
    have hgeo : (∑ k ∈ range (n + 1), u ^ k * v ^ (n - k)) =
        v ^ n / (1 - u / v) + u ^ n / (1 - v / u) := by
      have he := geom₂_sum huv (n + 1)
      simp only [Nat.add_sub_cancel] at he
      rw [he]
      have h1 : 1 - u / v = (v - u) / v := by field_simp
      have h2 : 1 - v / u = (u - v) / u := by field_simp
      rw [h1, h2, div_div_eq_mul_div, div_div_eq_mul_div, pow_succ, pow_succ]
      field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huv.symm]
      ring
    have hleft : (∑ k ∈ range (n + 1), (a k - A) * B * (u ^ k * v ^ (n - k))) =
        v ^ n * B * (∑ k ∈ range (n + 1), (a k - A) * (u / v) ^ k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [hpow u v hv0 (by simpa using mem_range.mp hk)]
      ring
    have hright : (∑ k ∈ range (n + 1), A * (b (n - k) - B) *
        (u ^ k * v ^ (n - k))) =
        u ^ n * A * (∑ k ∈ range (n + 1), (b k - B) * (v / u) ^ k) := by
      have href := sum_range_reflect (fun k => A * (b k - B) *
        (u ^ (n - k) * v ^ k)) (n + 1)
      simp only [Nat.add_sub_cancel] at href
      have hs : (∑ k ∈ range (n + 1), A * (b (n - k) - B) *
          (u ^ k * v ^ (n - k))) = ∑ k ∈ range (n + 1),
            A * (b k - B) * (u ^ (n - k) * v ^ k) := by
        rw [← href]
        apply sum_congr rfl
        intro k hk
        have hkn : k ≤ n := by simpa using mem_range.mp hk
        rw [Nat.sub_sub_self hkn]
      rw [hs, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_comm (u ^ (n - k)), hpow v u hu0 (by simpa using mem_range.mp hk)]
      ring
    calc
      _ = ∑ k ∈ range (n + 1), ((A * B) * (u ^ k * v ^ (n - k)) +
          (a k - A) * B * (u ^ k * v ^ (n - k)) +
          A * (b (n - k) - B) * (u ^ k * v ^ (n - k)) +
          ((a k - A) * u ^ k) * ((b (n - k) - B) * v ^ (n - k))) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, hgeo, hleft,
          hright]
  have hlim := (hconv'.add haerr).add hberr
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  rw [hdecomp]
  ring
end Asymptotics
