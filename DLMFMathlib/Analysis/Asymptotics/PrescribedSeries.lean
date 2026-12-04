/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prescribed asymptotic sums on arbitrary regions and logarithmic sectors

Olver, *Asymptotics and Special Functions*, Chapter 1, §9, pp. 22–24.
The arbitrary-region construction need not be continuous.
The analytic construction lives in the logarithmic coordinate and keeps its sheet.
-/

public noncomputable section

open Filter Set Asymptotics Finset
open scoped Topology

namespace Asymptotics

/-- The cutoff radius of the `n`-th term in the arbitrary-region asymptotic sum. -/
@[expose] def invPowCutoffRadius (a : ℕ → ℂ) (n : ℕ) : ℝ := 2 ^ n * (‖a n‖ + 1)

/-- The arbitrary-region asymptotic sum: keep the `n`-th term once `‖z‖` exceeds its cutoff. -/
@[expose] def invPowCutoffSum (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖), z⁻¹ ^ n * a n

/-- The defining formula of the cutoff radius. -/
theorem invPowCutoffRadius_def (a : ℕ → ℂ) (n : ℕ) :
    invPowCutoffRadius a n = 2 ^ n * (‖a n‖ + 1) := rfl

/-- The defining finite sum of the arbitrary-region asymptotic sum. -/
theorem invPowCutoffSum_def (a : ℕ → ℂ) (z : ℂ) : invPowCutoffSum a z =
    ∑ n ∈ (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖),
      z⁻¹ ^ n * a n := rfl

/-- Termwise bound for the cutoff sum: beyond index `N`, a kept term is at most
`‖z⁻¹‖ ^ N` times `‖a N‖` (for `n = N`) or `2⁻ⁿ` (for `n > N`). -/
theorem norm_inv_pow_mul_le_of_cutoff {a : ℕ → ℂ} {z : ℂ} (hz : 1 ≤ ‖z‖) {N n : ℕ} (hn : N ≤ n)
    (hR : invPowCutoffRadius a n ≤ ‖z‖) :
    ‖z⁻¹ ^ n * a n‖ ≤ ‖z⁻¹‖ ^ N * (‖a N‖ * (if n = N then 1 else 0) + (1 / 2) ^ n) := by
  have hρ1 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  rw [norm_mul, norm_pow]
  rcases hn.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte]; nlinarith [pow_nonneg (norm_nonneg z⁻¹) N, norm_nonneg (a N),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) N]
  · simp only [hlt.ne', ↓reduceIte, mul_zero, zero_add]
    have ha : ‖a n‖ ≤ ‖z‖ * (1 / 2) ^ n := by
      unfold invPowCutoffRadius at hR
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
    have hpow : ‖z⁻¹‖ ^ n ≤ ‖z⁻¹‖ ^ N * ‖z⁻¹‖ := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one (norm_nonneg _) hρ1 hlt
    calc ‖z⁻¹‖ ^ n * ‖a n‖ ≤ (‖z⁻¹‖ ^ N * ‖z⁻¹‖) * (‖z‖ * (1 / 2) ^ n) := by gcongr
      _ = ‖z⁻¹‖ ^ N * (1 / 2) ^ n := by
        rw [norm_inv]; field_simp

/-- Every coefficient sequence has an asymptotic sum on an arbitrary unbounded region.
Olver, Chapter 1, §9. No continuity is asserted. -/
theorem exists_hasAsymptoticExpansion_inv_pow_region (a : ℕ → ℂ) (S : Set ℂ) :
    ∃ f : ℂ → ℂ, HasAsymptoticExpansion (comap norm atTop ⊓ 𝓟 S)
      (fun n (z : ℂ) => z⁻¹ ^ n) a f := by
  refine ⟨invPowCutoffSum a, fun N => ?_⟩
  set C : ℝ := max 1 (∑ n ∈ range N, invPowCutoffRadius a n)
  have hev : ∀ᶠ z in comap norm atTop ⊓ 𝓟 S, C ≤ ‖z‖ :=
    mem_inf_of_left (tendsto_comap.eventually (eventually_ge_atTop C))
  refine IsBigO.of_bound (‖a N‖ + 2) (hev.mono fun z hz => ?_)
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  set s := (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖)
  have hRN : ∀ n ∈ range N, invPowCutoffRadius a n ≤ ‖z‖ := fun n hn =>
    (single_le_sum (fun i _ => by unfold invPowCutoffRadius; positivity) hn).trans
      ((le_max_right _ _).trans hz)
  have hsub : range N ⊆ s := by
    intro n hn
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hRN n hn⟩
    refine le_trans ?_ (hRN n hn)
    unfold invPowCutoffRadius
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    nlinarith [norm_nonneg (a n), pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hdiff : invPowCutoffSum a z - ∑ n ∈ range N, z⁻¹ ^ n • a n =
      ∑ n ∈ s \ range N, z⁻¹ ^ n * a n := by
    simp only [smul_eq_mul, invPowCutoffSum]
    rw [← sum_sdiff hsub, add_sub_cancel_right]
  rw [hdiff, norm_pow]
  have hgeom : ∑ n ∈ s \ range N, (1 / 2 : ℝ) ^ n ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _))
      (fun _ _ _ => by positivity)).trans (sum_geometric_two_le _)
  have hind : ∑ n ∈ s \ range N, (if n = N then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  calc ‖∑ n ∈ s \ range N, z⁻¹ ^ n * a n‖
      ≤ ∑ n ∈ s \ range N, ‖z⁻¹‖ ^ N * (‖a N‖ * (if n = N then 1 else 0) + (1 / 2) ^ n) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        obtain ⟨hns, hnN⟩ := mem_sdiff.mp hn
        exact norm_inv_pow_mul_le_of_cutoff hz1 (not_lt.mp (mem_range.not.mp hnN))
          (mem_filter.mp hns).2
    _ = ‖z⁻¹‖ ^ N * (‖a N‖ * ∑ n ∈ s \ range N, (if n = N then (1 : ℝ) else 0) +
          ∑ n ∈ s \ range N, (1 / 2 : ℝ) ^ n) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ ‖z⁻¹‖ ^ N * (‖a N‖ * 1 + 2) := by gcongr
    _ = (‖a N‖ + 2) * ‖z⁻¹‖ ^ N := by ring

/-- The analytic cutoff construction converges normally on any bounded logarithmic sector and
has the prescribed expansion, even when the sector covers more than one full turn.
Olver, Chapter 1, §9. Zero coefficients are omitted. -/
theorem exists_analytic_cutoff_sum_log_sector (a : ℕ → ℂ) {α β R b p : ℝ}
    (hαβ : α < β) (hR : 0 < R) (hb : 0 < b) (hbR : b < R)
    (hp : 0 < p) (hpangle : p * (β - α) < Real.pi) :
    let term : ℕ → ℂ → ℂ := fun n w => if a n = 0 then 0 else
      a n * Complex.exp (-(n : ℂ) * w) *
        (1 - Complex.exp (-Complex.exp (p * (w - Complex.I * ((α + β) / 2))) *
          (b : ℂ) ^ n / ‖a n‖))
    SummableLocallyUniformlyOn term {w | Real.log R < w.re ∧ w.im ∈ Icc α β} ∧
      ∃ f : ℂ → ℂ,
        AnalyticOnNhd ℂ f {w | Real.log R < w.re ∧ w.im ∈ Icc α β} ∧
        (∀ w, Real.log R < w.re → w.im ∈ Icc α β → HasSum (fun n => term n w) (f w)) ∧
        HasAsymptoticExpansion (comap Complex.re atTop ⊓ 𝓟 {w | w.im ∈ Icc α β})
          (fun n w => Complex.exp (-(n : ℂ) * w)) a f := by
  sorry

end Asymptotics
