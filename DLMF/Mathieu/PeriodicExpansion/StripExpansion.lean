module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.ModePairing
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import all DLMF.Mathieu.PeriodicExpansion.NormalizedModes
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricData
import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Periodic Mathieu expansion on a strip

The weighted synthesis map gives a convergent expansion on each closed substrip.
The period integrals determine its coefficients and grouping the two parities gives the
natural-number series of DLMF §28.11.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- The signed periodic Mathieu expansion sums to the function on a closed inner strip. -/
private theorem hasSum_periodicMathieu_closedStrip {f : ℂ → ℂ} {c s : ℝ} (hs : 0 ≤ s)
    (hsc : s < c) (hf : DifferentiableOn ℂ f (periodicStrip c))
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) (q : ℝ) :
    ∃ B : ℤ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧ ∀ z : ℂ, |z.im| ≤ s →
      HasSum (fun n => periodicMathieuExpansionCoeff q f n * periodicMathieuMode q n z) (f z) ∧
        ∀ n : ℤ, ‖periodicMathieuExpansionCoeff q f n * periodicMathieuMode q n z‖ ≤ B n := by
  let x := periodicTrigData (summable_periodicFourierCoeff_weight hs hsc hf hper)
  let V := periodicNormalizedMathieuMode hs q
  let L := periodicMathieuRow hs q
  have he {z : ℂ} (hz : |z.im| ≤ s) : periodicModeEvaluation hz x = f z :=
    periodicModeEvaluation_trigData hz _ (hasSum_periodicFourier hf hper (hz.trans_lt hsc))
  have hL (n : ℤ) := periodicMathieuRow_eq_integral hs q n x f (fun t =>
    he (by simpa only [ofReal_im, abs_zero] using hs))
  have H := hasSum_of_modeSynthesis (tendsto_periodicNormalizedMathieuMode_sub_norm q hs)
    L (periodicMathieuRow_normalized hs q) x
  refine ⟨fun n => ‖L n x • V n‖, H.1, fun _ => norm_nonneg _, fun z hz => ?_⟩
  let E := periodicModeEvaluation hz
  have hterm (n : ℤ) :
      E (L n x • V n) = periodicMathieuExpansionCoeff q f n * periodicMathieuMode q n z := by
    change E (periodicMathieuRow hs q n x • periodicNormalizedMathieuMode hs q n) = _
    rw [map_smul, smul_eq_mul, hL, show E (V n) = _ from
      periodicModeEvaluation_normalized hs q n hz]
    field_simp [periodicModeAmplitude_ne_zero]
  have hsum := E.hasSum H.2
  rw [show E x = f z from he hz] at hsum
  exact ⟨hsum.congr_fun (fun n => (hterm n).symm), fun n => (hterm n).symm ▸
    norm_periodicModeEvaluation_le hz (L n x • V n)⟩

/-- The period coefficient times its Mathieu mode at a natural index. -/
private def periodicMathieuNatTerm (q : ℝ) (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((1 / π : ℂ) * ∫ t in (0 : ℝ)..2 * π, f t * mathieuCe n t q) * mathieuCe n z q +
    if n = 0 then 0 else
      ((1 / π : ℂ) * ∫ t in (0 : ℝ)..2 * π, f t * mathieuSe n t q) * mathieuSe n z q

/-- Grouping opposite signed indices gives the natural-index contribution. -/
private theorem periodicMathieuNatTerm_eq_signed (q : ℝ) (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    periodicMathieuNatTerm q f n z =
      periodicMathieuExpansionCoeff q f n * periodicMathieuMode q n z +
        if n = 0 then 0 else
          periodicMathieuExpansionCoeff q f (-(n : ℤ)) * periodicMathieuMode q (-(n : ℤ)) z := by
  have h₀ : ¬(n : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg n)
  by_cases hn : n = 0
  · subst n
    simp [periodicMathieuNatTerm, periodicMathieuMode, periodicMathieuExpansionCoeff]
  have h₁ : -(n : ℤ) < 0 := by exact neg_lt_zero.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
  simp only [periodicMathieuNatTerm, periodicMathieuMode, periodicMathieuExpansionCoeff,
    h₀, h₁, hn, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

/-- The natural-index expansion sums to the function on a closed inner strip. -/
private theorem hasSum_periodicMathieuNat_closedStrip {f : ℂ → ℂ} {c s : ℝ} (hs : 0 ≤ s)
    (hsc : s < c) (hf : DifferentiableOn ℂ f (periodicStrip c))
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) (q : ℝ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ z : ℂ, |z.im| ≤ s →
      HasSum (fun n => periodicMathieuNatTerm q f n z) (f z) ∧
        ∀ n, ‖periodicMathieuNatTerm q f n z‖ ≤ B n := by
  obtain ⟨B, hB, hB₀, h⟩ := hasSum_periodicMathieu_closedStrip hs hsc hf hper q
  have hcast : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
  refine ⟨fun n : ℕ => B n + B (-(n : ℤ)), (hB.comp_injective hcast).add
    (hB.comp_injective (neg_injective.comp hcast)), fun z hz => ?_⟩
  let T (n : ℤ) := periodicMathieuExpansionCoeff q f n * periodicMathieuMode q n z
  have hT : HasSum T (f z) := (h z hz).1
  have hS := hT.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (T 0))
  rw [add_sub_cancel_right] at hS
  have he (n : ℕ) : periodicMathieuNatTerm q f n z =
      (T n + T (-(n : ℤ))) - if n = 0 then T 0 else 0 := by
    rw [periodicMathieuNatTerm_eq_signed]
    change T n + (if n = 0 then 0 else T (-(n : ℤ))) = _
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, sub_zero]
  refine ⟨hS.congr_fun (fun n => he n), fun n => ?_⟩
  have hN (m : ℤ) : ‖T m‖ ≤ B m := (h z hz).2 m
  rw [periodicMathieuNatTerm_eq_signed]
  change ‖T n + (if n = 0 then 0 else T (-(n : ℤ)))‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (hN _) ?_)
  split_ifs
  · rw [norm_zero]
    exact hB₀ _
  · exact hN _

/-- A compact subset of the open strip lies in a narrower closed strip. -/
private theorem exists_periodic_closedStrip_of_isCompact {c : ℝ} (hc : 0 < c) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ periodicStrip c) :
    ∃ s : ℝ, 0 ≤ s ∧ s < c ∧ ∀ z ∈ K, |z.im| ≤ s := by
  let S := (fun z : ℂ => |z.im|) '' insert (0 : ℂ) K
  have hS : IsCompact S := (hK.insert 0).image continuous_im.abs
  have hS₀ : (0 : ℝ) ∈ S := ⟨0, mem_insert _ _, by simp⟩
  obtain ⟨s, hs⟩ := hS.exists_isGreatest ⟨0, hS₀⟩
  have hbound : s < c := by
    obtain ⟨z, hz, rfl⟩ := hs.1
    rcases hz with rfl | hz
    · simpa only [zero_im, abs_zero] using hc
    · exact hsub hz
  exact ⟨s, hs.2 hS₀, hbound, fun z hz => hs.2
    (mem_image_of_mem _ (mem_insert_of_mem _ hz))⟩

/-- The periodic Mathieu expansion recovers the function inside its holomorphic strip. -/
private theorem hasSum_periodicMathieu_expansion {f : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableOn ℂ f (periodicStrip c))
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) (q : ℝ) :
    (∀ z ∈ periodicStrip c, HasSum (fun n => periodicMathieuNatTerm q f n z) (f z)) ∧
      (∀ z ∈ periodicStrip c, Summable fun n => ‖periodicMathieuNatTerm q f n z‖) ∧
      TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, periodicMathieuNatTerm q f n z)
        f atTop (periodicStrip c) := by
  have hPoint (z : ℂ) (hz : z ∈ periodicStrip c) :=
    hasSum_periodicMathieuNat_closedStrip (abs_nonneg z.im) hz hf hper q
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨B, -, h⟩ := hPoint z hz
    exact (h z le_rfl).1
  · obtain ⟨B, hB, h⟩ := hPoint z hz
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h z le_rfl).2 hB
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_periodicStrip c)]
    intro K hsub hK
    obtain ⟨s, hs, hsc, hb⟩ := exists_periodic_closedStrip_of_isCompact hc hK hsub
    obtain ⟨B, hB, h⟩ := hasSum_periodicMathieuNat_closedStrip hs hsc hf hper q
    exact (tendstoUniformlyOn_tsum_nat hB (fun n z hz => (h z (hb z hz)).2 n)).congr_right
      (fun z hz => (h z (hb z hz)).1.tsum_eq)

end DLMF.Mathieu
