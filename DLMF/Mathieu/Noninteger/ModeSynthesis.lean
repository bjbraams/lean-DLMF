/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Synthesis of a biorthogonal system in ℓ¹

A sequence of bounded columns defines a synthesis map on ℓ¹. If the columns approach the
coordinate vectors in norm, the map is a compact perturbation of the identity. Continuous
biorthogonal functionals imply injectivity, and the Fredholm alternative then gives surjectivity.
-/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace DLMF.Mathieu

/-- The space of absolutely summable complex sequences indexed by the integers. -/
private abbrev ModeL1 := lp (fun _ : ℤ => ℂ) 1

/-- The sequence norm is the sum of the coefficient moduli. -/
private theorem modeL1_norm_eq (x : ModeL1) : ‖x‖ = ∑' n, ‖x n‖ := by
  rw [lp.norm_eq_tsum_rpow (p := 1) (by simp)]
  simp

/-- The coefficient norms of each mode vector form a summable family. -/
private theorem modeL1_summable_norm (x : ModeL1) : Summable (fun n => ‖x n‖) := by
  simpa using x.2.summable

/-- An absolutely summable sequence bundled as a mode vector. -/
private def modeL1Of (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖)) : ModeL1 :=
  ⟨x, memℓp_gen (by simpa using hx)⟩

/-- The coordinate vector concentrated at integer index n. -/
private def modeUnit (n : ℤ) : ModeL1 := lp.single 1 n 1

/-- Each coordinate vector has unit norm. -/
private theorem norm_modeUnit (n : ℤ) : ‖modeUnit n‖ = 1 := by
  rw [modeUnit, lp.norm_single one_pos, norm_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Bounded columns give an absolutely summable synthesis series. -/
private theorem summable_modeSynthesis (v : ℤ → E) {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B)
    (x : ModeL1) : Summable (fun n => ‖x n • v n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) ((modeL1_summable_norm x).mul_right B)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)

omit [CompleteSpace E] in
/-- The uniform column bound controls synthesis by the coefficient norm. -/
private theorem norm_tsum_smul_le (v : ℤ → E) {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B)
    (x : ModeL1) :
    ‖∑' n, x n • v n‖ ≤ B * ‖x‖ := by
  rw [modeL1_norm_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_modeSynthesis v hB x)).trans ?_
  apply (summable_modeSynthesis v hB x).tsum_le_tsum _
    ((modeL1_summable_norm x).mul_left B)
  intro n
  rw [norm_smul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)

/-- The continuous linear map synthesizing a vector from bounded columns and summable
coefficients. -/
private def modeSynthesis (v : ℤ → E) {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B) :
    ModeL1 →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, x n • v n
      map_add' x y := by
        simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
          ((summable_modeSynthesis v hB x).of_norm.tsum_add
            (summable_modeSynthesis v hB y).of_norm)
      map_smul' c x := by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact ((summable_modeSynthesis v hB x).of_norm.tsum_const_smul c) }
    B (norm_tsum_smul_le v hB)

/-- Evaluation of the synthesis operator gives its defining vector series. -/
private theorem modeSynthesis_apply (v : ℤ → E) {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B) (x : ModeL1) :
    modeSynthesis v hB x = ∑' n, x n • v n := rfl

/-- Uniformly close columns give equally close synthesis operators in operator norm. -/
private theorem modeSynthesis_norm_sub_le (v w : ℤ → E) {B C ε : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B) (hC : ∀ n, ‖w n‖ ≤ C) (hε : 0 ≤ ε)
    (h : ∀ n, ‖v n - w n‖ ≤ ε) : ‖modeSynthesis v hB - modeSynthesis w hC‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  change ‖(∑' n, x n • v n) - (∑' n, x n • w n)‖ ≤ ε * ‖x‖
  rw [← (summable_modeSynthesis v hB x).of_norm.tsum_sub (summable_modeSynthesis w hC x).of_norm]
  simp only [← smul_sub]
  exact norm_tsum_smul_le _ h x

/-- Columns tending to zero off finite sets give a compact synthesis operator. -/
private theorem isCompactOperator_modeSynthesis {v : ℤ → ModeL1} {B : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B) (h₀ : Tendsto (fun n => ‖v n‖) cofinite (𝓝 0)) :
    IsCompactOperator (modeSynthesis v hB) := by
  classical
  let cut (s : Finset ℤ) (n : ℤ) := if n ∈ s then v n else 0
  have hcut (s : Finset ℤ) (n : ℤ) : ‖cut s n‖ ≤ B := by
    by_cases hn : n ∈ s
    · simpa only [cut, hn, ite_true] using hB n
    · simpa only [cut, hn, ite_false, norm_zero] using (norm_nonneg (v n)).trans (hB n)
  apply isCompactOperator_of_tendsto
    (F := fun s : Finset ℤ => modeSynthesis (cut s) (hcut s)) (l := atTop)
  · apply Metric.tendsto_nhds.2
    intro ε hε
    have hex := h₀.eventually (Iio_mem_nhds (half_pos hε))
    have hfin : {n : ℤ | ε / 2 ≤ ‖v n‖}.Finite := by
      simpa only [eventually_cofinite, mem_Iio, not_lt] using hex
    filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
    rw [dist_eq_norm]
    refine (modeSynthesis_norm_sub_le (cut s) v (hcut s) hB (by positivity) fun n => ?_).trans_lt
      (half_lt_self hε)
    by_cases hn : n ∈ s
    · simp [cut, hn, le_of_lt (half_pos hε)]
    · simp only [cut, hn, ite_false, zero_sub, norm_neg]
      exact le_of_not_ge (fun h => hn (hs (hfin.mem_toFinset.mpr h)))
  · apply Eventually.of_forall
    intro s
    let T (n : ℤ) : ModeL1 →L[ℂ] ModeL1 :=
      (ContinuousLinearMap.toSpanSingleton ℂ (v n)).comp (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n)
    have he : modeSynthesis (cut s) (hcut s) = ∑ n ∈ s, T n := by
      ext1 x
      rw [modeSynthesis_apply, tsum_eq_sum (s := s)]
      · simp only [sum_apply]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [show cut s n = v n from ite_eq_left hn]
        rfl
      · intro n hn
        simp [cut, hn]
    rw [he]
    change (∑ n ∈ s, T n) ∈ compactOperator (RingHom.id ℂ) ModeL1 ModeL1
    apply Submodule.sum_mem
    intro n _
    exact isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (v n)) |>.comp_clm _

/-- Biorthogonal coordinates give absolute reconstruction when columns approach the coordinate
vectors. -/
private theorem hasSum_of_modeSynthesis {v : ℤ → ModeL1}
    (h₀ : Tendsto (fun n => ‖v n - modeUnit n‖) cofinite (𝓝 0))
    (L : ℤ → ModeL1 →L[ℂ] ℂ)
    (hL : ∀ n m, L n (v m) = if m = n then 1 else 0) (x : ModeL1) :
    Summable (fun n => ‖L n x • v n‖) ∧ HasSum (fun n => L n x • v n) x := by
  classical
  obtain ⟨B, hB⟩ := h₀.bddAbove_range_of_cofinite
  have hv (n : ℤ) : ‖v n‖ ≤ B + 1 := calc
    ‖v n‖ = ‖v n - modeUnit n + modeUnit n‖ := by rw [sub_add_cancel]
    _ ≤ ‖v n - modeUnit n‖ + ‖modeUnit n‖ := norm_add_le _ _
    _ ≤ B + 1 := by rw [norm_modeUnit]; exact add_le_add (hB (mem_range_self n)) le_rfl
  let T := modeSynthesis v hv
  have hd (d : ModeL1) : HasSum (fun n => d n • v n) (T d) :=
    (summable_modeSynthesis v hv d).of_norm.hasSum
  have hrow (d : ModeL1) (n : ℤ) : L n (T d) = d n := by
    have h := (L n).hasSum (hd d)
    simp_rw [map_smul, hL, smul_eq_mul] at h
    rw [← h.tsum_eq, tsum_eq_single n]
    · simp
    · intro m hm
      simp [hm]
  have hinj : Function.Injective T := fun d e he => by
    ext n
    rw [← hrow d n, ← hrow e n, he]
  let K := modeSynthesis (fun n => modeUnit n - v n)
    (fun n => by simpa only [norm_sub_rev (modeUnit n)] using hB (mem_range_self n))
  have hk : IsCompactOperator K := isCompactOperator_modeSynthesis _
    (by simpa only [norm_sub_rev (modeUnit _)] using h₀)
  have he : 1 - K = T := by
    ext1 d
    have hu := lp.hasSum_single (p := (1 : ℝ≥0∞)) (by simp) d
    have hu' : HasSum (fun n => d n • modeUnit n) d := by
      refine hu.congr_fun fun n => ?_
      ext m
      by_cases h : m = n
      · subst m
        simp [modeUnit, lp.coeFn_smul]
      · simp [modeUnit, lp.coeFn_smul, Pi.single_eq_of_ne h]
    change d - (∑' n, d n • (modeUnit n - v n)) = _
    have hs := (hu'.sub (hd d)).tsum_eq
    simp_rw [← smul_sub] at hs
    rw [hs, sub_sub_cancel]
  have hsurj : Function.Surjective T := by
    rcases hk.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with h | h
    · obtain ⟨y, hy⟩ := h.exists_hasEigenvector
      have hy' : K y = y := by simpa using hy.apply_eq_smul
      have hyT : T y = 0 := by rw [← he]; change y - K y = 0; rw [hy', sub_self]
      exact (hy.2 (hinj (hyT.trans (map_zero T).symm))).elim
    · rw [spectrum.mem_resolventSet_iff, map_one, he,
        ContinuousLinearMap.isUnit_iff_bijective] at h
      exact h.2
  obtain ⟨d, rfl⟩ := hsurj x
  exact ⟨by simpa only [hrow] using summable_modeSynthesis v hv d,
    by simpa only [hrow] using hd d⟩

end DLMF.Mathieu
