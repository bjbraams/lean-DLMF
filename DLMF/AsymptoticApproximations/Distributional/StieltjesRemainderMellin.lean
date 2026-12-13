/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Regularization
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mellin transforms of Stieltjes remainders (DLMF §2.6(iv))

For a function with a Stieltjes expansion `f(t) ∼ ∑ aⱼ t^{j+α-1}` as `t → 0+`, the continued
Mellin transform is identified with the ordinary Mellin transform of a remainder.

## Main results

* `mellin_eq_stieltjesRemainder_of_between`, `mellin_eq_stieltjesRemainder_of_lt_one`: the
  ordinary moment of a Stieltjes remainder equals the corresponding value of the continued
  Mellin transform.
* `mellinConvergent_stieltjesRemainder_of_between`: convergence of these moments.
* `hasMellin_stieltjesLogRemainder`: the finite part at an integral Mellin pole is the ordinary
  moment of a remainder formed by splitting the positive ray at one.
-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset Complex
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- Above the last subtracted power and below the first retained one, the continued Mellin
transform equals the convergent Mellin transform of the remainder. -/
theorem mellin_eq_stieltjesRemainder_of_between {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hlo : (n : ℝ) + α - 1 < ζ.re) (hhi : ζ.re < (n : ℝ) + α)
    (hconv : MellinConvergent (stieltjesRemainder f α a n) ζ) :
    M ζ = mellin (stieltjesRemainder f α a n) ζ := by
  obtain ⟨hdM, σ, hσ₀, hσα, hStrip⟩ := hM
  let c : ℝ := (σ + α) / 2
  have hcσ : σ < c := by dsimp [c]; linarith
  have hcα : c < α := by dsimp [c]; linarith
  let g : ℝ → ℂ := fun t => f t⁻¹
  let G : ℂ → ℂ := fun w => M (-w)
  have hcg : MellinConvergent g (-(c : ℂ)) := mellinConvergent_comp_inv_iff.mpr (by
    simpa using (hStrip (c : ℂ) (by simpa using hcσ) (by simpa using hcα)).1)
  have hloc : ∀ R : ℝ, 0 < R → IntegrableOn g (Ioc 0 R) := by
    intro R _
    have hp : Continuous (fun t : ℝ => ((t ^ (c + 1) : ℝ) : ℂ)) := by
      exact Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by linarith : 0 ≤ c + 1))
    have hi := IntegrableOn.continuousOn_mul_of_subset hp.continuousOn
      (hcg.mono_set (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0))
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only [smul_eq_mul, ofReal_cpow ht.1.le, ← mul_assoc,
      ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
      show ((c + 1 : ℝ) : ℂ) + (-(c : ℂ) - 1) = 0 by push_cast; ring, cpow_zero, one_mul]
  have hrw (t : ℝ) (ht : 0 < t) (k : ℕ) :
      (t⁻¹) ^ (-((k : ℝ) + α)) = t ^ ((k : ℝ) + α + 1 - 1) := by
    rw [add_sub_cancel_right, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  have hfun : (fun t : ℝ => stieltjesRemainder f α a n t⁻¹) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [g, stieltjesRemainder_def]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hrw t ht, ← add_assoc]
  have hrem : (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ ((n : ℝ) + (α + 1) - 1)) := by
    refine ((hf.expansion n).comp_tendsto tendsto_inv_nhdsGT_zero).congr' hfun ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa only [Function.comp_apply, add_assoc, add_sub_cancel_right] using hrw t ht n
  let z : ℂ := -ζ
  let B : ℝ := (n : ℝ) + α
  let δ : ℝ := (B - ζ.re) / 2
  have hδ : 0 < δ := by dsimp [δ, B]; linarith
  let slope : ℝ := if 0 ≤ z.im then δ / (1 + |z.im|) else -(δ / (1 + |z.im|))
  have hslope : slope ≠ 0 := by
    dsimp [slope]
    have hne : δ / (1 + |z.im|) ≠ 0 := (div_pos hδ (by positivity)).ne'
    split_ifs <;> simp [hne]
  have hm : slope * z.im = δ * (|z.im| / (1 + |z.im|)) := by
    dsimp [slope]
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h)]
      ring
  have hm₀ : 0 ≤ slope * z.im := by rw [hm]; positivity
  have hm₁ : slope * z.im ≤ δ := by
    rw [hm]
    exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (by linarith) (by positivity))
  let coord : ℂ →L[ℝ] ℝ := slope • Complex.imCLM - Complex.reCLM
  let N : ℝ := coord z
  have hN : N = slope * z.im + ζ.re := by
    -- unfold the linear functional `coord`
    change slope * z.im - (-ζ).re = _
    rw [neg_re, sub_neg_eq_add]
  have hN₀ : B - 1 < N := by rw [hN]; linarith [show B - 1 < ζ.re from hlo]
  have hN₁ : N < B := by rw [hN]; dsimp [δ] at hm₁; linarith
  let margin : ℝ := min (N - (B - 1)) (B - N) / 2
  have hmargin : 0 < margin := div_pos (lt_min (sub_pos.mpr hN₀) (sub_pos.mpr hN₁)) (by norm_num)
  let U : Set ℂ := {w | w.re < -σ} ∩ ({w | N - margin < coord w} ∩ {w | coord w < N + margin})
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const coord.continuous).inter
      (isOpen_lt coord.continuous continuous_const))
  have hlin (L : ℂ →L[ℝ] ℝ) : IsLinearMap ℝ L := ⟨map_add L, map_smul L⟩
  have hu : Convex ℝ U := (convex_halfSpace_lt (hlin Complex.reCLM) _).inter
    ((convex_halfSpace_gt (hlin coord) _).inter (convex_halfSpace_lt (hlin coord) _))
  let V : Set ℂ := U ∩ {w | -α < w.re}
  have hV : IsOpen V := ho.inter (isOpen_lt continuous_const continuous_re)
  have hVN : V.Nonempty := by
    let w : ℂ := -(c : ℂ) + (((N - c) / slope : ℝ) : ℂ) * I
    have hw : w.re = -c := by simp [w, mul_re]
    have hwi : w.im = (N - c) / slope := by simp [w, mul_im]
    have hwc : coord w = N := by
      -- unfold the linear functional `coord`
      change slope * w.im - w.re = N
      rw [hwi, hw]
      field_simp
      ring
    refine ⟨w, ?_⟩
    -- unfold membership in `V = U ∩ {w | -α < w.re}`
    change (w.re < -σ ∧ N - margin < coord w ∧ coord w < N + margin) ∧ -α < w.re
    rw [hw, hwc]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have hG : IsMellinContinuationOn g G U := by
    refine ⟨ho, hu.isPreconnected, ?_, V, inter_subset_left, hV, hVN, ?_⟩
    · refine hdM.comp differentiableOn_id.neg fun w hw => ?_
      refine ⟨by simp only [neg_re]; linarith [show w.re < -σ from hw.1], fun k he => ?_⟩
      have hw' : w = -((k : ℂ) + α) := by linear_combination -he
      have hl := hw.2.1
      have hh := hw.2.2
      have hcPole : coord (-((k : ℂ) + α)) = (k : ℝ) + α := by
        -- unfold the linear functional `coord`
        change slope * (-((k : ℂ) + α)).im - (-((k : ℂ) + α)).re = _
        simp
      -- unfold the set-builder memberships in `U`
      change N - margin < coord w at hl
      change coord w < N + margin at hh
      rw [hw', hcPole] at hl hh
      by_cases hk : k < n
      · have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hk)
        have hm : margin ≤ (N - (B - 1)) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        dsimp [B] at hm hN₀
        linarith
      · have hk' : (n : ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hk)
        have hm : margin ≤ (B - N) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        dsimp [B] at hm hN₁
        linarith
    · intro w hw
      obtain ⟨hi, he⟩ := hStrip (-w) (by simp only [neg_re]; linarith [show w.re < -σ from hw.1.1])
        (by simp only [neg_re]; linarith [show -α < w.re from hw.2])
      exact ⟨mellinConvergent_comp_inv_iff.mpr hi, he.trans (mellin_comp_inv f w).symm⟩
  have hζσ : σ < ζ.re := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz : z ∈ U := by
    -- unfold membership in `U` and use `coord z = N`
    change (-ζ).re < -σ ∧ N - margin < coord z ∧ coord z < N + margin
    change (-ζ).re < -σ ∧ N - margin < N ∧ N < N + margin
    rw [neg_re]
    exact ⟨by linarith, by linarith, by linarith⟩
  have eqRem : (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => stieltjesRemainder f α a n t⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    simp only [g, stieltjesRemainder_def]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hrw t ht, ← add_assoc]
  have convInv : MellinConvergent (fun t => stieltjesRemainder f α a n t⁻¹) z :=
    mellinConvergent_comp_inv_iff.2 (by simpa [z] using hconv)
  have hconv' : MellinConvergent (fun t : ℝ => g t - ∑ k ∈ range n,
      a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) z := by
    exact convInv.congr (eqRem.symm.mono fun t ht =>
      congrArg (fun x : ℂ => (t : ℂ) ^ (z - 1) • x) ht)
  have he := mellin_continuation_eq_mellin_remainder' (by linarith [hf.alpha_pos] : 0 < α + 1)
    hloc hrem hG hu hz (by simp [z]; linarith) (by simp [z]; linarith) hconv'
  have hm : mellin (fun t : ℝ => g t - ∑ k ∈ range n,
      a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) z =
      mellin (fun t => stieltjesRemainder f α a n t⁻¹) z :=
    integral_congr_ae (eqRem.mono fun t ht => congrArg (fun x : ℂ => (t : ℂ) ^ (z - 1) • x) ht)
  rw [hm, mellin_comp_inv] at he
  simpa only [G, z, neg_neg] using he


/-- In the nonintegral Stieltjes expansion the moment at `j+1` is an ordinary Mellin integral. -/
theorem mellin_eq_stieltjesRemainder_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ}
    (hM : IsMellinContinuation f α M) (j : ℕ)
    (hconv : MellinConvergent (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1)) :
    M ((j : ℂ) + 1) = mellin (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1) := by
  refine mellin_eq_stieltjesRemainder_of_between hf hM (Nat.succ_pos j) ?_ ?_ hconv
  · simp; linarith
  · simp; linarith [hf.alpha_pos]

/-- The locally integrable function in a Stieltjes expansion is measurable on the whole ray. -/
theorem IsStieltjesExpansion.aestronglyMeasurable {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (locallyIntegrableOn_positive_of_integrableOn_Ioc hf.locallyIntegrable).aestronglyMeasurable

/-- The subtracted Stieltjes remainder is a.e. strongly measurable on the positive ray. -/
theorem IsStieltjesExpansion.aestronglyMeasurable_remainder
    {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f α a) (n : ℕ) :
    AEStronglyMeasurable (stieltjesRemainder f α a n) (volume.restrict (Ioi 0)) :=
  hf.aestronglyMeasurable.sub (by
    exact (by fun_prop : Measurable fun t : ℝ =>
      ∑ s ∈ range n, a s * ((t ^ (-(s + α)) : ℝ) : ℂ)).aestronglyMeasurable)

/-- The Mellin transform of a subtracted Stieltjes remainder converges between the last
subtracted power and the first retained one. An initial Mellin integral controls the low tail. -/
theorem mellinConvergent_stieltjesRemainder_of_between {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) {w ζ : ℂ} (hw : MellinConvergent f w) (hwζ : w.re ≤ ζ.re)
    {n : ℕ} (hlo : (n : ℝ) + α - 1 < ζ.re) (hhi : ζ.re < (n : ℝ) + α) :
    MellinConvergent (stieltjesRemainder f α a n) ζ := by
  let r := stieltjesRemainder f α a n
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi 0)) :=
    hf.aestronglyMeasurable_remainder n
  -- name the remainder `r` so that `hmeas` applies
  change MellinConvergent r ζ
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hF : IntegrableOn (fun t : ℝ => t ^ (ζ.re - 1) * ‖f t‖) (Ioc 0 1) := by
      have hw' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
        hf.aestronglyMeasurable).mp hw
      refine (hw'.mono_set Set.Ioc_subset_Ioi_self).mono' ?_
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
      · exact ((by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.mono_set Set.Ioc_subset_Ioi_self).norm)
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) (norm_nonneg _)
    have hterm (k : ℕ) (hk : k ∈ range n) :
        IntegrableOn (fun t : ℝ => ‖a k‖ * t ^ (ζ.re - 1 - ((k : ℝ) + α))) (Ioc 0 1) := by
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hk)
      refine Integrable.const_mul ?_ _
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := ζ.re - 1 - ((k : ℝ) + α)) (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine (hF.add (integrable_finsetSum _ hterm)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
        (hmeas.mono_set Set.Ioc_subset_Ioi_self).norm
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
      unfold r
      rw [stieltjesRemainder_def]
      calc
        _ ≤ t ^ (ζ.re - 1) * (‖f t‖ + ∑ k ∈ range n, ‖a k‖ * t ^ (-((k : ℝ) + α))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1.le _)
          apply (norm_sub_le _ _).trans
          apply add_le_add_right
          refine (norm_sum_le (range n) (fun k : ℕ =>
            a k * ((t ^ (-((k : ℝ) + α)) : ℝ) : ℂ))).trans ?_
          refine sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        _ = _ := by
          simp only [Pi.add_apply, mul_add, mul_sum]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          rw [mul_left_comm, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
  · obtain ⟨C, hC⟩ := (hf.expansion n).bound
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
    let T := max T₀ 1
    have hT : 1 ≤ T := le_max_right _ _
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    refine IntegrableOn.union ?_ ?_
    · have hfT := (hf.locallyIntegrable T (zero_lt_one.trans_le hT)).mono_set
        (show Ioc (1 : ℝ) T ⊆ Ioc 0 T from Ioc_subset_Ioc_left zero_le_one)
      have hsmall : IntegrableOn r (Ioc 1 T) := by
        unfold r
        refine hfT.sub (integrable_finsetSum _ fun k _ => ?_)
        refine (ContinuousOn.integrableOn_Icc
          (continuousOn_const.mul ?_)).mono_set Ioc_subset_Icc_self
        exact Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const (fun t ht =>
            Or.inl (show t ≠ 0 from (zero_lt_one.trans_le ht.1).ne')))
          (fun _ _ => mem_univ _)
      exact IntegrableOn.continuousOn_mul_of_subset
        (continuousOn_id.rpow_const (fun t (ht : t ∈ Icc 1 T) =>
          Or.inl (show t ≠ 0 from (zero_lt_one.trans_le ht.1).ne'))) hsmall.norm
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    · have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hmajor := (integrableOn_Ioi_rpow_of_lt (a := ζ.re - 1 - ((n : ℝ) + α))
        (by linarith) hTpos).const_mul C
      refine hmajor.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t (ht : T < t) => ?_))
      · exact (by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
          (hmeas.mono_set (Set.Ioi_subset_Ioi hTpos.le)).norm
      · have ht₀ := hTpos.trans ht
        have hn := hT₀ t ((le_max_left _ _).trans ht.le)
        -- fold the remainder into the local name `r`
        change ‖r t‖ ≤ C * ‖t ^ (-((n : ℝ) + α))‖ at hn
        rw [Real.norm_of_nonneg (by positivity)] at hn ⊢
        calc
          _ ≤ t ^ (ζ.re - 1) * (C * t ^ (-((n : ℝ) + α))) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
          _ = _ := by rw [mul_left_comm, ← Real.rpow_add ht₀, ← sub_eq_add_neg]

/-- Convergence at two real exponents gives continuity of the Mellin transform between them. -/
private lemma continuousAt_mellin_of_bounds {g : ℝ → ℂ} {lo hi : ℝ} {w : ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hlo : MellinConvergent g (lo : ℂ)) (hhi : MellinConvergent g (hi : ℂ))
    (hlw : lo < w.re) (hwh : w.re < hi) : ContinuousAt (mellin g) w := by
  let bound : ℝ → ℝ := fun t => t ^ (lo - 1) * ‖g t‖ + t ^ (hi - 1) * ‖g t‖
  have hnorm {s : ℂ} := mellin_convergent_iff_norm (s := s) Set.Subset.rfl measurableSet_Ioi hg
  have hbound : IntegrableOn bound (Ioi 0) := by
    exact (by simpa only [ofReal_re] using hnorm.mp hlo :
      IntegrableOn (fun t => t ^ (lo - 1) * ‖g t‖) (Ioi 0)).add
      (by simpa only [ofReal_re] using hnorm.mp hhi)
  unfold ContinuousAt mellin
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun s =>
      (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (s - 1)).aestronglyMeasurable.smul hg
  · have hmem : ∀ᶠ s in 𝓝 w, s.re ∈ Set.Ioo lo hi :=
      (continuous_re.tendsto w).eventually (isOpen_Ioo.mem_nhds ⟨hlw, hwh⟩)
    filter_upwards [hmem] with s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    have hb (x y : ℝ) (h : t ^ (s.re - 1) ≤ t ^ (x - 1)) :
        t ^ (s.re - 1) * ‖g t‖ ≤ t ^ (x - 1) * ‖g t‖ + t ^ (y - 1) * ‖g t‖ :=
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    rcases le_or_gt t 1 with ht' | ht'
    · exact hb lo hi (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith [hs.1]))
    · simpa only [bound, add_comm] using hb hi lo
        (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith [hs.2]))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    have h : Continuous (fun s : ℂ => (t : ℂ) ^ (s - 1)) :=
      (continuous_const_cpow' (ofReal_ne_zero.mpr ht.ne')).comp (by fun_prop)
    exact (h.smul continuous_const).continuousAt

/-- The Mellin transform of `t^c` on `(0, 1]` is `1/(s+c)` for `0 < ℜ(s+c)`. -/
private lemma hasMellin_cpow_Ioc_one (c : ℂ) {s : ℂ} (hs : 0 < (s + c).re) :
    HasMellin ((Set.Ioc 0 1).indicator fun t : ℝ => (t : ℂ) ^ c) s (1 / (s + c)) := by
  have hre : -1 < (s - 1 + c).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hs ⊢
    linarith
  have hint := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hre
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  have heq : EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (Set.Ioc 0 1).indicator
        (fun t : ℝ => (t : ℂ) ^ c) t)
      ((Set.Ioc 0 1).indicator fun t : ℝ => (t : ℂ) ^ (s - 1 + c)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    by_cases h1 : t ∈ Set.Ioc 0 1
    · simp only [indicator_of_mem h1, smul_eq_mul, Complex.cpow_add _ _ ht0]
    · simp [h1]
  refine ⟨IntegrableOn.congr_fun
    ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn heq.symm
    measurableSet_Ioi, ?_⟩
  have hzero : (s - 1 + c + 1) ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp only [add_re, sub_re, one_re, zero_re] at hz
    simp only [add_re] at hs
    linarith
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hre)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow hzero, sub_zero]
  ring_nf

/-- At the pole `j+1` the Mellin finite part uses the `j`-th remainder up to one and the
`(j+1)`-st remainder above one. -/
@[expose]
def stieltjesLogRemainder (f : ℝ → ℂ) (a : ℕ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  if t ≤ 1 then stieltjesRemainder f 1 a j t else stieltjesRemainder f 1 a (j + 1) t

/-- The two branches of the logarithmic Stieltjes remainder. -/
theorem stieltjesLogRemainder_def (f : ℝ → ℂ) (a : ℕ → ℂ) (j : ℕ) (t : ℝ) :
    stieltjesLogRemainder f a j t =
      if t ≤ 1 then stieltjesRemainder f 1 a j t
      else stieltjesRemainder f 1 a (j + 1) t := rfl

/-- The logarithmic remainder restores the last subtracted term on `(0, 1]`. -/
theorem stieltjesLogRemainder_eq_add_indicator {f : ℝ → ℂ} {a : ℕ → ℂ} {j : ℕ}
    {t : ℝ} (ht : 0 < t) :
    stieltjesLogRemainder f a j t = stieltjesRemainder f 1 a (j + 1) t +
      a j * (Set.Ioc 0 1).indicator (fun u : ℝ => (u : ℂ) ^ (-((j : ℂ) + 1))) t := by
  have hpow : (((t ^ (-((j : ℝ) + 1)) : ℝ)) : ℂ) = (t : ℂ) ^ (-((j : ℂ) + 1)) := by
    rw [ofReal_cpow ht.le]
    push_cast
    rfl
  by_cases h : t ≤ 1
  · rw [stieltjesLogRemainder, ite_eq_left h, indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, h⟩),
      stieltjesRemainder_def, stieltjesRemainder_def, sum_range_succ, hpow]
    ring
  · rw [stieltjesLogRemainder, ite_eq_right h,
      indicator_of_notMem (fun ht' : t ∈ Set.Ioc 0 1 => h ht'.2)]
    simp

/-- The logarithmic remainder subtracts one extra term on `(1, ∞)`. -/
private theorem stieltjesLogRemainder_eq_sub_indicator {f : ℝ → ℂ} {a : ℕ → ℂ} {j : ℕ}
    {t : ℝ} (ht : 0 < t) :
    stieltjesLogRemainder f a j t = stieltjesRemainder f 1 a j t -
      a j * (Set.Ioi 1).indicator (fun u : ℝ => (u : ℂ) ^ (-((j : ℂ) + 1))) t := by
  rw [stieltjesLogRemainder_eq_add_indicator ht, stieltjesRemainder_def,
    stieltjesRemainder_def, sum_range_succ, ofReal_cpow ht.le]
  push_cast
  by_cases h : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, h⟩),
      indicator_of_notMem (show t ∉ Set.Ioi 1 from not_lt.mpr h)]
    simp only [mul_zero, sub_zero]
    ring
  · rw [indicator_of_mem (show t ∈ Set.Ioi 1 from lt_of_not_ge h),
      indicator_of_notMem (fun ht' : t ∈ Set.Ioc 0 1 => h ht'.2)]
    ring

/-- Mellin transform of the logarithmic remainder below the next pole. -/
private lemma hasMellin_stieltjesLogRemainder_of_lt
    {f : ℝ → ℂ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f 1 a)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) {j : ℕ} {σ : ℝ} (hσ1 : σ < 1)
    (hσ : ∀ s : ℂ, σ < s.re → s.re < 1 → HasMellin f s (M s))
    {s : ℂ} (hσs : σ < s.re) (hlo : (j : ℝ) < s.re) (hhi : s.re < (j : ℝ) + 1) :
    HasMellin (stieltjesLogRemainder f a j) s (M s + a j / (s - ((j : ℂ) + 1))) := by
  have hbase : HasMellin (stieltjesRemainder f 1 a j) s (M s) := by
    by_cases hj : j = 0
    · subst j
      have heq : stieltjesRemainder f 1 a 0 = f := by ext t; simp [stieltjesRemainder_def]
      rw [heq]
      exact hσ s hσs (by simpa using hhi)
    · let c : ℝ := (σ + min 1 s.re) / 2
      have hm : σ < min 1 s.re := lt_min hσ1 hσs
      have hc : σ < c := by dsimp [c]; linarith
      have hcm : c < min 1 s.re := by dsimp [c]; linarith
      have hconv := mellinConvergent_stieltjesRemainder_of_between hf
        (hσ (c : ℂ) (by simpa using hc) (by simpa using hcm.trans_le (min_le_left _ _))).1
        (by simpa using hcm.le.trans (min_le_right _ _)) (n := j) (by linarith) hhi
      exact ⟨hconv, (mellin_eq_stieltjesRemainder_of_between hf hM
        (Nat.one_le_iff_ne_zero.mpr hj) (by linarith) hhi hconv).symm⟩
  have hpow := hasMellin_cpow_Ioi_one (-((j : ℂ) + 1)) (s := s)
    (by simpa [sub_eq_add_neg] using sub_neg.mpr hhi)
  have hc := hasMellin_const_mul (a := -a j) (fun _ => hpow)
  have hadd := hasMellin_add hbase.1 hc.1
  rw [hbase.2, hc.2] at hadd
  have hval : M s + -a j * (-1 / (s + -((j : ℂ) + 1))) =
      M s + a j / (s - ((j : ℂ) + 1)) := by simp [div_eq_mul_inv, sub_eq_add_neg]
  rw [hval] at hadd
  refine hasMellin_congr_positive hadd fun t (ht : 0 < t) => ?_
  rw [stieltjesLogRemainder_eq_sub_indicator ht]
  simp [sub_eq_add_neg]

/-- Mellin transform of the logarithmic remainder above the pole. -/
private lemma hasMellin_stieltjesLogRemainder_of_gt
    {f : ℝ → ℂ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f 1 a)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) {j : ℕ} {σ : ℝ} (hσ1 : σ < 1)
    (hσ : ∀ s : ℂ, σ < s.re → s.re < 1 → HasMellin f s (M s)) {s : ℂ}
    (hlo : (j : ℝ) + 1 < s.re) (hhi : s.re < (j : ℝ) + 2) :
    HasMellin (stieltjesLogRemainder f a j) s (M s + a j / (s - ((j : ℂ) + 1))) := by
  let c : ℝ := (σ + 1) / 2
  have hc : σ < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hconv := mellinConvergent_stieltjesRemainder_of_between hf
    (hσ (c : ℂ) (by simpa using hc) (by simpa using hc1)).1
    (by simp; linarith [show 0 ≤ (j : ℝ) by positivity]) (n := j + 1)
    (by push_cast; linarith) (by push_cast; linarith)
  have hbase := mellin_eq_stieltjesRemainder_of_between hf hM (Nat.succ_pos j)
    (by push_cast; linarith) (by push_cast; linarith) hconv
  have hpow := hasMellin_cpow_Ioc_one (-((j : ℂ) + 1)) (s := s)
    (by simpa [sub_eq_add_neg] using sub_pos.mpr hlo)
  have hc' := hasMellin_const_mul (a := a j) (fun _ => hpow)
  have hadd := hasMellin_add hconv hc'.1
  rw [← hbase, hc'.2] at hadd
  refine hasMellin_congr_positive
    (by simpa only [div_eq_mul_inv, sub_eq_add_neg, one_mul] using hadd) fun t (ht : 0 < t) => ?_
  exact (stieltjesLogRemainder_eq_add_indicator ht).symm

/-- The finite part of the Mellin transform is a convergent integral after splitting at one. -/
theorem hasMellin_stieltjesLogRemainder {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) (j : ℕ) :
    HasMellin (stieltjesLogRemainder f a j) ((j : ℂ) + 1)
      (stieltjesLogCoeff M a j) := by
  obtain ⟨hdM, σ, hσ₀, hσ1, hσ⟩ := hM
  have hσ' (z : ℂ) (hlo : σ < z.re) (hhi : z.re < 1) : HasMellin f z (M z) :=
    ⟨(hσ z hlo hhi).1, (hσ z hlo hhi).2.symm⟩
  let w₀ : ℂ := (j : ℂ) + 1
  let g : ℝ → ℂ := stieltjesLogRemainder f a j
  let r : ℝ := min (1 / 2) ((1 - σ) / 2)
  have hr : 0 < r := by dsimp [r]; exact lt_min (by norm_num) (by linarith)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrσ : r ≤ (1 - σ) / 2 := min_le_right _ _
  have hw₀ : w₀.re = (j : ℝ) + 1 := by simp [w₀]
  have hleft : σ < w₀.re - r ∧ (j : ℝ) < w₀.re - r := by rw [hw₀]; constructor <;> linarith
  have hright : w₀.re + r < (j : ℝ) + 2 := by rw [hw₀]; linarith
  have hlower {w : ℂ} (hσw : σ < w.re) (hlo : (j : ℝ) < w.re) (hhi : w.re < w₀.re) :
      HasMellin g w (M w + a j / (w - w₀)) :=
    hasMellin_stieltjesLogRemainder_of_lt hf ⟨hdM, σ, hσ₀, hσ1, hσ⟩ hσ1 hσ'
      hσw hlo (hhi.trans_eq hw₀)
  have hupper {w : ℂ} (hlo : w₀.re < w.re) (hhi : w.re < (j : ℝ) + 2) :
      HasMellin g w (M w + a j / (w - w₀)) :=
    hasMellin_stieltjesLogRemainder_of_gt hf ⟨hdM, σ, hσ₀, hσ1, hσ⟩ hσ1 hσ'
      (hw₀.symm.trans_lt hlo) hhi
  have hl : MellinConvergent g ((w₀.re - r : ℝ) : ℂ) := (hlower
    (by simpa only [ofReal_re] using hleft.1)
    (by simpa only [ofReal_re] using hleft.2)
    (by simpa only [ofReal_re] using sub_lt_self w₀.re hr)).1
  have hu : MellinConvergent g ((w₀.re + r : ℝ) : ℂ) := (hupper
    (by simpa only [ofReal_re] using lt_add_of_pos_right w₀.re hr)
    (by simpa only [ofReal_re] using hright)).1
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have hremainder := hf.aestronglyMeasurable_remainder j
    have hpow : Measurable
        ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ (-((j : ℂ) + 1))) :=
      (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (-((j : ℂ) + 1))).indicator
        measurableSet_Ioi
    refine (hremainder.sub
      ((aestronglyMeasurable_const (b := a j)).mul hpow.aestronglyMeasurable)).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => (stieltjesLogRemainder_eq_sub_indicator ht).symm)
  have hbounds {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : w₀.re - r < w.re ∧ w.re < w₀.re + r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := (abs_re_le_norm (w - w₀)).trans_lt hw
    rw [sub_re, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hcont {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : ContinuousAt (mellin g) w :=
    continuousAt_mellin_of_bounds hg hl hu (hbounds hw).1 (hbounds hw).2
  have hball : Metric.ball w₀ r ∈ 𝓝 w₀ := Metric.ball_mem_nhds _ hr
  have hcurved {w : ℂ} (hw : w ∈ Metric.ball w₀ r) (hwneq : w ≠ w₀)
      (hwre : w.re = w₀.re) : mellin g w = M w + a j / (w - w₀) := by
    let B : Set ℂ := Metric.ball w₀ r \ {w₀}
    have hB : IsOpen B := Metric.isOpen_ball.sdiff isClosed_singleton
    have hDM : ∀ u ∈ B, 0 < u.re ∧ ∀ k : ℕ, u ≠ (k : ℂ) + 1 := by
      intro u hu
      refine ⟨hσ₀.trans_lt (hleft.1.trans (hbounds hu.1).1), ?_⟩
      intro k hk
      by_cases hkj : k = j
      · exact hu.2 (by simpa [hkj, w₀] using hk)
      · have hb := hbounds hu.1
        simp only [hw₀, hk, add_re, natCast_re, one_re] at hb
        have hcast : k + 1 ≤ j ∨ j + 1 ≤ k := by omega
        rcases hcast with h | h
        · have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith [hb.1]
        · have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
          linarith [hb.2]
    have hwb : w ∈ B := ⟨hw, hwneq⟩
    have hMw := ((hdM.mono hDM).continuousOn w hwb).continuousAt (hB.mem_nhds hwb)
    have hF : ContinuousAt (fun u : ℂ => M u + a j / (u - w₀)) w :=
      hMw.add (continuousAt_const.div (continuous_id.sub continuous_const).continuousAt
        (sub_ne_zero.mpr hwneq))
    let ray : ℝ → ℂ := fun t => w + (t : ℂ)
    have hray : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have h : ContinuousAt ray 0 := continuousAt_const.add continuous_ofReal.continuousAt
      simpa [ray] using h.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hcont hw).tendsto.comp hray) ((hF.tendsto.comp hray).congr' ?_)
    filter_upwards [hray.eventually (Metric.isOpen_ball.mem_nhds hw), self_mem_nhdsWithin]
      with t ht ht₀
    have ht₀ : 0 < t := ht₀
    have hwt : w₀.re < (ray t).re := by simp [ray, hwre, ht₀]
    exact (hupper hwt ((hbounds ht).2.trans hright)).2.symm
  have heq : mellin g =ᶠ[𝓝[≠] w₀] fun w => M w + a j / (w - w₀) := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hwneq
    rcases lt_trichotomy w.re w₀.re with h | h | h
    · exact (hlower (hleft.1.trans (hbounds hw).1) (hleft.2.trans (hbounds hw).1) h).2
    · exact hcurved hw hwneq h
    · exact (hupper h ((hbounds hw).2.trans hright)).2
  have hlim := ((hcont (Metric.mem_ball_self hr)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] w₀ ≤ 𝓝 w₀)).congr' heq
  have hc : MellinConvergent g w₀ := by
    have hl' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mp hl
    have hu' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mp hu
    refine (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mpr
      ((hl'.add hu').mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t (ht : 0 < t) => ?_)))
    · exact (by fun_prop : Measurable fun t : ℝ => t ^ (w₀.re - 1)).aestronglyMeasurable.mul
        hg.norm
    · rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply, ofReal_re]
      rcases le_or_gt t 1 with ht' | ht'
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)) (norm_nonneg _)).trans
            (le_add_of_nonneg_right (by positivity))
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)) (norm_nonneg _)).trans
            (le_add_of_nonneg_left (by positivity))
  exact ⟨hc, hlim.limUnder_eq.symm⟩

end DLMF.AsymptoticApproximations
