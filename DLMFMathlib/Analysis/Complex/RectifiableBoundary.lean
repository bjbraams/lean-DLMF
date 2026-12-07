/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Hausdorff

import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Rectifiable boundary traces of holomorphic disks

The length of every concentric radial trace of a holomorphic disk with continuous
injective boundary values is bounded by the geometric length of its boundary. The
Poisson formula writes a radial chord as an average of boundary chords. Positivity
and normalization of the kernel then bound every finite sum of radial chord lengths.

For an absolutely continuous curve, weighted sums of chords approximate integration
against its derivative. The error is bounded by the oscillation of the weights on
the partition intervals times the curve length.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal Real Topology Interval

namespace Complex

private def circularPoissonWeight (r t : ℝ) : ℝ :=
  (2 * π)⁻¹ * poissonKernel 0 (r : ℂ) (circleMap 0 1 t)

private lemma circleMap_rotate (r t s : ℝ) :
    circleMap 0 r (t + s) = circleMap 0 r t * circleMap 0 1 s := by
  simp only [circleMap_zero, ofReal_add, ofReal_one, one_mul, add_mul, exp_add, mul_assoc]

private lemma poissonKernel_rotate (r t s : ℝ) :
    poissonKernel 0 (circleMap 0 r s) (circleMap 0 1 (t + s)) =
      poissonKernel 0 (r : ℂ) (circleMap 0 1 t) := by
  have h : circleMap 0 r s = (r : ℂ) * circleMap 0 1 s := by
    simp [circleMap_zero]
  rw [circleMap_rotate, h, poissonKernel_def, poissonKernel_def]
  simp only [sub_zero, ← sub_mul, norm_mul, norm_circleMap_zero, abs_one, mul_one]

/-- A nonnegative radius below one gives a trace in the open unit disk. -/
theorem circleMap_mem_unitBall {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    circleMap 0 r t ∈ ball (0 : ℂ) 1 :=
  sphere_subset_ball hr.2 (circleMap_mem_sphere _ hr.1 _)

private lemma continuous_circularPoissonWeight {r : ℝ} (hr : r ∈ Ico 0 1) :
    Continuous (circularPoissonWeight r) := by
  have hn : ∀ t, circleMap 0 1 t - (r : ℂ) ≠ 0 := by
    intro t h
    have he := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
    simp [norm_circleMap_zero, abs_of_nonneg hr.1] at he
    exact hr.2.ne' he
  unfold circularPoissonWeight
  simp only [poissonKernel_def, sub_zero]
  have hc := continuous_circleMap 0 1
  exact continuous_const.mul (((hc.norm.pow 2).sub continuous_const).div
    ((hc.sub continuous_const).norm.pow 2) fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn t)))

private lemma circularPoissonWeight_nonneg {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    0 ≤ circularPoissonWeight r t := by
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.mpr hr.2.le)]
  simp only [circularPoissonWeight, poissonKernel_def, sub_zero, norm_circleMap_zero,
    abs_one, one_pow, Complex.norm_of_nonneg hr.1]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (div_nonneg hn (sq_nonneg _))

private lemma eq_integral_circularPoissonWeight {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) {r : ℝ} (hr : r ∈ Ico 0 1) (s : ℝ) :
    g (circleMap 0 r s) =
      ∫ t in 0..2 * π, circularPoissonWeight r t • g (circleMap 0 1 (t + s)) := by
  rw [← hg.circleAverage_poissonKernel_smul (circleMap_mem_unitBall hr s),
    Real.circleAverage_eq_integral_add s, ← intervalIntegral.integral_smul]
  congr 1
  funext t
  change (2 * π)⁻¹ • (poissonKernel 0 (circleMap 0 r s) (circleMap 0 1 (t + s)) •
    g (circleMap 0 1 (t + s))) = _
  rw [poissonKernel_rotate, circularPoissonWeight, smul_smul]

private lemma integral_circularPoissonWeight_eq_one {r : ℝ} (hr : r ∈ Ico 0 1) :
    (∫ t in 0..2 * π, circularPoissonWeight r t) = 1 := by
  have h := eq_integral_circularPoissonWeight
    (g := fun _ => (1 : ℂ)) ⟨differentiableOn_const _, continuousOn_const⟩ hr 0
  rw [show (fun t => circularPoissonWeight r t • (1 : ℂ)) =
    fun t => (circularPoissonWeight r t : ℂ) by ext; simp [Complex.real_smul] ] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h.symm

private lemma circleMap_image_Icc_period (s : ℝ) :
    circleMap 0 1 '' Icc s (s + 2 * π) = sphere (0 : ℂ) 1 := by
  apply le_antisymm
  · intro z hz
    change ∃ t ∈ Icc s (s + 2 * π), circleMap 0 1 t = z at hz
    obtain ⟨t, _, rfl⟩ := hz
    exact circleMap_mem_sphere _ zero_le_one _
  · intro z hz
    have hs : ‖circleMap 0 1 s‖ = 1 := by simp
    have hq : z / circleMap 0 1 s ∈ sphere (0 : ℂ) 1 := by
      rwa [mem_sphere_zero_iff_norm, norm_div, hs, div_one, ← mem_sphere_zero_iff_norm]
    have hq' : z / circleMap 0 1 s ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
      simpa only [image_circleMap_Ioc, abs_one] using hq
    change ∃ t ∈ Ioc 0 (2 * π), circleMap 0 1 t = z / circleMap 0 1 s at hq'
    obtain ⟨t, ht, he⟩ := hq'
    refine ⟨t + s, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [circleMap_rotate, he, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hs]; norm_num))]

/-- The angular trace of an injective circle map has its geometric length on each period. -/
private lemma eVariationOn_circular_trace {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hginj : InjOn g (sphere 0 1)) (s : ℝ) :
    eVariationOn (fun t => g (circleMap 0 1 t)) (Icc s (s + 2 * π)) =
      μH[1] (g '' sphere (0 : ℂ) 1) := by
  have hm : MapsTo (circleMap 0 1) univ (sphere 0 1) :=
    fun _ _ => circleMap_mem_sphere _ zero_le_one _
  have hc : ContinuousOn (fun t => g (circleMap 0 1 t)) (Icc s (s + 2 * π)) :=
    (hg.mono sphere_subset_closedBall).comp (continuous_circleMap _ _).continuousOn
      (hm.mono_left (subset_univ _))
  have hi : InjOn (circleMap 0 1) (Ioo s (s + 2 * π)) :=
    (injOn_circleMap_of_abs_sub_le' one_ne_zero (show s + 2 * π - s ≤ 2 * π by linarith)).mono
      Ioo_subset_Ico_self
  rw [hc.eVariationOn_eq_hausdorffMeasure_image
    (hginj.comp hi (hm.mono_left (subset_univ _)))]
  exact congrArg (μH[1]) ((image_image _ _ _).symm.trans (by rw [circleMap_image_Icc_period]))

/-- A radial chord is bounded by the positive Poisson average of boundary chords. -/
private lemma norm_radial_chord_le {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ico 0 1) {u₁ u₂ : ℝ} :
    ‖g (circleMap 0 r u₂) - g (circleMap 0 r u₁)‖ ≤
      ∫ t in 0..2 * π, circularPoissonWeight r t *
        ‖g (circleMap 0 1 (t + u₂)) - g (circleMap 0 1 (t + u₁))‖ := by
  let f : ℝ → ℂ := fun t => g (circleMap 0 1 t)
  let K := circularPoissonWeight r
  have hgc : ContinuousOn g (closedBall 0 1) := by
    simpa [closure_ball _ one_ne_zero] using hg.continuousOn
  have hf : Continuous f := hgc.comp_continuous (continuous_circleMap _ _)
    (fun t => sphere_subset_closedBall (circleMap_mem_sphere _ zero_le_one _))
  have hK := continuous_circularPoissonWeight hr
  have hKpos := circularPoissonWeight_nonneg hr
  rw [eq_integral_circularPoissonWeight hg hr u₂, eq_integral_circularPoissonWeight hg hr u₁]
  have hcont (z : ℝ) : Continuous (fun t => K t • f (t + z)) :=
    hK.smul (hf.comp (continuous_id.add continuous_const))
  rw [← intervalIntegral.integral_sub ((hcont u₂).intervalIntegrable _ _)
    ((hcont u₁).intervalIntegrable _ _)]
  simp_rw [← smul_sub]
  change ‖∫ t in 0..2 * π, K t • (f (t + u₂) - f (t + u₁))‖ ≤ _
  have hnorm : (fun t => ‖K t • (f (t + u₂) - f (t + u₁))‖) =
      fun t => K t * ‖f (t + u₂) - f (t + u₁)‖ :=
    funext fun t => by rw [norm_smul, Real.norm_of_nonneg (hKpos t)]
  simpa only [hnorm] using
    (intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => K t • (f (t + u₂) - f (t + u₁))) Real.two_pi_pos.le)

/-- The radial trace has variation bounded by the geometric length of the boundary. -/
private lemma eVariationOn_radial_trace_le {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hginj : InjOn g (sphere 0 1))
    (hfin : μH[1] (g '' sphere (0 : ℂ) 1) ≠ ⊤)
    {r : ℝ} (hr : r ∈ Ico 0 1) (s : ℝ) :
    eVariationOn (fun t => g (circleMap 0 r t)) (Icc s (s + 2 * π)) ≤
      μH[1] (g '' sphere (0 : ℂ) 1) := by
  have hgc : ContinuousOn g (closedBall 0 1) := by
    simpa [closure_ball _ one_ne_zero] using hg.continuousOn
  let L := (μH[1] (g '' sphere (0 : ℂ) 1)).toReal
  let f : ℝ → ℂ := fun t => g (circleMap 0 1 t)
  let K := circularPoissonWeight r
  have hf : Continuous f := hgc.comp_continuous (continuous_circleMap _ _)
    (fun t => sphere_subset_closedBall (circleMap_mem_sphere _ zero_le_one _))
  have hK := continuous_circularPoissonWeight hr
  have hKpos := circularPoissonWeight_nonneg hr
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  have hv (t : ℝ) : (∑ i ∈ Finset.range n, ‖f (t + u (i + 1)) - f (t + u i)‖) ≤ L := by
    have hm : Monotone (fun i => t + u i) := fun i j hij => add_le_add_right (hu hij) _
    have hs (i : ℕ) : t + u i ∈ Icc (t + s) (t + s + 2 * π) := by
      constructor
      · linarith [(hus i).1]
      · linarith [(hus i).2]
    have h := eVariationOn.sum_le (f := f) (n := n) hm hs
    rw [eVariationOn_circular_trace hgc hginj] at h
    have h' : ENNReal.ofReal (∑ i ∈ Finset.range n, ‖f (t + u (i + 1)) - f (t + u i)‖)
        ≤ μH[1] (g '' sphere (0 : ℂ) 1) := by
      simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _), edist_dist,
        dist_eq_norm] using h
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => norm_nonneg _)] using
      ENNReal.toReal_mono hfin h'
  have hsum : (∑ i ∈ Finset.range n,
      ‖g (circleMap 0 r (u (i + 1))) - g (circleMap 0 r (u i))‖) ≤ L := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ∫ t in 0..2 * π, K t * ‖f (t + u (i + 1)) - f (t + u i)‖ :=
        Finset.sum_le_sum fun i _ => norm_radial_chord_le hg hr
      _ = ∫ t in 0..2 * π, ∑ i ∈ Finset.range n, K t * ‖f (t + u (i + 1)) - f (t + u i)‖ := by
        symm
        exact intervalIntegral.integral_finsetSum fun i _ =>
          (hK.mul ((hf.comp (continuous_id.add continuous_const)).sub
            (hf.comp (continuous_id.add continuous_const))).norm).intervalIntegrable _ _
      _ ≤ ∫ t in 0..2 * π, K t * L := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun t _ => ?_
        · exact (continuous_finsetSum _ (fun i _ =>
            hK.mul ((hf.comp (continuous_id.add continuous_const)).sub
              (hf.comp (continuous_id.add continuous_const))).norm)).intervalIntegrable _ _
        · exact (hK.mul continuous_const).intervalIntegrable _ _
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hv t) (hKpos t)
      _ = L := by rw [intervalIntegral.integral_mul_const, integral_circularPoissonWeight_eq_one hr,
        one_mul]
  have hsum' := ENNReal.ofReal_le_ofReal hsum
  simpa [L, ENNReal.ofReal_toReal hfin, edist_dist, dist_eq_norm,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)] using hsum'

private lemma norm_weightedIntegral_sub_chord_le {γ q : ℝ → ℂ} {a b ε : ℝ} {w : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hq : ContinuousOn q (uIcc a b))
    (hbound : ∀ t ∈ uIcc a b, ‖q t - w‖ ≤ ε) :
    ‖(∫ t in a..b, q t * deriv γ t) - w * (γ b - γ a)‖ ≤
      ε * ∫ t in min a b..max a b, ‖deriv γ t‖ := by
  have hd := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hf := hd.continuousOn_mul hq
  have hw := hd.const_mul w
  rw [← hγ.integral_deriv_eq_sub_of_finiteDimensional, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hf hw]
  simp_rw [← sub_mul]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [intervalIntegral.integral_of_le (min_le_max (a := a) (b := b)), ← uIoc,
    ← integral_const_mul]
  have hleft : IntegrableOn (fun t => ‖(q t - w) * deriv γ t‖) (uIoc a b) := by
    simpa only [sub_mul] using (hf.sub hw).norm.def'
  refine setIntegral_mono_on hleft (hd.norm.const_mul ε).def' measurableSet_uIoc fun t ht => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound t (uIoc_subset_uIcc ht)) (norm_nonneg _)

/-- A finite sum of chord increments approximates a weighted contour integral. -/
theorem norm_weightedIntegral_sub_partition_le {γ q : ℝ → ℂ} {a b ε : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hq : ContinuousOn q (uIcc a b))
    {N : ℕ} {u : ℕ → ℝ} (h0 : u 0 = a) (hN : u N = b)
    (hmono : MonotoneOn u (Iic N) ∨ AntitoneOn u (Iic N)) (w : ℕ → ℂ)
    (hbound : ∀ i < N, ∀ t ∈ uIcc (u i) (u (i + 1)), ‖q t - w i‖ ≤ ε) :
    ‖(∫ t in a..b, q t * deriv γ t) -
        ∑ i ∈ Finset.range N, w i * (γ (u (i + 1)) - γ (u i))‖ ≤
      ε * ∫ t in min a b..max a b, ‖deriv γ t‖ := by
  have hs : ∀ i ≤ N, u i ∈ uIcc a b := by
    intro i hi
    rcases hmono with hm | hm
    · refine Icc_subset_uIcc ?_
      constructor
      · rw [← h0]; exact hm (Nat.zero_le _) hi (Nat.zero_le _)
      · rw [← hN]; exact hm hi (mem_Iic.mpr le_rfl) hi
    · refine Icc_subset_uIcc' ?_
      constructor
      · rw [← hN]; exact hm hi (mem_Iic.mpr le_rfl) hi
      · rw [← h0]; exact hm (Nat.zero_le _) hi (Nat.zero_le _)
  have hseg (i : ℕ) (hi : i < N) : uIcc (u i) (u (i + 1)) ⊆ uIcc a b :=
    ordConnected_uIcc.uIcc_subset (hs i hi.le) (hs (i + 1) hi)
  have hd := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hqint (i : ℕ) (hi : i < N) :
      IntervalIntegrable (fun t => q t * deriv γ t) volume (u i) (u (i + 1)) :=
    (hd.continuousOn_mul hq).mono_set (hseg i hi)
  have hdint (i : ℕ) (hi : i < N) :
      IntervalIntegrable (fun t => ‖deriv γ t‖) volume (u i) (u (i + 1)) :=
    hd.norm.mono_set (hseg i hi)
  have hsum : (∑ i ∈ Finset.range N,
      ∫ t in min (u i) (u (i + 1))..max (u i) (u (i + 1)), ‖deriv γ t‖) =
        ∫ t in min a b..max a b, ‖deriv γ t‖ := by
    rcases hmono with hm | hm
    · have hle (i : ℕ) (hi : i < N) : u i ≤ u (i + 1) := hm hi.le hi (Nat.le_succ _)
      have hab : a ≤ b := by
        rw [← h0, ← hN]
        exact hm (Nat.zero_le _) (mem_Iic.mpr le_rfl) (Nat.zero_le _)
      rw [min_eq_left hab, max_eq_right hab, ← h0, ← hN,
        ← intervalIntegral.sum_integral_adjacent_intervals hdint]
      exact Finset.sum_congr rfl fun i hi => by
        have h := hle i (Finset.mem_range.mp hi)
        rw [min_eq_left h, max_eq_right h]
    · have hle (i : ℕ) (hi : i < N) : u (i + 1) ≤ u i := hm hi.le hi (Nat.le_succ _)
      have hab : b ≤ a := by
        rw [← h0, ← hN]
        exact hm (Nat.zero_le _) (mem_Iic.mpr le_rfl) (Nat.zero_le _)
      rw [min_eq_right hab, max_eq_left hab, ← h0, ← hN, intervalIntegral.integral_symm (u 0) (u N),
        ← intervalIntegral.sum_integral_adjacent_intervals hdint, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        have h := hle i (Finset.mem_range.mp hi)
        rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm]
  have hexact := intervalIntegral.sum_integral_adjacent_intervals hqint
  rw [h0, hN] at hexact
  rw [← hexact, ← Finset.sum_sub_distrib, ← hsum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
    have hi' := Finset.mem_range.mp hi
    exact norm_weightedIntegral_sub_chord_le (hγ.mono (hseg i hi')) (hq.mono (hseg i hi'))
      (hbound i hi'))

/-- A continuous weight on a compact interval has a finite partition of prescribed oscillation. -/
theorem exists_partition_with_small_oscillation {q : ℝ → ℂ} {a b ε : ℝ} (hab : a ≤ b)
    (hq : ContinuousOn q (Icc a b)) (hε : 0 < ε) :
    ∃ (N : ℕ) (u : ℕ → ℝ), u 0 = a ∧ u N = b ∧ MonotoneOn u (Iic N) ∧
      (∀ i ≤ N, u i ∈ Icc a b) ∧ ∀ i < N, ∀ t ∈ Icc (u i) (u (i + 1)), ‖q t - q (u i)‖ ≤ ε := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hq) ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : 0 < n := by
    exact_mod_cast (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  let u : ℕ → ℝ := fun i => a + (b - a) * (i : ℝ) / n
  have h0 : u 0 = a := by simp [u]
  have hN : u n = b := by dsimp [u]; field_simp [hnR.ne']; ring
  have hm : Monotone u := by
    intro i j hij
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) hnR.le) _
  have hs (i : ℕ) (hi : i ≤ n) : u i ∈ Icc a b := by
    rw [← h0, ← hN]
    exact ⟨hm (Nat.zero_le _), hm hi⟩
  refine ⟨n, u, h0, hN, hm.monotoneOn _, hs, fun i hi t ht => ?_⟩
  have ht_mem := Icc_subset_Icc (hs i hi.le).1 (hs (i + 1) hi).2 ht
  have hstep : u (i + 1) - u i = (b - a) / n := by push_cast [u]; ring
  have hstep' : (b - a) / (n : ℝ) < δ :=
    (div_lt_iff₀ hnR).mpr (by rw [div_lt_iff₀ hδ] at hn; linarith)
  have hdist : dist t (u i) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  exact le_of_lt (by simpa only [dist_eq_norm] using hsmall t ht_mem (u i) (hs i hi.le) hdist)
/-- A circle centered at zero is a radius multiple of the unit circle. -/
theorem circleMap_eq_radius_mul (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * circleMap 0 1 t := by simp [circleMap_zero]

/-- The radial trace of a holomorphic disk is continuously differentiable. -/
theorem contDiff_radial_trace {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ico 0 1) : ContDiff ℝ 1 (fun t : ℝ => g (circleMap 0 r t)) := by
  have hc : ContDiffOn ℂ 1 g (ball 0 1) :=
    (hg.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  have hcm : ContDiff ℝ 1 (circleMap 0 r) := by
    change ContDiff ℝ 1 (fun t => circleMap 0 r t)
    simp only [circleMap_zero]
    have hre : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    have hexpC : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ 1 Complex.exp := hexpC.restrict_scalars ℝ
    exact contDiff_const.mul (hexp.comp (hre.mul contDiff_const))
  exact contDiffOn_univ.mp ((hc.restrict_scalars ℝ).comp hcm.contDiffOn
    (fun t _ => circleMap_mem_unitBall hr t))

/-- On an arc of at most one revolution, the radial length is bounded by the boundary
length. -/
theorem norm_integral_deriv_radial_le {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hginj : InjOn g (sphere 0 1))
    (hfin : μH[1] (g '' sphere (0 : ℂ) 1) ≠ ⊤)
    {r : ℝ} (hr : r ∈ Ico 0 1) {s t : ℝ} (hst : s ≤ t) (hperiod : t ≤ s + 2 * π) :
    (∫ x in s..t, ‖deriv (fun θ : ℝ => g (circleMap 0 r θ)) x‖) ≤
      (μH[1] (g '' sphere (0 : ℂ) 1)).toReal := by
  have hAC : AbsolutelyContinuousOnInterval (fun θ : ℝ => g (circleMap 0 r θ)) s t :=
    (contDiff_radial_trace hg.differentiableOn hr).contDiffOn.absolutelyContinuousOnInterval
  rw [hAC.integral_norm_deriv_eq_eVariationOn_toReal hst, uIcc_of_le hst]
  refine ENNReal.toReal_mono hfin ?_
  exact (eVariationOn.mono _ (Icc_subset_Icc_right hperiod)).trans
    (eVariationOn_radial_trace_le hg hginj hfin hr s)

/-- Holomorphic disk traces approach their boundary uniformly under continuous composition. -/
theorem eventually_norm_radial_trace_sub_lt {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico 0 1 ∧ ∀ t : ℝ,
      ‖F (circleMap 0 r t) - F (circleMap 0 1 t)‖ < ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hF) ε hε
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < (1 : ℝ) by simp [hδ])] with r hr
  have hr0 : 0 ≤ r := (le_max_left 0 (1 - δ)).trans hr.1.le
  refine ⟨⟨hr0, hr.2⟩, fun t => ?_⟩
  have hd : dist (circleMap 0 r t) (circleMap 0 1 t) < δ := by
    have he : circleMap 0 r t - circleMap 0 1 t = ((r : ℂ) - 1) * circleMap 0 1 t := by
      rw [circleMap_eq_radius_mul r t, sub_mul, one_mul]
    rw [dist_eq_norm, he, norm_mul, norm_circleMap_zero, abs_one, mul_one, ← ofReal_one,
      ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2.le)]
    linarith [(le_max_right 0 (1 - δ)).trans_lt hr.1]
  rw [← dist_eq_norm]
  exact hclose _ (ball_subset_closedBall (circleMap_mem_unitBall ⟨hr0, hr.2⟩ t))
    _ (sphere_subset_closedBall (circleMap_mem_sphere _ zero_le_one _)) hd

end Complex
