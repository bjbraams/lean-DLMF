/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Asymptotics.WatsonGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian sector expansions with analytic amplitude

A finite symmetric Gaussian integral with values in a complex Banach space has an
integer-spaced expansion throughout each closed right-half-plane sector. The coefficients
are the even Taylor coefficients of its amplitude multiplied by half-integer Gamma values.
No analyticity away from the origin is needed beyond continuity on the finite interval.

The substitution `u = x^2` reduces the integral to Watson's lemma. Opposite Taylor sums
cancel the odd coefficients and give the required local half-power remainder estimates.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped Topology

namespace FormalMultilinearSeries
variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
/-- Opposite Taylor sums retain precisely their even coefficients. -/
theorem partialSum_add_partialSum_neg (p : FormalMultilinearSeries 𝕜 𝕜 V) (N : ℕ) (x : 𝕜) :
    p.partialSum (2 * N) x + p.partialSum (2 * N) (-x) =
      (2 : 𝕜) • ∑ n ∈ range N, (x ^ 2) ^ n • p.coeff (2 * n) := by
  simp only [partialSum, apply_eq_pow_smul_coeff]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, show 2 * N + 2 = (2 * N + 1) + 1 by omega]
    simp only [sum_range_succ]
    have hp : x ^ (2 * N) = (x ^ 2) ^ N := by rw [pow_mul]
    have hn : (-x) ^ (2 * N) = (x ^ 2) ^ N := by rw [pow_mul, neg_sq]
    have hp' : x ^ (2 * N + 1) = (x ^ 2) ^ N * x := by rw [pow_succ, hp]
    have hn' : (-x) ^ (2 * N + 1) = -((x ^ 2) ^ N * x) := by rw [pow_succ, hn]; ring
    rw [hp, hn, hp', hn']
    calc
      _ = ((∑ i ∈ range (2 * N), x ^ i • p.coeff i) +
          ∑ i ∈ range (2 * N), (-x) ^ i • p.coeff i) +
          ((x ^ 2) ^ N • p.coeff (2 * N) + (x ^ 2) ^ N • p.coeff (2 * N)) := by
        module
      _ = _ := by rw [ih, smul_add]; module
end FormalMultilinearSeries

namespace Asymptotics
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Substitution of a positive square root into the even part of an analytic function
produces an asymptotic series in integer powers of the argument. -/
theorem isBigO_add_neg_sqrt_sub_sum {H : ℝ → V} {p : FormalMultilinearSeries ℝ ℝ V}
    (hp : HasFPowerSeriesAt H p 0) (N : ℕ) :
    (fun u : ℝ => H (Real.sqrt u) + H (-Real.sqrt u) -
      (2 : ℝ) • ∑ n ∈ range N, u ^ n • p.coeff (2 * n))
      =O[𝓝[>] 0] (fun u : ℝ => u ^ N) := by
  have ht : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have htneg : Tendsto (fun u : ℝ => -Real.sqrt u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  have hTaylor := hp.isBigO_sub_partialSum_pow (2 * N)
  have hscale : (fun u : ℝ => ‖Real.sqrt u‖ ^ (2 * N)) =ᶠ[𝓝[>] 0] (fun u => u ^ N) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg u), pow_mul, Real.sq_sqrt hu.le]
  have hpos : (fun u : ℝ => H (Real.sqrt u) - p.partialSum (2 * N) (Real.sqrt u))
      =O[𝓝[>] 0] (fun u : ℝ => u ^ N) := by
    simpa only [Function.comp_def, zero_add] using
      (hTaylor.comp_tendsto ht).congr' EventuallyEq.rfl hscale
  have hneg : (fun u : ℝ => H (-Real.sqrt u) - p.partialSum (2 * N) (-Real.sqrt u))
      =O[𝓝[>] 0] (fun u : ℝ => u ^ N) := by
    have hs : (fun u : ℝ => ‖-Real.sqrt u‖ ^ (2 * N)) =ᶠ[𝓝[>] 0] (fun u => u ^ N) := by
      simpa only [norm_neg] using hscale
    simpa only [Function.comp_def, zero_add] using
      (hTaylor.comp_tendsto htneg).congr' EventuallyEq.rfl hs
  refine (hpos.add hneg).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hP := p.partialSum_add_partialSum_neg N (Real.sqrt u)
  rw [Real.sq_sqrt hu.le] at hP
  rw [← hP]
  abel
end Asymptotics

namespace Asymptotics
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The even Taylor germ supplies the half-integer Watson amplitude after squaring
its argument. -/
theorem isBigO_half_weight_add_neg_sqrt_sub_sum {H : ℝ → V}
    {p : FormalMultilinearSeries ℝ ℝ V} (hp : HasFPowerSeriesAt H p 0)
    (N : ℕ) :
    (fun u : ℝ => ((u : ℂ) ^ (-(1 / 2 : ℂ)) / 2) •
      (H (Real.sqrt u) + H (-Real.sqrt u)) -
        ∑ n ∈ range N, (u : ℂ) ^ ((n : ℂ) - 1 / 2) • p.coeff (2 * n))
      =O[𝓝[>] 0] (fun u : ℝ => u ^ ((N : ℝ) - 1 / 2)) := by
  have hw : (fun u : ℝ => (u : ℂ) ^ (-(1 / 2 : ℂ)) / 2)
      =O[𝓝[>] 0] (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) := by
    have hb := Complex.isBigO_cpow_rpow (f := fun u : ℝ => (u : ℂ))
      (g := fun _ => -(1 / 2 : ℂ)) (l := 𝓝[>] (0 : ℝ)) isBoundedUnder_const
    have h := hb.const_mul_left (1 / 2 : ℂ)
    refine h.congr' (Eventually.of_forall fun u => by ring) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    norm_num
  have h := hw.smul (isBigO_add_neg_sqrt_sub_sum hp N)
  refine h.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [smul_sub]
    congr 1
    rw [algebra_compatible_smul ℂ (2 : ℝ), smul_smul, smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [algebra_compatible_smul ℂ (u ^ n : ℝ), smul_smul]
    congr 1
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    calc
      _ = (u : ℂ) ^ (-(1 / 2 : ℂ)) * (u : ℂ) ^ n := by
        ring
      _ = _ := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
        congr 1
        ring
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hu]
    congr 1
    ring
end Asymptotics

namespace Asymptotics
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
/-- A finite symmetric Gaussian integral with analytic amplitude has its full
integer-spaced expansion in every closed right-half-plane sector. -/
theorem hasAsymptoticExpansion_integral_cexp_neg_mul_sq {H : ℝ → V}
    {p : FormalMultilinearSeries ℝ ℝ V} (hp : HasFPowerSeriesAt H p 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hH : ContinuousOn H (Icc (-r) r)) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + 1 / 2)))
      (fun n => Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n))
      (fun z : ℂ => ∫ x in -r..r, Complex.exp (-z * (x : ℂ) ^ 2) • H x) := by
  let F : ℝ → V := (Ioc (0 : ℝ) (r ^ 2)).indicator (fun u =>
    ((u : ℂ) ^ (-(1 / 2 : ℂ)) / 2) • (H (Real.sqrt u) + H (-Real.sqrt u)))
  have hint : Integrable F := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
    have hroot (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (r ^ 2)) : Real.sqrt u ≤ r := by
      exact (Real.sqrt_le_sqrt hu.2).trans_eq (Real.sqrt_sq hr.le)
    have hplus (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (r ^ 2)) : Real.sqrt u ∈ Icc (-r) r :=
      ⟨(neg_nonpos.mpr hr.le).trans (Real.sqrt_nonneg u), hroot u hu⟩
    have hminus (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (r ^ 2)) : -Real.sqrt u ∈ Icc (-r) r :=
      ⟨neg_le_neg (hroot u hu), (neg_nonpos.mpr (Real.sqrt_nonneg u)).trans hr.le⟩
    have hc : ContinuousOn (fun u : ℝ =>
        ((u : ℂ) ^ (-(1 / 2 : ℂ)) / 2) • (H (Real.sqrt u) + H (-Real.sqrt u)))
        (Ioc (0 : ℝ) (r ^ 2)) := by
      apply ContinuousOn.smul
      · intro u hu
        exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')).div_const 2)
          |>.continuousWithinAt
      · exact (hH.comp Real.continuous_sqrt.continuousOn hplus).add
          (hH.comp Real.continuous_sqrt.neg.continuousOn hminus)
    have hg : IntegrableOn (fun u : ℝ => M * u ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) (r ^ 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).1)
        |>.const_mul M
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    apply hg.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hweight : ‖(u : ℂ) ^ (-(1 / 2 : ℂ)) / 2‖ = u ^ (-(1 / 2 : ℝ)) / 2 := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
      norm_num
    calc
      _ = u ^ (-(1 / 2 : ℝ)) / 2 * ‖H (Real.sqrt u) + H (-Real.sqrt u)‖ := by
        rw [norm_smul, hweight]
      _ ≤ u ^ (-(1 / 2 : ℝ)) / 2 * (M + M) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (hM _ (hplus u hu)) (hM _ (hminus u hu))))
          (div_nonneg (Real.rpow_nonneg hu.1.le _) (by norm_num))
      _ = _ := by ring
  have hF (N : ℕ) : (fun u => F u - ∑ n ∈ range N,
      (u : ℂ) ^ ((n : ℂ) + (1 / 2 : ℂ) - 1) • p.coeff (2 * n))
      =O[𝓝[>] 0] (fun u : ℝ => u ^ ((N : ℝ) + (1 / 2 : ℂ).re - 1)) := by
    refine (isBigO_half_weight_add_neg_sqrt_sub_sum hp N).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sq_pos_of_pos hr))] with u hu hur
      simp only [F, indicator_of_mem (show u ∈ Ioc (0 : ℝ) (r ^ 2) from ⟨hu, hur.le⟩)]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [show (n : ℂ) + 1 / 2 - 1 = (n : ℂ) - 1 / 2 by ring]
    · have he : (N : ℝ) + (1 / 2 : ℂ).re - 1 = (N : ℝ) - 1 / 2 := by
        norm_num
        ring
      exact Eventually.of_forall fun u => congrArg (fun v : ℝ => u ^ v) he.symm
  have hWatson := hasAsymptoticExpansion_integral_cexp_smul_sector
    (μ := (1 / 2 : ℂ)) (c := 0) (by norm_num) hδ
    (by simpa using hint.integrableOn) hF
  have hpoint (z : ℂ) (x : ℝ) (hx : 0 < x) :
      (2 * x : ℝ) • (Complex.exp (-z * (x : ℂ) ^ 2) • F (x ^ 2)) =
        (Ioc (0 : ℝ) r).indicator
          (fun x : ℝ => Complex.exp (-z * (x : ℂ) ^ 2) • (H x + H (-x))) x := by
    dsimp only [F]
    by_cases hxr : x ≤ r
    · have hxx : x ^ 2 ∈ Ioc (0 : ℝ) (r ^ 2) :=
        ⟨sq_pos_of_pos hx, pow_le_pow_left₀ hx.le hxr 2⟩
      rw [indicator_of_mem hxx, indicator_of_mem (show x ∈ Ioc (0 : ℝ) r from ⟨hx, hxr⟩),
        Real.sqrt_sq hx.le]
      have hpow : ((x ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = (x : ℂ)⁻¹ := by
        rw [show -(1 / 2 : ℂ) = (-1 : ℂ) / 2 by ring,
          ← Complex.ofReal_sqrt_cpow (sq_pos_of_pos hx) (-1), Real.sqrt_sq hx.le,
          cpow_neg_one]
      rw [hpow, algebra_compatible_smul ℂ, smul_smul, smul_smul]
      congr 1
      simp only [Complex.coe_algebraMap, ofReal_mul, ofReal_ofNat]
      field_simp [ofReal_ne_zero.mpr hx.ne']
    · have hxx : x ^ 2 ∉ Ioc (0 : ℝ) (r ^ 2) := by
        intro h
        nlinarith [h.2, lt_of_not_ge hxr]
      have hnot : x ∉ Ioc (0 : ℝ) r := fun h => hxr h.2
      simp only [indicator_of_notMem hxx, indicator_of_notMem hnot, smul_zero]
  have hsubst (z : ℂ) : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * u) • F u) =
      ∫ x in Ioc (0 : ℝ) r, Complex.exp (-z * (x : ℂ) ^ 2) • (H x + H (-x)) := by
    have h := integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ))
      (g := fun u : ℝ => Complex.exp (-z * u) • F u) (by norm_num)
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Complex.ofReal_pow] at h
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hpoint z x hx),
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self] at h
    exact h.symm
  have hfinal (z : ℂ) : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * u) • F u) =
      ∫ x in -r..r, Complex.exp (-z * (x : ℂ) ^ 2) • H x := by
    rw [hsubst]
    let G : ℝ → V := fun x => Complex.exp (-z * (x : ℂ) ^ 2) • H x
    have hc : ContinuousOn G (Set.Icc (-r) r) := by
      apply ContinuousOn.smul _ hH
      fun_prop
    have hright : IntervalIntegrable G volume 0 r :=
      (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hr.le
    have hleft : IntervalIntegrable G volume (-r) 0 :=
      (hc.mono (Set.Icc_subset_Icc le_rfl hr.le)).intervalIntegrable_of_Icc (by linarith)
    have hneg : IntervalIntegrable (fun x => G (-x)) volume 0 r := by
      simpa only [neg_zero, neg_neg] using
        (IntervalIntegrable.iff_comp_neg (f := G) (a := 0) (b := -r)).mp hleft.symm
    calc
      _ = ∫ x in (0 : ℝ)..r, G x + G (-x) := by
        rw [intervalIntegral.integral_of_le hr.le]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x _
        simp only [G, Complex.ofReal_neg, neg_sq, smul_add]
      _ = (∫ x in (0 : ℝ)..r, G x) + ∫ x in (0 : ℝ)..r, G (-x) :=
        intervalIntegral.integral_add hright hneg
      _ = (∫ x in (0 : ℝ)..r, G x) + ∫ x in -r..0, G x := by
        rw [intervalIntegral.integral_comp_neg, neg_zero]
      _ = _ := by
        rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hleft hright]

  exact hWatson.congr' (Eventually.of_forall fun z => by
    simpa only [neg_mul] using hfinal z)
end Asymptotics
