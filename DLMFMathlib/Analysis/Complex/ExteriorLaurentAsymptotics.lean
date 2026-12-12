/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Exterior Laurent expansions and divergent-series obstructions

Olver, *Asymptotics and Special Functions*, Chapter 1, Theorems 7.2–7.3,
pp. 18–19-1.12. Holomorphy is on the entire deleted
neighborhood of infinity, including in the sector obstruction theorem.
-/

public noncomputable section

open Filter Set Asymptotics PowerSeries
open scoped Topology NNReal

namespace Complex

/-- Evaluation of a truncated power series built from a coefficient sequence. -/
theorem eval_trunc_mk (c : ℕ → ℂ) (N : ℕ) (y : ℂ) :
    (trunc N (PowerSeries.mk c)).eval y = ∑ k ∈ Finset.range N, c k * y ^ k := by
  rw [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range]
  simp

/-- Convergence of the asymptotic Laurent series at one point of the exterior disk. -/
theorem hasSum_laurent_of_hasAsymptoticPowerSeries_of_lt_norm {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f {z | R < ‖z‖})
    (m : ℤ) (P : ℂ⟦X⟧)
    (hP : HasAsymptoticPowerSeries (comap norm atTop) (fun z : ℂ => z⁻¹) P
      (fun z => z ^ (-m) * f z)) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun n => coeff n P * z⁻¹ ^ n) (z ^ (-m) * f z) := by
  set G : ℂ → ℂ := fun w => (w⁻¹) ^ (-m) * f w⁻¹
  set D : Set ℂ := {w | R * ‖w‖ < 1}
  have hDo : IsOpen D := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have h0D : (0 : ℂ) ∈ D := by simp [D]
  have hGd : DifferentiableOn ℂ G (D \ {0}) := by
    intro w ⟨hwD, hw0⟩
    have hw0' : w ≠ 0 := hw0
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0'
    have hRw : R < ‖w⁻¹‖ := by
      rw [norm_inv, ← one_div, lt_div_iff₀ hwn]
      exact hwD
    have hzd : DifferentiableAt ℂ (fun z : ℂ => z ^ (-m) * f z) w⁻¹ :=
      ((differentiableAt_zpow).2 (Or.inl (inv_ne_zero hw0'))).mul
        (hf.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hRw))
    exact (hzd.comp w (differentiableAt_inv hw0')).differentiableWithinAt
  have hy : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (comap norm atTop) := by
    rw [tendsto_comap_iff]
    exact tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
  have hPG : HasAsymptoticPowerSeries (𝓝[≠] (0 : ℂ)) (fun w => w) P G := by
    have := hP.comp_tendsto hy
    simpa only [inv_inv] using this
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (norm ∘ fun w => G w - G 0) := by
    have := hPG.isBigO_one.sub (isBigO_const_const (G 0) (one_ne_zero' ℂ) (𝓝[≠] (0 : ℂ)))
    exact (isBigO_one_iff ℂ).1 this
  set Gt := Function.update G 0 (limUnder (𝓝[≠] 0) G) with hGt
  have hGtd : DifferentiableOn ℂ Gt D :=
    differentiableOn_update_limUnder_of_isLittleO (hDo.mem_nhds h0D) hGd
      (Filter.IsBoundedUnder.isLittleO_sub_self_inv hb)
  have hzpos : 0 < ‖z‖ := hR.trans_lt hz
  set r' : ℝ≥0 := (2 / (‖z‖ + R)).toNNReal
  have hr'c : (r' : ℝ) = 2 / (‖z‖ + R) := Real.coe_toNNReal _ (by positivity)
  have hr'pos : 0 < r' := Real.toNNReal_pos.2 (by positivity)
  have hsub : Metric.closedBall (0 : ℂ) r' ⊆ D := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, hr'c] at hw
    simp only [D, Set.mem_ofPred_eq]
    have h1 : R * ‖w‖ ≤ R * (2 / (‖z‖ + R)) := mul_le_mul_of_nonneg_left hw hR
    have h2 : R * (2 / (‖z‖ + R)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith
    linarith
  have hps := (hGtd.mono hsub).hasFPowerSeriesOnBall hr'pos
  set p := cauchyPowerSeries Gt 0 r'
  set c : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hterm : ∀ n (y : ℂ), p n (fun _ => y) = c n * y ^ n := by
    intro n y
    have : (fun _ : Fin n => y) = fun i => y • (fun _ : Fin n => (1 : ℂ)) i := by
      ext; simp
    rw [this, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, mul_comm, c]
  have hcG : HasAsymptoticPowerSeries (𝓝[≠] (0 : ℂ)) (fun w => w) (PowerSeries.mk c) G := by
    refine HasAsymptoticPowerSeries.of_remainder fun N => ?_
    have h1 := (hps.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have h2 : (fun y : ℂ => ‖y‖ ^ N) =O[𝓝[≠] (0 : ℂ)] fun y => y ^ N :=
      isBigO_norm_left.2 (isBigO_refl _ _) |>.congr_left fun y => by rw [norm_pow]
    refine (h1.trans h2).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [zero_add, eval_trunc_mk, FormalMultilinearSeries.partialSum]
    simp only [hterm, Gt, Function.update_of_ne hy]
  have hne : ∃ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 :=
    (eventually_mem_nhdsWithin.mono fun w hw => hw).frequently
  have hunique := HasAsymptoticPowerSeries.unique (tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id) hne hPG hcG
  have hw₀ : z⁻¹ ∈ Metric.eball (0 : ℂ) r' := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, norm_inv, hr'c, inv_lt_iff_one_lt_mul₀ hzpos]
    rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
    linarith
  have hsum := hps.hasSum hw₀
  have hz0 : z⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hzpos)
  rw [zero_add, hGt, Function.update_of_ne hz0] at hsum
  simp only [G, inv_inv, hterm] at hsum
  rw [hunique]
  simpa [coeff_mk] using hsum
/-- An all-argument asymptotic Laurent series converges on the entire exterior disk on which
the function is holomorphic. An arbitrary integer leading power is permitted.
Olver, Chapter 1, Theorem 7.2. -/
theorem hasSum_laurent_of_hasAsymptoticPowerSeries {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f {z | R < ‖z‖})
    (m : ℤ) (P : ℂ⟦X⟧)
    (hP : HasAsymptoticPowerSeries (comap norm atTop) (fun z : ℂ => z⁻¹) P
      (fun z => z ^ (-m) * f z)) :
    (∀ z, R < ‖z‖ → HasSum (fun n => coeff n P * z⁻¹ ^ n) (z ^ (-m) * f z)) ∧
      SummableLocallyUniformlyOn (fun n z => coeff n P * z⁻¹ ^ n) {z | R < ‖z‖} := by
  have hsum := fun z (hz : R < ‖z‖) =>
    hasSum_laurent_of_hasAsymptoticPowerSeries_of_lt_norm hR hf m P hP hz
  refine ⟨hsum, ?_⟩
  refine SummableLocallyUniformlyOn_of_locally_bounded
    (isOpen_lt continuous_const continuous_norm) fun K hK hKc => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, summable_zero, fun _ k hk => absurd hk (Set.notMem_empty k)⟩
  obtain ⟨z₀, hz₀K, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
  set ρ := ‖z₀‖
  have hρ : R < ρ := hK hz₀K
  set ρ₁ := (R + ρ) / 2
  have hρ₁ : R < ρ₁ := by simp only [ρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := hR.trans_lt hρ₁
  have hρ0 : 0 < ρ := hR.trans_lt hρ
  have hz₁ : R < ‖(ρ₁ : ℂ)‖ := by rwa [norm_real, Real.norm_of_nonneg hρ₁0.le]
  obtain ⟨M, hM⟩ := ((hsum _ hz₁).summable.tendsto_atTop_zero.norm).bddAbove_range
  refine ⟨fun n => M * (ρ₁ / ρ) ^ n, (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one hρ0).2 (by simp only [ρ₁]; linarith))).mul_left M, fun n k hk => ?_⟩
  have hkρ : ρ ≤ ‖k‖ := hmin hk
  have hMn : ‖coeff n P‖ * ρ₁⁻¹ ^ n ≤ M := by
    have := hM ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hρ₁0.le] using this
  calc ‖coeff n P * k⁻¹ ^ n‖ = ‖coeff n P‖ * ‖k‖⁻¹ ^ n := by simp [norm_pow]
    _ ≤ ‖coeff n P‖ * ρ⁻¹ ^ n := by
        gcongr
    _ = (‖coeff n P‖ * ρ₁⁻¹ ^ n) * (ρ₁ / ρ) ^ n := by
        rw [div_pow, inv_pow, inv_pow]
        field_simp
    _ ≤ M * (ρ₁ / ρ) ^ n := by gcongr

/-- A power series expansion at `0` is an asymptotic power series at `0`. -/
theorem hasAsymptoticPowerSeries_of_hasFPowerSeriesAt {H : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt H p 0) :
    HasAsymptoticPowerSeries (𝓝 (0 : ℂ)) (fun w => w)
      (PowerSeries.mk fun n => p n (fun _ => 1)) H := by
  have hterm : ∀ n (y : ℂ), p n (fun _ => y) = p n (fun _ => 1) * y ^ n := by
    intro n y
    have : (fun _ : Fin n => y) = fun i => y • (fun _ : Fin n => (1 : ℂ)) i := by
      ext; simp
    rw [this, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, mul_comm]
  refine HasAsymptoticPowerSeries.of_remainder fun N => ?_
  have h2 : (fun y : ℂ => ‖y‖ ^ N) =O[𝓝 (0 : ℂ)] fun y => y ^ N :=
    isBigO_norm_left.2 (isBigO_refl _ _) |>.congr_left fun y => by rw [norm_pow]
  refine ((hp.isBigO_sub_partialSum_pow N).trans h2).congr' ?_ (Eventually.of_forall fun _ => rfl)
  refine Eventually.of_forall fun y => ?_
  simp only [zero_add, eval_trunc_mk, FormalMultilinearSeries.partialSum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => hterm k y)

/-- An everywhere-divergent formal expansion of a single-valued exterior holomorphic function
cannot hold uniformly over every argument; infinity is an essential singularity.
Olver, Chapter 1, Theorem 7.3. -/
theorem angle_lt_pi_and_not_meromorphicAt_inv_of_divergent_expansion
    {f : ℂ → ℂ} {R θ ω : ℝ} (hR : 0 ≤ R) (hω : 0 < ω)
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (m : ℤ) (P : ℂ⟦X⟧)
    (hP : HasAsymptoticPowerSeries
      (comap norm atTop ⊓ 𝓟 {z | |(z * exp (-I * θ)).arg| ≤ ω})
      (fun z : ℂ => z⁻¹) P (fun z => z ^ (-m) * f z))
    (hdiv : ∀ w : ℂ, w ≠ 0 → ¬ Summable (fun n => coeff n P * w ^ n)) :
    ω < Real.pi ∧ ¬ MeromorphicAt (fun w : ℂ => f w⁻¹) 0 := by
  set S : Set ℂ := {z | |(z * exp (-I * θ)).arg| ≤ ω}
  set l := comap norm atTop ⊓ 𝓟 S
  refine ⟨?_, ?_⟩
  · by_contra hωπ
    have hS : S = univ := by
      ext z
      simp only [S, mem_ofPred_eq, mem_univ, iff_true]
      exact (abs_arg_le_pi _).trans (not_lt.1 hωπ)
    have hP' : HasAsymptoticPowerSeries (comap norm atTop) (fun z : ℂ => z⁻¹) P
        (fun z => z ^ (-m) * f z) := by
      simpa [l, hS] using hP
    have hz : R < ‖((R + 1 : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h := (hasSum_laurent_of_hasAsymptoticPowerSeries hR hf m P hP').1 _ hz
    exact hdiv _ (inv_ne_zero (by exact_mod_cast (show R + 1 ≠ 0 by linarith))) h.summable
  · rintro ⟨n, hn⟩
    simp only [sub_zero] at hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ((n + m.natAbs : ℕ) : ℤ) = m + k :=
      ⟨((n + m.natAbs : ℕ) - m).toNat, by omega⟩
    set H : ℂ → ℂ := fun w => w ^ (n + m.natAbs) * f w⁻¹
    have hH : AnalyticAt ℂ H 0 := by
      have := (analyticAt_id.pow m.natAbs).mul hn
      convert this using 1
      funext w
      simp only [H, smul_eq_mul, pow_add, Pi.mul_apply, Pi.pow_apply, id]
      ring
    obtain ⟨p, hp⟩ := hH
    have hnorm : Tendsto norm l atTop := tendsto_comap.mono_left inf_le_left
    have hinv : Tendsto (fun z : ℂ => z⁻¹) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (hnorm.inv_tendsto_atTop.congr fun z => by rw [Pi.inv_apply, norm_inv])
    have hB := (hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hp).comp_tendsto hinv
    have hz0 : ∀ᶠ z in l, z ≠ 0 :=
      (hnorm.eventually (eventually_gt_atTop 0)).mono fun z hz => norm_pos_iff.1 hz
    have hXP : HasAsymptoticPowerSeries l (fun z => z⁻¹) (X ^ k * P) (fun z => H z⁻¹) := by
      refine (((hasAsymptoticPowerSeries_var hinv).pow hinv k).mul hinv hP).congr' ?_
      filter_upwards [hz0] with z hz
      simp only [H, inv_inv]
      rw [← zpow_natCast, ← zpow_natCast, hk, inv_zpow', inv_zpow', neg_add, zpow_add₀ hz]
      ring
    have hray : Tendsto (fun r : ℝ => (r : ℂ) * exp (I * θ)) atTop l := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · have : (norm ∘ fun r : ℝ => (r : ℂ) * exp (I * θ)) =ᶠ[atTop] fun r => r := by
          filter_upwards [eventually_ge_atTop 0] with r hr
          simp [mul_comm I, norm_exp_ofReal_mul_I, abs_of_nonneg hr]
        exact tendsto_id.congr' this.symm
      · filter_upwards [eventually_ge_atTop 0] with r hr
        simp only [S, mem_ofPred_eq]
        rw [mul_assoc, ← exp_add, show I * θ + -I * θ = 0 by ring, exp_zero, mul_one,
          arg_ofReal_of_nonneg hr, abs_zero]
        exact hω.le
    have hne : ∃ᶠ z in l, z⁻¹ ≠ 0 :=
      hray.frequently ((eventually_gt_atTop 0).mono fun r hr => by
        simp [hr.ne', exp_ne_zero]).frequently
    have hunique := HasAsymptoticPowerSeries.unique hinv hne hXP hB
    obtain ⟨y, hy, hy0⟩ := ((hp.eventually_hasSum.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    have hterm : ∀ j, p j (fun _ => y) = coeff j (X ^ k * P) * y ^ j := by
      intro j
      have : (fun _ : Fin j => y) = fun i => y • (fun _ : Fin j => (1 : ℂ)) i := by
        ext; simp
      rw [this, ContinuousMultilinearMap.map_smul_univ, hunique]
      simp [Finset.prod_const, mul_comm]
    have hs := (summable_nat_add_iff k).2 (hy.summable.congr hterm)
    have hs' : Summable fun j => coeff j P * y ^ j := by
      have := hs.mul_right (y ^ k)⁻¹
      refine this.congr fun j => ?_
      simp only [add_comm j k, coeff_X_pow_mul', Nat.le_add_right, ↓reduceIte,
        Nat.add_sub_cancel_left, pow_add]
      field_simp [pow_ne_zero k hy0]
    exact hdiv y hy0 hs'

end Complex
