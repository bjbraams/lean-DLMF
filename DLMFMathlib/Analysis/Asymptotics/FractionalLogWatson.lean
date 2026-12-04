/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional logarithmic Watson scales

Olver, *Asymptotics and Special Functions*, Chapter 9, Theorem 1.2,
p. 324. Positive real logarithmic powers define a separate
scale; the inverse-log expansion does not replace its sharper finite remainder.
-/

public noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace Real.FractionalLogWatson

/-- The fractional logarithmic moment of Olver, Chapter 9, Theorem 1.2, p. 324. -/
@[expose] def moment (a β x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β

/-- The defining fractional logarithmic moment integral. -/
theorem moment_def (a β x : ℝ) : moment a β x =
    ∫ v in (0 : ℝ)..1,
      Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β := rfl

/-- A power majorant for the fractional logarithmic moment integrand on `(0, 1]`: with
`ε = a / (2β)`, the bound `log (1 / v) ≤ v ^ (-ε) / ε` absorbs half of the power `v ^ (a - 1)`. -/
theorem norm_moment_integrand_le {a β x : ℝ} (ha : 0 < a) (hβ : 0 < β) {v : ℝ}
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    ‖Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β‖ ≤
      Real.exp |x| * (a / (2 * β)) ^ (-β) * v ^ (a / 2 - 1) := by
  obtain ⟨hv0, hv1⟩ := hv
  set ε := a / (2 * β) with hε
  have hεpos : 0 < ε := by positivity
  have hlog0 : 0 ≤ Real.log (1 / v) := Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith)
  have hlog : Real.log (1 / v) ≤ (1 / v) ^ ε / ε := Real.log_le_rpow_div (by positivity) hεpos
  have hpow : Real.log (1 / v) ^ β ≤ ((1 / v) ^ ε / ε) ^ β :=
    Real.rpow_le_rpow hlog0 hlog hβ.le
  have hεβ : ε * β = a / 2 := by rw [hε]; field_simp
  have hrw : ((1 / v) ^ ε / ε) ^ β = ε ^ (-β) * v ^ (-(a / 2)) := by
    rw [Real.div_rpow (by positivity) hεpos.le, ← Real.rpow_mul (by positivity),
      Real.rpow_neg hεpos.le, one_div, Real.inv_rpow hv0.le, Real.rpow_neg hv0.le, hεβ]
    ring
  have hexp : Real.exp (-x * v) ≤ Real.exp |x| := by
    apply Real.exp_le_exp.mpr
    have := neg_abs_le x
    nlinarith [abs_nonneg x]
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-x * v) * v ^ (a - 1) * Real.log (1 / v) ^ β
      ≤ Real.exp |x| * v ^ (a - 1) * (ε ^ (-β) * v ^ (-(a / 2))) := by
        rw [← hrw]; gcongr
    _ = Real.exp |x| * ε ^ (-β) * v ^ (a / 2 - 1) := by
        rw [show a / 2 - 1 = (a - 1) + -(a / 2) by ring, Real.rpow_add hv0]; ring

/-- Absolute convergence for every real Laplace parameter. Olver Theorem 1.2. -/
theorem intervalIntegrable_moment {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    IntervalIntegrable
      (fun v => Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β)
      volume 0 1 := by
  have hg : IntervalIntegrable (fun v : ℝ => Real.exp |x| * (a / (2 * β)) ^ (-β) *
      v ^ (a / 2 - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  refine hg.mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun v : ℝ =>
      Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact norm_moment_integrand_le ha hβ hv

/-- Every positive fractional logarithmic moment is strictly positive.
Olver, Chapter 9, Theorem 1.2, p. 324. -/
theorem moment_pos {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    0 < moment a β x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_moment ha hβ x) (fun v hv => ?_) zero_lt_one
  have hlog : 0 < Real.log (1 / v) :=
    Real.log_pos (by rw [lt_div_iff₀ hv.1]; linarith [hv.2])
  have := Real.rpow_pos_of_pos hv.1 (a - 1)
  have := Real.rpow_pos_of_pos hlog β
  positivity

/-- The moment integrand is nonnegative on `(0, 1]`. -/
theorem moment_integrand_nonneg (a β x : ℝ) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    0 ≤ Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β := by
  have hlog0 : 0 ≤ Real.log (1 / v) := Real.log_nonneg (by rw [le_div_iff₀ hv.1]; linarith [hv.2])
  have := Real.rpow_nonneg hv.1.le (a - 1)
  have := Real.rpow_nonneg hlog0 β
  positivity

/-- Exponentially small quantities are dominated by the moment: the part of the moment
integral over `(0, η)` is at least `exp (-x η)` times a positive constant. -/
theorem exists_exp_mul_le_moment {a β η : ℝ} (ha : 0 < a) (hβ : 0 < β) (hη : 0 < η)
    (hη1 : η < 1) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → Real.exp (-x * η) * K ≤ moment a β x := by
  have hsub : uIcc (0 : ℝ) η ⊆ uIcc 0 1 := uIcc_subset_uIcc left_mem_uIcc (by
    rw [uIcc_of_le zero_le_one]; exact ⟨hη.le, hη1.le⟩)
  refine ⟨∫ v in (0 : ℝ)..η, Real.exp (-0 * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β,
    ?_, fun x hx => ?_⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_moment ha hβ 0).mono_set hsub) (fun v hv => ?_) hη
    have hlog : 0 < Real.log (1 / v) :=
      Real.log_pos (by rw [lt_div_iff₀ hv.1]; linarith [hv.2])
    have := Real.rpow_pos_of_pos hv.1 (a - 1)
    have := Real.rpow_pos_of_pos hlog β
    positivity
  rw [← intervalIntegral.integral_const_mul, moment_def]
  calc (∫ v in (0 : ℝ)..η, Real.exp (-x * η) *
        (Real.exp (-0 * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β))
      ≤ ∫ v in (0 : ℝ)..η, Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hη.le
          (((intervalIntegrable_moment ha hβ 0).mono_set hsub).const_mul _)
          ((intervalIntegrable_moment ha hβ x).mono_set hsub) fun v hv => ?_
        have h0 := moment_integrand_nonneg a β 0 ⟨hv.1, by linarith [hv.2]⟩
        have hle : Real.exp (-x * η) ≤ Real.exp (-x * v) :=
          Real.exp_le_exp.mpr (by nlinarith [hv.2])
        rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at h0 ⊢
        rw [mul_assoc (Real.exp (-x * v))]
        exact mul_le_mul_of_nonneg_right hle h0
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_interval le_rfl hη.le hη1.le ?_
          (intervalIntegrable_moment ha hβ x)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact moment_integrand_nonneg a β x hv

/-- The remainder integral against the moment weight is bounded by the moment of the
remainder order plus an exponentially small contribution away from the origin. -/
theorem norm_integral_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ → E} {b β C δ x : ℝ} (hb : 0 < b) (hβ : 0 < β) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hRm : AEStronglyMeasurable R (volume.restrict (Ioc 0 1)))
    (hRδ : IntegrableOn R (Icc δ 1))
    (hnear : ∀ v ∈ Ioo 0 δ, ‖R v‖ ≤ C * v ^ (b - 1)) :
    IntervalIntegrable (fun v => (Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v)
        volume 0 1 ∧
      ‖∫ v in (0 : ℝ)..1, (Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v‖ ≤
        C * moment b β x + Real.exp (-x * δ) * Real.log (1 / δ) ^ β *
          ∫ v in Ioc (0 : ℝ) 1, (Icc δ 1).indicator (fun v => ‖R v‖) v := by
  set g : ℝ → ℝ := fun v => C * (Real.exp (-x * v) * v ^ (b - 1) * Real.log (1 / v) ^ β) +
    Real.exp (-x * δ) * Real.log (1 / δ) ^ β * (Icc δ 1).indicator (fun v => ‖R v‖) v with hg
  have hind : Integrable ((Icc δ 1).indicator (fun v => ‖R v‖)) (volume.restrict (Ioc 0 1)) :=
    (IntegrableOn.integrable_indicator hRδ.norm measurableSet_Icc).integrableOn
  have hgi : IntegrableOn g (Ioc 0 1) :=
    ((intervalIntegrable_moment hb hβ x).1.const_mul C).add (hind.const_mul _)
  have hbound : ∀ v ∈ Ioc (0 : ℝ) 1,
      ‖(Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v‖ ≤ g v := by
    intro v hv
    have hlog0 : 0 ≤ Real.log (1 / v) :=
      Real.log_nonneg (by rw [le_div_iff₀ hv.1]; linarith [hv.2])
    have hw0 : 0 ≤ Real.exp (-x * v) * Real.log (1 / v) ^ β :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hlog0 β)
    have hm0 := moment_integrand_nonneg b β x hv
    rw [norm_smul, Real.norm_of_nonneg hw0, hg]
    beta_reduce
    rcases lt_or_ge v δ with hvδ | hvδ
    · have hi0 : 0 ≤ Real.exp (-x * δ) * Real.log (1 / δ) ^ β *
          (Icc δ 1).indicator (fun v => ‖R v‖) v := by
        rw [indicator_of_notMem (fun h : v ∈ Icc δ 1 => absurd h.1 (not_le.mpr hvδ)), mul_zero]
      calc (Real.exp (-x * v) * Real.log (1 / v) ^ β) * ‖R v‖
          ≤ (Real.exp (-x * v) * Real.log (1 / v) ^ β) * (C * v ^ (b - 1)) :=
            mul_le_mul_of_nonneg_left (hnear v ⟨hv.1, hvδ⟩) hw0
        _ = C * (Real.exp (-x * v) * v ^ (b - 1) * Real.log (1 / v) ^ β) := by ring
        _ ≤ _ := le_add_of_nonneg_right hi0
    · rw [indicator_of_mem (⟨hvδ, hv.2⟩ : v ∈ Icc δ 1)]
      have hexp : Real.exp (-x * v) ≤ Real.exp (-x * δ) := Real.exp_le_exp.mpr (by nlinarith)
      have hlog : Real.log (1 / v) ^ β ≤ Real.log (1 / δ) ^ β :=
        Real.rpow_le_rpow hlog0 (Real.log_le_log (by have := hv.1; positivity)
          (one_div_le_one_div_of_le hδ hvδ)) hβ.le
      have hw : Real.exp (-x * v) * Real.log (1 / v) ^ β ≤
          Real.exp (-x * δ) * Real.log (1 / δ) ^ β :=
        mul_le_mul hexp hlog (Real.rpow_nonneg hlog0 β) (Real.exp_pos _).le
      exact le_add_of_nonneg_of_le (mul_nonneg hC hm0)
        (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hmeas : AEStronglyMeasurable
      (fun v => (Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v) (volume.restrict (Ioc 0 1)) :=
    (by fun_prop : Measurable fun v : ℝ =>
      Real.exp (-x * v) * Real.log (1 / v) ^ β).aestronglyMeasurable.smul hRm
  have hae : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ‖(Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v‖ ≤ g v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hbound v hv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hgi.mono' hmeas hae), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (norm_integral_le_of_norm_le hgi hae).trans_eq ?_
  rw [hg, integral_add ((intervalIntegrable_moment hb hβ x).1.const_mul C) (hind.const_mul _),
    integral_const_mul, integral_const_mul, moment_def, intervalIntegral.integral_of_le zero_le_one]

/-- A local ramified expansion gives the sharper finite expansion in fractional
logarithmic moments. Olver, Chapter 9, Theorem 1.2, p. 324. -/
theorem isBigO_integral_sub_sum_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a : ℕ → E} {lam μ β : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hβ : 0 < β)
    (hlocal : LocallyIntegrableOn f (Ioc 0 1))
    (hexp : ∀ N : ℕ, (fun v => f v - ∑ s ∈ Finset.range N,
      (v ^ (((s : ℝ) + lam) / μ - 1)) • a s) =O[𝓝[>] 0]
        (fun v : ℝ => v ^ (((N : ℝ) + lam) / μ - 1))) (N : ℕ) :
    (fun x => (∫ v in (0 : ℝ)..1,
      (Real.exp (-x * v) * (Real.log (1 / v)) ^ β) • f v) -
        ∑ s ∈ Finset.range N, moment (((s : ℝ) + lam) / μ) β x • a s) =O[atTop]
          (fun x => moment (((N : ℝ) + lam) / μ) β x) := by
  set e : ℕ → ℝ := fun s => ((s : ℝ) + lam) / μ with he
  have hepos (s : ℕ) : 0 < e s := by simp only [he]; positivity
  set R : ℝ → E := fun v => f v - ∑ s ∈ Finset.range N, (v ^ (e s - 1)) • a s with hR
  obtain ⟨C, hC0, hC⟩ := (hexp N).exists_pos
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC.bound
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hnear : ∀ v ∈ Ioo 0 δ, ‖R v‖ ≤ C * v ^ (e N - 1) := by
    intro v hv
    have h := hδ₀sub ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩
    simp only [mem_ofPred_eq, Real.norm_of_nonneg (Real.rpow_nonneg hv.1.le _)] at h
    exact h
  have hsum : ContinuousOn (fun v : ℝ => ∑ s ∈ Finset.range N, (v ^ (e s - 1)) • a s)
      (Ioc 0 1) := by
    refine continuousOn_finsetSum _ fun s _ v hv => ?_
    exact ((Real.continuousAt_rpow_const v (e s - 1) (Or.inl hv.1.ne')).smul
      continuousAt_const).continuousWithinAt
  have hRloc : LocallyIntegrableOn R (Ioc 0 1) :=
    hlocal.sub (hsum.locallyIntegrableOn measurableSet_Ioc)
  have hRδ : IntegrableOn R (Icc δ 1) :=
    hRloc.integrableOn_compact_subset (fun v hv => ⟨hδ.trans_le hv.1, hv.2⟩) isCompact_Icc
  obtain ⟨K, hK, hKle⟩ := exists_exp_mul_le_moment (hepos N) hβ (half_pos hδ) (by linarith)
  set K₁ := ∫ v in Ioc (0 : ℝ) 1, (Icc δ 1).indicator (fun v => ‖R v‖) v
  have hK₁0 : 0 ≤ K₁ := setIntegral_nonneg measurableSet_Ioc fun v _ =>
    indicator_nonneg (fun _ _ => norm_nonneg _) v
  have hL0 : 0 ≤ Real.log (1 / δ) ^ β := Real.rpow_nonneg
    (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)) β
  refine IsBigO.of_bound (C + Real.log (1 / δ) ^ β * K₁ / K) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  obtain ⟨hint, hnorm⟩ := norm_integral_smul_le (hepos N) hβ hC0.le hδ hx
    hRloc.aestronglyMeasurable hRδ hnear
  have hpt (v : ℝ) : (Real.exp (-x * v) * Real.log (1 / v) ^ β) • f v =
      (∑ s ∈ Finset.range N,
        (Real.exp (-x * v) * v ^ (e s - 1) * Real.log (1 / v) ^ β) • a s) +
      (Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v := by
    rw [show f v = (∑ s ∈ Finset.range N, (v ^ (e s - 1)) • a s) + R v by
      simp only [hR, add_sub_cancel], smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]
    congr 1
    ring
  have hterm (s : ℕ) : IntervalIntegrable (fun v =>
      (Real.exp (-x * v) * v ^ (e s - 1) * Real.log (1 / v) ^ β) • a s) volume 0 1 :=
    ⟨(intervalIntegrable_moment (hepos s) hβ x).1.smul_const (a s),
      (intervalIntegrable_moment (hepos s) hβ x).2.smul_const (a s)⟩
  have hI : (∫ v in (0 : ℝ)..1, (Real.exp (-x * v) * Real.log (1 / v) ^ β) • f v) -
      ∑ s ∈ Finset.range N, moment (e s) β x • a s =
      ∫ v in (0 : ℝ)..1, (Real.exp (-x * v) * Real.log (1 / v) ^ β) • R v := by
    have hsumI : IntervalIntegrable (fun v => ∑ s ∈ Finset.range N,
        (Real.exp (-x * v) * v ^ (e s - 1) * Real.log (1 / v) ^ β) • a s) volume 0 1 := by
      convert IntervalIntegrable.sum (Finset.range N) (fun s _ => hterm s) using 1
      ext v
      simp only [Finset.sum_apply]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hsumI hint,
      intervalIntegral.integral_finsetSum fun s _ => hterm s]
    simp only [intervalIntegral.integral_smul_const, moment_def, add_sub_cancel_left]
  have hmpos := moment_pos (hepos N) hβ x
  have hexp2 : Real.exp (-x * δ) ≤ Real.exp (-x * (δ / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexpK : Real.exp (-x * δ) ≤ moment (e N) β x / K := by
    rw [le_div_iff₀ hK]; exact (mul_le_mul_of_nonneg_right hexp2 hK.le).trans (hKle x hx)
  simp only [he] at hI hnorm hexpK hmpos ⊢
  rw [hI, Real.norm_of_nonneg hmpos.le]
  calc _ ≤ _ := hnorm
    _ ≤ C * moment (((N : ℝ) + lam) / μ) β x + moment (((N : ℝ) + lam) / μ) β x / K *
          Real.log (1 / δ) ^ β * K₁ := by gcongr
    _ = _ := by field_simp

/-- The all-orders expansion of a fractional logarithmic moment in inverse
logarithms. Olver, Chapter 9, Theorem 1.2, p. 324. The coefficient uses the
canonical generalized binomial polynomial `Ring.choose`. -/
theorem isBigO_moment_sub_sum {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (N : ℕ) :
    (fun x : ℝ => moment a β x - x ^ (-a) * (Real.log x) ^ β *
      ∑ j ∈ Finset.range N,
        Ring.choose β j * (-1 : ℝ) ^ j * iteratedDeriv j Real.Gamma a /
          (Real.log x) ^ j) =O[atTop]
      (fun x : ℝ => x ^ (-a) * (Real.log x) ^ (β - N)) := by
  sorry

end Real.FractionalLogWatson
