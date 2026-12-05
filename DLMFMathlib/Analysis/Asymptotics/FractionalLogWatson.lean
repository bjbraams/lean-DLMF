/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

/-- A real power of `|log s|` is dominated by `s^ε + s^{-ε}`. -/
theorem abs_log_rpow_le {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → |Real.log s| ^ k ≤ C * (s ^ ε + s ^ (-ε)) := by
  set n := ⌈k⌉₊
  refine ⟨1 + n.factorial * ε⁻¹ ^ n, by positivity, fun s hs => ?_⟩
  set y := |Real.log s|
  have hy : 0 ≤ y := abs_nonneg _
  have hexp : Real.exp (ε * y) ≤ s ^ ε + s ^ (-ε) := by
    rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos hs]
    rcases le_total 0 (Real.log s) with h | h
    · rw [show y = Real.log s from abs_of_nonneg h]
      have := (Real.exp_pos (Real.log s * -ε)).le
      rw [mul_comm]; linarith
    · rw [show y = -Real.log s from abs_of_nonpos h]
      have := (Real.exp_pos (Real.log s * ε)).le
      rw [show ε * -Real.log s = Real.log s * -ε by ring]; linarith
  have h1 : 1 ≤ s ^ ε + s ^ (-ε) := (Real.one_le_exp (by positivity)).trans hexp
  have hpow : y ^ n ≤ n.factorial * ε⁻¹ ^ n * (s ^ ε + s ^ (-ε)) := by
    have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hε.le hy) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    have h' : y ^ n ≤ Real.exp (ε * y) * n.factorial * ε⁻¹ ^ n := by
      have : ε ^ n * ε⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
      nlinarith [pow_nonneg hy n, pow_nonneg (inv_nonneg.2 hε.le) n]
    calc y ^ n ≤ Real.exp (ε * y) * n.factorial * ε⁻¹ ^ n := h'
      _ ≤ (s ^ ε + s ^ (-ε)) * n.factorial * ε⁻¹ ^ n := by gcongr
      _ = _ := by ring
  have hyk : y ^ k ≤ 1 + y ^ n := by
    rcases le_total y 1 with h | h
    · have := Real.rpow_le_one hy h hk
      linarith [pow_nonneg hy n]
    · have : y ^ k ≤ y ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil k)
      rw [Real.rpow_natCast] at this; linarith
  calc y ^ k ≤ 1 + y ^ n := hyk
    _ ≤ 1 * (s ^ ε + s ^ (-ε)) + n.factorial * ε⁻¹ ^ n * (s ^ ε + s ^ (-ε)) := by
        linarith
    _ = _ := by ring

/-- Gamma-type integrability with a power of the logarithm. -/
theorem integrableOn_exp_mul_rpow_mul_abs_log {b c k : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hk : 0 ≤ k) :
    IntegrableOn (fun s => Real.exp (-c * s) * s ^ (b - 1) * |Real.log s| ^ k) (Ioi 0) := by
  obtain ⟨C, -, hlog⟩ := abs_log_rpow_le hk (half_pos hb)
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b + b / 2 - 1) (p := 1)
    (by linarith) one_pos hc
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b - b / 2 - 1) (p := 1)
    (by linarith) one_pos hc
  refine Integrable.mono' ((h1.add h2).const_mul C) ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hl : ContinuousOn (fun s : ℝ => |Real.log s|) (Ioi 0) :=
      (Real.continuousOn_log.mono fun s (hs : s ∈ Ioi (0 : ℝ)) =>
        (show s ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hs)).abs
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs))).mul
      (hl.rpow_const fun _ _ => Or.inr hk)
  · simp only [Real.rpow_one, Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    have e1 : s ^ (b + b / 2 - 1) = s ^ (b - 1) * s ^ (b / 2) := by
      rw [← Real.rpow_add hs]; ring_nf
    have e2 : s ^ (b - b / 2 - 1) = s ^ (b - 1) * s ^ (-(b / 2)) := by
      rw [← Real.rpow_add hs]; ring_nf
    rw [e1, e2]
    have := hlog s hs
    calc Real.exp (-c * s) * s ^ (b - 1) * |Real.log s| ^ k
        ≤ Real.exp (-c * s) * s ^ (b - 1) * (C * (s ^ (b / 2) + s ^ (-(b / 2)))) := by gcongr
      _ = _ := by ring

/-- Continuity of the Gamma-type integrand with a logarithmic power on `(0, ∞)`. -/
theorem continuousOn_exp_mul_rpow_mul_log_pow (b : ℝ) (j : ℕ) :
    ContinuousOn (fun s => Real.exp (-s) * s ^ (b - 1) * Real.log s ^ j) (Ioi 0) :=
  ((Real.continuous_exp.comp_continuousOn continuousOn_id.neg).mul
    (continuousOn_id.rpow_const fun _ hs => Or.inl (ne_of_gt hs))).mul
    ((Real.continuousOn_log.mono fun s (hs : s ∈ Ioi (0 : ℝ)) =>
      (show s ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hs)).pow j)

/-- Gamma-type integrability with an integer power of the logarithm. -/
theorem integrableOn_exp_mul_rpow_mul_log_pow {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (fun s => Real.exp (-s) * s ^ (b - 1) * Real.log s ^ j) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_rpow_mul_abs_log (k := j) hb one_pos
    (Nat.cast_nonneg j)) ((continuousOn_exp_mul_rpow_mul_log_pow b j).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.rpow_natCast, neg_one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hs.le _)]

/-- Differentiation under the integral sign in the Gamma integral. -/
theorem hasDerivAt_integral_log_pow {a : ℝ} (ha : 0 < a) (j : ℕ) :
    HasDerivAt (fun b => ∫ s in Ioi 0, Real.exp (-s) * s ^ (b - 1) * Real.log s ^ j)
      (∫ s in Ioi 0, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ (j + 1)) a := by
  have hball : Metric.ball a (a / 2) ∈ 𝓝 a := Metric.ball_mem_nhds a (half_pos ha)
  have hpos : ∀ b ∈ Metric.ball a (a / 2), 0 < b := fun b hb => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb; linarith
  set bound : ℝ → ℝ := fun s =>
    Real.exp (-1 * s) * s ^ (a / 2 - 1) * |Real.log s| ^ ((j + 1 : ℕ) : ℝ) +
      Real.exp (-1 * s) * s ^ (3 * a / 2 - 1) * |Real.log s| ^ ((j + 1 : ℕ) : ℝ)
  have hbound : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_mul_rpow_mul_abs_log (half_pos ha) one_pos (Nat.cast_nonneg _)).add
      (integrableOn_exp_mul_rpow_mul_abs_log (by linarith) one_pos (Nat.cast_nonneg _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun b s => Real.exp (-s) * s ^ (b - 1) * Real.log s ^ j)
    (F' := fun b s => Real.exp (-s) * s ^ (b - 1) * Real.log s ^ (j + 1)) (bound := bound)
    hball ?_ (integrableOn_exp_mul_rpow_mul_log_pow ha j) ?_ ?_ hbound ?_).2
  · filter_upwards [hball] with b hb
    exact (integrableOn_exp_mul_rpow_mul_log_pow (hpos b hb) j).aestronglyMeasurable
  · exact (integrableOn_exp_mul_rpow_mul_log_pow ha (j + 1)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s (hs : 0 < s) b hb => ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    simp only [bound, neg_one_mul, Real.rpow_natCast]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    have hsb : s ^ (b - 1) ≤ s ^ (a / 2 - 1) + s ^ (3 * a / 2 - 1) := by
      rcases le_total s 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge hs h (show a / 2 - 1 ≤ b - 1 by linarith)
        linarith [Real.rpow_nonneg hs.le (3 * a / 2 - 1)]
      · have := Real.rpow_le_rpow_of_exponent_le h (show b - 1 ≤ 3 * a / 2 - 1 by linarith)
        linarith [Real.rpow_nonneg hs.le (a / 2 - 1)]
    calc Real.exp (-s) * s ^ (b - 1) * |Real.log s| ^ (j + 1)
        ≤ Real.exp (-s) * (s ^ (a / 2 - 1) + s ^ (3 * a / 2 - 1)) * |Real.log s| ^ (j + 1) := by
          gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s (hs : 0 < s) b _ => ?_)
    have h : HasDerivAt (fun x : ℝ => s ^ (x - 1)) (Real.log s * 1 * s ^ (b - 1)) b :=
      ((hasDerivAt_id b).sub_const 1).const_rpow hs
    have h2 := (h.const_mul (Real.exp (-s))).mul_const (Real.log s ^ j)
    convert h2 using 1
    ring

/-- The derivatives of the Gamma function are the logarithmic moments of `e^{-s} s^{a-1}`. -/
theorem iteratedDeriv_Gamma_eq_integral (j : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv j Real.Gamma a =
      ∫ s in Ioi 0, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j := by
  induction j generalizing a with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact Real.Gamma_eq_integral ha
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j Real.Gamma =ᶠ[𝓝 a]
        fun b => ∫ s in Ioi 0, Real.exp (-s) * s ^ (b - 1) * Real.log s ^ j := by
      filter_upwards [lt_mem_nhds ha] with b hb using ih hb
    rw [heq.deriv_eq, (hasDerivAt_integral_log_pow ha j).deriv]

/-- The generalized binomial expansion with a uniform remainder on `|u| ≤ 1/2`. -/
theorem exists_abs_one_add_rpow_sub_sum_le (β : ℝ) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(1 + u) ^ β - ∑ j ∈ Finset.range N, Ring.choose β j * u ^ j| ≤ C * |u| ^ N := by
  obtain ⟨a, ha, C, hC, h⟩ :=
    Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := β).uniform_geometric_approx'
      (r' := 3 / 4) (by rw [ENNReal.coe_lt_one_iff]; norm_num)
  refine ⟨C * (4 / 3) ^ N, by positivity, fun u hu => ?_⟩
  have e : ((3 / 4 : NNReal) : ℝ) = 3 / 4 := by norm_num
  have hmem : u ∈ Metric.ball (0 : ℝ) (3 / 4 : NNReal) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, e]; linarith
  have h1 := h u hmem N
  have hps : (binomialSeries ℝ β).partialSum N u =
      ∑ j ∈ Finset.range N, Ring.choose β j * u ^ j := by
    simp only [FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
      List.prod_replicate, smul_eq_mul]
  rw [hps, zero_add, Real.norm_eq_abs, Real.norm_eq_abs, e] at h1
  refine h1.trans ?_
  have hu0 := abs_nonneg u
  have hle : a * (|u| / (3 / 4)) ≤ |u| / (3 / 4) := by
    have : 0 ≤ |u| / (3 / 4) := by positivity
    nlinarith [ha.1, ha.2]
  calc C * (a * (|u| / (3 / 4))) ^ N ≤ C * (|u| / (3 / 4)) ^ N := by
        gcongr
        exact mul_nonneg ha.1.le (by positivity)
    _ = C * (4 / 3) ^ N * |u| ^ N := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow]; norm_num; ring

/-- The substitution `v = s / x` in the fractional logarithmic moment. -/
theorem moment_eq_integral (a β : ℝ) {x : ℝ} (hx : 0 < x) :
    moment a β x = x ^ (-a) * ∫ s in (0 : ℝ)..x,
      Real.exp (-s) * s ^ (a - 1) * (Real.log x - Real.log s) ^ β := by
  have h := intervalIntegral.integral_comp_div
    (fun v => Real.exp (-x * v) * v ^ (a - 1) * (Real.log (1 / v)) ^ β) hx.ne' (a := 0) (b := x)
  rw [zero_div, div_self hx.ne', smul_eq_mul] at h
  have h' : ∫ v in (0 : ℝ)..1, Real.exp (-x * v) * v ^ (a - 1) * Real.log (1 / v) ^ β =
      x⁻¹ * ∫ s in (0 : ℝ)..x, Real.exp (-x * (s / x)) * (s / x) ^ (a - 1) *
        Real.log (1 / (s / x)) ^ β := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  rw [moment_def, h']
  have hcongr : ∫ s in (0 : ℝ)..x, Real.exp (-x * (s / x)) * (s / x) ^ (a - 1) *
      Real.log (1 / (s / x)) ^ β = ∫ s in (0 : ℝ)..x, x ^ (1 - a) *
      (Real.exp (-s) * s ^ (a - 1) * (Real.log x - Real.log s) ^ β) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le hx.le] at hs
    have hs0 : 0 < s := hs.1
    rw [Real.div_rpow hs0.le hx.le, one_div_div, Real.log_div hx.ne' hs0.ne',
      show -x * (s / x) = -s by field_simp]
    have e : x ^ (a - 1) * x ^ (1 - a) = 1 := by rw [← Real.rpow_add hx]; simp
    field_simp
    rw [mul_right_comm, e, one_mul]
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp

/-- Far from the centre, `|y|^β` is absorbed by `L^(β - N) (|y|^N + |y|^β)` when `L ≤ 2|y|`. -/
theorem rpow_le_of_le_two_mul {β L y : ℝ} (hβ : 0 < β) (N : ℕ) (hL : 1 ≤ L) (hy : L ≤ 2 * y) :
    y ^ β ≤ 2 ^ N * L ^ (β - N) * (y ^ N + y ^ β) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hy0 : 0 < y := by linarith
  have hyN := pow_nonneg hy0.le N
  have hyβ := Real.rpow_nonneg hy0.le β
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  rcases le_or_gt β N with h | h
  · have h1 : 1 ≤ (2 * y / L) ^ ((N : ℝ) - β) :=
      Real.one_le_rpow (by rw [le_div_iff₀ hL0]; linarith) (by linarith)
    have e : y ^ β * (2 * y / L) ^ ((N : ℝ) - β) = 2 ^ ((N : ℝ) - β) * L ^ (β - N) * y ^ N := by
      rw [Real.div_rpow (by positivity) hL0.le, Real.mul_rpow (by norm_num) hy0.le,
        show β - (N : ℝ) = -((N : ℝ) - β) by ring, Real.rpow_neg hL0.le]
      have : y ^ β * y ^ ((N : ℝ) - β) = y ^ N := by
        rw [← Real.rpow_add hy0, add_sub_cancel, Real.rpow_natCast]
      field_simp
      exact this
    have h22 : (2 : ℝ) ^ ((N : ℝ) - β) ≤ 2 ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc y ^ β ≤ y ^ β * (2 * y / L) ^ ((N : ℝ) - β) := le_mul_of_one_le_right hyβ h1
      _ = 2 ^ ((N : ℝ) - β) * L ^ (β - N) * y ^ N := e
      _ ≤ 2 ^ N * L ^ (β - N) * y ^ N := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have h1 : 1 ≤ L ^ (β - N) := Real.one_le_rpow hL (by linarith)
    calc y ^ β ≤ 1 * 1 * (y ^ N + y ^ β) := by linarith
      _ ≤ _ := by gcongr

/-- A term of the truncated binomial sum is bounded by `L^(β - N) |y|^N` when `L ≤ 2|y|`. -/
theorem abs_choose_mul_le {β L y : ℝ} {N j : ℕ} (hjN : j ≤ N) (hL0 : 0 < L)
    (hy2 : L ≤ 2 * |y|) :
    |Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j| ≤
      |Ring.choose β j| * (2 ^ N * L ^ (β - N) * |y| ^ N) := by
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e1 : L ^ (β - j) = L ^ (β - N) * L ^ (N - j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0, Nat.cast_sub hjN]; ring_nf
  have e2 : |y| ^ N = |y| ^ (N - j) * |y| ^ j := by rw [← pow_add, Nat.sub_add_cancel hjN]
  have h3 : L ^ (N - j) ≤ 2 ^ N * |y| ^ (N - j) := by
    calc L ^ (N - j) ≤ (2 * |y|) ^ (N - j) := pow_le_pow_left₀ hL0.le hy2 _
      _ = 2 ^ (N - j) * |y| ^ (N - j) := mul_pow _ _ _
      _ ≤ 2 ^ N * |y| ^ (N - j) := by
          gcongr
          · norm_num
          · exact Nat.sub_le N j
  rw [e1, e2]
  have := pow_nonneg (abs_nonneg y) j
  calc L ^ (β - N) * L ^ (N - j) * |y| ^ j ≤ L ^ (β - N) * (2 ^ N * |y| ^ (N - j)) *
        |y| ^ j := by gcongr
    _ = _ := by ring

/-- The pointwise remainder of the binomial expansion of `(L - y)^β` in powers of `y / L`,
uniform in `L ≥ 1` and `y ≤ L`. -/
theorem exists_abs_rpow_sub_sum_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ L y : ℝ, 1 ≤ L → y ≤ L →
      |(L - y) ^ β - ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j| ≤
        C * L ^ (β - N) * (|y| ^ N + |y| ^ β) := by
  obtain ⟨C₁, hC₁, hbin⟩ := exists_abs_one_add_rpow_sub_sum_le β N
  set S := ∑ j ∈ Finset.range N, |Ring.choose β j|
  refine ⟨C₁ + 3 ^ β * 2 ^ N + 2 ^ N * S, by positivity, fun L y hL hyL => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hyβ := Real.rpow_nonneg (abs_nonneg y) β
  rcases le_or_gt |y| (L / 2) with h | h
  · set u := -y / L with hu_def
    have hu : |u| ≤ 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos hL0, div_le_iff₀ hL0]; linarith
    have hLy : L - y = L * (1 + u) := by rw [hu_def]; field_simp; ring
    have h1u : 0 ≤ 1 + u := by linarith [neg_abs_le u]
    have hsum : ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j =
        L ^ β * ∑ j ∈ Finset.range N, Ring.choose β j * u ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_sub hL0, Real.rpow_natCast]
      rw [hu_def, div_pow, neg_pow]
      ring
    rw [hLy, Real.mul_rpow hL0.le h1u, hsum, ← mul_sub, abs_mul, abs_of_nonneg
      (Real.rpow_nonneg hL0.le _)]
    have hb := hbin u hu
    have hu' : |u| ^ N = |y| ^ N / L ^ N := by
      rw [hu_def, abs_div, abs_neg, abs_of_pos hL0, div_pow]
    have e : L ^ β * (C₁ * (|y| ^ N / L ^ N)) = C₁ * L ^ (β - N) * |y| ^ N := by
      rw [Real.rpow_sub hL0, Real.rpow_natCast]; field_simp
    calc L ^ β * |(1 + u) ^ β - ∑ j ∈ Finset.range N, Ring.choose β j * u ^ j|
        ≤ L ^ β * (C₁ * |u| ^ N) := by gcongr
      _ = C₁ * L ^ (β - N) * |y| ^ N := by rw [hu', e]
      _ ≤ C₁ * L ^ (β - N) * (|y| ^ N + |y| ^ β) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ (3 ^ β * 2 ^ N + 2 ^ N * S) * (L ^ (β - N) * (|y| ^ N + |y| ^ β)) := by
          positivity
        nlinarith
  · have hy2 : L ≤ 2 * |y| := by linarith
    have hfar := rpow_le_of_le_two_mul hβ N hL hy2
    have ht1 : |(L - y) ^ β| ≤ 3 ^ β * |y| ^ β := by
      have h0 : 0 ≤ L - y := by linarith
      rw [abs_of_nonneg (Real.rpow_nonneg h0 _), ← Real.mul_rpow (by norm_num) (abs_nonneg _)]
      exact Real.rpow_le_rpow h0 (by linarith [neg_abs_le y]) hβ.le
    have ht2 : ∀ j ∈ Finset.range N, |Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j| ≤
        |Ring.choose β j| * (2 ^ N * L ^ (β - N) * |y| ^ N) :=
      fun j hj => abs_choose_mul_le (Finset.mem_range.1 hj).le hL0 hy2
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ht2)
    rw [← Finset.sum_mul] at hsum
    calc _ ≤ |(L - y) ^ β| + |∑ j ∈ Finset.range N,
          Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j| := abs_sub _ _
      _ ≤ 3 ^ β * (2 ^ N * L ^ (β - N) * (|y| ^ N + |y| ^ β)) +
          S * (2 ^ N * L ^ (β - N) * (|y| ^ N + |y| ^ β)) := by
          gcongr
          · exact ht1.trans (by gcongr)
          · refine hsum.trans ?_
            gcongr
            linarith
      _ ≤ _ := by
        have : 0 ≤ C₁ * (L ^ (β - N) * (|y| ^ N + |y| ^ β)) := by positivity
        nlinarith

/-- The tail of a logarithmic Gamma moment beyond `x` is exponentially small. -/
theorem abs_setIntegral_Ioi_log_pow_le {a : ℝ} (ha : 0 < a) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    |∫ s in Ioi x, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j| ≤
      Real.exp (-(x / 2)) * ∫ s in Ioi 0, Real.exp (-(1 / 2) * s) * s ^ (a - 1) *
        |Real.log s| ^ (j : ℝ) := by
  have hint := integrableOn_exp_mul_rpow_mul_abs_log (k := j) ha (one_half_pos) (Nat.cast_nonneg j)
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx.le
  set k : ℝ → ℝ := fun s => Real.exp (-(x / 2)) *
    (Real.exp (-(1 / 2) * s) * s ^ (a - 1) * |Real.log s| ^ (j : ℝ)) with hk
  have hkint : IntegrableOn k (Ioi 0) := hint.const_mul _
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  calc ‖∫ s in Ioi x, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j‖
      ≤ ∫ s in Ioi x, ‖Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi x, k s := by
      refine setIntegral_mono_on
        (IntegrableOn.mono_set (integrableOn_exp_mul_rpow_mul_log_pow ha j) hsub).norm
        (hkint.mono_set hsub) measurableSet_Ioi fun s (hs : x < s) => ?_
      have hs0 : 0 < s := hx.trans hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hs0.le _), hk]
      simp only [Real.rpow_natCast]
      have he : Real.exp (-s) ≤ Real.exp (-(x / 2)) * Real.exp (-(1 / 2) * s) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h0 : 0 ≤ s ^ (a - 1) * |Real.log s| ^ j := by positivity
      calc Real.exp (-s) * s ^ (a - 1) * |Real.log s| ^ j
          = Real.exp (-s) * (s ^ (a - 1) * |Real.log s| ^ j) := by ring
        _ ≤ Real.exp (-(x / 2)) * Real.exp (-(1 / 2) * s) * (s ^ (a - 1) * |Real.log s| ^ j) :=
            mul_le_mul_of_nonneg_right he h0
        _ = _ := by ring
    _ ≤ ∫ s in Ioi 0, k s :=
      setIntegral_mono_set hkint ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s (hs : 0 < s) => by simp only [hk]; positivity))
        (Eventually.of_forall hsub)

/-- The fractional logarithmic integrand minus its truncated expansion, integrated over
`(0, x]`, is `O(L^(β - N))`, `L = log x`. -/
theorem integrableOn_Ioc_and_abs_integral_sub_le {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {N : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (hE : ∀ L y : ℝ, 1 ≤ L → y ≤ L →
      |(L - y) ^ β - ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) * y ^ j| ≤
        C * L ^ (β - N) * (|y| ^ N + |y| ^ β)) {x : ℝ} (hL : 1 ≤ Real.log x) :
    IntegrableOn (fun s => Real.exp (-s) * s ^ (a - 1) * (Real.log x - Real.log s) ^ β)
        (Ioc 0 x) ∧
      |∫ s in Ioc 0 x, (Real.exp (-s) * s ^ (a - 1) * (Real.log x - Real.log s) ^ β -
        ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * Real.log x ^ (β - j) *
          (Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j))| ≤
        C * Real.log x ^ (β - N) *
          ((∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ (N : ℝ)) +
            ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ β) := by
  set L := Real.log x
  have hsub : Ioc 0 x ⊆ Ioi 0 := Ioc_subset_Ioi_self
  set F : ℝ → ℝ := fun s => Real.exp (-s) * s ^ (a - 1) * (L - Real.log s) ^ β with hF
  set G : ℝ → ℝ := fun s => ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) *
    (Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j) with hG
  set M : ℝ → ℝ := fun s => C * L ^ (β - N) *
    (Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ (N : ℝ) +
      Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ β) with hM
  have hMint : IntegrableOn M (Ioi 0) :=
    ((integrableOn_exp_mul_rpow_mul_abs_log ha one_pos (Nat.cast_nonneg N)).add
      (integrableOn_exp_mul_rpow_mul_abs_log ha one_pos hβ.le)).const_mul _
  have hGint : IntegrableOn G (Ioi 0) := integrable_finsetSum _ fun j _ =>
    (integrableOn_exp_mul_rpow_mul_log_pow ha j).const_mul _
  have hFcont : ContinuousOn F (Ioi 0) := by
    have hl : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono
      fun s (hs : s ∈ Ioi (0 : ℝ)) => (show s ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hs)
    exact ((Real.continuous_exp.comp_continuousOn continuousOn_id.neg).mul
      (continuousOn_id.rpow_const fun _ hs => Or.inl (ne_of_gt hs))).mul
      ((continuousOn_const.sub hl).rpow_const fun _ _ => Or.inr hβ.le)
  have hpt : ∀ s ∈ Ioc 0 x, ‖F s - G s‖ ≤ M s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hyL : Real.log s ≤ L := Real.log_le_log hs0 hs.2
    have e : F s - G s = Real.exp (-s) * s ^ (a - 1) * ((L - Real.log s) ^ β -
        ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) * Real.log s ^ j) := by
      simp only [hF, hG, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _), hM]
    simp only [neg_one_mul, Real.rpow_natCast]
    have h0 : 0 ≤ Real.exp (-s) * s ^ (a - 1) := by positivity
    calc Real.exp (-s) * s ^ (a - 1) * |(L - Real.log s) ^ β -
          ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * L ^ (β - j) * Real.log s ^ j|
        ≤ Real.exp (-s) * s ^ (a - 1) * (C * L ^ (β - N) *
          (|Real.log s| ^ N + |Real.log s| ^ β)) :=
          mul_le_mul_of_nonneg_left (hE L _ hL hyL) h0
      _ = _ := by ring
  have hFGint : IntegrableOn (fun s => F s - G s) (Ioc 0 x) :=
    Integrable.mono' (hMint.mono_set hsub)
      (((hFcont.mono hsub).aestronglyMeasurable measurableSet_Ioc).sub
        (hGint.mono_set hsub).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
  have hFint : IntegrableOn F (Ioc 0 x) := by
    refine (hFGint.add (hGint.mono_set hsub)).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  refine ⟨hFint, ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∫ s in Ioc 0 x, (F s - G s)‖ ≤ ∫ s in Ioc 0 x, M s :=
        norm_integral_le_of_norm_le (hMint.mono_set hsub)
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
    _ ≤ ∫ s in Ioi 0, M s := by
        refine setIntegral_mono_set hMint ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun s (hs : 0 < s) => ?_)) (Eventually.of_forall hsub)
        simp only [hM]; positivity
    _ = _ := by
        rw [hM, integral_const_mul, integral_add
          (integrableOn_exp_mul_rpow_mul_abs_log ha one_pos (Nat.cast_nonneg N))
          (integrableOn_exp_mul_rpow_mul_abs_log ha one_pos hβ.le)]

/-- The rescaled moment minus its truncated inverse-log expansion is `O(L^(β - N))`,
`L = log x`, uniformly for `x > 0`, `log x ≥ 1` and `x^N e^{-x/2} ≤ 1`. -/
theorem exists_abs_integral_sub_sum_le {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (N : ℕ) :
    ∃ K, ∀ x : ℝ, 0 < x → 1 ≤ Real.log x → x ^ N * Real.exp (-(x / 2)) ≤ 1 →
      |(∫ s in (0 : ℝ)..x, Real.exp (-s) * s ^ (a - 1) * (Real.log x - Real.log s) ^ β) -
        ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * Real.log x ^ (β - j) *
          ∫ s in Ioi 0, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j| ≤
        K * Real.log x ^ (β - N) := by
  obtain ⟨C, hC, hE⟩ := exists_abs_rpow_sub_sum_le hβ N
  set A := (∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ (N : ℝ)) +
    ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (a - 1) * |Real.log s| ^ β
  set T : ℕ → ℝ := fun j => ∫ s in Ioi 0, Real.exp (-(1 / 2) * s) * s ^ (a - 1) *
    |Real.log s| ^ (j : ℝ)
  set g : ℕ → ℝ → ℝ := fun j s => Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j
  set c : ℕ → ℝ := fun j => Ring.choose β j * (-1) ^ j
  refine ⟨C * A + ∑ j ∈ Finset.range N, |c j| * T j, fun x hx0 hL hxN => ?_⟩
  set L := Real.log x
  have hL0 : 0 < L := one_pos.trans_le hL
  obtain ⟨hFint, hnear⟩ := integrableOn_Ioc_and_abs_integral_sub_le (a := a) ha hβ hC hE hL
  have hgint : ∀ j, IntegrableOn (g j) (Ioi 0) := fun j =>
    integrableOn_exp_mul_rpow_mul_log_pow ha j
  have hsplit : ∀ j, ∫ s in Ioi 0, g j s = (∫ s in Ioc 0 x, g j s) + ∫ s in Ioi x, g j s := by
    intro j
    rw [← MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hgint j).mono_set Ioc_subset_Ioi_self) ((hgint j).mono_set (Ioi_subset_Ioi hx0.le)),
      Ioc_union_Ioi_eq_Ioi hx0.le]
  have hGint : ∀ j ∈ Finset.range N,
      IntegrableOn (fun s => c j * L ^ (β - j) * g j s) (Ioc 0 x) := fun j _ =>
    ((hgint j).mono_set Ioc_subset_Ioi_self).const_mul _
  have hdiff : (∫ s in (0 : ℝ)..x, Real.exp (-s) * s ^ (a - 1) * (L - Real.log s) ^ β) -
      ∑ j ∈ Finset.range N, c j * L ^ (β - j) * ∫ s in Ioi 0, g j s =
      (∫ s in Ioc 0 x, (Real.exp (-s) * s ^ (a - 1) * (L - Real.log s) ^ β -
        ∑ j ∈ Finset.range N, c j * L ^ (β - j) * g j s)) -
      ∑ j ∈ Finset.range N, c j * L ^ (β - j) * ∫ s in Ioi x, g j s := by
    rw [intervalIntegral.integral_of_le hx0.le, integral_sub hFint
      (integrable_finsetSum _ hGint), integral_finsetSum _ hGint]
    simp only [hsplit, integral_const_mul, mul_add, Finset.sum_add_distrib]
    ring
  have htail : ∀ j ∈ Finset.range N,
      |c j * L ^ (β - j) * ∫ s in Ioi x, g j s| ≤ |c j| * T j * L ^ (β - N) := by
    intro j _
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL0 _)]
    have ht := abs_setIntegral_Ioi_log_pow_le ha j hx0
    have hLx : L ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hpow : L ^ (β - j) * Real.exp (-(x / 2)) ≤ L ^ (β - N) := by
      have e : L ^ (β - j) = L ^ (β - N) * L ^ ((N : ℝ) - j) := by
        rw [← Real.rpow_add hL0]; ring_nf
      have h1 : L ^ ((N : ℝ) - j) ≤ x ^ N := by
        calc L ^ ((N : ℝ) - j) ≤ L ^ (N : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
          _ = L ^ N := Real.rpow_natCast _ _
          _ ≤ x ^ N := pow_le_pow_left₀ hL0.le hLx N
      rw [e, mul_assoc]
      calc L ^ (β - N) * (L ^ ((N : ℝ) - j) * Real.exp (-(x / 2)))
          ≤ L ^ (β - N) * (x ^ N * Real.exp (-(x / 2))) := by gcongr
        _ ≤ L ^ (β - N) * 1 := by gcongr
        _ = _ := mul_one _
    have hT : 0 ≤ T j := setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by positivity
    calc |c j| * L ^ (β - j) * |∫ s in Ioi x, g j s|
        ≤ |c j| * L ^ (β - j) * (Real.exp (-(x / 2)) * T j) := by gcongr
      _ = |c j| * T j * (L ^ (β - j) * Real.exp (-(x / 2))) := by ring
      _ ≤ |c j| * T j * L ^ (β - N) := by gcongr
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum htail)
  rw [← Finset.sum_mul] at hsum
  change |(∫ s in (0 : ℝ)..x, Real.exp (-s) * s ^ (a - 1) * (L - Real.log s) ^ β) -
      ∑ j ∈ Finset.range N, c j * L ^ (β - j) * ∫ s in Ioi 0, g j s| ≤ _
  rw [hdiff]
  calc _ ≤ |∫ s in Ioc 0 x, (Real.exp (-s) * s ^ (a - 1) * (L - Real.log s) ^ β -
          ∑ j ∈ Finset.range N, c j * L ^ (β - j) * g j s)| +
        |∑ j ∈ Finset.range N, c j * L ^ (β - j) * ∫ s in Ioi x, g j s| := abs_sub _ _
    _ ≤ C * L ^ (β - N) * A + (∑ j ∈ Finset.range N, |c j| * T j) * L ^ (β - N) :=
        add_le_add hnear hsum
    _ = _ := by ring

/-- The all-orders expansion of a fractional logarithmic moment in inverse
logarithms. Olver, Chapter 9, Theorem 1.2, p. 324. The coefficient uses the
canonical generalized binomial polynomial `Ring.choose`. -/
theorem isBigO_moment_sub_sum {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (N : ℕ) :
    (fun x : ℝ => moment a β x - x ^ (-a) * (Real.log x) ^ β *
      ∑ j ∈ Finset.range N,
        Ring.choose β j * (-1 : ℝ) ^ j * iteratedDeriv j Real.Gamma a /
          (Real.log x) ^ j) =O[atTop]
      (fun x : ℝ => x ^ (-a) * (Real.log x) ^ (β - N)) := by
  obtain ⟨K, hK⟩ := exists_abs_integral_sub_sum_le ha hβ N
  have hexp : ∀ᶠ x : ℝ in atTop, x ^ N * Real.exp (-(x / 2)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (1 / 2) one_half_pos).eventually
      (ge_mem_nhds one_pos)
    filter_upwards [h] with x hx
    rwa [Real.rpow_natCast, show -(1 / 2) * x = -(x / 2) by ring] at hx
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  refine IsBigO.of_bound K ?_
  filter_upwards [hexp, hlog, eventually_gt_atTop 0] with x hxN hL hx0
  have hL0 : 0 < Real.log x := one_pos.trans_le hL
  have hsum : Real.log x ^ β * ∑ j ∈ Finset.range N,
      Ring.choose β j * (-1 : ℝ) ^ j * iteratedDeriv j Real.Gamma a / Real.log x ^ j =
      ∑ j ∈ Finset.range N, Ring.choose β j * (-1) ^ j * Real.log x ^ (β - j) *
        ∫ s in Ioi 0, Real.exp (-s) * s ^ (a - 1) * Real.log s ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_Gamma_eq_integral j ha, Real.rpow_sub hL0, Real.rpow_natCast]
    field_simp
  rw [moment_eq_integral a β hx0, mul_assoc, hsum, ← mul_sub, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)]
  calc _ ≤ x ^ (-a) * (K * Real.log x ^ (β - N)) := by gcongr; exact hK x hx0 hL hxN
    _ = _ := by ring

end Real.FractionalLogWatson
