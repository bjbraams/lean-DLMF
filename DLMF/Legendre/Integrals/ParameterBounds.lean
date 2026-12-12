/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Integrals.FerrersGreen
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.Singularities
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Complex.Liouville
import DLMF.Legendre.HypergeometricRecurrences

/-!
# Parameter-uniform bounds for Ferrers functions

Bounds `𝖯_λ, 𝖰_λ = O((1-x²)^{-1/4})` on `(-1, 1)` that are uniform for `λ` near `ν`, from the
zero-balanced expansion DLMF 15.8.10 at `m = 0` with Cauchy's estimate in the third parameter,
the resulting dominated-convergence lemmas, and the off-diagonal integral DLMF 14.17.10. Helper
names live in the namespace `UniformBound`.

## Main results

* `UniformBound.bound_zeroBalanced`, `UniformBound.exists_bound_ferrersP`,
  `UniformBound.exists_bound_ferrersQ`:
  parameter-uniform bounds.
* `UniformBound.tendsto_PP`, `UniformBound.tendsto_sq`, `UniformBound.tendsto_integral`: dominated
  convergence on `(-1, 1)`.
* `integral_ferrersP_mul_ferrersP`: DLMF 14.17.10.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

/-! ### Parameter-uniform bounds and diagonal integrals

The zero-balanced expansion `BoundaryAsymptotics.zeroBalanced_eq` (DLMF 15.8.10 at `m = 0`) holds
with a remainder `BoundaryAsymptotics.zeroBalancedAnalytic` that is bounded uniformly in the
parameters (Cauchy's estimate in the third parameter,
`UniformBound.exists_bound_zeroBalancedAnalytic`). This gives
`𝖯_λ, 𝖰_λ = O((1-x²)^{-1/4})` on `(-1,1)` uniformly for `λ` near `ν`, and dominated convergence
turns the off-diagonal integrals 14.17.10, 12, 14 into the diagonal ones 14.17.11, 13, 15. Helper
names live in the namespace `UniformBound`. -/

/-- Uniform bound for `𝐅(a,b;c;w)` on `‖a‖, ‖b‖, ‖c‖ ≤ R`, `‖w‖ ≤ 1/2`. -/
theorem UniformBound.exists_bound_regularizedGaussHGFun (R : ℝ) : ∃ M : ℝ, ∀ a b c w : ℂ, ‖a‖ ≤ R →
    ‖b‖ ≤ R → ‖c‖ ≤ R →
    ‖w‖ ≤ 1/2 → ‖regularizedGaussHGFun a b c w‖ ≤ M := by
  set S : Set (ℂ × ℂ × ℂ × ℂ) := Metric.closedBall 0 R ×ˢ (Metric.closedBall 0 R ×ˢ
    (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 (1/2)))
  have hS : IsCompact S := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hsub : S ⊆ {q : ℂ × ℂ × ℂ × ℂ | q.2.2.2 ∈ cutPlane} := by
    rintro ⟨a, b, c, w⟩ ⟨-, -, -, hw⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    show 1 - w ∈ slitPlane
    refine Or.inl ?_
    have := Complex.re_le_norm w
    simp only [sub_re, one_re]; linarith
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (differentiableOn_regularizedGaussHypergeometric_joint.continuousOn.mono hsub)
  refine ⟨M, fun a b c w ha hb hc hw => ?_⟩
  have hq : ((a, b, c, w) : ℂ × ℂ × ℂ × ℂ) ∈ S := by
    simp only [S, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨ha, hb, hc, hw⟩
  have := hM _ hq
  rwa [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _
      (by linarith)] at this

/-- A continuous function is bounded on `‖a‖, ‖b‖ ≤ R`. -/
theorem UniformBound.bound_pair {f : ℂ × ℂ → ℂ} (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖f (a, b)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0:ℂ) R).prod (isCompact_closedBall (0:ℂ) R)
    ).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun a b ha hb => hM _ (by
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right]; exact ⟨ha, hb⟩)⟩

/-- Uniform bound for the analytic part `H(a,b;w)` of DLMF 15.8.10 on `‖a‖, ‖b‖ ≤ R`,
`‖w‖ ≤ 1/2`, from Cauchy's estimate in the third parameter. -/
theorem UniformBound.exists_bound_zeroBalancedAnalytic (R : ℝ) : ∃ M : ℝ, ∀ a b w : ℂ, ‖a‖ ≤ R →
    ‖b‖ ≤ R →
    ‖w‖ ≤ 1/2 → ‖BoundaryAsymptotics.zeroBalancedAnalytic a b w‖ ≤ M := by
  obtain ⟨MF, hMF⟩ := UniformBound.exists_bound_regularizedGaussHGFun (R+2)
  have cK : Continuous fun p : ℂ × ℂ => BoundaryAsymptotics.zeroBalancedConst p.1 p.2 := by
    unfold BoundaryAsymptotics.zeroBalancedConst
    exact (continuous_recip_Gamma.comp continuous_fst).mul
        (continuous_recip_Gamma.comp continuous_snd)
  have cK' : Continuous fun p : ℂ × ℂ => BoundaryAsymptotics.zeroBalancedConstDeriv p.1 p.2 := by
    unfold BoundaryAsymptotics.zeroBalancedConstDeriv
    have h1 := DLMF.Gamma.continuous_recipGammaDeriv 1
    exact ((h1.comp continuous_snd).mul (continuous_recip_Gamma.comp continuous_fst)).add
      ((continuous_recip_Gamma.comp continuous_snd).mul (h1.comp continuous_fst))
  obtain ⟨MK, hMK⟩ := UniformBound.bound_pair cK R
  obtain ⟨MK', hMK'⟩ := UniformBound.bound_pair cK' R
  refine ⟨MK * MF + MK' * MF + MK * MF, fun a b w ha hb hw => ?_⟩
  have hw1 : ‖w‖ < 1 := by linarith
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) ha
  have hMF0 : 0 ≤ MF := le_trans (norm_nonneg _) (hMF 0 0 0 0 (by simp; linarith)
    (by simp; linarith) (by simp; linarith) (by simp))
  have hK := hMK a b ha hb
  have hK' := hMK' a b ha hb
  -- first derivative
  have hd1 : ‖deriv (fun c => regularizedGaussHGFun a b (a+b-c+1) w) (a+b)‖ ≤ MF := by
    have hdiff : Differentiable ℂ (fun c => regularizedGaussHGFun a b (a+b-c+1) w) :=
      differentiable_regularizedGaussHypergeometricFun_of_differentiable (differentiable_const _)
        (differentiable_const _) ((differentiable_const _).sub differentiable_id |>.add_const 1) hw1
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := a+b) (R := 1) one_pos
      hdiff.diffContOnCl (C := MF) fun c hc => by
        rw [mem_sphere_iff_norm] at hc
        refine hMF _ _ _ _ (by linarith) (by linarith) ?_ hw
        calc ‖a+b-c+1‖ ≤ ‖a+b-c‖ + ‖(1:ℂ)‖ := norm_add_le _ _
          _ = 2 := by rw [← norm_neg, neg_sub, hc]; simp; norm_num
          _ ≤ R+2 := by linarith
    simpa using this
  have hd2 : ‖deriv (fun c => regularizedGaussHGFun (c-a) (c-b) (c-a-b+1) w) (a+b)‖ ≤ MF := by
    have hdiff : Differentiable ℂ (fun c => regularizedGaussHGFun (c-a) (c-b) (c-a-b+1) w) :=
      differentiable_regularizedGaussHypergeometricFun_of_differentiable
          (differentiable_id.sub_const _)
        (differentiable_id.sub_const _)
            ((differentiable_id.sub_const _).sub_const _ |>.add_const 1) hw1
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := a+b) (R := 1) one_pos
      hdiff.diffContOnCl (C := MF) fun c hc => by
        rw [mem_sphere_iff_norm] at hc
        refine hMF _ _ _ _ ?_ ?_ ?_ hw
        · calc ‖c-a‖ = ‖(c-(a+b)) + b‖ := by ring_nf
            _ ≤ ‖c-(a+b)‖ + ‖b‖ := norm_add_le _ _
            _ ≤ R+2 := by linarith
        · calc ‖c-b‖ = ‖(c-(a+b)) + a‖ := by ring_nf
            _ ≤ ‖c-(a+b)‖ + ‖a‖ := norm_add_le _ _
            _ ≤ R+2 := by linarith
        · calc ‖c-a-b+1‖ = ‖(c-(a+b)) + 1‖ := by ring_nf
            _ ≤ ‖c-(a+b)‖ + ‖(1:ℂ)‖ := norm_add_le _ _
            _ ≤ R+2 := by simp; linarith
    simpa using this
  have hF1 : ‖regularizedGaussHGFun a b 1 w‖ ≤ MF :=
    hMF _ _ _ _ (by linarith) (by linarith) (by simp; linarith) hw
  unfold BoundaryAsymptotics.zeroBalancedAnalytic
  calc _ ≤ ‖BoundaryAsymptotics.zeroBalancedConst a b *
         deriv (fun c => regularizedGaussHGFun a b (a+b-c+1) w) (a+b)‖ +
        ‖BoundaryAsymptotics.zeroBalancedConstDeriv a b * regularizedGaussHGFun a b 1 w‖ +
        ‖BoundaryAsymptotics.zeroBalancedConst a b *
            deriv (fun c => regularizedGaussHGFun (c-a) (c-b) (c-a-b+1) w) (a+b)‖ :=
        norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ MK * MF + MK' * MF + MK * MF := by
      rw [norm_mul, norm_mul, norm_mul]
      gcongr <;> first | exact le_trans (norm_nonneg _) hK | exact le_trans (norm_nonneg _) hK'

/-- `𝖯_α(x) = O((1-x²)^{-1/4})` on `(-1,1)` uniformly for `‖α‖ ≤ R`: the parameter-uniform form of
DLMF 15.8.10 at `m = 0` used for diagonal integrals. -/
theorem UniformBound.exists_bound_ferrersP (R : ℝ) : ∃ M : ℝ, ∀ α : ℂ, ‖α‖ ≤ R → ∀ x ∈ Ioo (-1:ℝ) 1,
    ‖ferrersP α 0 x‖ ≤ M * FerrersGreen.weight x := by
  set R1 := |R| + 1
  obtain ⟨MF, hMF⟩ := UniformBound.exists_bound_regularizedGaussHGFun R1
  obtain ⟨MH, hMH⟩ := UniformBound.exists_bound_zeroBalancedAnalytic R1
  have cK : Continuous fun p : ℂ × ℂ => BoundaryAsymptotics.zeroBalancedConst p.1 p.2 := by
    unfold BoundaryAsymptotics.zeroBalancedConst
    exact (continuous_recip_Gamma.comp continuous_fst).mul
        (continuous_recip_Gamma.comp continuous_snd)
  obtain ⟨MK, hMK⟩ := UniformBound.bound_pair cK R1
  set A := max MF 0
  set B := 4 * max MK 0 * max MF 0 + max MH 0
  refine ⟨A + B, fun α hα x hx => ?_⟩
  have hR1 : R ≤ |R| := le_abs_self R
  have ha : ‖α+1‖ ≤ R1 := by
    calc ‖α+1‖ ≤ ‖α‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ R1 := by simp only [norm_one, R1]; linarith
  have hb : ‖-α‖ ≤ R1 := by rw [norm_neg]; simp only [R1]; linarith
  have hone : ‖(1:ℂ)‖ ≤ R1 := by simp only [norm_one, R1]; linarith [abs_nonneg R]
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := by positivity
  have hw1 := FerrersGreen.weight_one_le hx
  have hw0 := FerrersGreen.weight_pos hx
  rw [FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric]
  by_cases hx0 : 0 ≤ x
  · have hn : ‖(1-(x:ℂ))/2‖ ≤ 1/2 := by
      rw [show (1-(x:ℂ))/2 = (((1-x)/2:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
                                                  Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [hx.2]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ (by linarith)]
    calc _ ≤ MF := hMF _ _ _ _ ha hb hone hn
      _ ≤ A := le_max_left _ _
      _ ≤ A + B := by linarith
      _ ≤ (A + B) * FerrersGreen.weight x := le_mul_of_one_le_right (by linarith) hw1
  · push Not at hx0
    set t : ℝ := (1+x)/2 with ht
    have ht0 : 0 < t := by simp only [t]; linarith [hx.1]
    have ht1 : t ≤ 1/2 := by simp only [t]; linarith
    have hz : (1-(x:ℂ))/2 = 1 - (t:ℂ) := by simp only [t]; push_cast; ring
    have hzn : ‖1 - (t:ℂ)‖ < 1 := by
      rw [show (1:ℂ) - t = ((1-t:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      constructor <;> linarith
    have htn : ‖(1:ℂ) - (1 - (t:ℂ))‖ < 1 := by
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; linarith
    rw [hz, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hzn,
      show regularizedGaussHGFun (α+1) (-α) 1 (1 - (t:ℂ)) =
        regularizedGaussHGFun (α+1) (-α) ((α+1) + -α) (1 - (t:ℂ)) by
          rw [show (α+1) + -α = (1:ℂ) by ring],
      BoundaryAsymptotics.zeroBalanced_eq _ _ hzn htn, sub_sub_cancel, ← Complex.ofReal_log ht0.le]
    have htn' : ‖(t:ℂ)‖ ≤ 1/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
    have hF := hMF _ _ _ _ ha hb hone htn'
    have hH := hMH _ _ _ ha hb htn'
    have hK := hMK _ _ ha hb
    have hlog := FerrersGreen.abs_log_le ht0 (by linarith)
    have hp : 1 ≤ t^(-(1/4:ℝ)) := FerrersGreen.rpow_ge_one ht0 (by linarith)
    have hwt : t^(-(1/4:ℝ)) ≤ FerrersGreen.weight x := by
      rw [FerrersGreen.weight_eq hx]
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _)
        (FerrersGreen.rpow_ge_one (by linarith [hx.2]) (by linarith [hx.1]))
    calc ‖-BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) * ((Real.log t : ℝ) : ℂ) *
           regularizedGaussHGFun (α+1) (-α) 1 (t:ℂ) +
          BoundaryAsymptotics.zeroBalancedAnalytic (α+1) (-α) (t:ℂ)‖
        ≤ ‖BoundaryAsymptotics.zeroBalancedConst (α+1) (-α)‖ * |Real.log t| *
            ‖regularizedGaussHGFun (α+1) (-α) 1 (t:ℂ)‖ +
          ‖BoundaryAsymptotics.zeroBalancedAnalytic (α+1) (-α) (t:ℂ)‖ := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ max MK 0 * (4 * t^(-(1/4:ℝ))) * max MF 0 + max MH 0 := by
          gcongr
          · exact le_trans hK (le_max_left _ _)
          · exact le_trans hF (le_max_left _ _)
          · exact le_trans hH (le_max_left _ _)
      _ ≤ B * t^(-(1/4:ℝ)) := by
          simp only [B]
          nlinarith [le_max_right MK 0, le_max_right MF 0, le_max_right MH 0,
            mul_nonneg (le_max_right MK 0) (le_max_right MF 0)]
      _ ≤ (A + B) * FerrersGreen.weight x := by
          have := Real.rpow_nonneg ht0.le (-(1/4:ℝ))
          nlinarith

/-- `λ ↦ 𝖯_λ(x)` is entire for `x > -1`. -/
theorem UniformBound.continuous_degree {x : ℝ} (hx : -1 < x) : Continuous fun α : ℂ =>
    ferrersP α 0 x := by
  simp only [FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric]
  exact (differentiable_regularizedGaussHypergeometric_comp (A := fun α : ℂ => α+1)
      (B := fun α : ℂ => -α)
    (C := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
        (OrthogonalityIntegrals.half_mem_cutPlane hx)).continuous

/-- Almost everywhere on `(-1, 1]`, a product of two functions bounded by multiples of
`FerrersGreen.weight` is bounded by a multiple of `(1-x²)^{-1/2}`. -/
private theorem UniformBound.ae_norm_mul_le_weight {g h : ℝ → ℂ} {A B : ℝ}
    (hg : ∀ x ∈ Ioo (-1:ℝ) 1, ‖g x‖ ≤ A * FerrersGreen.weight x)
    (hh : ∀ x ∈ Ioo (-1:ℝ) 1, ‖h x‖ ≤ B * FerrersGreen.weight x) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1:ℝ) 1 →
      ‖g x * h x‖ ≤ A*B/4^(-1/2:ℝ)*(1-x^2)^(-1/2:ℝ) := by
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx1 hx
  rw [Set.uIoc_of_le (by norm_num)] at hx
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have h0 : 0 ≤ 1 - x^2 := by nlinarith [hx'.1, hx'.2]
  have hw : FerrersGreen.weight x * FerrersGreen.weight x = (1-x^2)^(-1/2:ℝ) / 4^(-1/2:ℝ) := by
    rw [FerrersGreen.weight, ← Real.rpow_add' (by positivity) (by norm_num),
        Real.div_rpow h0 (by norm_num)]
    norm_num
  have h1 := hg x hx'
  have h2 := hh x hx'
  rw [norm_mul]
  calc ‖g x‖ * ‖h x‖ ≤ (A * FerrersGreen.weight x) * (B * FerrersGreen.weight x) :=
        mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    _ = A*B/4^(-1/2:ℝ)*(1-x^2)^(-1/2:ℝ) := by rw [mul_mul_mul_comm, hw]; ring

/-- Dominated convergence: `∫₋₁¹ 𝖯_ν 𝖯_λ → ∫₋₁¹ 𝖯_ν²` as `λ → ν`. -/
theorem UniformBound.tendsto_PP (ν : ℂ) :
    Tendsto (fun lam : ℂ => ∫ x : ℝ in -1..1, ferrersP ν 0 x * ferrersP lam 0 x) (𝓝 ν)
      (𝓝 (∫ x : ℝ in -1..1, ferrersP ν 0 x * ferrersP ν 0 x)) := by
  obtain ⟨M, hM⟩ := UniformBound.exists_bound_ferrersP (‖ν‖ + 1)
  have hI := (OrthogonalityIntegrals.intervalIntegrable_rpow (r := -1/2) (Or.inl rfl)).const_mul
      (M*M/4^(-1/2:ℝ))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => M*M/4^(-1/2:ℝ) * (1-x^2)^(-1/2:ℝ)) ?_ ?_ hI ?_
  · refine Eventually.of_forall fun lam => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact ((FerrersGreen.continuousAt_ferrersP ν hx.1).mul
      (FerrersGreen.continuousAt_ferrersP lam hx.1)).continuousWithinAt
  · have hb : ∀ᶠ lam in 𝓝 ν, ‖lam‖ ≤ ‖ν‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds ν one_pos] with lam hl
      rw [Metric.mem_ball, dist_eq_norm] at hl
      calc ‖lam‖ = ‖ν + (lam - ν)‖ := by ring_nf
        _ ≤ ‖ν‖ + ‖lam - ν‖ := norm_add_le _ _
        _ ≤ ‖ν‖ + 1 := by linarith
    filter_upwards [hb] with lam hl
    exact UniformBound.ae_norm_mul_le_weight (hM ν (by linarith)) (hM lam hl)
  · refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact tendsto_const_nhds.mul ((UniformBound.continuous_degree hx.1).tendsto ν)

/-- Dominated convergence: `∫₋₁¹ 𝖯_λ² → ∫₋₁¹ 𝖯_ν²` as `λ → ν`. -/
theorem UniformBound.tendsto_sq (ν : ℂ) :
    Tendsto (fun lam : ℂ => ∫ x : ℝ in -1..1, (ferrersP lam 0 x)^2) (𝓝 ν)
      (𝓝 (∫ x : ℝ in -1..1, (ferrersP ν 0 x)^2)) := by
  obtain ⟨M, hM⟩ := UniformBound.exists_bound_ferrersP (‖ν‖ + 1)
  have hI := (OrthogonalityIntegrals.intervalIntegrable_rpow (r := -1/2) (Or.inl rfl)).const_mul
      (M*M/4^(-1/2:ℝ))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => M*M/4^(-1/2:ℝ) * (1-x^2)^(-1/2:ℝ)) ?_ ?_ hI ?_
  · refine Eventually.of_forall fun lam => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact ((FerrersGreen.continuousAt_ferrersP lam hx.1).pow 2).continuousWithinAt
  · have hb : ∀ᶠ lam in 𝓝 ν, ‖lam‖ ≤ ‖ν‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds ν one_pos] with lam hl
      rw [Metric.mem_ball, dist_eq_norm] at hl
      calc ‖lam‖ = ‖ν + (lam - ν)‖ := by ring_nf
        _ ≤ ‖ν‖ + ‖lam - ν‖ := norm_add_le _ _
        _ ≤ ‖ν‖ + 1 := by linarith
    filter_upwards [hb] with lam hl
    filter_upwards [UniformBound.ae_norm_mul_le_weight (hM lam hl) (hM lam hl)] with x hx hx'
    rw [pow_two]
    exact hx hx'
  · refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact ((UniformBound.continuous_degree hx.1).tendsto ν).pow 2

/-- Uniform zero-balanced bound (DLMF 15.8.10 at `m = 0`):
`‖𝐅(a,b;a+b;1-t)‖ ≤ C t^{-1/4}` for `‖a‖, ‖b‖ ≤ R`, `0 < t ≤ 1/2`. -/
theorem UniformBound.bound_zeroBalanced (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R →
    ∀ t : ℝ, 0 < t →
    t ≤ 1/2 → ‖regularizedGaussHGFun a b (a+b) (1 - (t:ℂ))‖ ≤ C * t^(-(1/4:ℝ)) := by
  set R1 := |R| + 1
  obtain ⟨MF, hMF⟩ := UniformBound.exists_bound_regularizedGaussHGFun R1
  obtain ⟨MH, hMH⟩ := UniformBound.exists_bound_zeroBalancedAnalytic R1
  have cK : Continuous fun p : ℂ × ℂ => BoundaryAsymptotics.zeroBalancedConst p.1 p.2 := by
    unfold BoundaryAsymptotics.zeroBalancedConst
    exact (continuous_recip_Gamma.comp continuous_fst).mul
        (continuous_recip_Gamma.comp continuous_snd)
  obtain ⟨MK, hMK⟩ := UniformBound.bound_pair cK R1
  refine ⟨4 * max MK 0 * max MF 0 + max MH 0, by positivity, fun a b ha hb t ht0 ht1 => ?_⟩
  have hR1 : R ≤ |R| := le_abs_self R
  have ha' : ‖a‖ ≤ R1 := by simp only [R1]; linarith
  have hb' : ‖b‖ ≤ R1 := by simp only [R1]; linarith
  have hone : ‖(1:ℂ)‖ ≤ R1 := by simp only [norm_one, R1]; linarith [abs_nonneg R]
  have hzn : ‖1 - (t:ℂ)‖ < 1 := by
    rw [show (1:ℂ) - t = ((1-t:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
                                          Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have htn : ‖(1:ℂ) - (1 - (t:ℂ))‖ < 1 := by
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; linarith
  rw [BoundaryAsymptotics.zeroBalanced_eq _ _ hzn htn, sub_sub_cancel, ← Complex.ofReal_log ht0.le]
  have htn' : ‖(t:ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hF := hMF _ _ _ _ ha' hb' hone htn'
  have hH := hMH _ _ _ ha' hb' htn'
  have hK := hMK _ _ ha' hb'
  have hlog := FerrersGreen.abs_log_le ht0 (by linarith)
  have hp : 1 ≤ t^(-(1/4:ℝ)) := FerrersGreen.rpow_ge_one ht0 (by linarith)
  calc ‖-BoundaryAsymptotics.zeroBalancedConst a b * ((Real.log t : ℝ) : ℂ) *
         regularizedGaussHGFun a b 1 (t:ℂ) +
         BoundaryAsymptotics.zeroBalancedAnalytic a b (t:ℂ)‖
      ≤ ‖BoundaryAsymptotics.zeroBalancedConst a b‖ * |Real.log t| *
          ‖regularizedGaussHGFun a b 1 (t:ℂ)‖ +
          ‖BoundaryAsymptotics.zeroBalancedAnalytic a b (t:ℂ)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ max MK 0 * (4 * t^(-(1/4:ℝ))) * max MF 0 + max MH 0 := by
        gcongr
        · exact le_trans hK (le_max_left _ _)
        · exact le_trans hF (le_max_left _ _)
        · exact le_trans hH (le_max_left _ _)
    _ ≤ (4 * max MK 0 * max MF 0 + max MH 0) * t^(-(1/4:ℝ)) := by
        nlinarith [le_max_right MK 0, le_max_right MF 0, le_max_right MH 0,
          mul_nonneg (le_max_right MK 0) (le_max_right MF 0)]

/-- `‖𝐅(a,b;a+b;x²)‖ ≤ M (1-x²)^{-1/4}` on `(-1,1)`, uniformly for `‖a‖, ‖b‖ ≤ R`. -/
theorem UniformBound.bound_sq (R : ℝ) : ∃ M : ℝ, ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → ∀ x ∈ Ioo (-1:ℝ) 1,
    ‖regularizedGaussHypergeometric a b (a+b) ((x:ℂ)^2)‖ ≤ M * FerrersGreen.weight x := by
  obtain ⟨C, hC0, hC⟩ := UniformBound.bound_zeroBalanced R
  obtain ⟨MF, hMF⟩ := UniformBound.exists_bound_regularizedGaussHGFun (2*|R| + 1)
  refine ⟨max MF 0 + C, fun a b ha hb x hx => ?_⟩
  have hR1 : R ≤ |R| := le_abs_self R
  have hw1 := FerrersGreen.weight_one_le hx
  have hx2 : x^2 < 1 := by nlinarith [hx.1, hx.2]
  have hsq : ((x:ℂ))^2 = ((x^2:ℝ):ℂ) := by push_cast; ring
  have hn : ‖((x:ℂ))^2‖ < 1 := by
    rw [hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; exact hx2
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hn]
  by_cases hx0 : x^2 ≤ 1/2
  · have hn' : ‖((x:ℂ))^2‖ ≤ 1/2 := by
      rw [hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; exact hx0
    have hab : ‖a+b‖ ≤ 2*|R|+1 := by
      calc ‖a+b‖ ≤ ‖a‖+‖b‖ := norm_add_le _ _
        _ ≤ 2*|R|+1 := by linarith
    calc _ ≤ MF := hMF _ _ _ _ (by linarith [abs_nonneg R]) (by linarith [abs_nonneg R]) hab hn'
      _ ≤ max MF 0 + C := by linarith [le_max_left MF 0]
      _ ≤ (max MF 0 + C) * FerrersGreen.weight x :=
          le_mul_of_one_le_right (by linarith [le_max_right MF 0]) hw1
  · push Not at hx0
    set t : ℝ := 1 - x^2
    have ht0 : 0 < t := by simp only [t]; linarith
    have ht1 : t ≤ 1/2 := by simp only [t]; linarith
    rw [show ((x:ℂ))^2 = 1 - (t:ℂ) by simp only [t]; push_cast; ring]
    have hwt : t^(-(1/4:ℝ)) ≤ FerrersGreen.weight x := by
      rw [FerrersGreen.weight]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by simp only [t]; linarith) (by norm_num)
    calc _ ≤ C * t^(-(1/4:ℝ)) := hC a b ha hb t ht0 ht1
      _ ≤ (max MF 0 + C) * FerrersGreen.weight x := by
          have := Real.rpow_nonneg ht0.le (-(1/4:ℝ))
          nlinarith [le_max_right MF 0]

/-- A function continuous on a compact set is bounded there. -/
theorem UniformBound.bound_of_isCompact {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖f y‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun y hy => le_trans (hB y hy) (le_max_left _ _)⟩

/-- `𝖰_λ(x) = O((1-x²)^{-1/4})` on `(-1,1)` uniformly for `λ` near a regular `ν`. -/
theorem UniformBound.exists_bound_ferrersQ {ν : ℂ} (hν : LegendreQRegular ν 0) : ∃ r : ℝ, 0 < r ∧ ∃
    M : ℝ,
    ∀ lam : ℂ, ‖lam - ν‖ ≤ r → LegendreQRegular lam 0 ∧
      ∀ x ∈ Ioo (-1:ℝ) 1, ‖ferrersQ lam 0 x‖ ≤ M * FerrersGreen.weight x := by
  have hν1 := DegreeDerivative.add_one_ne_neg_nat hν
  have o : IsOpen {lam : ℂ | (Gamma (lam+0+1))⁻¹ ≠ 0} :=
    isOpen_ne_fun (continuous_recip_Gamma.comp (by fun_prop)) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp o ν (by simpa using inv_ne_zero (Gamma_ne_zero hν1))
  set r := ε/2
  have hr : 0 < r := by positivity
  set K := Metric.closedBall ν r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hreg : ∀ lam ∈ K, LegendreQRegular lam 0 := fun lam hl =>
      DegreeDerivative.regular_of_recip (hball (by
    rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp hl; simp only [r] at this; linarith))
  obtain ⟨B1, hB10, hB1⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => Gamma ((lam+0+1)/2)) hK
    (fun lam hl => (continuousAt_Gamma_ferrersQ (hreg lam hl)).1.continuousWithinAt)
  obtain ⟨B2, hB20, hB2⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => Gamma ((lam+0+2)/2)) hK
    (fun lam hl => (continuousAt_Gamma_ferrersQ (hreg lam hl)).2.continuousWithinAt)
  obtain ⟨B3, hB30, hB3⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => (Gamma ((lam-0+2)/2))⁻¹) hK
    (continuous_recip_Gamma.comp (by fun_prop)).continuousOn
  obtain ⟨B4, hB40, hB4⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => (Gamma ((lam-0+1)/2))⁻¹) hK
    (continuous_recip_Gamma.comp (by fun_prop)).continuousOn
  obtain ⟨B5, hB50, hB5⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => sin ((lam+0)*π/2)) hK
    (by fun_prop)
  obtain ⟨B6, hB60, hB6⟩ :=
      UniformBound.bound_of_isCompact (f := fun lam : ℂ => cos ((lam+0)*π/2)) hK
    (by fun_prop)
  obtain ⟨MS, hMS⟩ := UniformBound.bound_sq (‖ν‖ + r + 2)
  set MS' := max MS 0
  refine ⟨r, hr, (π/2) * (B5*B1*B3*MS' + B6*B2*B4*MS'), fun lam hl => ?_⟩
  have hlK : lam ∈ K := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hl)
  refine ⟨hreg lam hlK, fun x hx => ?_⟩
  have hlam : ‖lam‖ ≤ ‖ν‖ + r := by
    calc ‖lam‖ = ‖ν + (lam - ν)‖ := by ring_nf
      _ ≤ ‖ν‖ + ‖lam - ν‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hw0 := FerrersGreen.weight_pos hx
  have hxa : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  -- the two hypergeometric factors
  have hE : ‖ferrersEven lam 0 x‖ ≤ MS' * FerrersGreen.weight x := by
    unfold ferrersEven
    rw [show -(lam+0)/2 = -lam/2 by ring, show (lam-0+1)/2 = (lam+1)/2 by ring, neg_zero, zero_div,
      cpow_zero, one_mul, show (1/2:ℂ) = -lam/2 + (lam+1)/2 by ring]
    refine le_trans (hMS _ _ ?_ ?_ x hx) (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le)
    · rw [norm_div, norm_neg]
      exact le_trans (div_le_self (norm_nonneg _) (by simp)) (by linarith)
    · calc ‖(lam+1)/2‖ ≤ ‖lam+1‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) (by simp)
        _ ≤ ‖lam‖ + 1 := by simpa using norm_add_le lam 1
        _ ≤ _ := by linarith
  have hO : ‖ferrersOdd lam 0 x‖ ≤ MS' * FerrersGreen.weight x := by
    unfold ferrersOdd
    rw [show (1-lam-0)/2 = (1-lam)/2 by ring, show (lam-0+2)/2 = (lam+2)/2 by ring,
      neg_zero, zero_div, cpow_zero, one_mul, show (3/2:ℂ) = (1-lam)/2 + (lam+2)/2 by
          ring, norm_mul]
    have h := hMS ((1-lam)/2) ((lam+2)/2) ?_ ?_ x hx
    · calc ‖(x:ℂ)‖ * _ ≤ 1 * (MS * FerrersGreen.weight x) :=
             mul_le_mul hxa h (norm_nonneg _) zero_le_one
        _ ≤ MS' * FerrersGreen.weight x := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le
    · calc ‖(1-lam)/2‖ ≤ ‖1-lam‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) (by simp)
        _ ≤ 1 + ‖lam‖ := by simpa using norm_sub_le (1:ℂ) lam
        _ ≤ _ := by linarith
    · calc ‖(lam+2)/2‖ ≤ ‖lam+2‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) (by simp)
        _ ≤ ‖lam‖ + 2 := by simpa using norm_add_le lam 2
        _ ≤ _ := by linarith
  rw [ferrersQ_even_odd, cpow_zero, one_mul]
  have hπ : ‖((π:ℂ))/2‖ = π/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
  rw [norm_mul, hπ]
  have e1 := hB1 lam hlK; have e2 := hB2 lam hlK; have e3 := hB3 lam hlK
  have e4 := hB4 lam hlK; have e5 := hB5 lam hlK; have e6 := hB6 lam hlK
  have hMS0 : 0 ≤ MS' := le_max_right _ _
  calc π/2 * ‖-sin ((lam+0)*π/2)*Gamma ((lam+0+1)/2)*(Gamma ((lam-0+2)/2))⁻¹*ferrersEven lam 0 x +
        cos ((lam+0)*π/2)*Gamma ((lam+0+2)/2)*(Gamma ((lam-0+1)/2))⁻¹*ferrersOdd lam 0 x‖
      ≤ π/2 * (B5*B1*B3*(MS' * FerrersGreen.weight x) +
          B6*B2*B4*(MS' * FerrersGreen.weight x)) := by
        gcongr
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul]
        gcongr
    _ = _ := by ring

/-- Dominated convergence on `(-1,1)` with the weight `(1-x²)^{-1/4}`. -/
theorem UniformBound.tendsto_integral {F : ℂ → ℝ → ℂ} {f : ℝ → ℂ} {ν : ℂ} {M N : ℝ}
    (hf : ContinuousOn f (Ioo (-1) 1)) (hfN : ∀ x ∈ Ioo (-1:ℝ) 1, ‖f x‖ ≤ N * FerrersGreen.weight x)
    (hFc : ∀ lam, ContinuousOn (F lam) (Ioo (-1) 1))
    (hFM : ∀ᶠ lam in 𝓝 ν, ∀ x ∈ Ioo (-1:ℝ) 1, ‖F lam x‖ ≤ M * FerrersGreen.weight x)
    (hlim : ∀ x ∈ Ioo (-1:ℝ) 1, ContinuousAt (fun lam => F lam x) ν) :
    Tendsto (fun lam => ∫ x in (-1:ℝ)..1, f x * F lam x) (𝓝 ν)
      (𝓝 (∫ x in (-1:ℝ)..1, f x * F ν x)) := by
  have hI := (OrthogonalityIntegrals.intervalIntegrable_rpow (r := -1/2) (Or.inl rfl)).const_mul
      (N*M/4^(-1/2:ℝ))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => N*M/4^(-1/2:ℝ) * (1-x^2)^(-1/2:ℝ)) ?_ ?_ hI ?_
  · refine Eventually.of_forall fun lam => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hf.mul (hFc lam)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hFM] with lam hl
    exact UniformBound.ae_norm_mul_le_weight hfN hl
  · filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx1 hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact tendsto_const_nhds.mul (hlim x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).tendsto

/-- DLMF 14.17.10: for `λ ≠ ν`, `λ ≠ -ν-1` and `ν, λ ∉ {-1,-2,…}`, `∫_{-1}^{1} 𝖯_ν(x) 𝖯_λ(x) dx =
2(2 sin(νπ) sin(λπ)(ψ(ν+1) - ψ(λ+1)) + π sin((λ-ν)π))/(π² (λ-ν)(λ+ν+1))`. -/
@[dlmf 14.17.E10]
theorem integral_ferrersP_mul_ferrersP (ν : ℂ) (lam : ℂ) (h0 : lam ≠ ν) (h1 : lam ≠ -ν-1)
    (hν : LegendreQRegular ν 0) (hlam : LegendreQRegular lam 0) :
    (∫ x : ℝ in -1..1, ferrersP ν 0 x*ferrersP lam 0 x)=2*(2*sin (ν*π)*sin
        (lam*π)*(digamma (ν+1)-digamma (lam+1))+π*sin ((lam-ν)*π))/(π^2*(lam-ν)*(lam+ν+1)) := by
  have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr h0
  have hd2 : lam + ν + 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have hc : ν*(ν+1) - lam*(lam+1) ≠ 0 := by
    rw [show ν*(ν+1) - lam*(lam+1) = -((lam-ν)*(lam+ν+1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hd1 hd2)
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hB := FerrersGreen.boundary_const hν hlam
  rw [FerrersGreen.integral_PP ν lam hc,
      show 2*sin (ν*π)*sin (lam*π)*(digamma (ν+1)-digamma (lam+1))+
    π*sin ((lam-ν)*π) = (π:ℂ)^2 *
        (FerrersGreen.logCoeff ν * FerrersGreen.constTerm lam - FerrersGreen.logCoeff lam *
        FerrersGreen.constTerm ν) by
    rw [hB]; ring]
  field_simp
  ring

end DLMF.Legendre
end
