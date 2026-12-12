/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.ODE.Complex.System
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.UniformLimit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import DLMF.GeneralizedHypergeometric.ParameterSeries
import DLMF.Hypergeometric.Basic.GeneralizedEquation
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Analytic continuation along nonsingular paths

The Euler derivatives of the balanced regularized series satisfy a holomorphic first-order
system away from zero and one. Overlapping discs along a compact path transport its initial
value, and local uniqueness identifies the carried germs at the junctions.
The majorant for the propagator coefficients is uniform on small closed parameter balls,
giving joint holomorphy in the parameters at the endpoint.
-/

public noncomputable section

open Set Filter Metric Polynomial Complex Matrix
open scoped Topology Matrix

namespace DLMF.Hypergeometric

/-- Derivatives in the second variable of a jointly analytic family remain jointly analytic. -/
private theorem analyticOnNhd_partial_iteratedDeriv {P B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {A : P → ℂ → B} {U : Set ℂ} (hU : IsOpen U)
    (hA : AnalyticOnNhd ℂ (fun X : P × ℂ => A X.1 X.2) (univ ×ˢ U)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun X : P × ℂ => iteratedDeriv k (A X.1) X.2) (univ ×ˢ U) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hA
  | succ k ih =>
    let F (X : P × ℂ) := iteratedDeriv k (A X.1) X.2
    let e : P × ℂ := (0, 1)
    have hF : AnalyticOnNhd ℂ (fun X : P × ℂ => fderiv ℂ F X e) (univ ×ˢ U) := by
      intro X hX
      exact ((ContinuousLinearMap.apply ℂ B e).analyticAt _).comp (ih.fderiv X hX)
    refine hF.congr (isOpen_univ.prod hU) fun X hX => ?_
    have hline : HasDerivAt (fun z : ℂ => (X.1, z)) e X.2 :=
      (hasDerivAt_const _ X.1).prodMk (hasDerivAt_id X.2)
    have hderiv := ((ih X hX).differentiableAt.hasFDerivAt.comp_hasDerivAt X.2 hline).deriv
    rw [iteratedDeriv_succ]
    exact hderiv.symm

/-- The propagator coefficients are differentiable in the parameters. -/
private theorem differentiable_parameter_propagatorCoeff {P B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {A : P → ℂ → B} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ (fun X : P × ℂ => A X.1 X.2) (univ ×ˢ ball z₀ r)) (n : ℕ) :
    Differentiable ℂ (fun x : P => TauCeti.propagatorCoeff (A x) z₀ n) := by
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hD (k : ℕ) : Differentiable ℂ (fun x : P => iteratedDeriv k (A x) z₀) := by
    intro x
    have hc : AnalyticAt ℂ (fun y : P => (y, z₀)) x := by fun_prop
    exact (((analyticOnNhd_partial_iteratedDeriv isOpen_ball hA k) (x, z₀)
      ⟨mem_univ _, hz₀⟩).comp (f := fun y : P => (y, z₀)) hc).differentiableAt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [TauCeti.propagatorCoeff_zero] using differentiable_const (1 : B)
    | succ n =>
      simp only [TauCeti.propagatorCoeff_succ]
      have hs : Differentiable ℂ (fun x : P => ∑ j ∈ Finset.range (n + 1),
          (((j.factorial : ℂ)⁻¹) • iteratedDeriv j (A x) z₀) *
            TauCeti.propagatorCoeff (A x) z₀ (n - j)) := by
        apply Differentiable.fun_sum
        intro j _
        exact ((hD j).const_smul ((j.factorial : ℂ)⁻¹)).fun_mul (ih (n - j) (by omega))
      exact hs.const_smul (((n : ℂ) + 1)⁻¹)

/-- At every point of the disc of a holomorphic coefficient family, its propagator is
holomorphic in the parameters. The Cauchy majorant is uniform on a closed parameter ball. -/
private theorem differentiable_parameter_propagatorSeries {P B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [ProperSpace P]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {A : P → ℂ → B} {z₀ z : ℂ} {r : ℝ} (hz : z ∈ ball z₀ r)
    (hA : AnalyticOnNhd ℂ (fun X : P × ℂ => A X.1 X.2) (univ ×ˢ ball z₀ r)) :
    Differentiable ℂ (fun x : P => TauCeti.propagatorSeries (A x) z₀ z) := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hsection (x : P) : DifferentiableOn ℂ (A x) (ball z₀ r) :=
    hA.differentiableOn.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun w hw => ⟨mem_univ _, hw⟩
  have hcoeff := differentiable_parameter_propagatorCoeff hr hA
  intro x₀
  obtain ⟨ρ, hzρ, hρr⟩ := exists_between (mem_ball_iff_norm.mp hz)
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hzρ
  have hsub : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball hρr
  have hS : (closedBall x₀ 1 ×ˢ sphere z₀ ρ : Set (P × ℂ)) ⊆ univ ×ˢ ball z₀ r :=
    fun X hX => ⟨mem_univ _, hsub (sphere_subset_closedBall hX.2)⟩
  have hK : IsCompact (closedBall x₀ 1 ×ˢ sphere z₀ ρ) :=
    (isCompact_closedBall x₀ 1).prod (isCompact_sphere z₀ ρ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hS)
  let K := Nat.ceil (C * ρ)
  let w := ‖z - z₀‖ / ρ
  have hw : ‖w‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hρ.le)]
    exact (div_lt_one hρ).mpr hzρ
  let majorant (n : ℕ) := ‖(1 : B)‖ * ((n + 1 : ℝ) ^ K * w ^ n)
  have hmaj : Summable majorant :=
    (TauCeti.summable_add_pow_mul_geometric_of_norm_lt_one (1 : ℝ) K hw).mul_left _
  have hle (n : ℕ) (x : P) (hx : x ∈ ball x₀ 1) :
      ‖(z - z₀) ^ n • TauCeti.propagatorCoeff (A x) z₀ n‖ ≤ majorant n := by
    have hDCl : DiffContOnCl ℂ (A x) (ball z₀ ρ) :=
      ((hsection x).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    have hbound := TauCeti.norm_propagatorCoeff_le_of_forall_mem_sphere_norm_le hρ hDCl
      (fun y hy => hC (x, y) ⟨ball_subset_closedBall hx, hy⟩) n
    rw [norm_smul, norm_pow]
    calc
      _ ≤ ‖z - z₀‖ ^ n * (‖(1 : B)‖ * (n + 1 : ℝ) ^ K / ρ ^ n) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg _) n)
      _ = _ := by dsimp only [majorant, w]; rw [div_pow]; ring
  have hT := tendstoUniformlyOn_tsum hmaj hle
  have hdiff := hT.differentiableOn (Eventually.of_forall fun s =>
    DifferentiableOn.fun_sum fun n _ => ((hcoeff n).const_smul ((z - z₀) ^ n)).differentiableOn)
    isOpen_ball
  rw [show (fun x : P => TauCeti.propagatorSeries (A x) z₀ z) =
      fun x : P => ∑' n : ℕ, (z - z₀) ^ n • TauCeti.propagatorCoeff (A x) z₀ n from
      funext fun x => TauCeti.propagatorSeries_def (A x) z₀ z]
  exact hdiff.differentiableAt (ball_mem_nhds x₀ zero_lt_one)

/-- The holomorphic propagators of a jointly analytic coefficient family converge uniformly
on a smaller closed disc as the coefficient parameter tends to its limiting value. -/
theorem tendstoUniformlyOn_parameter_propagatorSeries {P B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [ProperSpace P]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {A : P → ℂ → B} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ (fun X : P × ℂ => A X.1 X.2) (univ ×ˢ ball z₀ r)) (a : P) :
    TendstoUniformlyOn (fun x => TauCeti.propagatorSeries (A x) z₀)
      (TauCeti.propagatorSeries (A a) z₀) (𝓝 a) (closedBall z₀ (r / 4)) := by
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hsub : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball (by dsimp only [ρ]; linarith)
  have hS : (closedBall a 1 ×ˢ sphere z₀ ρ : Set (P × ℂ)) ⊆ univ ×ˢ ball z₀ r :=
    fun X hX => ⟨mem_univ _, hsub (sphere_subset_closedBall hX.2)⟩
  have hK : IsCompact (closedBall a 1 ×ˢ sphere z₀ ρ) :=
    (isCompact_closedBall a 1).prod (isCompact_sphere z₀ ρ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hS)
  let K := Nat.ceil (C * ρ)
  let majorant (n : ℕ) := ‖(1 : B)‖ * ((n + 1 : ℝ) ^ K * (1 / 2 : ℝ) ^ n)
  have hmaj : Summable majorant :=
    (TauCeti.summable_add_pow_mul_geometric_of_norm_lt_one (1 : ℝ) K
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  let D := closedBall a 1 ×ˢ closedBall z₀ (r / 4)
  let v (n : ℕ) (X : P × ℂ) := (X.2 - z₀) ^ n • TauCeti.propagatorCoeff (A X.1) z₀ n
  have hsection (x : P) : DifferentiableOn ℂ (A x) (ball z₀ r) :=
    hA.differentiableOn.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun w hw => ⟨mem_univ _, hw⟩
  have hle (n : ℕ) (X : P × ℂ) (hX : X ∈ D) : ‖v n X‖ ≤ majorant n := by
    have hDC : DiffContOnCl ℂ (A X.1) (ball z₀ ρ) :=
      ((hsection X.1).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    have hB := TauCeti.norm_propagatorCoeff_le_of_forall_mem_sphere_norm_le hρ hDC
      (fun z hz => hC (X.1, z) ⟨hX.1, hz⟩) n
    have hz : ‖X.2 - z₀‖ / ρ ≤ 1 / 2 := by
      rw [div_le_iff₀ hρ]
      have H := mem_closedBall.mp hX.2
      rw [dist_eq_norm] at H
      dsimp only [ρ]
      linarith
    simp only [v, norm_smul, norm_pow]
    calc
      _ ≤ ‖X.2 - z₀‖ ^ n * (‖(1 : B)‖ * (n + 1 : ℝ) ^ K / ρ ^ n) :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg (norm_nonneg _) n)
      _ = ‖(1 : B)‖ * ((n + 1 : ℝ) ^ K * (‖X.2 - z₀‖ / ρ) ^ n) := by
        rw [div_pow ‖X.2 - z₀‖ ρ n]
        simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ _ := by
        dsimp only [majorant]
        gcongr
  have hc : ContinuousOn (fun X : P × ℂ => TauCeti.propagatorSeries (A X.1) z₀ X.2) D := by
    simp only [TauCeti.propagatorSeries_def]
    apply (tendstoUniformlyOn_tsum hmaj hle).continuousOn
    apply Eventually.frequently
    refine Eventually.of_forall fun s => continuousOn_finsetSum s (fun n _ => ?_)
    exact (((continuous_snd.sub continuous_const).pow n).smul
      ((differentiable_parameter_propagatorCoeff hr hA n).continuous.comp
        continuous_fst)).continuousOn
  have hD : IsCompact D := (isCompact_closedBall a 1).prod (isCompact_closedBall z₀ (r / 4))
  have H := UniformContinuousOn.tendstoUniformlyOn
    (F := fun x z => TauCeti.propagatorSeries (A x) z₀ z)
    (hD.uniformContinuousOn_of_continuous hc) (mem_closedBall_self zero_le_one)
  rwa [nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds a zero_lt_one)] at H

/-- Two local solutions of a holomorphic operator system with the same initial value
have the same germ. -/
private theorem operator_solution_eventuallyEq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {A : ℂ → V →L[ℂ] V} {U : Set ℂ} (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f g : ℂ → V}
    (hf : ∀ᶠ z in 𝓝 z₀, HasDerivAt f (A z (f z)) z)
    (hg : ∀ᶠ z in 𝓝 z₀, HasDerivAt g (A z (g z)) z)
    (hfg : f z₀ = g z₀) : f =ᶠ[𝓝 z₀] g := by
  have hU₀ : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hU₀.and (hf.and hg))
  have hrU : ball z₀ r ⊆ U := fun _ hz => (hball hz).1
  obtain ⟨v, _, _, _, huniq⟩ := TauCeti.exists_analyticOnNhd_ball_hasDerivAt_clm_apply
    (hA.mono hrU) (f z₀)
  have he₁ := huniq f (fun w hw => (hball hw).2.1) rfl
  have he₂ := huniq g (fun w hw => (hball hw).2.2) hfg.symm
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
  exact (he₁ hw).trans (he₂ hw).symm

/-- For a jointly holomorphic operator family, continuation along a fixed path preserves
holomorphy of the initial values in the parameters. -/
private theorem exists_operator_continuation_family_along {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [ProperSpace P]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {A : P → ℂ → V →L[ℂ] V} {U : Set ℂ} (hU : IsOpen U)
    (hA : AnalyticOnNhd ℂ (fun X : P × ℂ => A X.1 X.2) (univ ×ˢ U))
    (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (hγU : MapsTo γ (Icc 0 1) U)
    (f : P → ℂ → V)
    (hf : ∀ x, ∀ᶠ z in 𝓝 (γ 0), HasDerivAt (f x) (A x z (f x z)) z)
    (hf₀ : Differentiable ℂ (fun x => f x (γ 0))) :
    ∃ F : P → ℝ → ℂ → V,
      (∀ x, TauCeti.IsAnalyticContinuationAlong (F x) γ (Icc 0 1)) ∧
      (∀ x, F x 0 =ᶠ[𝓝 (γ 0)] f x) ∧ Differentiable ℂ (fun x => F x 1 (γ 1)) := by
  classical
  have hAs (x : P) : DifferentiableOn ℂ (A x) U :=
    hA.differentiableOn.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun z hz => ⟨mem_univ _, hz⟩
  have hK : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU (image_subset_iff.mpr hγU)
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ball (γ t) r ⊆ U :=
    (ball_subset_thickening (mem_image_of_mem γ ht) r).trans hrU
  let extend (u : ℝ) (Y : P → V) (x : P) (z : ℂ) :=
    TauCeti.propagatorSeries (A x) (γ u) z (Y x)
  have hextend (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (Y : P → V) (hY : Differentiable ℂ Y) :
      (∀ x, extend u Y x (γ u) = Y x) ∧
      (∀ x z, z ∈ ball (γ u) r → HasDerivAt (extend u Y x) (A x z (extend u Y x z)) z) ∧
      ∀ z ∈ ball (γ u) r, Differentiable ℂ (fun x => extend u Y x z) := by
    refine ⟨fun x => by simp [extend], ?_, ?_⟩
    · intro x z hz
      exact TauCeti.hasDerivAt_propagatorSeries_apply_of_mem_ball ((hAs x).mono (hball u hu))
        hz (Y x)
    · intro z hz
      have ha := hA.mono (show (univ ×ˢ ball (γ u) r : Set (P × ℂ)) ⊆ univ ×ˢ U from
        fun X hX => ⟨hX.1, hball u hu hX.2⟩)
      exact (differentiable_parameter_propagatorSeries hz ha).clm_apply hY
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) r hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let n := N + 1
  let t (k : ℕ) : ℝ := (k : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos N
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = 1 := div_self hn.ne'
  have htmono : StrictMono t := fun k l hkl => div_lt_div_of_pos_right (by exact_mod_cast hkl) hn
  have ht (k : ℕ) (hk : k ≤ n) : t k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by rw [← ht0]; exact htmono.monotone (Nat.zero_le k), ?_⟩
    rw [← htn]
    exact htmono.monotone hk
  have hsegment {k : ℕ} (hk : k + 1 ≤ n) :
      Icc (t k) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ((ht k (by omega)).1) (ht (k + 1) hk).2
  have hsegBall {k : ℕ} (hk : k + 1 ≤ n) (u : ℝ) (hu : u ∈ Icc (t k) (t (k + 1))) :
      γ u ∈ ball (γ (t k)) r := by
    have huLt : u - t k ≤ 1 / (n : ℝ) := calc
      _ ≤ t (k + 1) - t k := sub_le_sub_right hu.2 _
      _ = _ := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    exact hmod u (hsegment hk hu) (t k) (ht k (by omega)) (by
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)] using huLt.trans_lt
        (by simpa only [n, Nat.cast_add, Nat.cast_one] using hN))
  have hex (k : ℕ) (hk : k ≤ n) :
      ∃ (F : P → ℝ → ℂ → V) (v : P → ℂ → V),
        (∀ x, TauCeti.IsAnalyticContinuationAlong (F x) γ (Icc 0 (t k))) ∧
        (∀ x, F x 0 =ᶠ[𝓝 (γ 0)] f x) ∧
        (∀ x, F x (t k) =ᶠ[𝓝 (γ (t k))] v x) ∧
        (∀ x z, z ∈ ball (γ (t k)) r → HasDerivAt (v x) (A x z (v x z)) z) ∧
        ∀ z ∈ ball (γ (t k)) r, Differentiable ℂ (fun x => v x z) := by
    induction k with
    | zero =>
      rw [ht0]
      have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      let v := extend 0 (fun x => f x (γ 0))
      obtain ⟨hv₀, hvd, hparam⟩ := hextend 0 hzero _ hf₀
      refine ⟨fun x _ => v x, v, ?_, ?_, fun _ => .rfl, hvd, hparam⟩
      · intro x
        apply TauCeti.IsAnalyticContinuationAlong.const
          (hγ.mono (Icc_subset_Icc le_rfl zero_le_one))
        intro u hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        rw [hu0]
        have hda : DifferentiableOn ℂ (v x) (ball (γ 0) r) :=
          fun z hz => (hvd x z hz).differentiableAt.differentiableWithinAt
        exact hda.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
      · intro x
        apply operator_solution_eventuallyEq hU (hAs x) (hγU hzero) ?_ (hf x) (hv₀ x)
        filter_upwards [ball_mem_nhds (γ 0) hr] with z hz using hvd x z hz
    | succ k ih =>
      obtain ⟨F, v, hF, hF0, hFend, hvd, hparam⟩ := ih (by omega)
      have hk' : t k < t (k + 1) := htmono (Nat.lt_succ_self k)
      let F' := fun x u => if u ≤ t k then F x u else v x
      have hF' (x : P) : TauCeti.IsAnalyticContinuationAlong (F' x) γ (Icc 0 (t (k + 1))) := by
        have h₁ : TauCeti.IsAnalyticContinuationAlong (F' x) γ (Icc 0 (t k)) :=
          (hF x).congr fun u hu => by simp [F', hu.2]
        have hva : AnalyticOnNhd ℂ (v x) (ball (γ (t k)) r) :=
          (show DifferentiableOn ℂ (v x) (ball (γ (t k)) r) from
            fun z hz => (hvd x z hz).differentiableAt.differentiableWithinAt).analyticOnNhd
            isOpen_ball
        have hconst := TauCeti.IsAnalyticContinuationAlong.const
          (hγ.mono (hsegment hk)) (fun u hu => hva _ (hsegBall hk u hu))
        have h₂ : TauCeti.IsAnalyticContinuationAlong (F' x) γ (Icc (t k) (t (k + 1))) := by
          apply hconst.congr
          intro u hu
          by_cases he : u ≤ t k
          · have : u = t k := le_antisymm he hu.1
            subst u
            simpa [F'] using hFend x
          · simp [F', he]
        rw [← Icc_union_Icc_eq_Icc (ht k (by omega)).1 hk'.le]
        exact h₁.union h₂ isClosed_Icc isClosed_Icc
      let z₀ := γ (t (k + 1))
      have hz₀ : z₀ ∈ ball (γ (t k)) r := hsegBall hk _ ⟨hk'.le, le_rfl⟩
      let v' := extend (t (k + 1)) (fun x => v x z₀)
      obtain ⟨hv'₀, hv'd, hv'p⟩ := hextend (t (k + 1)) (ht (k + 1) hk) _ (hparam z₀ hz₀)
      refine ⟨F', v', hF', fun x => ?_, fun x => ?_, hv'd, hv'p⟩
      · simpa [F', (ht k (by omega)).1] using hF0 x
      · have hvnear : ∀ᶠ z in 𝓝 z₀, HasDerivAt (v x) (A x z (v x z)) z := by
          filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz using hvd x z hz
        have hv'near : ∀ᶠ z in 𝓝 z₀, HasDerivAt (v' x) (A x z (v' x z)) z := by
          filter_upwards [ball_mem_nhds z₀ hr] with z hz using hv'd x z hz
        have hev := operator_solution_eventuallyEq hU (hAs x) (hγU (ht (k + 1) hk))
          hv'near hvnear (hv'₀ x)
        simpa only [F', not_le.mpr hk', ite_false] using hev.symm
  obtain ⟨F, v, hF, hF0, hFend, -, hparam⟩ := hex n le_rfl
  simp only [htn] at hF hFend hparam
  refine ⟨F, hF, hF0, ?_⟩
  have he : (fun x => F x 1 (γ 1)) = fun x => v x (γ 1) := funext fun x => (hFend x).eq_of_nhds
  rw [he]
  exact hparam _ (mem_ball_self hr)

/-- The finite argument plane excluding the singularities zero and one. -/
private def hypergeometricArgumentDomain : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

/-- Removing the two singularities leaves an open set. -/
private theorem isOpen_hypergeometricArgumentDomain : IsOpen hypergeometricArgumentDomain :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)

/-- The Euler polynomial with roots at the negated upper parameters. -/
private def thetaPolynomialUpper (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun x => X + C x).prod

/-- The Euler polynomial with a zero root and shifted lower roots. -/
private def thetaPolynomialLower (b : Multiset ℂ) : ℂ[X] :=
  X * (b.map fun x => X + C (x - 1)).prod

/-- The companion system for the balanced hypergeometric Euler equation. -/
private def balancedThetaMatrix (n : ℕ) (a b : Multiset ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val + 1 < n then
    if j.val = i.val + 1 then z⁻¹ else 0
  else (z * (thetaPolynomialUpper a).coeff j.val - (thetaPolynomialLower b).coeff j.val) /
    (z * (1 - z))

/-- The vector of successive Euler derivatives of the regularized function. -/
private def regularizedThetaJet (n : ℕ) (a b : Multiset ℂ) (z : ℂ) (i : Fin n) : ℂ :=
  (eulerTheta^[i.val] (regularizedHGFun a b)) z

/-- The regularized Euler jet solves the companion system. -/
private theorem hasDerivAt_regularizedThetaJet {n : ℕ} {a b : Multiset ℂ}
    (hn : n = b.card + 1) (h : a.card = b.card + 1) {z : ℂ}
    (hz : z ∈ hypergeometricArgumentDomain) (hz' : ‖z‖ < 1) :
    HasDerivAt (regularizedThetaJet n a b)
      (balancedThetaMatrix n a b z *ᵥ regularizedThetaJet n a b z) z := by
  subst n
  let n := b.card + 1
  let U := hypergeometricArgumentDomain
  let F := Complex.regularizedHGFun a b
  let V : ℂ → Fin n → ℂ := fun z i => (eulerTheta^[i.val] F) z
  let P := thetaPolynomialUpper a
  let Q := thetaPolynomialLower b
  have hmonic (m : Multiset ℂ) : ((m.map fun x => X + C x).prod : ℂ[X]).Monic :=
    Polynomial.monic_multiset_prod_of_monic m (fun x => X + C x)
      fun x _ => Polynomial.monic_X_add_C x
  have hdeg (m : Multiset ℂ) : ((m.map fun x => X + C x).prod : ℂ[X]).natDegree = m.card := by
    rw [Polynomial.natDegree_multiset_prod_of_monic]
    · simp [Multiset.map_map,
        Multiset.map_const', Multiset.sum_replicate]
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact Polynomial.monic_X_add_C x
  have hP : P.Monic := hmonic a
  have hPdeg : P.natDegree = n := (hdeg a).trans h
  have hQprod : Q = (((0 : ℂ) ::ₘ b.map (· - 1)).map (fun x => X + C x)).prod := by
    simp [Q, thetaPolynomialLower, Multiset.map_map]
  have hQ : Q.Monic := hQprod ▸ hmonic _
  have hQdeg : Q.natDegree = n := by rw [hQprod, hdeg]; simp [n]
  have htop (R : ℂ[X]) (hR : R.Monic) (hd : R.natDegree = n) (z : ℂ) :
      thetaPoly R F z = (∑ j : Fin n, R.coeff j.val * V z j) + (eulerTheta^[n] F) z := by
    have hcoeff : R.coeff n = 1 := by rw [← hd, hR.coeff_natDegree]
    rw [thetaPoly, hd, Finset.sum_range_succ, hcoeff, one_mul, ← Fin.sum_univ_eq_sum_range]
  let M := balancedThetaMatrix n a b
  have han (j : ℕ) : AnalyticOnNhd ℂ (eulerTheta^[j] F) (ball (0 : ℂ) 1) := by
    induction j with
    | zero =>
      exact fun _ hz => Complex.analyticAt_regularizedHGFun_of_card_eq_add_one h
        (mem_ball_zero_iff.mp hz)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact analyticOnNhd_id.mul ih.deriv
  have hderiv (z : ℂ) (hz : z ∈ U) (hz' : ‖z‖ < 1) :
      HasDerivAt V ((M z : Matrix (Fin n) (Fin n) ℂ) *ᵥ V z) z := by
    have hzball := mem_ball_zero_iff.mpr hz'
    have hstep (j : ℕ) :
        HasDerivAt (eulerTheta^[j] F) ((eulerTheta^[j + 1] F) z / z) z := by
      rw [Function.iterate_succ_apply', eulerTheta, mul_div_cancel_left₀ _ hz.1]
      exact ((han j) z hzball).differentiableAt.hasDerivAt
    apply hasDerivAt_pi.mpr
    intro i
    have he : ((M z : Matrix (Fin n) (Fin n) ℂ) *ᵥ V z) i =
        ((eulerTheta^[i.val + 1] F) z) / z := by
      change (∑ j : Fin n, M z i j * V z j) = _
      by_cases hi : i.val + 1 < n
      · simp only [M, balancedThetaMatrix, hi, ite_true, ite_mul, zero_mul]
        rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · simp [V, div_eq_mul_inv, mul_comm]
        · intro j _ hj
          exact ite_eq_right fun h' => hj (Fin.ext h')
        · simp
      · have hin : i.val + 1 = n := by omega
        have hode := regularizedHGFun_ode_of_card_eq_add_one h hz'
        change thetaPoly Q F z = z * thetaPoly P F z at hode
        rw [htop Q hQ hQdeg, htop P hP hPdeg] at hode
        have hsum : (∑ j : Fin n, (z * P.coeff j.val - Q.coeff j.val) * V z j) =
            (1 - z) * (eulerTheta^[n] F) z := by
          simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          linear_combination -hode
        simp only [M, balancedThetaMatrix, hi, ite_false, div_mul_eq_mul_div]
        rw [← Finset.sum_div, hsum, hin]
        field_simp [hz.1, sub_ne_zero.mpr hz.2.symm]
    rw [he]
    exact hstep i.val
  exact hderiv z hz hz'

/-- The Euler polynomial coefficients vary analytically with the parameters. -/
private theorem analyticOnNhd_thetaPolynomial_coeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {S : Set E}
    (A : E → Fin n → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (fun x => A x i) S)
    {k : ℕ} (hk : k ≤ n) :
    AnalyticOnNhd ℂ (fun x => (thetaPolynomialUpper (parametersOfFin (A x))).coeff k) S := by
  have he (x : E) : (thetaPolynomialUpper (parametersOfFin (A x))).coeff k =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), ∏ i ∈ t, A x i := by
    simp only [thetaPolynomialUpper, parametersOfFin, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn, Function.comp_def]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hk)]
    simp
  simp_rw [he]
  exact Finset.analyticOnNhd_fun_sum _ fun _ _ =>
    Finset.analyticOnNhd_fun_prod _ fun i _ => ha i

/-- Ordered parameter coordinates with one more upper than lower entry. -/
private abbrev BalancedParameterVector (q : ℕ) := (Fin (q + 1) → ℂ) × (Fin q → ℂ)

/-- The balanced companion matrix depends analytically on the regular data. -/
private theorem analyticOnNhd_balancedThetaMatrix {q : ℕ} (i j : Fin (q + 1)) :
    AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ =>
      balancedThetaMatrix (q + 1) (parametersOfFin X.1.1) (parametersOfFin X.1.2) X.2 i j)
      (univ ×ˢ hypergeometricArgumentDomain) := by
  let S : Set (BalancedParameterVector q × ℂ) := univ ×ˢ hypergeometricArgumentDomain
  have hS : IsOpen S := isOpen_univ.prod isOpen_hypergeometricArgumentDomain
  have ha (l : Fin (q + 1)) : AnalyticOnNhd ℂ
      (fun X : BalancedParameterVector q × ℂ => X.1.1 l) S :=
    (show Differentiable ℂ (fun X : BalancedParameterVector q × ℂ => X.1.1 l) by
      fun_prop).differentiableOn.analyticOnNhd_of_finiteDimensional hS
  have hb (l : Fin q) : AnalyticOnNhd ℂ
      (fun X : BalancedParameterVector q × ℂ => X.1.2 l - 1) S :=
    (show Differentiable ℂ (fun X : BalancedParameterVector q × ℂ => X.1.2 l - 1) by
      fun_prop).differentiableOn.analyticOnNhd_of_finiteDimensional hS
  have hz : AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ => X.2) S :=
    fun X _ => (ContinuousLinearMap.snd ℂ (BalancedParameterVector q) ℂ).analyticAt X
  have hP := analyticOnNhd_thetaPolynomial_coeff (fun X : BalancedParameterVector q × ℂ => X.1.1)
    ha j.isLt.le
  have hQ : AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ =>
      (thetaPolynomialLower (parametersOfFin X.1.2)).coeff j.val) S := by
    cases hj : j.val with
    | zero => simpa only [thetaPolynomialLower, Polynomial.coeff_X_mul_zero] using
        (analyticOnNhd_const (s := S) (v := (0 : ℂ)))
    | succ k =>
      have hk : k ≤ q := by have := j.isLt; omega
      have hh := analyticOnNhd_thetaPolynomial_coeff
        (fun X : BalancedParameterVector q × ℂ => fun l => X.1.2 l - 1) hb hk
      simpa only [thetaPolynomialLower, Polynomial.coeff_X_mul, thetaPolynomialUpper,
        parametersOfFin, Multiset.map_coe, List.map_ofFn, List.map_map, Function.comp_def]
        using hh
  dsimp only [balancedThetaMatrix]
  split_ifs
  · exact hz.inv fun X hX => hX.2.1
  · exact analyticOnNhd_const
  · exact ((hz.mul hP).sub hQ).div (hz.mul (analyticOnNhd_const.sub hz))
      fun X hX => mul_ne_zero hX.2.1 (sub_ne_zero.mpr hX.2.2.symm)

/-- The regularized balanced Euler jet varies analytically with the parameters. -/
private theorem analyticOnNhd_balanced_theta_jet (q : ℕ) (j : ℕ) :
    AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ =>
      (eulerTheta^[j] (regularizedHGFun (parametersOfFin X.1.1) (parametersOfFin X.1.2))) X.2)
      (univ ×ˢ ball (0 : ℂ) 1) := by
  induction j with
  | zero =>
    intro X hX
    simpa only [Function.iterate_zero, id_eq] using
      analyticAt_regularizedHGFun_joint (p := q + 1) (q := q) le_rfl X
        (fun _ => mem_ball_zero_iff.mp hX.2)
  | succ j ih =>
    let F (P : BalancedParameterVector q) (z : ℂ) :=
      (eulerTheta^[j] (regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2))) z
    have hz : AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ => X.2)
        (univ ×ˢ ball (0 : ℂ) 1) :=
      fun X _ => (ContinuousLinearMap.snd ℂ (BalancedParameterVector q) ℂ).analyticAt X
    have hF := analyticOnNhd_partial_iteratedDeriv (A := F) isOpen_ball ih 1
    simpa only [Function.iterate_succ_apply', eulerTheta, iteratedDeriv_one, F] using hz.mul hF

/-- Continuation in one coordinate transports the initial solution. -/
private theorem continuation_along_coordinate {n : ℕ} {W : ℝ → ℂ → Fin n → ℂ}
    {γ : ℝ → ℂ} (hW : TauCeti.IsAnalyticContinuationAlong W γ (Icc 0 1)) (i : Fin n) :
    TauCeti.IsAnalyticContinuationAlong (fun t z => W t z i) γ (Icc 0 1) := by
  refine ⟨hW.continuousOn, fun t ht => analyticAt_pi_iff.mp (hW.analyticAt t ht) i, ?_⟩
  intro t ht
  exact (hW.locallyEq t ht).mono fun u hu => hu.mono fun z hz => congrFun hz i

/-- The regularized jet equation holds locally around regular arguments. -/
private theorem eventually_hasDerivAt_regularizedThetaJet {n : ℕ} {a b : Multiset ℂ}
    (hn : n = b.card + 1) (h : a.card = b.card + 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ hypergeometricArgumentDomain) (hz₀' : ‖z₀‖ < 1) :
    ∀ᶠ z in 𝓝 z₀, HasDerivAt (regularizedThetaJet n a b)
      ((balancedThetaMatrix n a b z).mulVecCLM (regularizedThetaJet n a b z)) z := by
  filter_upwards [isOpen_hypergeometricArgumentDomain.mem_nhds hz₀,
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀')] with z hz hz'
  rw [Matrix.mulVecCLM_apply]
  exact hasDerivAt_regularizedThetaJet hn h hz (mem_ball_zero_iff.mp hz')

/-- The balanced matrix is differentiable away from its argument singularities. -/
private theorem differentiableOn_balancedThetaMatrix {n : ℕ} (a b : Multiset ℂ)
    (i j : Fin n) :
    DifferentiableOn ℂ (fun z => balancedThetaMatrix n a b z i j) hypergeometricArgumentDomain := by
  dsimp only [balancedThetaMatrix]
  split_ifs
  · exact differentiableOn_id.inv fun z hz => hz.1
  · exact differentiableOn_const 0
  · have hnum : DifferentiableOn ℂ (fun z : ℂ =>
        z * (thetaPolynomialUpper a).coeff j.val - (thetaPolynomialLower b).coeff j.val)
        hypergeometricArgumentDomain :=
      (differentiableOn_id.mul_const _).sub (differentiableOn_const _)
    have hden : DifferentiableOn ℂ (fun z : ℂ => z * (1 - z)) hypergeometricArgumentDomain :=
      differentiableOn_id.mul ((differentiableOn_const _).sub differentiableOn_id)
    exact hnum.div hden fun z hz => mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2.symm)

/-- General branches continue along every path avoiding the possible finite singularities zero and
one. -/
theorem generalizedHypergeometric_continuation_along {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 ∧ γ t ≠ 1) (h0 : ‖γ 0‖ < 1) :
    ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
      F 0 =ᶠ[𝓝 (γ 0)] Complex.regularizedHGFun a b := by
  let n := b.card + 1
  let A (_ : ℂ) (z : ℂ) := (balancedThetaMatrix n a b z).mulVecCLM
  have ha : AnalyticOnNhd ℂ (A 0) hypergeometricArgumentDomain :=
    (Matrix.differentiableOn_mulVecCLM (differentiableOn_balancedThetaMatrix a b)).analyticOnNhd
      isOpen_hypergeometricArgumentDomain
  have hjoint : AnalyticOnNhd ℂ (fun X : ℂ × ℂ => A X.1 X.2)
      (univ ×ˢ hypergeometricArgumentDomain) := by
    intro X hX
    exact (ha X.2 hX.2).comp (f := Prod.snd) ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt X)
  have hγU : MapsTo γ (Icc 0 1) hypergeometricArgumentDomain := hs
  have hzero := hγU (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  obtain ⟨W, hW, hW0, -⟩ := exists_operator_continuation_family_along
    isOpen_hypergeometricArgumentDomain hjoint γ hc hγU (fun _ => regularizedThetaJet n a b)
    (fun _ => eventually_hasDerivAt_regularizedThetaJet rfl h hzero h0) (differentiable_const _)
  let i₀ : Fin n := ⟨0, Nat.succ_pos _⟩
  exact ⟨fun t z => W 0 t z i₀, continuation_along_coordinate (hW 0) i₀,
    (hW0 0).mono fun _ hz => congrFun hz i₀⟩

/-- Every fixed analytically continued regularized branch is jointly entire in its parameters. -/
@[dlmf 16.2.E5]
theorem differentiable_generalizedContinued_parameter {q : ℕ} (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc
    0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 ∧ γ t ≠ 1) (h0 : ‖γ 0‖ < 1)
    (F : ((Fin (q + 1) → ℂ) × (Fin q → ℂ)) → ℝ → ℂ → ℂ)
    (hF : ∀ P, TauCeti.IsAnalyticContinuationAlong (F P) γ (Icc 0 1) ∧
      F P 0 =ᶠ[𝓝 (γ 0)] Complex.regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2)) :
    Differentiable ℂ (fun P => F P 1 (γ 1)) := by
  let A (P : BalancedParameterVector q) (z : ℂ) :=
    (balancedThetaMatrix (q + 1) (parametersOfFin P.1) (parametersOfFin P.2) z).mulVecCLM
  have ha : AnalyticOnNhd ℂ (fun X : BalancedParameterVector q × ℂ => A X.1 X.2)
      (univ ×ˢ hypergeometricArgumentDomain) :=
    (Matrix.differentiableOn_mulVecCLM fun i j =>
      (analyticOnNhd_balancedThetaMatrix i j).differentiableOn).analyticOnNhd_of_finiteDimensional
        (isOpen_univ.prod isOpen_hypergeometricArgumentDomain)
  let f (P : BalancedParameterVector q) :=
    regularizedThetaJet (q + 1) (parametersOfFin P.1) (parametersOfFin P.2)
  have hγU : MapsTo γ (Icc 0 1) hypergeometricArgumentDomain := hs
  have hzero := hγU (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hseed (P : BalancedParameterVector q) :
      ∀ᶠ z in 𝓝 (γ 0), HasDerivAt (f P) (A P z (f P z)) z :=
    eventually_hasDerivAt_regularizedThetaJet (by simp [parametersOfFin])
      (by simp [parametersOfFin]) hzero h0
  have hparam : Differentiable ℂ (fun P : BalancedParameterVector q => f P (γ 0)) := by
    apply differentiable_pi.mpr
    intro i P
    have hc' : AnalyticAt ℂ (fun Q : BalancedParameterVector q => (Q, γ 0)) P := by fun_prop
    exact (((analyticOnNhd_balanced_theta_jet q i.val) (P, γ 0)
      ⟨mem_univ _, mem_ball_zero_iff.mpr h0⟩).comp
        (f := fun Q : BalancedParameterVector q => (Q, γ 0)) hc').differentiableAt
  obtain ⟨W, hW, hW0, hd⟩ := exists_operator_continuation_family_along
    isOpen_hypergeometricArgumentDomain ha γ hc hγU f hseed hparam
  let i₀ : Fin (q + 1) := ⟨0, Nat.succ_pos _⟩
  have he (P : BalancedParameterVector q) : F P 1 (γ 1) = W P 1 (γ 1) i₀ := by
    refine (hF P).1.eq_of_eventuallyEq (continuation_along_coordinate (hW P) i₀)
      (convex_Icc 0 1).isPreconnected (a := 0) (by simp) (by simp) ?_
    have hW₀ : (fun z => W P 0 z i₀) =ᶠ[𝓝 (γ 0)]
        regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2) :=
      (hW0 P).mono fun _ hz => congrFun hz i₀
    exact (hF P).2.trans hW₀.symm
  rw [show (fun P => F P 1 (γ 1)) = fun P => W P 1 (γ 1) i₀ from funext he]
  exact differentiable_pi.mp hd i₀

end DLMF.Hypergeometric
