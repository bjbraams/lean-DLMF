/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LinearODEContinuation
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Progressive Liouville–Green estimates on continued branches

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 11.1,
p. 222. A branch on a covering surface is represented
by actual compatible analytic germs along its path, using TauCeti's canonical
continuation predicate. No single-valued phase or fourth root on the original
domain is assumed. Finite and prescribed improper initial arcs are both retained.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace Complex

/-- Actual continued fourth-root, phase and control germs along a path. The algebraic
and differential branch relations hold in neighborhoods of its points.
Olver, Chapter 6, §11. -/
def IsLiouvilleGreenContinuation (f g : ℂ → ℂ) (path : ℝ → ℂ) (s : Set ℝ)
    (amplitude phase control : ℝ → ℂ → ℂ) : Prop :=
  TauCeti.IsAnalyticContinuationAlong amplitude path s ∧
    TauCeti.IsAnalyticContinuationAlong phase path s ∧
    TauCeti.IsAnalyticContinuationAlong control path s ∧
    ∀ t ∈ s, ∀ᶠ z in 𝓝 (path t),
      amplitude t z ^ 4 * f z = 1 ∧ deriv (phase t) z = (amplitude t z ^ 2)⁻¹ ∧
        deriv (control t) z = amplitude t z * deriv (deriv (amplitude t)) z -
          g z * amplitude t z ^ 2

/-- The defining compatible germs and local LG branch equations. -/
theorem isLiouvilleGreenContinuation_iff (f g : ℂ → ℂ) (path : ℝ → ℂ) (s : Set ℝ)
    (amplitude phase control : ℝ → ℂ → ℂ) :
    IsLiouvilleGreenContinuation f g path s amplitude phase control ↔
      TauCeti.IsAnalyticContinuationAlong amplitude path s ∧
        TauCeti.IsAnalyticContinuationAlong phase path s ∧
        TauCeti.IsAnalyticContinuationAlong control path s ∧
        ∀ t ∈ s, ∀ᶠ z in 𝓝 (path t),
          amplitude t z ^ 4 * f z = 1 ∧ deriv (phase t) z = (amplitude t z ^ 2)⁻¹ ∧
            deriv (control t) z = amplitude t z * deriv (deriv (amplitude t)) z -
              g z * amplitude t z ^ 2 := Iff.rfl

/-- Two nonvanishing fourth roots of the same function agree on a preconnected set where
they agree at one point. -/
theorem eqOn_of_pow_four_eq {U : Set ℂ} (hU : IsPreconnected U) {A B f : ℂ → ℂ}
    (hA : ContinuousOn A U) (hB : ContinuousOn B U) (hAf : ∀ z ∈ U, A z ^ 4 * f z = 1)
    (hBf : ∀ z ∈ U, B z ^ 4 * f z = 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h : A z₀ = B z₀) :
    EqOn A B U := by
  have hBne : ∀ z ∈ U, B z ≠ 0 := fun z hz he => by
    have := hBf z hz; rw [he] at this; simp at this
  have hT : MapsTo (fun z => A z / B z) U ({1, -1, I, -I} : Set ℂ) := by
    intro z hz
    have h4 : (A z / B z) ^ 4 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 (hBne z hz))]
      have h1 := hAf z hz; have h2 := hBf z hz
      have hf : f z ≠ 0 := fun he => by rw [he, mul_zero] at h1; exact zero_ne_one h1
      exact mul_right_cancel₀ hf (h1.trans h2.symm)
    set w := A z / B z
    have hfac : (w - 1) * (w + 1) * (w - I) * (w + I) = 0 := by
      linear_combination h4 + (1 - w ^ 2) * I_sq
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases mul_eq_zero.mp hfac with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))
  intro z hz
  have hc := hU.constant_of_mapsTo (Set.toFinite _).isDiscrete
    (hA.div hB hBne) hT hz hz₀
  rwa [Pi.div_apply, Pi.div_apply, h, div_self (hBne z₀ hz₀),
    div_eq_one_iff_eq (hBne z hz)] at hc

/-- On every disc in a zero-free analytic coefficient domain, the Liouville–Green data exist
with prescribed amplitude branch value and prescribed values of both primitives at the centre. -/
theorem exists_complexLiouvilleGreenData_ball {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball z₀ r)) (hg : AnalyticOnNhd ℂ g (Metric.ball z₀ r))
    (hne : ∀ z ∈ Metric.ball z₀ r, f z ≠ 0) {α : ℂ} (hα : α ^ 4 * f z₀ = 1) (ξ κ : ℂ) :
    ∃ A Ξ C : ℂ → ℂ, IsComplexLiouvilleGreenData f g A Ξ C (Metric.ball z₀ r) ∧
      A z₀ = α ∧ Ξ z₀ = ξ ∧ C z₀ = κ := by
  obtain ⟨A, Ξ, C, hd, hA, hΞ, hC⟩ := exists_complexLiouvilleGreenData Metric.isOpen_ball
    ((convex_ball z₀ r).isSimplyConnected ⟨z₀, Metric.mem_ball_self hr⟩)
    (Metric.mem_ball_self hr) hf hg hne hα
  refine ⟨A, fun z => Ξ z + ξ, fun z => C z + κ, ⟨hd.analytic_f, hd.analytic_g,
    hd.analytic_amplitude, fun z hz => (hd.analytic_phase z hz).add analyticAt_const,
    fun z hz => (hd.analytic_control z hz).add analyticAt_const, hd.amplitude_fourth_mul,
    fun z hz => ?_, fun z hz => ?_⟩, hA, by simp [hΞ], by simp [hC]⟩
  · rw [deriv_add_const]; exact hd.deriv_phase z hz
  · rw [deriv_add_const]; exact hd.deriv_control z hz

/-- Every path in an analytic zero-free coefficient domain carries its specified
fourth-root germ and the two normalized primitives. The domain may be multiply connected.
Olver, Chapter 6, §11. -/
theorem exists_liouvilleGreenContinuation {D : Set ℂ} (hD : IsOpen D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (hne : ∀ z ∈ D, f z ≠ 0) {path : ℝ → ℂ}
    (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    (him : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D)
    {a₀ : ℂ} (ha₀ : a₀ ^ 4 * f (path 0) = 1) :
    ∃ amplitude phase control : ℝ → ℂ → ℂ,
      IsLiouvilleGreenContinuation f g path (Icc 0 1) amplitude phase control ∧
      amplitude 0 (path 0) = a₀ ∧ phase 0 (path 0) = 0 ∧ control 0 (path 0) = 0 := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_Icc.image_of_continuousOn hpath).exists_thickening_subset_open hD
      (by rintro _ ⟨t, ht, rfl⟩; exact him t ht)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (path t) δ ⊆ D := fun t ht =>
    (Metric.ball_subset_thickening (mem_image_of_mem path ht) δ).trans hthick
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hpath) (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNη : 2 / (N : ℝ) < η := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hη] at hN; linarith
  set c : ℕ → ℝ := fun i => min ((i : ℝ) / N) 1
  have hc : ∀ i, c i ∈ Icc (0 : ℝ) 1 := fun i => ⟨le_min (by positivity) zero_le_one,
    min_le_right _ _⟩
  have hc0 : c 0 = 0 := by simp [c]
  have hex : ∀ (i : ℕ) (α ξ κ : ℂ), ∃ A Ξ C : ℂ → ℂ, α ^ 4 * f (path (c i)) = 1 →
      IsComplexLiouvilleGreenData f g A Ξ C (Metric.ball (path (c i)) δ) ∧
        A (path (c i)) = α ∧ Ξ (path (c i)) = ξ ∧ C (path (c i)) = κ := by
    intro i α ξ κ
    by_cases hα : α ^ 4 * f (path (c i)) = 1
    · obtain ⟨A, Ξ, C, h⟩ := exists_complexLiouvilleGreenData_ball hδ
        (hf.mono (hball _ (hc i))) (hg.mono (hball _ (hc i)))
        (fun z hz => hne z (hball _ (hc i) hz)) hα ξ κ
      exact ⟨A, Ξ, C, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hα⟩
  choose Asol Ξsol Csol hsol using hex
  let S : ℕ → ℂ × ℂ × ℂ := fun n => Nat.rec (a₀, 0, 0) (fun i x =>
    (Asol i x.1 x.2.1 x.2.2 (path (c (i + 1))), Ξsol i x.1 x.2.1 x.2.2 (path (c (i + 1))),
      Csol i x.1 x.2.1 x.2.2 (path (c (i + 1))))) n
  let A : ℕ → ℂ → ℂ := fun i => Asol i (S i).1 (S i).2.1 (S i).2.2
  let Ξ : ℕ → ℂ → ℂ := fun i => Ξsol i (S i).1 (S i).2.1 (S i).2.2
  let C : ℕ → ℂ → ℂ := fun i => Csol i (S i).1 (S i).2.1 (S i).2.2
  have hS : ∀ i, S (i + 1) = (A i (path (c (i + 1))), Ξ i (path (c (i + 1))),
      C i (path (c (i + 1)))) := fun i => rfl
  have hcdist : ∀ i, dist (path (c (i + 1))) (path (c i)) < δ / 2 := by
    intro i
    refine hunif _ (hc (i + 1)) _ (hc i) ((abs_min_sub_min_le_max _ _ _ _).trans_lt ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), Nat.cast_succ, add_div,
      add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hNpos]
  have hdata : ∀ i, IsComplexLiouvilleGreenData f g (A i) (Ξ i) (C i)
      (Metric.ball (path (c i)) δ) ∧ A i (path (c i)) = (S i).1 ∧
        Ξ i (path (c i)) = (S i).2.1 ∧ C i (path (c i)) = (S i).2.2 := by
    intro i
    refine hsol i _ _ _ ?_
    induction i with
    | zero => simpa [S, hc0] using ha₀
    | succ i ih =>
      rw [hS]
      exact (hsol i _ _ _ ih).1.amplitude_fourth_mul _
        (by rw [Metric.mem_ball]; linarith [hcdist i])
  have hadj : ∀ i, EqOn (A (i + 1)) (A i)
        (Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ) ∧
      EqOn (Ξ (i + 1)) (Ξ i)
        (Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ) ∧
      EqOn (C (i + 1)) (C i)
        (Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ) := by
    intro i
    set O := Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ
    have hO : IsOpen O := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hOc : IsPreconnected O := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hx₀ : path (c (i + 1)) ∈ O :=
      ⟨Metric.mem_ball_self hδ, by rw [Metric.mem_ball]; linarith [hcdist i]⟩
    obtain ⟨d₁, a₁, ξ₁, κ₁⟩ := hdata (i + 1)
    obtain ⟨d₀, -, -, -⟩ := hdata i
    rw [hS] at a₁ ξ₁ κ₁
    have hA : EqOn (A (i + 1)) (A i) O := eqOn_of_pow_four_eq hOc
      (d₁.analytic_amplitude.continuousOn.mono inter_subset_left)
      (d₀.analytic_amplitude.continuousOn.mono inter_subset_right)
      (fun z hz => d₁.amplitude_fourth_mul z hz.1) (fun z hz => d₀.amplitude_fourth_mul z hz.2)
      hx₀ a₁
    have hAe : ∀ z ∈ O, A (i + 1) =ᶠ[𝓝 z] A i := fun z hz =>
      Filter.eventually_of_mem (hO.mem_nhds hz) hA
    refine ⟨hA, hO.eqOn_of_deriv_eq hOc
      (d₁.analytic_phase.differentiableOn.mono inter_subset_left)
      (d₀.analytic_phase.differentiableOn.mono inter_subset_right) (fun z hz => ?_) hx₀ ξ₁,
      hO.eqOn_of_deriv_eq hOc
      (d₁.analytic_control.differentiableOn.mono inter_subset_left)
      (d₀.analytic_control.differentiableOn.mono inter_subset_right) (fun z hz => ?_) hx₀ κ₁⟩
    · rw [d₁.deriv_phase z hz.1, d₀.deriv_phase z hz.2, hA hz]
    · rw [d₁.deriv_control z hz.1, d₀.deriv_control z hz.2, hA hz,
        ((hAe z hz).deriv).deriv_eq]
  set idx : ℝ → ℕ := fun t => ⌊t * N⌋₊
  have hidx : ∀ t ∈ Icc (0 : ℝ) 1, dist t (c (idx t)) < 1 / N := by
    intro t ht
    have h₁ : (idx t : ℝ) ≤ t * N := Nat.floor_le (by nlinarith [ht.1])
    have h₂ : t * N < idx t + 1 := Nat.lt_floor_add_one _
    have hc' : c (idx t) = idx t / N := min_eq_left (by
      rw [div_le_one hNpos]; nlinarith [ht.2])
    rw [hc', Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, ← sub_eq_neg_add, div_sub_div_same, div_lt_iff₀ hNpos]; linarith
    · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNpos]; linarith
  have hcenter : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < 1 / N →
      path s ∈ Metric.ball (path (c (idx t))) δ := by
    intro s hs t ht hst
    have h := hunif _ hs _ (hc (idx t)) (by
      linarith [dist_triangle s t (c (idx t)), hidx t ht,
        (by ring : 1 / (N : ℝ) + 1 / N = 2 / N)])
    rw [Metric.mem_ball]; linarith
  have hself : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ Metric.ball (path (c (idx t))) δ := fun t ht =>
    hcenter t ht t ht (by rw [dist_self]; positivity)
  have hglue : ∀ G : ℕ → ℂ → ℂ, (∀ i, EqOn (G (i + 1)) (G i)
      (Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
        G (idx s) =ᶠ[𝓝 (path s)] G (idx t) := by
    intro G hG t ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t
      (by positivity : (0 : ℝ) < 1 / N))] with s hs hst
    rw [Metric.mem_ball] at hst
    have hO : path s ∈ Metric.ball (path (c (idx s))) δ ∩ Metric.ball (path (c (idx t))) δ :=
      ⟨hself s hs, hcenter s hs t ht hst⟩
    have hnhds := (Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hO
    have hst' : |s * N - t * N| < 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos hNpos, ← lt_div_iff₀ hNpos, ← Real.dist_eq]; exact hst
    have h₁ : idx s ≤ idx t + 1 := by
      rw [← Nat.floor_add_one (by nlinarith [ht.1])]
      exact Nat.floor_le_floor (by linarith [(abs_lt.mp hst').2])
    have h₂ : idx t ≤ idx s + 1 := by
      rw [← Nat.floor_add_one (by nlinarith [hs.1])]
      exact Nat.floor_le_floor (by linarith [(abs_lt.mp hst').1])
    obtain h | h | h : idx s = idx t ∨ idx s = idx t + 1 ∨ idx t = idx s + 1 := by omega
    · simp only [h]; exact EventuallyEq.rfl
    · simp only [h] at hnhds ⊢
      exact Filter.eventually_of_mem hnhds (hG (idx t))
    · simp only [h] at hnhds ⊢
      exact Filter.eventually_of_mem hnhds fun z hz => (hG (idx s) ⟨hz.2, hz.1⟩).symm
  have hd := fun t => (hdata (idx t)).1
  refine ⟨fun t => A (idx t), fun t => Ξ (idx t), fun t => C (idx t),
    ⟨⟨hpath, fun t ht => (hd t).analytic_amplitude _ (hself t ht),
      hglue A fun i => (hadj i).1⟩,
    ⟨hpath, fun t ht => (hd t).analytic_phase _ (hself t ht),
      hglue Ξ fun i => (hadj i).2.1⟩,
    ⟨hpath, fun t ht => (hd t).analytic_control _ (hself t ht),
      hglue C fun i => (hadj i).2.2⟩, fun t ht => ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (hself t ht)] with z hz
    exact ⟨(hd t).amplitude_fourth_mul z hz, (hd t).deriv_phase z hz,
      (hd t).deriv_control z hz⟩
  · simpa [idx, A, hc0, S] using (hdata 0).2.1
  · simpa [idx, Ξ, hc0, S] using (hdata 0).2.2.1
  · simpa [idx, C, hc0, S] using (hdata 0).2.2.2

/-- The finite-reference progressive estimate survives arbitrary continuation along
the actual path, including nontrivial monodromy of its coefficient roots and primitives.
Olver, Chapter 6, Theorem 11.1. -/
theorem exists_liouvilleGreenContinuation_error {D : Set ℂ} (hD : IsOpen D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    {path : ℝ → ℂ} (hpath : TauCeti.IsPiecewiseC1On path 0 1)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D)
    {A Ξ F : ℝ → ℂ → ℂ} (hdata : IsLiouvilleGreenContinuation f g path (Icc 0 1) A Ξ F)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hprogress : MonotoneOn (fun t => σ * (u * Ξ t (path t)).re) (Icc 0 1))
    (hvar : BoundedVariationOn (fun t => F t (path t)) (Icc 0 1)) :
    ∃ W ε : ℝ → ℂ → ℂ,
      IsLinearSecondOrderContinuation (fun _ => 0) (fun z => -(u ^ 2 * f z + g z)) D path W ∧
      TauCeti.IsAnalyticContinuationAlong ε path (Icc 0 1) ∧
      ε 0 (path 0) = 0 ∧ deriv (ε 0) (path 0) = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (path t),
        W t z = A t z * exp (σ * u * Ξ t z) * (1 + ε t z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖ε t (path t)‖ ≤
          Real.exp ((eVariationOn (fun s => F s (path s)) (Icc 0 t)).toReal / ‖u‖) - 1 ∧
        ‖A t (path t) ^ 2 * deriv (ε t) (path t) / u‖ ≤
          Real.exp ((eVariationOn (fun s => F s (path s)) (Icc 0 t)).toReal / ‖u‖) - 1) := by
  sorry

/-- A prescribed improper progressive initial arc gives continued solution/error germs,
zero endpoint errors, and every initial-tail variation bound on its covering branch.
Olver, Chapter 6, Theorem 11.1. -/
theorem exists_liouvilleGreenContinuation_endpoint_error {D : Set ℂ} (hD : IsOpen D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    {path : ℝ → ℂ} (hpath : ContinuousOn path (Ioc (0 : ℝ) 1))
    (hregular : ∀ t ∈ Ioo (0 : ℝ) 1, TauCeti.IsPiecewiseC1On path t 1)
    (him : ∀ t ∈ Ioc (0 : ℝ) 1, path t ∈ D)
    {A Ξ F : ℝ → ℂ → ℂ} (hdata : IsLiouvilleGreenContinuation f g path (Ioc 0 1) A Ξ F)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hprogress : MonotoneOn (fun t => σ * (u * Ξ t (path t)).re) (Ioc 0 1))
    (hinitial : Tendsto (fun t => σ * (u * Ξ t (path t)).re) (𝓝[>] 0) atBot)
    (hvar : BoundedVariationOn (fun t => F t (path t)) (Ioc 0 1)) :
    ∃ W ε : ℝ → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong W path (Ioc 0 1) ∧
      TauCeti.IsAnalyticContinuationAlong ε path (Ioc 0 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (path t),
        deriv (deriv (W t)) z = (u ^ 2 * f z + g z) * W t z ∧
        W t z = A t z * exp (σ * u * Ξ t z) * (1 + ε t z)) ∧
      Tendsto (fun t => ε t (path t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => A t (path t) ^ 2 * deriv (ε t) (path t) / u) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖ε t (path t)‖ ≤
          Real.exp ((eVariationOn (fun s => F s (path s)) (Ioc 0 t)).toReal / ‖u‖) - 1 ∧
        ‖A t (path t) ^ 2 * deriv (ε t) (path t) / u‖ ≤
          Real.exp ((eVariationOn (fun s => F s (path s)) (Ioc 0 t)).toReal / ‖u‖) - 1 := by
  sorry

end Complex
