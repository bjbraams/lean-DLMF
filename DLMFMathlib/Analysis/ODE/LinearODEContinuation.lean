/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMFMathlib.Analysis.ODE.BallLinear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Continuation of linear ODE solution germs along paths

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorems 3.1–3.2,
pp. 145–147-5.06. A continuation is an actual compatible
family of local solution germs along the supplied path. This retains path choices
on multiply connected domains instead of assuming single-valuedness there.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace Complex

/-- Compatible analytic solution germs of `y''+py'+qy=0` along `γ`.
The local representatives agree near neighboring path points.
Olver, Chapter 5, Theorems 3.1–3.2. -/
def IsLinearSecondOrderContinuation (p q : ℂ → ℂ) (D : Set ℂ)
    (path : ℝ → ℂ) (F : ℝ → ℂ → ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D ∧ AnalyticAt ℂ (F t) (path t) ∧
    ∀ᶠ z in 𝓝 (path t), z ∈ D ∧
      iteratedDeriv 2 (F t) z + p z * deriv (F t) z + q z * F t z = 0) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
    F s =ᶠ[𝓝 (path s)] F t

/-- The local solution and neighboring-germ compatibility conditions. -/
theorem isLinearSecondOrderContinuation_iff (p q : ℂ → ℂ) (D : Set ℂ)
    (path : ℝ → ℂ) (F : ℝ → ℂ → ℂ) :
    IsLinearSecondOrderContinuation p q D path F ↔
      ((∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D ∧ AnalyticAt ℂ (F t) (path t) ∧
        ∀ᶠ z in 𝓝 (path t), z ∈ D ∧
          iteratedDeriv 2 (F t) z + p z * deriv (F t) z + q z * F t z = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
        F s =ᶠ[𝓝 (path s)] F t) := Iff.rfl

/-- A carried ODE solution jet is the canonical TauCeti analytic continuation of its
value germ. Olver, Chapter 5, Theorems 3.1–3.2. -/
theorem IsLinearSecondOrderContinuation.isAnalyticContinuationAlong
    {p q : ℂ → ℂ} {D : Set ℂ} {path : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
    (hF : IsLinearSecondOrderContinuation p q D path F)
    (hpath : ContinuousOn path (Icc (0 : ℝ) 1)) :
    TauCeti.IsAnalyticContinuationAlong F path (Icc (0 : ℝ) 1) where
  continuousOn := hpath
  analyticAt t ht := (hF.1 t ht).2.1
  locallyEq := hF.2

/-- A solution germ of `y'' + p y' + q y = 0` solves `y'' = (-p) y' + (-q) y`, the form used
by the uniqueness and existence theorems for analytic solutions. -/
theorem deriv_deriv_eq_of_iteratedDeriv_two {p q f : ℂ → ℂ} {z : ℂ}
    (h : iteratedDeriv 2 f z + p z * deriv f z + q z * f z = 0) :
    deriv (deriv f) z = -p z * deriv f z + -q z * f z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  linear_combination h

/-- Two continuations of solution germs of `y'' + p y' + q y = 0` along the same path with the
same initial value and derivative agree as germs at every point of the path.
Olver, Chapter 5, Theorem 3.1. -/
theorem IsLinearSecondOrderContinuation.eventuallyEq {p q : ℂ → ℂ} {D : Set ℂ}
    (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D) {path : ℝ → ℂ}
    (hpath : ContinuousOn path (Icc (0 : ℝ) 1)) {F G : ℝ → ℂ → ℂ}
    (hF : IsLinearSecondOrderContinuation p q D path F)
    (hG : IsLinearSecondOrderContinuation p q D path G)
    (h₀ : F 0 (path 0) = G 0 (path 0)) (h₁ : deriv (F 0) (path 0) = deriv (G 0) (path 0)) :
    ∀ t ∈ Icc (0 : ℝ) 1, F t =ᶠ[𝓝 (path t)] G t := by
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      (F s =ᶠ[𝓝 (path s)] G s ↔ F t =ᶠ[𝓝 (path t)] G t) := by
    intro t ht
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
      (((hF.1 t ht).2.1.eventually_analyticAt).and (hG.1 t ht).2.1.eventually_analyticAt)
    have hFB : AnalyticOnNhd ℂ (F t) (Metric.ball (path t) r) := fun z hz => (hB hz).1
    have hGB : AnalyticOnNhd ℂ (G t) (Metric.ball (path t) r) := fun z hz => (hB hz).2
    have hpre := (convex_ball (path t) r).isPreconnected
    filter_upwards [hF.2 t ht, hG.2 t ht,
      hpath t ht (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with s hFs hGs hsB
    constructor
    · intro h
      exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr)
        (hFB.eqOn_of_preconnected_of_eventuallyEq hGB hpre hsB (hFs.symm.trans (h.trans hGs)))
    · intro h
      have hE := hFB.eqOn_of_preconnected_of_eventuallyEq hGB hpre (Metric.mem_ball_self hr) h
      have hE' : F t =ᶠ[𝓝 (path s)] G t :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hsB) hE
      exact hFs.trans (hE'.trans hGs.symm)
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hQ0 : F 0 =ᶠ[𝓝 (path 0)] G 0 := by
    have hz := (hF.1 0 hmem).1
    refine ODE.eventuallyEq_of_eventuallyEq_ode (p := fun z => -p z) (q := fun z => -q z)
      (hF.1 0 hmem).2.1 (hG.1 0 hmem).2.1 (hp _ hz).neg.contDiffAt (hq _ hz).neg.contDiffAt
      ?_ ?_ h₀ h₁
    · exact (hF.1 0 hmem).2.2.mono fun z hz => deriv_deriv_eq_of_iteratedDeriv_two hz.2
    · exact (hG.1 0 hmem).2.2.mono fun z hz => deriv_deriv_eq_of_iteratedDeriv_two hz.2
  intro t ht
  exact (isPreconnected_Icc.induction₂' (fun x y => (F x =ᶠ[𝓝 (path x)] G x ↔
    F y =ᶠ[𝓝 (path y)] G y))
    (fun x hx => (hloc x hx).mono fun y hy => ⟨hy.symm, hy⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hmem ht).mp hQ0

/-- Two nonnegative reals at distance less than `1` have natural floors differing by at most
`1`. -/
theorem natFloor_le_natFloor_add_one {x y : ℝ} (hy : 0 ≤ y) (hxy : x < y + 1) :
    ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
  rw [← Nat.floor_add_one hy]
  exact Nat.floor_le_floor hxy.le

/-- Every continuous path in the ordinary domain carries a continuation of the solution germ
with prescribed initial value and derivative. It is built from solutions on discs of a fixed
radius centred at finitely many path points. Olver, Chapter 5, Theorem 3.1. -/
theorem exists_linearSecondOrderContinuation {D : Set ℂ} (hD : IsOpen D)
    {p q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D)
    {path : ℝ → ℂ} (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D) (a b : ℂ) :
    ∃ F : ℝ → ℂ → ℂ, IsLinearSecondOrderContinuation p q D path F ∧
      F 0 (path 0) = a ∧ deriv (F 0) (path 0) = b := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_Icc.image_of_continuousOn hpath).exists_thickening_subset_open hD
      (by rintro _ ⟨t, ht, rfl⟩; exact himage t ht)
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
  have hex : ∀ (i : ℕ) (w₀ w₁ : ℂ), ∃ w : ℂ → ℂ,
      DifferentiableOn ℂ w (Metric.ball (path (c i)) δ) ∧
      (∀ z ∈ Metric.ball (path (c i)) δ,
        HasDerivAt (deriv w) (-p z * deriv w z + -q z * w z) z) ∧
      w (path (c i)) = w₀ ∧ deriv w (path (c i)) = w₁ := fun i w₀ w₁ =>
    ODE.exists_ball_solution_linear_ode (hp.neg.differentiableOn.mono (hball _ (hc i)))
      (hq.neg.differentiableOn.mono (hball _ (hc i))) w₀ w₁
  choose sol hsolD hsolode hsol₀ hsol₁ using hex
  let W : ℕ → ℂ → ℂ := fun n => Nat.rec (sol 0 a b)
    (fun i Wi => sol (i + 1) (Wi (path (c (i + 1)))) (deriv Wi (path (c (i + 1))))) n
  have hWs : ∀ i, W (i + 1) = sol (i + 1) (W i (path (c (i + 1))))
      (deriv (W i) (path (c (i + 1)))) := fun i => rfl
  have hWD : ∀ i, DifferentiableOn ℂ (W i) (Metric.ball (path (c i)) δ) := by
    intro i; cases i with
    | zero => exact hsolD 0 a b
    | succ i => rw [hWs]; exact hsolD _ _ _
  have hWode : ∀ i, ∀ z ∈ Metric.ball (path (c i)) δ,
      HasDerivAt (deriv (W i)) (-p z * deriv (W i) z + -q z * W i z) z := by
    intro i; cases i with
    | zero => exact hsolode 0 a b
    | succ i => rw [hWs]; exact hsolode _ _ _
  have hWA : ∀ i, AnalyticOnNhd ℂ (W i) (Metric.ball (path (c i)) δ) := fun i =>
    (hWD i).analyticOnNhd Metric.isOpen_ball
  have hcdist : ∀ i, dist (c (i + 1)) (c i) < η := by
    intro i
    refine (abs_min_sub_min_le_max _ _ _ _).trans_lt ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), Nat.cast_succ, add_div, add_sub_cancel_left,
      abs_of_pos (by positivity)]
    linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hNpos]
  have hadj : ∀ i, EqOn (W (i + 1)) (W i)
      (Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ) := by
    intro i
    have hclose := hunif _ (hc (i + 1)) _ (hc i) (hcdist i)
    have hx₀ : path (c (i + 1)) ∈ Metric.ball (path (c (i + 1))) δ ∩ Metric.ball (path (c i)) δ :=
      ⟨Metric.mem_ball_self hδ, by rw [Metric.mem_ball]; linarith⟩
    have hz := hball _ (hc (i + 1)) (Metric.mem_ball_self hδ)
    refine ODE.eqOn_of_ode (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ((hWA (i + 1)).mono inter_subset_left) ((hWA i).mono inter_subset_right) hx₀
      (p := fun z => -p z) (q := fun z => -q z) (hp _ hz).neg.contDiffAt
      (hq _ hz).neg.contDiffAt (fun z hz => (hWode (i + 1) z hz.1).deriv)
      (fun z hz => (hWode i z hz.2).deriv) ?_ ?_
    · rw [hWs, hsol₀]
    · rw [hWs, hsol₁]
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
  refine ⟨fun t => W (idx t), ⟨fun t ht => ⟨himage t ht, hWA _ _ (hself t ht), ?_⟩,
    fun t ht => ?_⟩, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (hself t ht)] with z hz
    refine ⟨hball _ (hc _) hz, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hWode _ z hz).deriv]
    ring
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t
      (by positivity : (0 : ℝ) < 1 / N))] with s hs hst
    rw [Metric.mem_ball] at hst
    have hO : path s ∈ Metric.ball (path (c (idx s))) δ ∩ Metric.ball (path (c (idx t))) δ :=
      ⟨hself s hs, hcenter s hs t ht hst⟩
    have hnhds := (Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hO
    have hst' : |s * N - t * N| < 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos hNpos, ← lt_div_iff₀ hNpos, ← Real.dist_eq]; exact hst
    have h₁ : idx s ≤ idx t + 1 := natFloor_le_natFloor_add_one (by nlinarith [ht.1])
      (by linarith [(abs_lt.mp hst').2])
    have h₂ : idx t ≤ idx s + 1 := natFloor_le_natFloor_add_one (by nlinarith [hs.1])
      (by linarith [(abs_lt.mp hst').1])
    obtain h | h | h : idx s = idx t ∨ idx s = idx t + 1 ∨ idx t = idx s + 1 := by omega
    · simp only [h]; exact EventuallyEq.rfl
    · simp only [h] at hnhds ⊢
      exact Filter.eventually_of_mem hnhds (hadj (idx t))
    · simp only [h] at hnhds ⊢
      exact Filter.eventually_of_mem hnhds fun z hz => (hadj (idx s) ⟨hz.2, hz.1⟩).symm
  · have : c 0 = 0 := by simp [c]
    simpa [idx, W, this] using hsol₀ 0 a b
  · have : c 0 = 0 := by simp [c]
    simpa [idx, W, this] using hsol₁ 0 a b

/-- Every continuous path in the ordinary domain carries a unique continuation of the
specified initial solution germ. No simply-connectedness assumption is made.
Olver, Chapter 5, Theorem 3.1, pp. 145–146. -/
theorem existsUnique_linearSecondOrderContinuation {D : Set ℂ} (hD : IsOpen D)
    {p q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D)
    {path : ℝ → ℂ} (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D) (a b : ℂ) :
    ∃ F : ℝ → ℂ → ℂ, IsLinearSecondOrderContinuation p q D path F ∧
      F 0 (path 0) = a ∧ deriv (F 0) (path 0) = b ∧
      ∀ G : ℝ → ℂ → ℂ, IsLinearSecondOrderContinuation p q D path G →
        G 0 (path 0) = a → deriv (G 0) (path 0) = b →
        ∀ t ∈ Icc (0 : ℝ) 1, F t =ᶠ[𝓝 (path t)] G t := by
  obtain ⟨F, hF, ha, hb⟩ := exists_linearSecondOrderContinuation hD hp hq hpath himage a b
  exact ⟨F, hF, ha, hb, fun G hG hGa hGb =>
    hF.eventuallyEq hp hq hpath hG (ha.trans hGa.symm) (hb.trans hGb.symm)⟩

/-- Fixed-path continuation preserves holomorphic dependence of the value and its first
 two argument derivatives on a holomorphic parameter.
Olver, Chapter 5, Theorem 3.2, pp. 146–147. -/
theorem exists_linearSecondOrderContinuation_param_analytic {U D : Set ℂ}
    (hU : IsOpen U) (hD : IsOpen D) {p q : ℂ → ℂ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ D))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ D))
    (hpu : ∀ z ∈ D, AnalyticOnNhd ℂ (fun u => p u z) U)
    (hqu : ∀ z ∈ D, AnalyticOnNhd ℂ (fun u => q u z) U)
    (hpz : ∀ u ∈ U, AnalyticOnNhd ℂ (p u) D)
    (hqz : ∀ u ∈ U, AnalyticOnNhd ℂ (q u) D)
    {a b : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    {path : ℝ → ℂ} (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ D) :
    ∃ F : ℂ → ℝ → ℂ → ℂ,
      (∀ u ∈ U, IsLinearSecondOrderContinuation (p u) (q u) D path (F u) ∧
        F u 0 (path 0) = a u ∧ deriv (F u 0) (path 0) = b u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ 2,
        AnalyticOnNhd ℂ (fun u => iteratedDeriv j (F u t) (path t)) U := by
  sorry

end Complex
