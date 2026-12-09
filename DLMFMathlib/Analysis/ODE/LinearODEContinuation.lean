/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMFMathlib.Analysis.ODE.BallLinear
import DLMFMathlib.Analysis.ODE.ParameterDependence
import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive

/-!
# Continuation of linear ODE solution germs along paths

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorems 3.1–3.2,
pp. 145–147-5.06. A continuation is an actual compatible
family of local solution germs along the supplied path. This retains path choices
on multiply connected domains instead of assuming single-valuedness there.
On a simply connected domain the analytic monodromy theorem gives a global solution.
The parameter argument uses `ODE.differentiable_complex_parametric_linear_ode`,
which is based on TauCeti's Dyson propagator, on straight segments in discs.
TauCeti's uniqueness of analytic continuation identifies these disc solutions with
solution germs along connected subpaths.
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

/-- The parameter-analytic initial jet of a holomorphic second-order equation on a convex domain
propagates along any straight segment in the domain. -/
private theorem analyticOnNhd_solution_jet_of_convex {U D : Set ℂ}
    (hU : IsOpen U) (hD : IsOpen D) (hconv : Convex ℝ D) {p q w : ℂ → ℂ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ D))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ D))
    (hpu : ∀ z ∈ D, DifferentiableOn ℂ (fun u => p u z) U)
    (hqu : ∀ z ∈ D, DifferentiableOn ℂ (fun u => q u z) U)
    (hw : ∀ u ∈ U, DifferentiableOn ℂ (w u) D)
    (hode : ∀ u ∈ U, ∀ z ∈ D,
      HasDerivAt (deriv (w u)) (-p u z * deriv (w u) z + -q u z * w u z) z)
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ D) (hz₁ : z₁ ∈ D)
    (h₀ : AnalyticOnNhd ℂ (fun u => w u z₀) U)
    (h₁ : AnalyticOnNhd ℂ (fun u => deriv (w u) z₀) U) :
    AnalyticOnNhd ℂ (fun u => w u z₁) U ∧ AnalyticOnNhd ℂ (fun u => deriv (w u) z₁) U := by
  by_cases he : z₁ = z₀
  · simpa only [he] using And.intro h₀ h₁
  let d := z₁ - z₀
  let γ : ℝ → ℂ := fun t => z₀ + (t : ℂ) * d
  have hγ : MapsTo γ (Icc 0 1) D := by
    intro t ht
    have H := hconv hz₀ hz₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert H using 1
    simp only [γ, d, real_smul, ofReal_sub, ofReal_one]
    ring
  have hγ₀ : γ 0 = z₀ := by simp [γ]
  have hγ₁ : γ 1 = z₁ := by simp [γ, d]
  let W : ℂ → ℝ → ℂ := fun u t => w u (γ t)
  let V : ℂ → ℝ → ℂ := fun u t => d * deriv (w u) (γ t)
  have hg (t : ℝ) : HasDerivAt (fun s : ℂ => z₀ + s * d) d (t : ℂ) := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add z₀
  have hE : ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (W u) (V u t) (Icc 0 1) t ∧
      HasDerivWithinAt (V u) (-(d * p u (γ t)) * V u t - (d ^ 2 * q u (γ t)) * W u t)
        (Icc 0 1) t := by
    intro u hu t ht
    have hz := hγ ht
    constructor
    · have h := (hw u hu _ hz).differentiableAt (hD.mem_nhds hz)
      simpa only [W, V, γ, Function.comp_def, mul_comm] using
        ((h.hasDerivAt.comp (t : ℂ) (hg t)).comp_ofReal).hasDerivWithinAt
    · have h := ((((hode u hu _ hz).comp (t : ℂ) (hg t)).comp_ofReal).const_mul d)
      refine h.hasDerivWithinAt.congr_deriv ?_
      dsimp only [W, V, γ]
      ring
  have hmap : MapsTo (fun ut : ℂ × ℝ => (ut.1, γ ut.2)) (U ×ˢ Icc 0 1) (U ×ˢ D) :=
    fun _ ht => ⟨ht.1, hγ ht.2⟩
  have hmapc : Continuous (fun ut : ℂ × ℝ => (ut.1, γ ut.2)) := by unfold γ; fun_prop
  have hinit : DifferentiableOn ℂ (fun u => W u 0) U := by
    simpa only [W, hγ₀] using h₀.differentiableOn
  have hinit' : DifferentiableOn ℂ (fun u => V u 0) U := by
    simpa only [V, hγ₀] using h₁.differentiableOn.const_mul d
  obtain ⟨hW, hV, -⟩ := ODE.differentiable_complex_parametric_linear_ode hU
    (show (0 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
    (p := fun u t => d * p u (γ t)) (q := fun u t => d ^ 2 * q u (γ t))
    ((hp.comp hmapc.continuousOn hmap).const_mul d)
    ((hq.comp hmapc.continuousOn hmap).const_mul (d ^ 2))
    (fun t ht => (hpu _ (hγ ht)).const_mul d)
    (fun t ht => (hqu _ (hγ ht)).const_mul (d ^ 2))
    hinit hinit' hE 1 (by simp)
  have hd : d ≠ 0 := sub_ne_zero.mpr he
  refine ⟨?_, ?_⟩
  · simpa only [W, hγ₁] using hW.analyticOnNhd hU
  · apply DifferentiableOn.analyticOnNhd _ hU
    refine (hV.const_mul d⁻¹).congr fun u _ => ?_
    dsimp only [V]
    rw [hγ₁, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- Continuation germs on a connected subpath of a fixed disc agree with one solution on that
whole disc, with initial data at the centre for each parameter. -/
private theorem exists_ball_solution_matching_subpath {U D : Set ℂ} {J : Set ℝ}
    {p q : ℂ → ℂ → ℂ} {path : ℝ → ℂ} {F : ℂ → ℝ → ℂ → ℂ} {t₀ : ℝ} {r : ℝ}
    (hB : Metric.ball (path t₀) r ⊆ D) (hJ : J ⊆ Icc (0 : ℝ) 1) (hconn : IsPreconnected J)
    (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    (hmap : MapsTo path J (Metric.ball (path t₀) r)) (ht₀ : t₀ ∈ J)
    (hpz : ∀ u ∈ U, AnalyticOnNhd ℂ (p u) D) (hqz : ∀ u ∈ U, AnalyticOnNhd ℂ (q u) D)
    (hF : ∀ u ∈ U, IsLinearSecondOrderContinuation (p u) (q u) D path (F u)) :
    ∃ w : ℂ → ℂ → ℂ, ∀ u ∈ U,
      DifferentiableOn ℂ (w u) (Metric.ball (path t₀) r) ∧
      (∀ z ∈ Metric.ball (path t₀) r,
        HasDerivAt (deriv (w u)) (-p u z * deriv (w u) z + -q u z * w u z) z) ∧
      ∀ t ∈ J, F u t =ᶠ[𝓝 (path t)] w u := by
  have hex (u : ℂ) : ∃ w : ℂ → ℂ, u ∈ U →
      DifferentiableOn ℂ w (Metric.ball (path t₀) r) ∧
      (∀ z ∈ Metric.ball (path t₀) r,
        HasDerivAt (deriv w) (-p u z * deriv w z + -q u z * w z) z) ∧
      ∀ t ∈ J, F u t =ᶠ[𝓝 (path t)] w := by
    by_cases hu : u ∈ U
    · obtain ⟨w, hw, hwode, ha, hb⟩ := ODE.exists_ball_solution_linear_ode
        ((hpz u hu).neg.differentiableOn.mono hB) ((hqz u hu).neg.differentiableOn.mono hB)
        (F u t₀ (path t₀)) (deriv (F u t₀) (path t₀))
      have hz := hmap ht₀
      have hd : path t₀ ∈ D := hB hz
      have hnear : ∀ᶠ z in 𝓝 (path t₀), z ∈ Metric.ball (path t₀) r :=
        Metric.isOpen_ball.mem_nhds hz
      have hF0 := (hF u hu).1 t₀ (hJ ht₀)
      have he : F u t₀ =ᶠ[𝓝 (path t₀)] w :=
        ODE.eventuallyEq_of_eventuallyEq_ode (p := fun z => -p u z) (q := fun z => -q u z)
          hF0.2.1 (hw.analyticOnNhd Metric.isOpen_ball _ hz)
          ((hpz u hu _ hd).neg.contDiffAt) ((hqz u hu _ hd).neg.contDiffAt)
          (hF0.2.2.mono fun _ hz => deriv_deriv_eq_of_iteratedDeriv_two hz.2)
          (hnear.mono fun z hz => (hwode z hz).deriv) ha.symm hb.symm
      refine ⟨w, fun _ => ⟨hw, hwode, fun t ht => ?_⟩⟩
      exact (((hF u hu).isAnalyticContinuationAlong hpath).mono hJ).eventuallyEq_of_mapsTo
        hconn Metric.isOpen_ball hw hmap ht₀ ht he
    · exact ⟨0, fun h => (hu h).elim⟩
  choose w hw using hex
  exact ⟨w, hw⟩

/-- The parameter analyticity of the value and derivative of a continued solution is locally
constant along the path. On a fixed disc, the jet can be transported in either direction. -/
private theorem eventually_analyticOnNhd_continuation_jet_iff {U D : Set ℂ}
    (hU : IsOpen U) (hD : IsOpen D) {path : ℝ → ℂ} {p q : ℂ → ℂ → ℂ}
    (hp : ContinuousOn (Function.uncurry p) (U ×ˢ D))
    (hq : ContinuousOn (Function.uncurry q) (U ×ˢ D))
    (hpu : ∀ z ∈ D, DifferentiableOn ℂ (fun u => p u z) U)
    (hqu : ∀ z ∈ D, DifferentiableOn ℂ (fun u => q u z) U)
    (hpz : ∀ u ∈ U, AnalyticOnNhd ℂ (p u) D) (hqz : ∀ u ∈ U, AnalyticOnNhd ℂ (q u) D)
    (hpath : ContinuousOn path (Icc (0 : ℝ) 1))
    {F : ℂ → ℝ → ℂ → ℂ}
    (hF : ∀ u ∈ U, IsLinearSecondOrderContinuation (p u) (q u) D path (F u))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htD : path t ∈ D) :
    let P (t : ℝ) := AnalyticOnNhd ℂ (fun u => F u t (path t)) U ∧
      AnalyticOnNhd ℂ (fun u => deriv (F u t) (path t)) U
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, P s ↔ P t := by
  intro P
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hD (path t) htD
  obtain ⟨δ, hδ, hmap⟩ := Metric.mem_nhdsWithin_iff.mp
    (hpath t ht (Metric.ball_mem_nhds (path t) hr))
  let J := Metric.ball t δ ∩ Icc (0 : ℝ) 1
  have htJ : t ∈ J := ⟨Metric.mem_ball_self hδ, ht⟩
  have hconn : IsPreconnected J := ((convex_ball _ _).inter (convex_Icc 0 1)).isPreconnected
  obtain ⟨w, hw⟩ := exists_ball_solution_matching_subpath hB inter_subset_right hconn
    hpath hmap htJ hpz hqz hF
  have hJ : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, s ∈ J :=
    Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩
  have he (s : ℝ) (hs : s ∈ J) :
      EqOn (fun u => F u s (path s)) (fun u => w u (path s)) U ∧
      EqOn (fun u => deriv (F u s) (path s)) (fun u => deriv (w u) (path s)) U :=
    ⟨fun u hu => ((hw u hu).2.2 s hs).eq_of_nhds,
      fun u hu => ((hw u hu).2.2 s hs).deriv_eq⟩
  have htransfer (s v : ℝ) (hs : s ∈ J) (hv : v ∈ J) (ha : P s) : P v := by
    obtain ⟨h₀, h₁⟩ := analyticOnNhd_solution_jet_of_convex hU Metric.isOpen_ball
      (convex_ball _ _) (hp.mono (prod_mono_right hB)) (hq.mono (prod_mono_right hB))
      (fun z hz => hpu z (hB hz)) (fun z hz => hqu z (hB hz))
      (fun u hu => (hw u hu).1) (fun u hu => (hw u hu).2.1)
      (hmap hs) (hmap hv) (ha.1.congr hU (he s hs).1) (ha.2.congr hU (he s hs).2)
    exact ⟨h₀.congr hU (he v hv).1.symm, h₁.congr hU (he v hv).2.symm⟩
  exact hJ.mono fun s hs => ⟨htransfer s t hs htJ, htransfer t s htJ hs⟩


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
  classical
  have hex (u : ℂ) : ∃ f : ℝ → ℂ → ℂ, u ∈ U →
      IsLinearSecondOrderContinuation (p u) (q u) D path f ∧
      f 0 (path 0) = a u ∧ deriv (f 0) (path 0) = b u := by
    by_cases hu : u ∈ U
    · obtain ⟨f, hf⟩ := exists_linearSecondOrderContinuation hD
        (hpz u hu) (hqz u hu) hpath himage (a u) (b u)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose F hF using hex
  let P (t : ℝ) := AnalyticOnNhd ℂ (fun u => F u t (path t)) U ∧
    AnalyticOnNhd ℂ (fun u => deriv (F u t) (path t)) U
  have hP₀ : P 0 :=
    ⟨ha.congr hU (fun u hu => (hF u hu).2.1.symm),
      hb.congr hU (fun u hu => (hF u hu).2.2.symm)⟩
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P t := by
    have hl (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] s, P v = P s :=
      (eventually_analyticOnNhd_continuation_jet_iff hU hD hp hq
        (fun z hz => (hpu z hz).differentiableOn) (fun z hz => (hqu z hz).differentiableOn)
        hpz hqz hpath (fun u hu => (hF u hu).1) hs (himage s hs)).mono fun _ h => propext h
    exact (isPreconnected_Icc.apply_eq_of_eventually_eq hl (by simp : (0 : ℝ) ∈ Icc 0 1) ht) ▸ hP₀
  refine ⟨F, hF, fun t ht j hj => ?_⟩
  obtain ⟨hv, hd⟩ := hP t ht
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hv
  · simpa only [iteratedDeriv_one] using hd
  · refine (((hpu _ (himage t ht)).mul hd).add ((hqu _ (himage t ht)).mul hv)).neg.congr hU ?_
    intro u hu
    have e := (((hF u hu).1.1 t ht).2.2.self_of_nhds).2
    simp only [Pi.neg_apply, Pi.add_apply]
    linear_combination -e

end Complex

namespace ODE

/-- A holomorphic second-order linear equation on a simply connected open set admits
a holomorphic solution for each prescribed initial value and first derivative. -/
theorem exists_analytic_solution_linear_ode {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (a b : ℂ) : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f D ∧
      (∀ z ∈ D, deriv (deriv f) z = p z * deriv f z + q z * f z) ∧
      f z₀ = a ∧ deriv f z₀ = b := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  obtain ⟨g, hg, hgode, hg₀, hg₁⟩ :=
    exists_ball_solution_linear_ode (hp.differentiableOn.mono hball)
      (hq.differentiableOn.mono hball) a b
  have hgB : AnalyticAt ℂ g z₀ :=
    hg.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self hr)
  have hgode' : ∀ᶠ z in 𝓝 z₀, deriv (deriv g) z = p z * deriv g z + q z * g z :=
    (Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds z₀ hr)).mono fun _ hz => (hgode _ hz).deriv
  have hinside : TauCeti.ContinuesInside g D z₀ := .of_forall fun c hc hcD hc₀ => by
    let π := Set.projIcc (0 : ℝ) 1 zero_le_one
    let γ := c ∘ π
    have hγ : Continuous γ := hc.comp continuous_projIcc
    have hγ₀ : γ 0 = z₀ := by simpa [γ, π] using hc₀
    obtain ⟨F, hF, hF₀, hF₁⟩ := Complex.exists_linearSecondOrderContinuation hD hp.neg
      hq.neg hγ.continuousOn (fun t _ => hcD (π t)) a b
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hfB := (hF.1 0 h0).2.1
    have hfode := (hF.1 0 h0).2.2.mono fun _ hz => by
      simpa only [Pi.neg_apply, neg_neg] using
        Complex.deriv_deriv_eq_of_iteratedDeriv_two hz.2
    rw [hγ₀] at hfB hfode hF₀ hF₁
    have he := eventuallyEq_of_eventuallyEq_ode hfB hgB (hp _ hz₀).contDiffAt
      (hq _ hz₀).contDiffAt hfode hgode' (hF₀.trans hg₀.symm) (hF₁.trans hg₁.symm)
    apply TauCeti.continuesAlong_iff_exists.mpr
    refine ⟨F ∘ Subtype.val, ?_, ?_⟩
    · simpa only [Function.comp_def, γ, π, projIcc_of_mem _ (Subtype.property _)] using
        (hF.isAnalyticContinuationAlong hγ.continuousOn).reparam
          continuous_subtype_val.continuousOn (fun t _ => t.property)
    · have hcoe : ((0 : unitInterval) : ℝ) = 0 := rfl
      simpa only [Function.comp_apply, hc₀, hcoe] using he
  obtain ⟨f, hf, he⟩ := hinside.exists_analyticOnNhd hD hsc hz₀
  refine ⟨f, hf, ?_, he.eq_of_nhds.trans hg₀, he.deriv_eq.trans hg₁⟩
  have hfode : ∀ᶠ z in 𝓝 z₀, deriv (deriv f) z = p z * deriv f z + q z * f z := by
    filter_upwards [he, he.deriv, he.deriv.deriv, hgode'] with z h₀ h₁ h₂ hode
    change f z = g z at h₀
    change deriv f z = deriv g z at h₁
    change deriv (deriv f) z = deriv (deriv g) z at h₂
    rwa [h₂, h₁, h₀]
  exact hf.deriv.deriv.eqOn_of_preconnected_of_eventuallyEq
    ((hp.mul hf.deriv).add (hq.mul hf)) hsc.isPathConnected.isConnected.isPreconnected hz₀ hfode

/-- A holomorphic second-order equation with a source and no first derivative term
has a holomorphic solution for each prescribed initial jet on a simply connected domain. -/
theorem exists_analytic_solution_inhomogeneous_ode {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {q r : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q D) (hr : AnalyticOnNhd ℂ r D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (a b : ℂ) : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f D ∧
      (∀ z ∈ D, deriv (deriv f) z = q z * f z + r z) ∧ f z₀ = a ∧ deriv f z₀ = b := by
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) D := analyticOnNhd_const
  obtain ⟨U, hU, hUode, hU₀, hU₁⟩ :=
    exists_analytic_solution_linear_ode hD hsc hzero hq hz₀ 1 0
  obtain ⟨V, hV, hVode, hV₀, hV₁⟩ :=
    exists_analytic_solution_linear_ode hD hsc hzero hq hz₀ 0 1
  have hw' (z : ℂ) (hz : z ∈ D) : HasDerivAt (wronskian U V) 0 z := by
    refine (hasDerivAt_wronskian (hU z hz).differentiableAt.hasDerivAt
      (hV z hz).differentiableAt.hasDerivAt (hU.deriv z hz).differentiableAt.hasDerivAt
      (hV.deriv z hz).differentiableAt.hasDerivAt).congr_deriv ?_
    rw [hUode z hz, hVode z hz]
    ring
  have hw (z : ℂ) (hz : z ∈ D) : wronskian U V z = 1 := by
    have H := hD.is_const_of_deriv_eq_zero hsc.isPathConnected.isConnected.isPreconnected
      (fun z hz => (hw' z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hw' z hz).deriv) hz hz₀
    simpa only [wronskian_def, hU₀, hU₁, hV₀, hV₁, zero_mul, one_mul, sub_zero] using H
  have hHull := hsc.filledHull_subset hD
  obtain ⟨c, hc₀, hc⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
    (hV.neg.mul hr).differentiableOn).with_val_at z₀ a
  obtain ⟨d, hd₀, hd⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
    (hU.mul hr).differentiableOn).with_val_at z₀ b
  let f := fun z => c z * U z + d z * V z
  have hca : AnalyticOnNhd ℂ c D :=
    (show DifferentiableOn ℂ c D from fun z hz =>
      (hc z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hD
  have hda : AnalyticOnNhd ℂ d D :=
    (show DifferentiableOn ℂ d D from fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hD
  have h₁ (z : ℂ) (hz : z ∈ D) :
      HasDerivAt f (c z * deriv U z + d z * deriv V z) z := by
    refine (((hc z hz).fun_mul (hU z hz).differentiableAt.hasDerivAt).fun_add
      ((hd z hz).fun_mul (hV z hz).differentiableAt.hasDerivAt)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine ⟨f, (hca.mul hU).add (hda.mul hV), ?_, by simp [f, hc₀, hd₀, hU₀, hV₀],
    by rw [(h₁ z₀ hz₀).deriv]; simp [hc₀, hd₀, hU₁, hV₁]⟩
  intro z hz
  have he : deriv f =ᶠ[𝓝 z] fun w => c w * deriv U w + d w * deriv V w :=
    eventually_of_mem (hD.mem_nhds hz) (fun w hw => (h₁ w hw).deriv)
  rw [he.deriv_eq]
  have h₂ := (((hc z hz).fun_mul (hU.deriv z hz).differentiableAt.hasDerivAt).fun_add
    ((hd z hz).fun_mul (hV.deriv z hz).differentiableAt.hasDerivAt)).deriv
  rw [h₂, hUode z hz, hVode z hz]
  have H := hw z hz
  simp only [f, Pi.neg_apply, zero_mul, zero_add, wronskian_def] at H ⊢
  linear_combination r z * H

/-- Linear superposition preserves a holomorphic second-order equation. -/
theorem analyticOnNhd_linearCombination_solution {D : Set ℂ} (hD : IsOpen D)
    {p q U V : ℂ → ℂ} (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = p z * deriv U z + q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = p z * deriv V z + q z * V z) (r s : ℂ) :
    let W := fun z => r * U z + s * V z
    AnalyticOnNhd ℂ W D ∧
      (∀ z ∈ D, deriv W z = r * deriv U z + s * deriv V z) ∧
      ∀ z ∈ D, deriv (deriv W) z = p z * deriv W z + q z * W z := by
  intro W
  have h₁ (z : ℂ) (hz : z ∈ D) : deriv W z = r * deriv U z + s * deriv V z :=
    (((hU z hz).differentiableAt.hasDerivAt.const_mul r).fun_add
      ((hV z hz).differentiableAt.hasDerivAt.const_mul s)).deriv
  refine ⟨(analyticOnNhd_const.mul hU).add (analyticOnNhd_const.mul hV), h₁, ?_⟩
  intro z hz
  have he : deriv W =ᶠ[𝓝 z] fun z => r * deriv U z + s * deriv V z :=
    eventually_of_mem (hD.mem_nhds hz) h₁
  rw [he.deriv_eq, h₁ z hz]
  have h₂ : deriv (fun z => r * deriv U z + s * deriv V z) z =
      r * deriv (deriv U) z + s * deriv (deriv V) z :=
    (((hU.deriv z hz).differentiableAt.hasDerivAt.const_mul r).fun_add
      ((hV.deriv z hz).differentiableAt.hasDerivAt.const_mul s)).deriv
  rw [h₂, hUODE z hz, hVODE z hz]
  dsimp only [W]
  ring

/-- Convergence of one initial jet for solutions of a common holomorphic linear
equation implies convergence of both the value and first derivative throughout
the simply connected domain. -/
theorem tendsto_solution_linear_ode_of_tendsto_jet {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D) {b : ℂ} (hb : b ∈ D)
    {ι : Type*} {l : Filter ι} {W : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (hW : ∀ i, AnalyticOnNhd ℂ (W i) D)
    (hWODE : ∀ i z, z ∈ D → deriv (deriv (W i)) z = p z * deriv (W i) z + q z * W i z)
    (hF : AnalyticOnNhd ℂ F D)
    (hFODE : ∀ z ∈ D, deriv (deriv F) z = p z * deriv F z + q z * F z)
    (h₀ : Tendsto (fun i => W i b) l (𝓝 (F b)))
    (h₁ : Tendsto (fun i => deriv (W i) b) l (𝓝 (deriv F b))) :
    ∀ z ∈ D, Tendsto (fun i => W i z) l (𝓝 (F z)) ∧
      Tendsto (fun i => deriv (W i) z) l (𝓝 (deriv F z)) := by
  obtain ⟨U, hU, hUODE, hU₀, hU₁⟩ := exists_analytic_solution_linear_ode hD hsc hp hq hb 1 0
  obtain ⟨V, hV, hVODE, hV₀, hV₁⟩ := exists_analytic_solution_linear_ode hD hsc hp hq hb 0 1
  have hre (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G D)
      (hGODE : ∀ z ∈ D, deriv (deriv G) z = p z * deriv G z + q z * G z) :
      ∀ z ∈ D, G z = G b * U z + deriv G b * V z ∧
        deriv G z = G b * deriv U z + deriv G b * deriv V z := by
    obtain ⟨hS, hS₁, hSODE⟩ :=
      analyticOnNhd_linearCombination_solution hD hU hV hUODE hVODE (G b) (deriv G b)
    have he := eqOn_of_ode hD hsc.isPathConnected.isConnected.isPreconnected hG hS hb
      (hp _ hb).contDiffAt (hq _ hb).contDiffAt hGODE hSODE
      (by simp [hU₀, hV₀]) (by rw [hS₁ b hb]; simp [hU₁, hV₁])
    intro z hz
    have hEq : G =ᶠ[𝓝 z] fun z => G b * U z + deriv G b * V z :=
      eventually_of_mem (hD.mem_nhds hz) he
    exact ⟨he hz, hEq.deriv_eq.trans (hS₁ z hz)⟩
  intro z hz
  obtain ⟨hFz, hF'z⟩ := hre F hF hFODE z hz
  have hWi := fun i => hre (W i) (hW i) (hWODE i) z hz
  refine ⟨?_, ?_⟩
  · rw [hFz]
    exact ((h₀.mul_const (U z)).add (h₁.mul_const (V z))).congr (fun i => (hWi i).1.symm)
  · rw [hF'z]
    exact ((h₀.mul_const (deriv U z)).add (h₁.mul_const (deriv V z))).congr
      (fun i => (hWi i).2.symm)

end ODE
