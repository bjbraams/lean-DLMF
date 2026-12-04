/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Complex.System

/-!
# Real analytic regularity of linear differential equations

Duverney, *An Introduction to Hypergeometric Functions*, Appendix B, Theorem B.13
and Corollary B.14. Analytic matrix coefficients force a differentiable solution to be
analytic. The scalar higher-order equation is the companion-system corollary, proved from the
system theorem with the companion matrix of the equation.
-/

public noncomputable section

open Set Finset Filter
open scoped Matrix Topology NNReal ENNReal

namespace ODE

/-- A real function analytic at a point extends to a holomorphic function on a complex disc
about that point. -/
theorem exists_differentiableOn_ball_eq_ofReal {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
      ∀ t : ℝ, |t - x₀| < r → g t = f t := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n => (p.coeff n : ℂ)
  have hnorm (n : ℕ) : ‖q n‖ = ‖p n‖ := by
    rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef,
      Complex.norm_real]
  have hrad : q.radius = p.radius := by
    simp only [FormalMultilinearSeries.radius, hnorm]
  have hrq : (r : ℝ≥0∞) < q.radius := hrad ▸ hrR.trans_le hp.r_le
  have hq := q.hasFPowerSeriesOnBall (zero_le.trans_lt hrq)
  refine ⟨r, by exact_mod_cast hr0, fun z => q.sum (z - x₀), ?_, ?_⟩
  · intro z hz
    have hmem : z - x₀ ∈ Metric.eball (0 : ℂ) q.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hrq.le
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact_mod_cast hz
    have ha := hq.analyticAt_of_mem hmem
    exact (ha.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    have hmem : t - x₀ ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hrR.le
      have h : ‖t - x₀‖₊ < r := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
        exact ht
      rw [eNorm_eq_nnNorm]
      exact_mod_cast h
    have hs := (hp.hasSum hmem).mapL Complex.ofRealCLM
    rw [add_sub_cancel] at hs
    have hs' : HasSum (fun n => q n fun _ => ((t : ℂ) - x₀)) (f t : ℂ) := by
      convert hs using 1
      · funext n
        simp [q]
      · simp
    exact hs'.tsum_eq

/-- The sup norm of a matrix-vector product is bounded by the sum of the absolute values of the
entries times the sup norm of the vector. -/
theorem norm_mulVec_le_sum_abs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖A *ᵥ v‖ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = |∑ j, A i j * v j| := by
        rw [Real.norm_eq_abs]
        rfl
    _ ≤ ∑ j, |A i j| * ‖v‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => by positivity) (Finset.mem_univ i)

/-- Real linear systems with continuous coefficients have locally unique solutions. -/
theorem eventuallyEq_of_hasDerivAt_matrix_mulVec {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {x₀ : ℝ} (hA : ∀ i j, ContinuousAt (fun x => A x i j) x₀) {y z : ℝ → Fin m → ℝ}
    (hy : ∀ᶠ x in 𝓝 x₀, HasDerivAt y (A x *ᵥ y x) x)
    (hz : ∀ᶠ x in 𝓝 x₀, HasDerivAt z (A x *ᵥ z x) x) (h0 : y x₀ = z x₀) :
    y =ᶠ[𝓝 x₀] z := by
  set S : ℝ → ℝ := fun x => ∑ i, ∑ j, |A x i j|
  have hS : ContinuousAt S x₀ := by
    simp only [S]
    fun_prop
  have hSb : ∀ᶠ x in 𝓝 x₀, S x < S x₀ + 1 :=
    hS.eventually (gt_mem_nhds (lt_add_one (S x₀)))
  set K : ℝ≥0 := ⟨S x₀ + 1, by positivity⟩
  refine ODE_solution_unique_of_eventually (K := K) (s := fun _ => univ)
    (v := fun x w => A x *ᵥ w) ?_ (hy.mono fun x hx => ⟨hx, mem_univ _⟩)
    (hz.mono fun x hx => ⟨hx, mem_univ _⟩) h0
  filter_upwards [hSb] with x hx
  refine (LipschitzWith.of_dist_le_mul fun v w => ?_).lipschitzOnWith
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  exact (norm_mulVec_le_sum_abs _ _).trans
    (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))

/-- Solutions of real linear systems with analytic matrix coefficients are analytic.
Duverney Appendix B, Theorem B.13, equation (B.12). -/
theorem analyticOnNhd_of_hasDerivAt_matrix_mulVec {U : Set ℝ} (hU : IsOpen U)
    {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) U)
    {y : ℝ → Fin m → ℝ} (hy : ∀ x ∈ U, HasDerivAt y (A x *ᵥ y x) x) :
    AnalyticOnNhd ℝ y U := by
  intro x₀ hx₀
  choose r hr g hg hgr using fun ij : Fin m × Fin m =>
    exists_differentiableOn_ball_eq_ofReal (hA ij.1 ij.2 x₀ hx₀)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ ij, s < r ij :=
    Filter.eventually_all.2 fun ij => eventually_lt_nhds (hr ij)
  obtain ⟨s, hsr, hs⟩ := ((hsmall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z i j => g (i, j) z
  have hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) (Metric.ball (x₀ : ℂ) s) :=
    fun i j => (hg (i, j)).mono (Metric.ball_subset_ball (hsr (i, j)).le)
  obtain ⟨Y, hYa, hYd, hY0, -⟩ :=
    TauCeti.exists_analyticOnNhd_ball_hasDerivAt_mulVec hM fun i => (y x₀ i : ℂ)
  let L : (Fin m → ℂ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  let z : ℝ → Fin m → ℝ := fun t i => (Y t i).re
  have hzA : AnalyticAt ℝ z x₀ := by
    have h1 : AnalyticAt ℝ (Y ∘ Complex.ofRealCLM) x₀ :=
      (hYa x₀ (Metric.mem_ball_self hs)).restrictScalars.comp
        (Complex.ofRealCLM.analyticAt x₀)
    exact (L.analyticAt _).comp h1
  have hzd : ∀ᶠ t in 𝓝 x₀, HasDerivAt z (A t *ᵥ z t) t := by
    filter_upwards [Metric.ball_mem_nhds x₀ hs] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hmem : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) s := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact ht
    have hd := hYd t hmem
    rw [hasDerivAt_pi] at hd ⊢
    intro i
    convert (hd i).real_of_complex using 1
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, M, z,
      fun j => hgr (i, j) t (ht.trans (hsr (i, j)))]
  have hyd : ∀ᶠ t in 𝓝 x₀, HasDerivAt y (A t *ᵥ y t) t :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) hy
  have h0 : y x₀ = z x₀ := by
    funext i
    simp [z, hY0]
  exact hzA.congr (eventuallyEq_of_hasDerivAt_matrix_mulVec
    (fun i j => (hA i j x₀ hx₀).continuousAt) hyd hzd h0).symm

/-- On an open set, a `C^n` function has `iteratedDeriv (i + 1)` as the derivative of
`iteratedDeriv i` for every `i < n`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {n i : ℕ}
    (hi : i < n) {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (iteratedDeriv i y) (iteratedDeriv (i + 1) y x) x := by
  have hd := (hy.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi)
    hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hx)
  have heq : iteratedDerivWithin i y U =ᶠ[nhds x] iteratedDeriv i y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => iteratedDerivWithin_of_isOpen hU hz
  rw [iteratedDeriv_succ]
  exact (hd.congr_of_eventuallyEq heq.symm).hasDerivAt

/-- A smooth solution of a monic scalar equation with analytic coefficients is analytic.
Duverney Appendix B, Corollary B.14, equation (B.16). -/
theorem analyticOnNhd_of_iteratedDeriv_eq_sum {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k < n, AnalyticOnNhd ℝ (a k) U) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y U)
    (hode : ∀ x ∈ U, iteratedDeriv n y x +
      ∑ k ∈ range n, a k x * iteratedDeriv k y x = 0) :
    AnalyticOnNhd ℝ y U := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i j =>
    if (i : ℕ) + 1 = n then -a j x else if (j : ℕ) = i + 1 then 1 else 0
  let Y : ℝ → Fin n → ℝ := fun x i => iteratedDeriv i y x
  have hA : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) U := by
    intro i j
    simp only [A, Matrix.of_apply]
    split_ifs
    · exact (ha j j.2).neg
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  have hY : ∀ x ∈ U, HasDerivAt Y (A x *ᵥ Y x) x := by
    intro x hx
    refine hasDerivAt_pi.mpr fun i => ?_
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn hU i.2 hy hx
    convert hd using 1
    simp only [A, Y, Matrix.mulVec, dotProduct, Matrix.of_apply]
    split_ifs with h
    · rw [h, eq_neg_of_add_eq_zero_left (hode x hx), ← Fin.sum_univ_eq_sum_range
        (fun k => a k x * iteratedDeriv k y x), ← Finset.sum_neg_distrib]
      simp only [neg_mul]
    · have hlt : (i : ℕ) + 1 < n := lt_of_le_of_ne i.2 h
      rw [Finset.sum_eq_single ⟨i + 1, hlt⟩]
      · simp
      · intro j _ hj
        rw [ite_eq_right (fun h' => hj (Fin.ext h')), zero_mul]
      · simp
  have := analyticOnNhd_of_hasDerivAt_matrix_mulVec hU hA hY
  have h0 : AnalyticOnNhd ℝ (fun x => Y x ⟨0, hn⟩) U := fun x hx =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨0, hn⟩).analyticAt
      _).comp (this x hx)
  simpa [Y] using h0

end ODE
