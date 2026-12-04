/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Haar transfer from uniformly convergent improper Fourier tails

Olver, *Asymptotics and Special Functions*, Chapter 8, §11,
pp. 316–320. This boundary-function formulation needs no
holomorphic extension across the contour. Positive and negative tails are kept
separate, as in the source's uniform convergence hypothesis.
-/

public noncomputable section
open Filter Asymptotics MeasureTheory Set
open scoped Topology
namespace Complex

/-- If `u → Λ` at `+∞` and the improper integral of `u` converges, then `Λ = 0`. -/
theorem eq_zero_of_tendsto_of_tendsto_intervalIntegral {u : ℝ → ℂ} {Λ A : ℂ} (hu : Continuous u)
    (hlim : Tendsto u atTop (𝓝 Λ))
    (hint : Tendsto (fun R => ∫ y in (0 : ℝ)..R, u y) atTop (𝓝 A)) : Λ = 0 := by
  have h1 : Tendsto (fun R => ∫ y in R..R + 1, u y) atTop (𝓝 0) := by
    have := (hint.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hint
    rw [sub_self] at this
    refine this.congr fun R => ?_
    simp only [Function.comp_apply, id]
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
  have h2 : Tendsto (fun R => ∫ y in R..R + 1, u y) atTop (𝓝 Λ) := by
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨N, fun R hR => ?_⟩
    have hΛ : ∫ _ in R..R + 1, Λ = Λ := by simp
    rw [dist_eq_norm, ← hΛ, ← intervalIntegral.integral_sub (hu.intervalIntegrable _ _)
      intervalIntegrable_const]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / 2) fun y hy => ?_) ?_
    · rw [uIoc_of_le (by linarith)] at hy
      have := hN y (by linarith [hy.1])
      rw [dist_eq_norm] at this
      exact this.le
    · simp only [add_sub_cancel_left, abs_one, mul_one]; linarith
  exact tendsto_nhds_unique h2 h1
/-- Integration by parts against `exp (i t y)` at `+∞`: if both improper integrals
`∫₀^∞ e^{ity} g` and `∫₀^∞ e^{ity} g'` converge, their limits `A`, `B` satisfy
`g 0 + i t A + B = 0`. -/
theorem add_mul_add_eq_zero_of_tendsto_intervalIntegral {g g' : ℝ → ℂ} {t : ℝ} {A B : ℂ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : Continuous g')
    (hA : Tendsto (fun R => ∫ y in (0 : ℝ)..R, exp (I * t * y) * g y) atTop (𝓝 A))
    (hB : Tendsto (fun R => ∫ y in (0 : ℝ)..R, exp (I * t * y) * g' y) atTop (𝓝 B)) :
    g 0 + I * t * A + B = 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hu : ∀ y : ℝ, HasDerivAt (fun y : ℝ => exp (I * t * y) * g y)
      (I * t * (exp (I * t * y) * g y) + exp (I * t * y) * g' y) y := by
    intro y
    have he : HasDerivAt (fun y : ℝ => exp (I * t * y)) (exp (I * t * y) * (I * t)) y := by
      have := ((hasDerivAt_id ((y : ℝ) : ℂ)).const_mul (I * t)).cexp.comp_ofReal
      simpa [mul_comm] using this
    refine (he.mul (hg y)).congr_deriv ?_
    ring
  have hcont : Continuous fun y : ℝ => I * t * (exp (I * t * y) * g y) +
      exp (I * t * y) * g' y := by fun_prop
  have hlim : Tendsto (fun R : ℝ => exp (I * t * R) * g R) atTop
      (𝓝 (g 0 + I * t * A + B)) := by
    have h := ((hA.const_mul (I * t)).add hB).const_add (g 0)
    rw [← add_assoc] at h
    refine h.congr fun R => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ => I * t * (exp (I * t * y) * g y)).intervalIntegrable
        _ _) ((by fun_prop : Continuous fun y : ℝ => exp (I * t * y) * g' y).intervalIntegrable
        _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y)
      (hcont.intervalIntegrable _ _)]
    simp
  exact eq_zero_of_tendsto_of_tendsto_intervalIntegral (by fun_prop) hlim hA
/-- Uniform ordinary Fourier-tail convergence for each derivative gives Haar's
full inverse-power decay. Olver, Chapter 8, §11, pp. 316–320. Applying this
boundary theorem to `(F-G)(r+i*y)` and multiplying by `exp(r*t)/(2*pi)` yields
the source inverse-Laplace transfer after the assumed contour deformation. -/
theorem isLittleO_sum_improper_fourier_limits
    {H : ℝ → ℂ} {m : ℕ} (hH : ContDiff ℝ m H)
    {T : ℝ} {Lplus Lminus : ℕ → ℝ → ℂ}
    (hplus : ∀ j ≤ m, TendstoUniformlyOn
      (fun R t : ℝ => ∫ y in (0 : ℝ)..R,
        exp (I * t * y) * iteratedDeriv j H y) (Lplus j) atTop (Set.Ici T))
    (hminus : ∀ j ≤ m, TendstoUniformlyOn
      (fun R t : ℝ => ∫ y in -R..(0 : ℝ),
        exp (I * t * y) * iteratedDeriv j H y) (Lminus j) atTop (Set.Ici T)) :
    (fun t : ℝ => Lplus 0 t + Lminus 0 t) =o[atTop]
      (fun t : ℝ => t ^ (-(m : ℝ))) := by
  set S : ℕ → ℝ → ℂ := fun j t => Lplus j t + Lminus j t
  have hcont : ∀ j ≤ m, Continuous (iteratedDeriv j H) := fun j hj =>
    hH.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hderiv : ∀ j < m, ∀ y, HasDerivAt (iteratedDeriv j H) (iteratedDeriv (j + 1) H y) y := by
    intro j hj y
    rw [iteratedDeriv_succ]
    exact ((hH.differentiable_iteratedDeriv j (by exact_mod_cast hj)) y).hasDerivAt
  -- the negative half-line, reflected to the positive one
  have hneg : ∀ (q : ℝ → ℂ) (t R : ℝ), ∫ y in -R..(0 : ℝ), exp (I * t * y) * q y =
      ∫ y in (0 : ℝ)..R, exp (I * ((-t : ℝ) : ℂ) * y) * q (-y) := by
    intro q t R
    have h : ∫ y in (0 : ℝ)..R, exp (I * ((-t : ℝ) : ℂ) * y) * q (-y) =
        ∫ y in (0 : ℝ)..R, (fun y : ℝ => exp (I * t * y) * q y) (-y) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [ofReal_neg, mul_neg, neg_mul]
    have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (f := fun y : ℝ => exp (I * t * y) * q y)
    rw [neg_zero] at h2
    rw [h, h2]
  have hrec : ∀ j < m, ∀ t ∈ Ici T, I * t * S j t + S (j + 1) t = 0 := by
    intro j hj t ht
    have hp := add_mul_add_eq_zero_of_tendsto_intervalIntegral (hderiv j hj)
      (hcont (j + 1) hj) ((hplus j hj.le).tendsto_at ht) ((hplus (j + 1) hj).tendsto_at ht)
    have hm := add_mul_add_eq_zero_of_tendsto_intervalIntegral (t := -t)
      (g := fun y => iteratedDeriv j H (-y)) (g' := fun y => -iteratedDeriv (j + 1) H (-y))
      (fun y => by
        have h := (hderiv j hj (-y)).scomp y (hasDerivAt_neg y)
        simp only [neg_one_smul] at h
        exact h)
      (by have := hcont (j + 1) hj; fun_prop)
      (((hminus j hj.le).tendsto_at ht).congr fun R => hneg _ t R)
      ((((hminus (j + 1) hj).tendsto_at ht).neg).congr fun R => by
        rw [hneg, ← intervalIntegral.integral_neg]
        simp only [mul_neg])
    simp only [neg_zero, ofReal_neg] at hm
    simp only [S]
    linear_combination hp - hm
  have hpow : ∀ t ∈ Ici (max T 1), ∀ k ≤ m, S 0 t = (-1 / (I * t)) ^ k * S k t := by
    intro t ht k
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [le_max_right T 1, mem_Ici.1 ht])
    have hT : t ∈ Ici T := le_trans (le_max_left T 1) ht
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega), pow_succ, mul_assoc]
      congr 1
      have h := hrec k (by omega) t hT
      field_simp
      linear_combination h
  -- Riemann–Lebesgue on a bounded interval
  have hRL : ∀ (q : ℝ → ℂ) (a b : ℝ), Tendsto (fun x : ℝ => ∫ y in a..b, exp (I * x * y) * q y)
      atTop (𝓝 0) := by
    have hset : ∀ (q : ℝ → ℂ) (s : Set ℝ), MeasurableSet s →
        Tendsto (fun x : ℝ => ∫ y in s, exp (I * x * y) * q y) (cocompact ℝ) (𝓝 0) := by
      intro q s hs
      have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hmap : Tendsto (fun x : ℝ => -(2 * Real.pi)⁻¹ * x) (cocompact ℝ) (cocompact ℝ) :=
        (Homeomorph.mulLeft₀ _ hc).isClosedEmbedding.tendsto_cocompact
      refine ((Real.tendsto_integral_exp_smul_cocompact (s.indicator q)).comp hmap).congr
        fun x => ?_
      simp only [Function.comp_apply]
      rw [← integral_indicator hs]
      congr 1
      funext y
      by_cases hy : y ∈ s
      · simp only [indicator_of_mem hy, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        congr 1
        push_cast
        field_simp
      · simp [indicator_of_notMem hy]
    intro q a b
    refine Tendsto.mono_left ?_ atTop_le_cocompact
    simpa [intervalIntegral] using (hset q _ (measurableSet_Ioc (a := a) (b := b))).sub
      (hset q _ (measurableSet_Ioc (a := b) (b := a)))
  have hSm : Tendsto (S m) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hRp, hRm⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hplus m le_rfl) (ε / 3)
      (by positivity)).and (Metric.tendstoUniformlyOn_iff.1 (hminus m le_rfl) (ε / 3)
      (by positivity))).exists
    filter_upwards [(hRL (iteratedDeriv m H) (-R) R).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)), eventually_ge_atTop T]
      with t h1 hT
    have hc : Continuous fun y : ℝ => exp (I * t * y) * iteratedDeriv m H y := by
      have := hcont m le_rfl; fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)
    have h2 := hRp t hT
    have h3 := hRm t hT
    rw [dist_zero_right, ← hsplit] at h1
    rw [dist_eq_norm] at h2 h3 ⊢
    rw [sub_zero]
    simp only [S]
    calc ‖Lplus m t + Lminus m t‖
        ≤ ‖Lplus m t - ∫ y in (0 : ℝ)..R, exp (I * t * y) * iteratedDeriv m H y‖ +
          ‖Lminus m t - ∫ y in -R..(0 : ℝ), exp (I * t * y) * iteratedDeriv m H y‖ +
          ‖(∫ y in -R..(0 : ℝ), exp (I * t * y) * iteratedDeriv m H y) +
            ∫ y in (0 : ℝ)..R, exp (I * t * y) * iteratedDeriv m H y‖ := by
          set P := ∫ y in (0 : ℝ)..R, exp (I * t * y) * iteratedDeriv m H y
          set Q := ∫ y in -R..(0 : ℝ), exp (I * t * y) * iteratedDeriv m H y
          rw [show Lplus m t + Lminus m t = (Lplus m t - P) + (Lminus m t - Q) + (Q + P) by ring]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = ε := by ring
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [(Metric.tendsto_nhds.1 hSm) c hc, eventually_ge_atTop (max T 1)] with t h1 ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right T 1) ht
  have ht0 : (0 : ℝ) < t := by linarith
  rw [dist_zero_right] at h1
  change ‖S 0 t‖ ≤ _
  rw [hpow t ht m le_rfl, norm_mul, norm_pow, norm_div, norm_neg, norm_one, norm_mul, norm_I,
    one_mul, norm_real, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg ht0.le, Real.rpow_natCast, one_div, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

end Complex
