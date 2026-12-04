/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Riemann–Lebesgue limits for uniformly convergent improper cutoffs

Olver, *Asymptotics and Special Functions*, Chapter 3, Theorem 4.1,
pp. 73–74. A finite family of intervals allows independent
excision of both endpoints and every interior improper point.
-/

public noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology

namespace Complex

/-- Riemann–Lebesgue lemma for the kernel `exp (i x t)` on a measurable set; no integrability
is needed, since a non-integrable integrand has Bochner integral zero. -/
theorem tendsto_setIntegral_exp_mul_I_cocompact (q : ℝ → ℂ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    Tendsto (fun x : ℝ => ∫ t in s, exp (I * x * t) * q t) (cocompact ℝ) (𝓝 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact (s.indicator q)
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hmap : Tendsto (fun x : ℝ => -(2 * Real.pi)⁻¹ * x) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ _ hc).isClosedEmbedding.tendsto_cocompact
  refine (hRL.comp hmap).congr fun x => ?_
  simp only [Function.comp_apply]
  rw [← integral_indicator hs]
  congr 1
  funext t
  by_cases ht : t ∈ s
  · simp only [indicator_of_mem ht, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 1
    push_cast
    field_simp
  · simp [indicator_of_notMem ht]

/-- Riemann–Lebesgue lemma for the kernel `exp (i x t)` on an oriented interval. -/
theorem tendsto_intervalIntegral_exp_mul_I_cocompact (q : ℝ → ℂ) (a b : ℝ) :
    Tendsto (fun x : ℝ => ∫ t in a..b, exp (I * x * t) * q t) (cocompact ℝ) (𝓝 0) := by
  simpa [intervalIntegral] using (tendsto_setIntegral_exp_mul_I_cocompact q
    (measurableSet_Ioc (a := a) (b := b))).sub
    (tendsto_setIntegral_exp_mul_I_cocompact q (measurableSet_Ioc (a := b) (b := a)))

/-- Uniform ordinary-improper convergence at finitely many endpoints preserves the
Riemann–Lebesgue limit. Olver, Chapter 3, Theorem 4.1.
No absolute integrability of the full improper amplitude is imposed. -/
theorem tendsto_zero_of_uniform_improper_fourier_cutoffs {ι : Type*}
    {l : Filter ι} [l.NeBot] {m : ℕ} {a b : ι → Fin m → ℝ}
    {q : ℝ → ℂ} {F : ℝ → ℂ} {X : ℝ}
    (hi : ∀ i j, IntervalIntegrable q volume (a i j) (b i j))
    (hlim : TendstoUniformlyOn (fun i (x : ℝ) => ∑ j : Fin m,
      ∫ t in a i j..b i j, exp (I * x * t) * q t) F l {x | X ≤ |x|}) :
    Tendsto F (atTop ⊔ atBot) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  obtain ⟨i, hiε⟩ := (hlim (ε / 2) (half_pos hε)).exists
  have hS : Tendsto (fun x : ℝ => ∑ j : Fin m, ∫ t in a i j..b i j, exp (I * x * t) * q t)
      (atTop ⊔ atBot) (𝓝 0) := by
    rw [sup_comm, ← cocompact_eq_atBot_atTop]
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_intervalIntegral_exp_mul_I_cocompact q (a i j) (b i j)
  have hX : ∀ᶠ x : ℝ in atTop ⊔ atBot, X ≤ |x| := by
    rw [eventually_sup]
    exact ⟨(eventually_ge_atTop X).mono fun x hx => hx.trans (le_abs_self x),
      (eventually_le_atBot (-X)).mono fun x hx => by linarith [neg_le_abs x]⟩
  filter_upwards [Metric.tendsto_nhds.1 hS (ε / 2) (half_pos hε), hX] with x hx hxX
  have := hiε x hxX
  calc dist (F x) 0 ≤ dist (F x) _ + dist _ 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add this hx
    _ = ε := add_halves ε

end Complex
