/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
import DLMF.AsymptoticApproximations.ODE.Frobenius
import DLMF.AsymptoticApproximations.ODE.RankOneParameterDependence
import DLMFMathlib.Analysis.ODE.ResonantCoefficients
import DLMFMathlib.Analysis.Complex.LogarithmicPair
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
public import DLMFMathlib.Analysis.ODE.Singularities
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.ODE.BallLinear
import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness

import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Singularities of linear second-order equations (DLMF §2.7(i), (ii), (iv))

## Main results

* `exists_unique_solution_of_ordinary`, `linearODERegularSingularAt_iff`: ordinary points and
  regular singularities (§2.7(i)).
* `frobenius_solutions`, `frobenius_log_solution`: the Frobenius solutions (DLMF 2.7.2–2.7.6).
* `hasSingularityRank_zero_of_regularSingular`: a regular singularity has rank `0` (§2.7(ii)).
* `characteristic_roots_eq_iff`: the characteristic equation 2.7.9.
* `rankOne_exists_unique_solutions`: the solutions at an irregular singularity of rank 1 at
  infinity (DLMF 2.7.7–2.7.11, 2.7.14–2.7.16).
* `rankOne_stokes_multipliers`: connection formulas with Stokes multipliers (DLMF 2.7.17).
* `rankOne_late_coefficients`: asymptotics of the late coefficients (DLMF 2.7.12–2.7.13,
  2.7.18).
* `fabry_transformation`, `fabry_coefficients`: Fabry's transformation (DLMF 2.7.19).
* `eq_exp_combination`, `eq_cosh_sinh_combination`, `exp_div_exp_neg_tendsto`: the solution
  pairs of `w'' = w` (DLMF 2.7.35–2.7.37, §2.7(iv)).

The logarithmic construction uses the normalized resonant coefficient recursion,
its full-disc majorant, and the exact logarithmic-pair residual and independence
lemmas in `DLMFMathlib`. These use Mathlib's analytic power-series and principal
complex logarithm calculus.

## Implementation notes

Solutions near an irregular singularity at infinity live on sectors of opening up to `3π`, so
they are stated on the logarithmic plane (`IsLogPlaneSolutionOn`, `z = e^ζ`, `ph z = ℑζ`). The
phase of `(λ₂ - λ₁) z` in 2.7.15–2.7.16 is `ℑ(ζ + Log(λ₂ - λ₁))`, and the power
`((λ₂ - λ₁) z)^{μ}` is `exp(μ (ζ + Log(λ₂ - λ₁)))`. Sector conditions `θ₁ ≤ ph ≤ θ₂` as `|z| → ∞`
are expressed by the filter `logSectorFilter θ₁ θ₂ c`.
-/

public noncomputable section

open Set Complex Filter Asymptotics
open scoped Topology Real

namespace DLMF.AsymptoticApproximations

/-! ### §2.7(i) Regular singularities: Fuchs–Frobenius theory -/

/-- DLMF 2.7.i: at an ordinary point the solutions are analytic. If `f` and `g` are holomorphic
on the disc `|z - z₀| < R`, then for all initial data there is a unique solution of 2.7.1 on
the whole disc; in particular its Taylor series at `z₀` converges in the disc (the radius of
convergence is at least the distance to the nearest singularity, 2.7.i.p5). -/
@[dlmf 2.7.i]
theorem exists_unique_solution_of_ordinary {f g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R)) (hg : DifferentiableOn ℂ g (Metric.ball z₀ R))
    (w₀ w₁ : ℂ) :
    ∃ w : ℂ → ℂ, AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 w (Metric.ball z₀ R) ∧ w z₀ = w₀ ∧
        deriv w z₀ = w₁ ∧
      AnalyticOnNhd ℂ w (Metric.ball z₀ R) ∧
      ∀ v : ℂ → ℂ, AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 v (Metric.ball z₀ R) → v z₀ = w₀ →
          deriv v z₀ = w₁ →
        EqOn v w (Metric.ball z₀ R) := by
  obtain ⟨w, hwd, hw2, hw0, hw1⟩ := ODE.exists_ball_solution_linear_ode
    (p := fun z => -f z) (q := fun z => -g z) hf.neg hg.neg w₀ w₁
  have hwa : AnalyticOnNhd ℂ w (Metric.ball z₀ R) := hwd.analyticOnNhd Metric.isOpen_ball
  have hz₀ : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  refine ⟨w, AlgebraicAnalytic.IsLinearODE2SolutionOn.of_homogeneous
    (fun z hz => hwd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    (fun z hz => ?_), hw0, hw1, hwa, fun v hv hv0 hv1 => ?_⟩
  · convert hw2 z hz using 1
    ring
  · have hvd : DifferentiableOn ℂ v (Metric.ball z₀ R) := fun z hz =>
      (hv.differentiableAt z hz).differentiableWithinAt
    have hva : AnalyticOnNhd ℂ v (Metric.ball z₀ R) := hvd.analyticOnNhd Metric.isOpen_ball
    refine ODE.eqOn_of_ode (p := fun z => -f z) (q := fun z => -g z) Metric.isOpen_ball
      (convex_ball z₀ R).isPreconnected hva hwa hz₀
      ((hf.analyticOnNhd Metric.isOpen_ball z₀ hz₀).neg.contDiffAt)
      ((hg.analyticOnNhd Metric.isOpen_ball z₀ hz₀).neg.contDiffAt)
      (fun z hz => ?_) (fun z hz => ?_) (hv0.trans hw0.symm) (hv1.trans hw1.symm)
    · rw [(hv.hasDerivAt_deriv_of_homogeneous z hz).deriv]; ring
    · rw [(hw2 z hz).deriv]

/-- DLMF 2.7.i: `z₀` is a regular singularity of 2.7.1 iff it is not an ordinary point and both
`(z - z₀) f(z)` and `(z - z₀)² g(z)` are analytic at `z₀` (after removal of a removable
singularity), in DLMFMathlib's classification with the coefficient vector `![g, f]`. -/
@[dlmf 2.7.i]
theorem linearODERegularSingularAt_iff (f g : ℂ → ℂ) (z₀ : ℂ) :
    Complex.LinearODERegularSingularAt ![g, f] z₀ ↔
      ¬ Complex.LinearODEOrdinaryAt ![g, f] z₀ ∧
        (∃ F : ℂ → ℂ, AnalyticAt ℂ F z₀ ∧ (fun z => (z - z₀) * f z) =ᶠ[𝓝[≠] z₀] F) ∧
        ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ (fun z => (z - z₀) ^ 2 * g z) =ᶠ[𝓝[≠] z₀] G := by
  unfold Complex.LinearODERegularSingularAt Complex.LinearODEAtMostRegularAt
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, Nat.sub_zero]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by simpa using h2, h1⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h2, by simpa using h1⟩

/-- If `∑ cₛ (z - z₀)^s` converges for every `z ≠ z₀` with `|z - z₀| < R`, then the power
series `∑ cₙ tⁿ` converges for every `|t| < R` (at `t = 0` trivially). -/
private lemma summable_mul_pow_of_hasSum {cs : ℕ → ℂ} {F : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (h : ∀ z, z ≠ z₀ → ‖z - z₀‖ < R → HasSum (fun s => cs s * (z - z₀) ^ s) (F z)) :
    ∀ t : ℂ, ‖t‖ < R → Summable (fun n => cs n * t ^ n) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    convert (hasSum_ite_eq 0 (cs 0)).summable using 1
    funext n
    cases n <;> simp
  · have hne : z₀ + t ≠ z₀ := by intro he; exact ht0 (by linear_combination he)
    have hs := (h (z₀ + t) hne (by simpa only [add_sub_cancel_left] using ht)).summable
    simpa only [add_sub_cancel_left] using hs

/-- Two roots `α₁, α₂` of the indicial equation `Q(α) = 0` with `α₁ - α₂ = N ∈ ℕ` satisfy
`α₁ + α₂ = 1 - f₀`; for `N = 0` this needs the double-root condition `2α₁ + f₀ - 1 = 0`. -/
private lemma indices_add_eq_of_sub_eq_natCast {f₀ g₀ α₁ α₂ : ℂ} {N : ℕ}
    (h₁ : indicialPoly f₀ g₀ α₁ = 0) (h₂ : indicialPoly f₀ g₀ α₂ = 0) (hN : α₁ - α₂ = N)
    (hdouble : N = 0 → 2 * α₁ + f₀ - 1 = 0) : α₁ + α₂ = 1 - f₀ := by
  by_cases hn : N = 0
  · have hd := hdouble hn
    simp only [hn, Nat.cast_zero] at hN
    linear_combination hd - hN
  · have hne : α₁ - α₂ ≠ 0 := by
      rw [hN]
      exact_mod_cast hn
    have he : (α₁ - α₂) * (α₁ + α₂ + f₀ - 1) = 0 := by
      dsimp only [indicialPoly] at h₁ h₂
      linear_combination h₁ - h₂
    have hs := (mul_eq_zero.mp he).resolve_left hne
    linear_combination hs

/-- If `α₁` is an indicial root with `2α₁ + f₀ - 1 = N ∈ ℕ`, then `Q(α₁ + n) = n (n + N) ≠ 0`
for `n ≥ 1`: the larger root is nonresonant. -/
private lemma indicialPoly_add_natCast_ne_zero {f₀ g₀ α₁ : ℂ} {N : ℕ}
    (h₁ : indicialPoly f₀ g₀ α₁ = 0) (hsource : 2 * α₁ + f₀ - 1 = (N : ℂ)) :
    ∀ n : ℕ, 1 ≤ n → indicialPoly f₀ g₀ (α₁ + n) ≠ 0 := by
  intro n hn
  have he : indicialPoly f₀ g₀ (α₁ + n) = (n : ℂ) * ((n : ℂ) + N) := by
    dsimp only [indicialPoly] at h₁ ⊢
    linear_combination h₁ + (n : ℂ) * hsource
  rw [he]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- The logarithmic Frobenius pair solves the equation: let `Y`, `B` be analytic on `|u| < R`,
`α₁ - α₂ = N ∈ ℕ`, `Y` satisfy the normalized equation for the index `α₁` and `B` the
normalized equation for `α₂` with the resonant source `-c uᴺ (2u Y' + (2α₁ + u f - 1) Y)`.
Then `w₂(z) = (z - z₀)^{α₂} B(z - z₀) + c (z - z₀)^{α₁} Y(z - z₀) ln(z - z₀)` solves
`w'' + f w' + g w = 0` on the slit disc. -/
private lemma isLinearODE2SolutionOn_cpow_log_pair {f g Y B : ℂ → ℂ} {z₀ α₁ α₂ c : ℂ} {N : ℕ}
    {R : ℝ} (hYa : AnalyticOnNhd ℂ Y (Metric.ball 0 R)) (hBa : AnalyticOnNhd ℂ B (Metric.ball 0 R))
    (hN : α₁ - α₂ = N)
    (hYn : ∀ z ∈ slitDisc z₀ R, (z - z₀) ^ 2 * deriv (deriv Y) (z - z₀) +
      (z - z₀) * (2 * α₁ + (z - z₀) * f z) * deriv Y (z - z₀) +
      (α₁ * (α₁ - 1) + α₁ * (z - z₀) * f z + (z - z₀) ^ 2 * g z) * Y (z - z₀) = 0)
    (hBn : ∀ z ∈ slitDisc z₀ R, (z - z₀) ^ 2 * deriv (deriv B) (z - z₀) +
      (z - z₀) * (2 * α₂ + (z - z₀) * f z) * deriv B (z - z₀) +
      (α₂ * (α₂ - 1) + α₂ * (z - z₀) * f z + (z - z₀) ^ 2 * g z) * B (z - z₀) =
        -c * (z - z₀) ^ N * (2 * (z - z₀) * deriv Y (z - z₀) +
          (2 * α₁ + (z - z₀) * f z - 1) * Y (z - z₀))) :
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0
      (fun z => (z - z₀) ^ α₂ * B (z - z₀) + c * ((z - z₀) ^ α₁ * Y (z - z₀)) * log (z - z₀))
      (slitDisc z₀ R) := by
  let W₂ := fun z => (z - z₀) ^ α₂ * B (z - z₀) +
    c * ((z - z₀) ^ α₁ * Y (z - z₀)) * log (z - z₀)
  have hWa : AnalyticOnNhd ℂ W₂ (slitDisc z₀ R) := by
    intro z hz
    have hball : z - z₀ ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    have hφ : AnalyticAt ℂ (fun t : ℂ => t - z₀) z := analyticAt_id.sub analyticAt_const
    have hw₁ : AnalyticAt ℂ (fun t => (t - z₀) ^ α₁ * Y (t - z₀)) z :=
      (hφ.cpow analyticAt_const hz.1).mul ((hYa _ hball).comp (f := fun t => t - z₀) hφ)
    exact ((hφ.cpow analyticAt_const hz.1).mul
      ((hBa _ hball).comp (f := fun t => t - z₀) hφ)).add
      (((analyticAt_const (v := c)).mul hw₁).mul (hφ.clog hz.1))
  refine AlgebraicAnalytic.IsLinearODE2SolutionOn.of_homogeneous
    (fun z hz => (hWa z hz).differentiableAt) ?_
  intro z hz
  have hball : z - z₀ ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz.2
  have he := (Complex.cpow_log_pair_residual (c := c) (p := f z) (q := g z)
    (hYa _ hball) (hBa _ hball) hz.1 hN).1
  dsimp only at he
  have hpower : (z - z₀) ^ α₁ = (z - z₀) ^ α₂ * (z - z₀) ^ N := by
    have he : α₁ = α₂ + (N : ℂ) := by linear_combination hN
    rw [he, cpow_add _ _ (slitPlane_ne_zero hz.1), cpow_natCast]
  have hres : deriv (deriv W₂) z + f z * deriv W₂ z + g z * W₂ z = 0 := by
    rw [he, hYn z hz, hBn z hz, hpower]
    ring
  exact ((hWa z hz).deriv.differentiableAt.hasDerivAt).congr_deriv
    (by linear_combination hres)

/-- DLMF 2.7.4–2.7.5 (with 2.7.2, 2.7.3 and the radius statement 2.7.i.p5): at a regular
singularity with `f(z) = ∑ f_s (z-z₀)^{s-1}`, `g(z) = ∑ g_s (z-z₀)^{s-2}` for
`0 < |z - z₀| < R` and indices `α₁, α₂` (roots of `Q(α) = 0`) with `α₁ - α₂ ∉ ℤ`, the series
`∑ a_{s,j} (z-z₀)^s` with the coefficients of 2.7.5 converge for `|z - z₀| < R`, and
`w_j(z) = (z-z₀)^{α_j} ∑ a_{s,j} (z-z₀)^s` are linearly independent solutions (principal
powers, on the slit disc). -/
@[dlmf 2.7.E4, dlmf 2.7.E2, dlmf 2.7.E3, dlmf 2.7.E5]
theorem frobenius_solutions {f g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {fs gs : ℕ → ℂ}
    (hf : ∀ z, z ≠ z₀ → ‖z - z₀‖ < R → HasSum (fun s => fs s * (z - z₀) ^ s) ((z - z₀) * f z))
    (hg : ∀ z, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun s => gs s * (z - z₀) ^ s) ((z - z₀) ^ 2 * g z))
    {α₁ α₂ : ℂ} (h₁ : indicialPoly (fs 0) (gs 0) α₁ = 0) (h₂ : indicialPoly (fs 0) (gs 0) α₂ = 0)
    (h₁₂ : ∀ k : ℤ, α₁ - α₂ ≠ k) :
    (∀ z, ‖z - z₀‖ < R → Summable (fun s => frobeniusCoeff fs gs α₁ s * (z - z₀) ^ s) ∧
      Summable (fun s => frobeniusCoeff fs gs α₂ s * (z - z₀) ^ s)) ∧
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 (fun z => (z - z₀) ^ α₁ *
      ∑' s, frobeniusCoeff fs gs α₁ s * (z - z₀) ^ s) (slitDisc z₀ R) ∧
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 (fun z => (z - z₀) ^ α₂ *
      ∑' s, frobeniusCoeff fs gs α₂ s * (z - z₀) ^ s) (slitDisc z₀ R) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ slitDisc z₀ R,
      (z - z₀) ^ α₁ * ∑' s, frobeniusCoeff fs gs α₁ s * (z - z₀) ^ s =
        c * ((z - z₀) ^ α₂ * ∑' s, frobeniusCoeff fs gs α₂ s * (z - z₀) ^ s) := by
  have hfs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => fs n * t ^ n) :=
    summable_mul_pow_of_hasSum hf
  have hgs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => gs n * t ^ n) :=
    summable_mul_pow_of_hasSum hg
  have hne : α₁ ≠ α₂ := sub_ne_zero.mp (by simpa only [Int.cast_zero] using h₁₂ 0)
  have hsum : α₁ + α₂ = 1 - fs 0 := by
    have ht : (α₁ - α₂) * (α₁ + α₂ + fs 0 - 1) = 0 := by
      dsimp only [indicialPoly] at h₁ h₂
      linear_combination h₁ - h₂
    have he := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hne)
    linear_combination he
  have hprod : α₁ * α₂ = gs 0 := by
    dsimp only [indicialPoly] at h₁
    linear_combination α₁ * hsum - h₁
  have hnonres₁ : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α₁ + n) ≠ 0 := by
    intro n hn
    dsimp only [indicialPoly]
    rw [frobenius_indicial_shift hsum hprod]
    apply mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega))
    intro he
    apply h₁₂ (-(n : ℤ))
    push_cast
    linear_combination he
  have hnonres₂ : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α₂ + n) ≠ 0 := by
    intro n hn
    dsimp only [indicialPoly]
    rw [frobenius_indicial_shift (α₁ := α₂) (α₂ := α₁)
      (by simpa only [add_comm] using hsum)
      (by simpa only [mul_comm] using hprod)]
    apply mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega))
    intro he
    apply h₁₂ (n : ℤ)
    push_cast
    linear_combination -he
  refine ⟨fun z hz => ⟨summable_frobeniusCoeff_of_nonresonant hR hfs hgs h₁ hnonres₁ hz,
      summable_frobeniusCoeff_of_nonresonant hR hfs hgs h₂ hnonres₂ hz⟩,
    frobeniusAnalyticFactor_isLinearODE2SolutionOn hR hf hg h₁ hnonres₁,
    frobeniusAnalyticFactor_isLinearODE2SolutionOn hR hf hg h₂ hnonres₂, ?_⟩
  rintro ⟨c, hc⟩
  let A₁ := frobeniusAnalyticFactor fs gs α₁ z₀
  let A₂ := frobeniusAnalyticFactor fs gs α₂ z₀
  have hA₁ : AnalyticOnNhd ℂ A₁ (Metric.ball z₀ R) :=
    analyticOnNhd_frobeniusAnalyticFactor hR hfs hgs h₁ hnonres₁
  have hA₂ : AnalyticOnNhd ℂ A₂ (Metric.ball z₀ R) :=
    analyticOnNhd_frobeniusAnalyticFactor hR hfs hgs h₂ hnonres₂
  have ha₁ := hA₁ z₀ (by simpa only [Metric.mem_ball, dist_self] using hR)
  have ha₂ := hA₂ z₀ (by simpa only [Metric.mem_ball, dist_self] using hR)
  let H := fun z => (z - z₀) * (A₁ z * deriv A₂ z - deriv A₁ z * A₂ z) +
    (α₂ - α₁) * (A₁ z * A₂ z)
  have hH : AnalyticAt ℂ H z₀ :=
    ((analyticAt_id.sub analyticAt_const).mul
      ((ha₁.mul ha₂.deriv).sub (ha₁.deriv.mul ha₂))).add
        (analyticAt_const.mul (ha₁.mul ha₂))
  have hH₀ : H z₀ = α₂ - α₁ := by
    simp only [H, A₁, A₂, sub_self, zero_mul, zero_add,
      frobeniusAnalyticFactor_self, mul_one]
  have hnear : ∀ᶠ z in 𝓝 z₀, H z ≠ 0 :=
    hH.continuousAt.eventually_ne (hH₀ ▸ sub_ne_zero.mpr hne.symm)
  obtain ⟨ε, hε, hεH⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min ε R / 2
  have hrpos : 0 < r := div_pos (lt_min hε hR) (by norm_num)
  have hrmin : r < min ε R := by dsimp only [r]; linarith [lt_min hε hR]
  have hrε : r < ε := hrmin.trans_le (min_le_left ε R)
  have hrR : r < R := hrmin.trans_le (min_le_right ε R)
  let z := z₀ + (r : ℂ)
  have hzdiff : z - z₀ = (r : ℂ) := by dsimp only [z]; ring
  have hznorm : ‖z - z₀‖ = r := by
    rw [hzdiff, norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
  have hz : z ∈ slitDisc z₀ R := by
    refine ⟨?_, ?_⟩
    · rw [hzdiff]
      exact ofReal_mem_slitPlane.mpr hrpos
    · rw [hznorm]
      exact hrR
  have hHz : H z ≠ 0 := hεH (by rw [dist_eq_norm, hznorm]; exact hrε)
  have haz₁ : AnalyticAt ℂ A₁ z :=
    hA₁ z (by simpa only [Metric.mem_ball, dist_eq_norm, hznorm] using hrR)
  have haz₂ : AnalyticAt ℂ A₂ z :=
    hA₂ z (by simpa only [Metric.mem_ball, dist_eq_norm, hznorm] using hrR)
  let D₁ := α₁ * (z - z₀) ^ (α₁ - 1) * A₁ z + (z - z₀) ^ α₁ * deriv A₁ z
  let D₂ := α₂ * (z - z₀) ^ (α₂ - 1) * A₂ z + (z - z₀) ^ α₂ * deriv A₂ z
  have hd₁ : HasDerivAt (fun w => (w - z₀) ^ α₁ * A₁ w) D₁ z := by
    exact ((((hasDerivAt_id z).sub_const z₀).cpow_const hz.1).mul
      haz₁.differentiableAt.hasDerivAt).congr_deriv (by dsimp only [D₁, id_eq]; ring)
  have hd₂ : HasDerivAt (fun w => (w - z₀) ^ α₂ * A₂ w) D₂ z := by
    exact ((((hasDerivAt_id z).sub_const z₀).cpow_const hz.1).mul
      haz₂.differentiableAt.hasDerivAt).congr_deriv (by dsimp only [D₂, id_eq]; ring)
  have hS : IsOpen (slitDisc z₀ R) :=
    (isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have heq : (fun w => (w - z₀) ^ α₁ * A₁ w) =ᶠ[𝓝 z]
      (fun w => c * ((w - z₀) ^ α₂ * A₂ w)) :=
    eventually_of_mem (hS.mem_nhds hz) hc
  have hder : D₁ = c * D₂ :=
    (hd₁.congr_of_eventuallyEq heq.symm).unique (hd₂.const_mul c)
  have hval : (z - z₀) ^ α₁ * A₁ z = c * ((z - z₀) ^ α₂ * A₂ z) := hc z hz
  have hWr : (z - z₀) ^ α₁ * A₁ z * D₂ - D₁ * ((z - z₀) ^ α₂ * A₂ z) = 0 := by
    rw [hval, hder]
    ring
  have hpow (α : ℂ) : (z - z₀) ^ α = (z - z₀) * (z - z₀) ^ (α - 1) := by
    calc
      (z - z₀) ^ α = (z - z₀) ^ (1 + (α - 1)) := by congr 1; ring
      _ = (z - z₀) ^ (1 : ℂ) * (z - z₀) ^ (α - 1) :=
        cpow_add _ _ (slitPlane_ne_zero hz.1)
      _ = _ := by rw [cpow_one]
  have hfactor : (z - z₀) ^ α₁ * A₁ z * D₂ - D₁ * ((z - z₀) ^ α₂ * A₂ z) =
      (z - z₀) ^ (α₁ - 1) * (z - z₀) ^ (α₂ - 1) * (z - z₀) * H z := by
    dsimp only [D₁, D₂, H]
    rw [hpow α₁, hpow α₂]
    ring
  have hnonzero : (z - z₀) ^ (α₁ - 1) * (z - z₀) ^ (α₂ - 1) * (z - z₀) * H z ≠ 0 :=
    mul_ne_zero
    (mul_ne_zero (mul_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz.1)))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz.1))))
      (slitPlane_ne_zero hz.1)) hHz
  exact hnonzero (hfactor.symm.trans hWr)

open ODE.ResonantCoefficients in
/-- DLMF 2.7.6: if `α₁ - α₂ = N ∈ {0, 1, 2, …}`, the Frobenius solution `w₁` exists, and there
is an independent solution
`w₂(z) = (z-z₀)^{α₂} ∑_{s ≠ N} b_s (z-z₀)^s + c w₁(z) ln(z - z₀)`, with `c = 1` if `N = 0` and
`b_0 = 1` if `N ≥ 1`; the series converges for `|z - z₀| < R` (2.7.i.p5).
The indices are indicial roots; when `N = 0`, `hdouble` requires the selected root
to have multiplicity two. -/
@[dlmf 2.7.E6]
theorem frobenius_log_solution {f g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {fs gs : ℕ → ℂ}
    (hf : ∀ z, z ≠ z₀ → ‖z - z₀‖ < R → HasSum (fun s => fs s * (z - z₀) ^ s) ((z - z₀) * f z))
    (hg : ∀ z, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun s => gs s * (z - z₀) ^ s) ((z - z₀) ^ 2 * g z))
    {α₁ α₂ : ℂ} (h₁ : indicialPoly (fs 0) (gs 0) α₁ = 0) (h₂ : indicialPoly (fs 0) (gs 0) α₂ = 0)
    {N : ℕ} (hN : α₁ - α₂ = N)
    (hdouble : N = 0 → 2 * α₁ + fs 0 - 1 = 0) :
    let w₁ : ℂ → ℂ := fun z => (z - z₀) ^ α₁ * ∑' s, frobeniusCoeff fs gs α₁ s * (z - z₀) ^ s
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 w₁ (slitDisc z₀ R) ∧
    ∃ (b : ℕ → ℂ) (c : ℂ), (N = 0 → c = 1) ∧ (1 ≤ N → b 0 = 1) ∧
      (∀ z, ‖z - z₀‖ < R → Summable (fun s => b s * (z - z₀) ^ s)) ∧
      AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 (fun z => (z - z₀) ^ α₂ *
          ∑' s, (if s = N then 0 else b s) * (z - z₀) ^ s + c * w₁ z * log (z - z₀))
        (slitDisc z₀ R) ∧
      ¬ ∃ d : ℂ, ∀ z ∈ slitDisc z₀ R, (z - z₀) ^ α₂ *
          ∑' s, (if s = N then 0 else b s) * (z - z₀) ^ s + c * w₁ z * log (z - z₀) =
        d * w₁ z := by
  have hindices : α₁ + α₂ = 1 - fs 0 := indices_add_eq_of_sub_eq_natCast h₁ h₂ hN hdouble
  intro w₁
  have hfs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => fs n * t ^ n) :=
    summable_mul_pow_of_hasSum hf
  have hgs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => gs n * t ^ n) :=
    summable_mul_pow_of_hasSum hg
  have hsource : 2 * α₁ + fs 0 - 1 = (N : ℂ) := by linear_combination hindices + hN
  have hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α₁ + n) ≠ 0 :=
    indicialPoly_add_natCast_ne_zero h₁ hsource
  let a := frobeniusCoeff fs gs α₁
  let Y := frobeniusAnalyticFactor fs gs α₁ 0
  let S := sourceCoefficient fs a α₁
  let c := logCoefficient fs gs S α₂ N
  let b := coefficient fs gs S α₂ N c
  let B := fun u : ℂ => ∑' n, b n * u ^ n
  have ha : a 0 = 1 := by simp only [a, frobeniusCoeff]
  have hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal R) := hasFPowerSeriesOnBall_frobeniusAnalyticFactor hR hfs hgs h₁ hnonres
  have hYa : AnalyticOnNhd ℂ Y (Metric.ball 0 R) :=
    analyticOnNhd_frobeniusAnalyticFactor hR hfs hgs h₁ hnonres
  have hY₀ : Y 0 = 1 := frobeniusAnalyticFactor_self _ _ _ _
  have hnorm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖b n‖ * r ^ n) :=
    summable_norm_coefficient_mul_pow (α := α₁) (β := α₂) (N := N)
      hfs hgs hY ha hsource
  have hB : HasFPowerSeriesOnBall B (FormalMultilinearSeries.ofScalars ℂ b) 0
      (ENNReal.ofReal R) :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hR hnorm
  have hBa : AnalyticOnNhd ℂ B (Metric.ball 0 R) := by
    simpa only [Metric.eball_ofReal] using hB.analyticOnNhd
  have hbN : b N = 0 := coefficient_resonant fs gs S α₂ c N
  have hb₀ : b 0 = if N = 0 then 0 else 1 := coefficient_zero fs gs S α₂ N c
  have hB₀ : B 0 = if N = 0 then 0 else 1 := by
    have he : B 0 = b 0 := by
      dsimp only [B]
      rw [tsum_eq_single 0]
      · simp only [pow_zero, mul_one]
      · intro n hn
        simp only [zero_pow hn, mul_zero]
    exact he.trans hb₀
  have hc : N = 0 → c = 1 := by
    intro hn
    simp only [c, logCoefficient, hn, ite_true]
  have hcut (n : ℕ) : (if n = N then 0 else b n) = b n := by
    by_cases hn : n = N
    · subst n
      simp only [ite_true, hbN]
    · simp only [hn, ite_false]
  have hw₁fun : w₁ = fun z => (z - z₀) ^ α₁ * Y (z - z₀) := by
    funext z
    simp only [w₁, Y, frobeniusAnalyticFactor, sub_zero]
  have hsecond : AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0
      (fun z => (z - z₀) ^ α₂ * B (z - z₀) + c * w₁ z * log (z - z₀))
      (slitDisc z₀ R) := by
    rw [hw₁fun]
    refine isLinearODE2SolutionOn_cpow_log_pair hYa hBa hN (fun z hz => ?_) (fun z hz => ?_)
    · have hne : z ≠ z₀ := sub_ne_zero.mp (slitPlane_ne_zero hz.1)
      have hYn := frobeniusAnalyticFactor_normalized_equation hR hfs hgs h₁ hnonres hz.2
      dsimp only at hYn
      rw [(hf z hne hz.2).tsum_eq, (hg z hne hz.2).tsum_eq] at hYn
      linear_combination hYn
    · have hne : z ≠ z₀ := sub_ne_zero.mp (slitPlane_ne_zero hz.1)
      have hBn := normalized_equation hfs hgs hY ha h₂ hindices hN hz.2
      dsimp only at hBn
      rw [(hf z hne hz.2).tsum_eq, (hg z hne hz.2).tsum_eq] at hBn
      linear_combination hBn
  refine ⟨frobeniusAnalyticFactor_isLinearODE2SolutionOn hR hf hg h₁ hnonres,
    b, c, hc, ?_, ?_, ?_, ?_⟩
  · intro hn
    rw [hb₀, ite_eq_right (by omega)]
  · intro z hz
    have hball : z - z₀ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
        ENNReal.coe_lt_ofReal, coe_nnNorm] using hz
    exact (hB.hasSum_mul_pow hball).summable
  · simpa only [hcut] using hsecond
  · have hi := Complex.not_exists_cpow_log_pair_eq_const_mul
      (z₀ := z₀) hR hYa hBa hY₀ hB₀ hc hN
    simpa only [hcut, slitDisc, Set.mem_ofPred_eq, and_imp, Y, frobeniusAnalyticFactor,
      sub_zero, w₁, B] using hi


/-! ### §2.7(ii) Irregular singularities of rank 1 -/

/-- DLMF 2.7.ii: a regular singularity has rank `0`. -/
@[dlmf 2.7.ii]
theorem hasSingularityRank_zero_of_regularSingular {f g : ℂ → ℂ} {z₀ : ℂ}
    (h : Complex.LinearODERegularSingularAt ![g, f] z₀) : HasSingularityRank f g z₀ 0 := by
  obtain ⟨-, hF, hG⟩ := (linearODERegularSingularAt_iff f g z₀).1 h
  refine ⟨⟨le_rfl, ?_, ?_⟩, fun ℓ hℓ => hℓ.1⟩
  · simpa using hF
  · simpa using hG

/-- DLMF 2.7.9 and the failure criterion after 2.7.11: if `λ₁, λ₂` are the roots of the
characteristic equation `λ² + f₀λ + g₀ = 0` (in Vieta form `λ₁ + λ₂ = -f₀`, `λ₁λ₂ = g₀`), then
`f₀ + 2λ₁ = λ₁ - λ₂`, so the recursion 2.7.11 for `j = 1` fails iff `λ₁ = λ₂`, iff
`f₀² = 4g₀`. -/
@[dlmf 2.7.E9]
theorem characteristic_roots_eq_iff {f₀ g₀ l₁ l₂ : ℂ} (hs : l₁ + l₂ = -f₀) (hp : l₁ * l₂ = g₀) :
    f₀ + 2 * l₁ = l₁ - l₂ ∧ (l₁ = l₂ ↔ f₀ ^ 2 = 4 * g₀) := by
  have hf : f₀ = -(l₁ + l₂) := by linear_combination hs
  rw [hf, ← hp]
  refine ⟨by ring, ⟨fun h => by subst h; ring, fun h => ?_⟩⟩
  have : (l₁ - l₂) ^ 2 = 0 := by linear_combination h
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- A constant multiple of a solution of the lifted equation is a solution. -/
theorem IsLogPlaneSolutionOn.const_mul {f g W : ℂ → ℂ} {U : Set ℂ}
    (hW : IsLogPlaneSolutionOn f g W U) (k : ℂ) :
    IsLogPlaneSolutionOn f g (fun ζ => k * W ζ) U := by
  refine ⟨fun z hz => (hW.differentiableAt z hz).const_mul k, fun z hz => ?_⟩
  rw [deriv_const_mul_field']
  exact ((hW.hasDerivAt_deriv z hz).const_mul k).congr_deriv (by ring)

/-- Changing the sector-orientation constant multiplies the rank-one scale by `exp(μ c)`. -/
theorem rankOneScale_eq_exp_mul (lam μ c : ℂ) :
    rankOneScale lam μ c = fun s ζ => exp (μ * c) * rankOneScale lam μ 0 s ζ := by
  funext s ζ
  rw [rankOneScale_def, rankOneScale_def, ← exp_add]
  ring_nf

/-- DLMF 2.7.14–2.7.16 (with 2.7.7–2.7.11): at a rank-one irregular singularity at infinity
with `λ₁ ≠ λ₂`, there are unique solutions `w₁, w₂` (on the logarithmic plane) with
`w_j(z) ∼ e^{λ_j z} ((λ₂-λ₁) z)^{μ_j} ∑ a_{s,j} z^{-s}` as `z → ∞` in the sectors
`-3π/2 + δ ≤ ph((λ₂-λ₁) z) ≤ 3π/2 - δ` (`j = 1`) and
`-π/2 + δ ≤ ph((λ₂-λ₁) z) ≤ 5π/2 - δ` (`j = 2`), for every `δ > 0`; `μ_j` and `a_{s,j}` are
given by 2.7.10–2.7.11. Uniqueness: any solution with the expansion in one such sector equals
`w_j`. -/
@[dlmf 2.7.E14, dlmf 2.7.E15, dlmf 2.7.E16, dlmf 2.7.E7, dlmf 2.7.E8]
theorem rankOne_exists_unique_solutions {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {a : ℝ} {l₁ l₂ : ℂ}
    (h : IsRankOneAtInfinity f g fs gs a l₁ l₂) :
    let c := Complex.log (l₂ - l₁)
    let μ₁ := rankOneExponent fs gs l₁
    let μ₂ := rankOneExponent fs gs l₂
    ∃ W₁ W₂ : ℂ → ℂ,
      IsLogPlaneSolutionOn f g W₁ (logExterior a) ∧ IsLogPlaneSolutionOn f g W₂ (logExterior a) ∧
      (∀ δ : ℝ, 0 < δ → δ < π →
        HasAsymptoticExpansion (Core.logSectorFilter (-(3 * π / 2) + δ) (3 * π / 2 - δ) c)
          (rankOneScale l₁ μ₁ c) (rankOneCoeff fs gs l₁) W₁ ∧
        HasAsymptoticExpansion (Core.logSectorFilter (-(π / 2) + δ) (5 * π / 2 - δ) c)
          (rankOneScale l₂ μ₂ c) (rankOneCoeff fs gs l₂) W₂) ∧
      (∀ δ : ℝ, 0 < δ → δ < π → ∀ V : ℂ → ℂ, IsLogPlaneSolutionOn f g V (logExterior a) →
        HasAsymptoticExpansion (Core.logSectorFilter (-(3 * π / 2) + δ) (3 * π / 2 - δ) c)
          (rankOneScale l₁ μ₁ c) (rankOneCoeff fs gs l₁) V → EqOn V W₁ (logExterior a)) ∧
      (∀ δ : ℝ, 0 < δ → δ < π → ∀ V : ℂ → ℂ, IsLogPlaneSolutionOn f g V (logExterior a) →
        HasAsymptoticExpansion (Core.logSectorFilter (-(π / 2) + δ) (5 * π / 2 - δ) c)
          (rankOneScale l₂ μ₂ c) (rankOneCoeff fs gs l₂) V → EqOn V W₂ (logExterior a)) := by
  intro c μ₁ μ₂
  obtain ⟨W, hsol, hW⟩ := RankOne.exists_unique_differentiated_solutions h
  -- transfer of expansions between the two normalizations
  have hup {F : Filter ℂ} {lam : ℂ} {V : ℂ → ℂ}
      (hV : HasAsymptoticExpansion F (rankOneScale lam (rankOneExponent fs gs lam) 0)
        (rankOneCoeff fs gs lam) V) :
      HasAsymptoticExpansion F (rankOneScale lam (rankOneExponent fs gs lam) c)
        (rankOneCoeff fs gs lam) (fun ζ => exp (rankOneExponent fs gs lam * c) * V ζ) := by
    rw [rankOneScale_eq_exp_mul]
    exact hV.smul_left fun _ => exp (rankOneExponent fs gs lam * c)
  have hdown {F : Filter ℂ} {lam : ℂ} {V : ℂ → ℂ}
      (hV : HasAsymptoticExpansion F (rankOneScale lam (rankOneExponent fs gs lam) c)
        (rankOneCoeff fs gs lam) V) :
      HasAsymptoticExpansion F (rankOneScale lam (rankOneExponent fs gs lam) 0)
        (rankOneCoeff fs gs lam) (fun ζ => exp (-(rankOneExponent fs gs lam * c)) * V ζ) := by
    have h2 := hV.smul_left fun _ => exp (-(rankOneExponent fs gs lam * c))
    rw [rankOneScale_eq_exp_mul] at h2
    convert h2 using 1
    funext s ζ
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have h1 (δ : ℝ) (hδ : 0 < δ) (hδπ : δ < π) := hW true δ hδ hδπ
  have h2 (δ : ℝ) (hδ : 0 < δ) (hδπ : δ < π) := hW false δ hδ hδπ
  simp only [RankOne.canonicalSector_def, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hback {k : ℂ} {V U : ℂ → ℂ} {ζ : ℂ} (he : exp (-k) * V ζ = U ζ) :
      V ζ = exp k * U ζ := by
    rw [← he, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  refine ⟨fun ζ => exp (μ₁ * c) * W true ζ, fun ζ => exp (μ₂ * c) * W false ζ,
    (hsol true).const_mul _, (hsol false).const_mul _,
    fun δ hδ hδπ => ⟨hup (h1 δ hδ hδπ).1, hup (h2 δ hδ hδπ).1⟩, ?_, ?_⟩
  · intro δ hδ hδπ V hV hE ζ hζ
    exact hback ((h1 δ hδ hδπ).2.2 _ (hV.const_mul _) (hdown hE) hζ)
  · intro δ hδ hδπ V hV hE ζ hζ
    exact hback ((h2 δ hδ hδπ).2.2 _ (hV.const_mul _) (hdown hE) hζ)

namespace RankOne

set_option maxHeartbeats 600000

/-- Horizontal path in the logarithmic plane shifted by the sector center. -/
private def stokesRay (c : ℂ) (θ r : ℝ) : ℂ := (r : ℂ) + (θ : ℂ) * I - c

/-- Translation by the center recovers the path at the given angle. -/
private theorem stokesRay_add_center (c : ℂ) (θ r : ℝ) :
    stokesRay c θ r + c = (r : ℂ) + (θ : ℂ) * I := sub_add_cancel _ _

/-- Approach to infinity in the logarithmic sector along a fixed angle. -/
private theorem tendsto_stokesRay_logSector {c : ℂ} {θ A B : ℝ}
    (hA : A ≤ θ) (hB : θ ≤ B) :
    Tendsto (stokesRay c θ) atTop (Core.logSectorFilter A B c) := by
  rw [Core.logSectorFilter_def]
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h := Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_right atTop (-c.re) tendsto_id :
        Tendsto (fun r : ℝ => r + -c.re) atTop atTop)
    simpa [stokesRay, Function.comp_def, sub_eq_add_neg] using h
  · exact Eventually.of_forall fun r => by
      simpa [stokesRay] using And.intro hA hB

/-- The ray eventually belongs to the logarithmic exterior domain. -/
private theorem eventually_stokesRay_mem_logExterior (c : ℂ) (θ a : ℝ) :
    ∀ᶠ r in atTop, stokesRay c θ r ∈ logExterior a := by
  have h := Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right atTop (-c.re) tendsto_id :
      Tendsto (fun r : ℝ => r + -c.re) atTop atTop)
  simpa [logExterior_def, stokesRay, Function.comp_def, sub_eq_add_neg] using
    h.eventually (eventually_gt_atTop a)

/-- Limit of a normalized Stokes solution along a ray. -/
private theorem tendsto_stokes_normalized_solution {W : ℂ → ℂ}
    {fs gs : ℕ → ℂ} {c lam μ : ℂ} {θ A B : ℝ} (hA : A ≤ θ) (hB : θ ≤ B)
    (h : HasAsymptoticExpansion (Core.logSectorFilter A B c)
      (rankOneScale lam μ c) (rankOneCoeff fs gs lam) W) :
    Tendsto (fun r => W (stokesRay c θ r) / rankOneScale lam μ c 0 (stokesRay c θ r))
      atTop (𝓝 1) := by
  have hN := (h.isBigO 1).comp_tendsto (tendsto_stokesRay_logSector hA hB)
  simp only [Function.comp_def, Finset.range_one, Finset.sum_singleton, smul_eq_mul,
    rankOneCoeff, mul_one] at hN
  have hscale : (fun r => rankOneScale lam μ c 1 (stokesRay c θ r))
      =o[atTop] (fun r => rankOneScale lam μ c 0 (stokesRay c θ r)) := by
    refine (isLittleO_iff_tendsto' (Eventually.of_forall fun r hr =>
      ((exp_ne_zero _ : rankOneScale lam μ c 0 (stokesRay c θ r) ≠ 0) hr).elim)).2 ?_
    have hlim := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-c.re) tendsto_id :
        Tendsto (fun r : ℝ => r + -c.re) atTop atTop))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hlim.congr fun r => ?_
    simp only [Function.comp_apply, rankOneScale_def, Nat.cast_one, Nat.cast_zero, one_mul,
      zero_mul, sub_zero, ← exp_sub, norm_exp]
    congr 1
    rw [show (lam * exp (stokesRay c θ r) + μ * (stokesRay c θ r + c) - stokesRay c θ r) -
      (lam * exp (stokesRay c θ r) + μ * (stokesRay c θ r + c)) = -stokesRay c θ r by ring]
    simp [stokesRay, sub_eq_add_neg]
  have hlim := (hN.trans_isLittleO hscale).tendsto_div_nhds_zero.const_add (1 : ℂ)
  rw [add_zero] at hlim
  refine hlim.congr fun r => ?_
  have hscale₀ : rankOneScale lam μ c 0 (stokesRay c θ r) ≠ 0 := exp_ne_zero _
  rw [sub_div, div_self hscale₀]
  ring

/-- Decay of the recessive scale relative to the dominant scale. -/
private theorem tendsto_stokes_recessive_scale {c κ lam ν μ : ℂ} {θ : ℝ}
    (hphase : ((κ - lam) * exp ((θ : ℂ) * I - c)).re = -1) :
    Tendsto (fun r => rankOneScale κ ν c 0 (stokesRay c θ r) /
      rankOneScale lam μ c 0 (stokesRay c θ r)) atTop (𝓝 0) := by
  set a := (ν - μ).re
  set b := ((ν - μ) * (θ : ℂ) * I).re
  have hnorm (r : ℝ) : ‖rankOneScale κ ν c 0 (stokesRay c θ r) /
      rankOneScale lam μ c 0 (stokesRay c θ r)‖ = Real.exp (-Real.exp r + a * r + b) := by
    simp only [rankOneScale_def, Nat.cast_zero, zero_mul, sub_zero, ← exp_sub, norm_exp]
    have hmul (z : ℂ) (t : ℝ) : (z * (t : ℂ)).re = z.re * t := by simp [mul_re]
    rw [show κ * exp (stokesRay c θ r) + ν * (stokesRay c θ r + c) -
      (lam * exp (stokesRay c θ r) + μ * (stokesRay c θ r + c)) =
      (κ - lam) * exp (stokesRay c θ r) + (ν - μ) * (stokesRay c θ r + c) by ring,
      stokesRay_add_center,
      show stokesRay c θ r = ((θ : ℂ) * I - c) + r by unfold stokesRay; ring,
      exp_add, ← mul_assoc, ← ofReal_exp, mul_add, add_re,
      hmul, hphase, neg_one_mul, add_re, hmul]
    simp only [a, b, mul_assoc, add_assoc]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  have hbound := (Real.tendsto_exp_div_pow_atTop 1).eventually
    (eventually_ge_atTop (|a| + |b| + 1))
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with r hr h1
  simp only [pow_one] at hr
  have hh := (le_div_iff₀ (by linarith : 0 < r)).1 hr
  rw [hnorm]
  apply Real.exp_le_exp.2
  have ha := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : 0 ≤ r)
  have hb := mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  nlinarith [le_abs_self b]

/-- The logarithmic exterior domain is open. -/
private theorem isOpen_logExterior (a : ℝ) : IsOpen (logExterior a) :=
  isOpen_lt continuous_const (Real.continuous_exp.comp continuous_re)

/-- The logarithmic exterior domain is preconnected. -/
private theorem isPreconnected_logExterior {a : ℝ} (ha : 0 ≤ a) :
    IsPreconnected (logExterior a) := by
  rcases ha.eq_or_lt with rfl | ha
  · have he : logExterior 0 = univ := by ext; simp [logExterior_def, Real.exp_pos]
    rw [he]
    exact isPreconnected_univ
  · have he : logExterior a = {z : ℂ | Real.log a < z.re} := by
      ext z
      simp only [logExterior_def, mem_ofPred_eq, Real.log_lt_iff_lt_exp ha]
    rw [he]
    exact (convex_halfSpace_re_gt _).isPreconnected

/-- Analyticity of solutions on the logarithmic exterior domain. -/
private theorem analyticOnNhd_logPlane_solution {f g W : ℂ → ℂ} {a : ℝ}
    (hW : IsLogPlaneSolutionOn f g W (logExterior a)) : AnalyticOnNhd ℂ W (logExterior a) := by
  have hd : DifferentiableOn ℂ W (logExterior a) :=
    fun z hz => (hW.differentiableAt z hz).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_logExterior a)

/-- Second derivative identity for a solution in logarithmic coordinates. -/
private theorem deriv_deriv_logPlane_solution {f g W : ℂ → ℂ} {a : ℝ}
    (hW : IsLogPlaneSolutionOn f g W (logExterior a)) {z : ℂ} (hz : z ∈ logExterior a) :
    deriv (deriv W) z = (1 - exp z * f (exp z)) * deriv W z -
      exp (2 * z) * g (exp z) * W z := by
  rw [hW.ode hz]
  ring

/-- Linear combinations preserve the logarithmic differential equation. -/
private theorem isLogPlaneSolutionOn_linear_combination {f g U V : ℂ → ℂ} {a : ℝ}
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) (s t : ℂ) :
    IsLogPlaneSolutionOn f g (fun z => s * U z + t * V z) (logExterior a) ∧
    ∀ z ∈ logExterior a, deriv (fun z => s * U z + t * V z) z =
      s * deriv U z + t * deriv V z := by
  let p := fun z => 1 - exp z * f (exp z)
  let q := fun z => -(exp (2 * z) * g (exp z))
  have h (W : ℂ → ℂ) (hW : IsLogPlaneSolutionOn f g W (logExterior a)) :
      ∀ z ∈ logExterior a, deriv (deriv W) z = p z * deriv W z + q z * W z := by
    intro z hz
    dsimp only [p, q]
    rw [deriv_deriv_logPlane_solution hW hz]
    ring
  obtain ⟨hA, hder, hODE⟩ := ODE.analyticOnNhd_linearCombination_solution
    (isOpen_logExterior a) (analyticOnNhd_logPlane_solution hU) (analyticOnNhd_logPlane_solution hV)
    (h U hU) (h V hV) s t
  refine ⟨⟨fun z hz => (hA z hz).differentiableAt, fun z hz => ?_⟩, hder⟩
  refine ((hA.deriv z hz).differentiableAt.hasDerivAt.congr_deriv ?_)
  rw [hODE z hz]
  dsimp only [p, q]
  ring

/-- Equality of solutions from matching value and derivative at one point. -/
private theorem eqOn_logPlane_of_jet {f g U V : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {a : ℝ} {l₁ l₂ z₀ : ℂ} (h : IsRankOneAtInfinity f g fs gs a l₁ l₂)
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) (hz₀ : z₀ ∈ logExterior a)
    (h₀ : U z₀ = V z₀) (h₁ : deriv U z₀ = deriv V z₀) : EqOn U V (logExterior a) := by
  let p := fun z => 1 - exp z * f (exp z)
  let q := fun z => -(exp (2 * z) * g (exp z))
  have hnorm : a < ‖exp z₀‖ := by rw [norm_exp]; exact hz₀
  have hf := (Complex.analyticAt_of_hasSum_inv_pow h.a_nonneg h.hasSum_f hnorm).comp
    analyticAt_cexp
  have hg := (Complex.analyticAt_of_hasSum_inv_pow h.a_nonneg h.hasSum_g hnorm).comp
    analyticAt_cexp
  have hp : AnalyticAt ℂ p z₀ := analyticAt_const.sub (analyticAt_cexp.mul hf)
  have hq : AnalyticAt ℂ q z₀ := by
    dsimp only [q]
    exact ((analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).mul hg).neg
  have hODE (W : ℂ → ℂ) (hW : IsLogPlaneSolutionOn f g W (logExterior a)) :
      ∀ z ∈ logExterior a, deriv (deriv W) z = p z * deriv W z + q z * W z := by
    intro z hz
    dsimp only [p, q]
    rw [deriv_deriv_logPlane_solution hW hz]
    ring
  exact ODE.eqOn_of_ode (isOpen_logExterior a) (isPreconnected_logExterior h.a_nonneg)
    (analyticOnNhd_logPlane_solution hU) (analyticOnNhd_logPlane_solution hV) hz₀
    hp.contDiffAt hq.contDiffAt (hODE U hU) (hODE V hV) h₀ h₁

/-- Translate a logarithmic solution by a period. -/
private theorem logPlane_solution_add_period {f g W : ℂ → ℂ} {a : ℝ} {k : ℂ}
    (hW : IsLogPlaneSolutionOn f g W (logExterior a)) (hk : exp k = 1) :
    IsLogPlaneSolutionOn f g (fun z => W (z + k)) (logExterior a) := by
  have hre : k.re = 0 := by
    have H := congrArg norm hk
    rw [norm_exp, norm_one, ← Real.exp_zero] at H
    exact Real.exp_injective H
  have hdomain (z : ℂ) (hz : z ∈ logExterior a) : z + k ∈ logExterior a := by
    simpa [logExterior_def, add_re, hre] using hz
  have he (z : ℂ) : exp (z + k) = exp z := by rw [exp_add, hk, mul_one]
  have he₂ (z : ℂ) : exp (2 * (z + k)) = exp (2 * z) := by
    rw [two_mul, exp_add, he, ← exp_add, ← two_mul]
  have hshift (z : ℂ) : HasDerivAt (fun z => z + k) 1 z := (hasDerivAt_id z).add_const k
  refine DLMF.Painleve.isODE2SolutionOn_of_hasDerivAt (isOpen_logExterior a)
    (v := fun z => deriv W (z + k)) (fun z hz => ?_) (fun z hz => ?_)
  · simpa only [mul_one, Function.comp_def] using
      (hW.hasDerivAt (hdomain z hz)).comp z (hshift z)
  · have H := (hW.hasDerivAt_deriv (z + k) (hdomain z hz)).comp z (hshift z)
    simpa only [mul_one, Function.comp_def, he, he₂] using H

/-- Limit of a normalized Stokes solution after a logarithmic shift. -/
private theorem tendsto_stokes_normalized_shift {W : ℂ → ℂ}
    {fs gs : ℕ → ℂ} {c lam μ : ℂ} {θ δ A B : ℝ}
    (hk : exp ((δ : ℂ) * I) = 1) (hA : A ≤ θ + δ) (hB : θ + δ ≤ B)
    (h : HasAsymptoticExpansion (Core.logSectorFilter A B c)
      (rankOneScale lam μ c) (rankOneCoeff fs gs lam) W) :
    Tendsto (fun r => (exp (-μ * ((δ : ℂ) * I)) * W (stokesRay c θ r + (δ : ℂ) * I)) /
      rankOneScale lam μ c 0 (stokesRay c θ r)) atTop (𝓝 1) := by
  refine (tendsto_stokes_normalized_solution hA hB h).congr fun r => ?_
  have he : stokesRay c (θ + δ) r = stokesRay c θ r + (δ : ℂ) * I := by
    simp only [stokesRay, ofReal_add]
    ring
  rw [he, rankOneScale_def, rankOneScale_def, exp_add _ ((δ : ℂ) * I), hk, mul_one]
  rw [show lam * exp (stokesRay c θ r) + μ * (stokesRay c θ r + (δ : ℂ) * I + c) -
        (0 : ℕ) * (stokesRay c θ r + (δ : ℂ) * I) =
      (lam * exp (stokesRay c θ r) + μ * (stokesRay c θ r + c) -
        (0 : ℕ) * stokesRay c θ r) + μ * ((δ : ℂ) * I) by push_cast; ring]
  simp only [exp_add, div_eq_mul_inv, mul_inv_rev, neg_mul, exp_neg]
  ring

/-- Represent a logarithmic solution in a given solution basis. -/
private theorem exists_logPlane_basis_combination {f g U V : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {a : ℝ} {l₁ l₂ z₀ : ℂ} (h : IsRankOneAtInfinity f g fs gs a l₁ l₂)
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) (hz₀ : z₀ ∈ logExterior a)
    (hdet : U z₀ * deriv V z₀ - V z₀ * deriv U z₀ ≠ 0)
    {W : ℂ → ℂ} (hW : IsLogPlaneSolutionOn f g W (logExterior a)) :
    ∃ s t : ℂ, EqOn W (fun z => s * U z + t * V z) (logExterior a) := by
  let d := U z₀ * deriv V z₀ - V z₀ * deriv U z₀
  let s := (W z₀ * deriv V z₀ - V z₀ * deriv W z₀) / d
  let t := (U z₀ * deriv W z₀ - W z₀ * deriv U z₀) / d
  obtain ⟨hS, hder⟩ := isLogPlaneSolutionOn_linear_combination hU hV s t
  refine ⟨s, t, eqOn_logPlane_of_jet h hW hS hz₀ ?_ ?_⟩
  · dsimp only [s, t]
    field_simp [show d ≠ 0 from hdet]
    unfold d
    ring
  · rw [hder _ hz₀]
    dsimp only [s, t]
    field_simp [show d ≠ 0 from hdet]
    unfold d
    ring

/-- Recessive asymptotics imply a nonzero determinant for the pair. -/
private theorem logPlane_det_ne_zero_of_recessive {f g U V : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {a : ℝ} {l₁ l₂ z₀ : ℂ} (h : IsRankOneAtInfinity f g fs gs a l₁ l₂)
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) (hz₀ : z₀ ∈ logExterior a)
    (hV₀ : V z₀ ≠ 0) {γ : ℝ → ℂ}
    (hγ : ∀ᶠ r in atTop, γ r ∈ logExterior a) (hUnonzero : ∀ᶠ r in atTop, U (γ r) ≠ 0)
    (hVnonzero : ∀ᶠ r in atTop, V (γ r) ≠ 0)
    (hlim : Tendsto (fun r => U (γ r) / V (γ r)) atTop (𝓝 0)) :
    U z₀ * deriv V z₀ - V z₀ * deriv U z₀ ≠ 0 := by
  intro hd
  let c := U z₀ / V z₀
  have hjet : deriv U z₀ = deriv (fun z => c * V z) z₀ := by
    rw [deriv_const_mul_field']
    dsimp only [c]
    field_simp [hV₀]
    linear_combination -hd
  have heq := eqOn_logPlane_of_jet h hU (hV.const_mul c) hz₀
    (by dsimp only [c]; field_simp [hV₀]) hjet
  have he : (fun r => U (γ r) / V (γ r)) =ᶠ[atTop] fun _ => c := by
    filter_upwards [hγ, hVnonzero] with r hr hvr
    rw [heq hr, mul_div_cancel_right₀ _ hvr]
  have hc : c = 0 := tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds |>.symm
  obtain ⟨r, hr, hur⟩ := (hγ.and hUnonzero).exists
  exact hur (by simpa only [hc, zero_mul] using heq hr)

/-- Eventual nonvanishing from a nonzero limit after normalization. -/
private theorem eventually_ne_zero_of_normalized_limit {U s : ℝ → ℂ}
    (h : Tendsto (fun r => U r / s r) atTop (𝓝 1)) : ∀ᶠ r in atTop, U r ≠ 0 := by
  filter_upwards [h.eventually_ne one_ne_zero] with r hr
  exact fun H => hr (by rw [H, zero_div])

/-- Limit of the recessive solution relative to the dominant solution. -/
private theorem tendsto_stokes_recessive_solution {U : ℂ → ℂ}
    {fs gs : ℕ → ℂ} {c κ lam ν μ : ℂ} {θ A B : ℝ} (hA : A ≤ θ) (hB : θ ≤ B)
    (h : HasAsymptoticExpansion (Core.logSectorFilter A B c)
      (rankOneScale κ ν c) (rankOneCoeff fs gs κ) U)
    (hphase : ((κ - lam) * exp ((θ : ℂ) * I - c)).re = -1) :
    Tendsto (fun r => U (stokesRay c θ r) / rankOneScale lam μ c 0 (stokesRay c θ r))
      atTop (𝓝 0) := by
  have hh := (tendsto_stokes_normalized_solution hA hB h).mul
    (tendsto_stokes_recessive_scale (ν := ν) (μ := μ) hphase)
  rw [mul_zero] at hh
  refine hh.congr fun r => ?_
  rw [div_mul_div_cancel₀ (show rankOneScale κ ν c 0 (stokesRay c θ r) ≠ 0 from exp_ne_zero _)]

/-- Uniqueness of the recessive logarithmic solution with prescribed normalization. -/
private theorem eqOn_recessive_logPlane_solution
    {U V F : ℂ → ℂ} {γ : ℝ → ℂ} {S : ℝ → ℂ} {a : ℝ} {s t : ℂ}
    (hγ : ∀ᶠ r in atTop, γ r ∈ logExterior a)
    (hUV : EqOn F (fun z => s * U z + t * V z) (logExterior a))
    (hU : Tendsto (fun r => U (γ r) / S r) atTop (𝓝 1))
    (hV : Tendsto (fun r => V (γ r) / S r) atTop (𝓝 0))
    (hF : Tendsto (fun r => F (γ r) / S r) atTop (𝓝 0)) :
    EqOn F (fun z => t * V z) (logExterior a) := by
  have hsum := (hU.const_mul s).add (hV.const_mul t)
  rw [mul_one, mul_zero, add_zero] at hsum
  have hh : Tendsto (fun r => F (γ r) / S r) atTop (𝓝 s) := by
    refine hsum.congr' (hγ.mono fun r hr => ?_)
    -- beta-reduce the right side so that `add_div` applies
    change _ = F (γ r) / S r
    rw [hUV hr, add_div, mul_div_assoc, mul_div_assoc]
  have hs : s = 0 := tendsto_nhds_unique hh hF
  simpa only [hs, zero_mul, zero_add] using hUV

/-- Find a point where the solution matrix is invertible. -/
private theorem exists_logPlane_basis_point {f g U V : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {a : ℝ} {l₁ l₂ : ℂ} (h : IsRankOneAtInfinity f g fs gs a l₁ l₂)
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) {c lam μ : ℂ} {θ : ℝ}
    (hU₀ : ∀ᶠ r in atTop, U (stokesRay c θ r) ≠ 0)
    (hUr : Tendsto (fun r => U (stokesRay c θ r) / rankOneScale lam μ c 0 (stokesRay c θ r))
      atTop (𝓝 0))
    (hV₁ : Tendsto (fun r => V (stokesRay c θ r) / rankOneScale lam μ c 0 (stokesRay c θ r))
      atTop (𝓝 1)) :
    ∃ z ∈ logExterior a, U z * deriv V z - V z * deriv U z ≠ 0 := by
  have hratio : Tendsto (fun r => U (stokesRay c θ r) / V (stokesRay c θ r)) atTop (𝓝 0) := by
    have hh := hUr.div hV₁ one_ne_zero
    rw [zero_div] at hh
    refine hh.congr fun r => ?_
    exact div_div_div_cancel_right₀ (show rankOneScale lam μ c 0 (stokesRay c θ r) ≠ 0
      from exp_ne_zero _) _ _
  have hV' := eventually_ne_zero_of_normalized_limit hV₁
  have hγ := eventually_stokesRay_mem_logExterior c θ a
  obtain ⟨r, hr, hVr⟩ := (hγ.and hV').exists
  exact ⟨stokesRay c θ r, hr,
    logPlane_det_ne_zero_of_recessive h hU hV hr hVr hγ hU₀ hV' hratio⟩

/-- Obtain a Stokes multiplier from neighboring sector data. -/
private theorem exists_stokes_multiplier_of_seam
    {f g U V : ℂ → ℂ} {fs gs : ℕ → ℂ} {a : ℝ} {l₁ l₂ : ℂ}
    (h : IsRankOneAtInfinity f g fs gs a l₁ l₂)
    (hU : IsLogPlaneSolutionOn f g U (logExterior a))
    (hV : IsLogPlaneSolutionOn f g V (logExterior a)) {z₀ : ℂ} (hz₀ : z₀ ∈ logExterior a)
    (hdet : U z₀ * deriv V z₀ - V z₀ * deriv U z₀ ≠ 0)
    {c lam μ : ℂ} {θ δ A B : ℝ} (hk : exp ((δ : ℂ) * I) = 1)
    (hA : A ≤ θ) (hB : θ ≤ B) (hA' : A ≤ θ + δ) (hB' : θ + δ ≤ B)
    (hE : HasAsymptoticExpansion (Core.logSectorFilter A B c)
      (rankOneScale lam μ c) (rankOneCoeff fs gs lam) U)
    (hVr : Tendsto (fun r => V (stokesRay c θ r) / rankOneScale lam μ c 0 (stokesRay c θ r))
      atTop (𝓝 0)) :
    ∃ C : ℂ, ∀ z ∈ logExterior a,
      U z = exp (-μ * ((δ : ℂ) * I)) * U (z + (δ : ℂ) * I) + C * V z := by
  let k := (δ : ℂ) * I
  let scale := exp (-μ * k)
  let shifted := fun z => U (z + k)
  let F := fun z => U z - scale * shifted z
  have hshifted : IsLogPlaneSolutionOn f g shifted (logExterior a) :=
    logPlane_solution_add_period hU hk
  have hF : IsLogPlaneSolutionOn f g F (logExterior a) := by
    simpa only [F, one_mul, neg_mul, ← sub_eq_add_neg] using
      (isLogPlaneSolutionOn_linear_combination hU hshifted 1 (-scale)).1
  obtain ⟨s, t, hbasis⟩ := exists_logPlane_basis_combination h hU hV hz₀ hdet hF
  have hu := tendsto_stokes_normalized_solution hA hB hE
  have hshift := tendsto_stokes_normalized_shift hk hA' hB' hE
  have hFn : Tendsto (fun r => F (stokesRay c θ r) /
      rankOneScale lam μ c 0 (stokesRay c θ r)) atTop (𝓝 0) := by
    simpa only [F, scale, shifted, k, sub_div, sub_self] using hu.sub hshift
  have hFv := eqOn_recessive_logPlane_solution (eventually_stokesRay_mem_logExterior c θ a)
    hbasis hu hVr hFn
  exact ⟨t, fun z hz => sub_eq_iff_eq_add'.1 (hFv hz)⟩

end RankOne

open RankOne in
/-- DLMF 2.7.17: connection formulas with the **Stokes multipliers** `C₁, C₂`: the solutions
`w₁, w₂` of 2.7.14 satisfy `w₁(z) = e^{2πiμ₁} w₁(z e^{-2πi}) + C₁ w₂(z)` and
`w₂(z) = e^{-2πiμ₂} w₂(z e^{2πi}) + C₂ w₁(z)` (on the logarithmic plane, `z e^{±2πi}` is
`ζ ± 2πi`). -/
@[dlmf 2.7.E17]
theorem rankOne_stokes_multipliers {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {a : ℝ} {l₁ l₂ : ℂ}
    (h : IsRankOneAtInfinity f g fs gs a l₁ l₂) {W₁ W₂ : ℂ → ℂ}
    (hW₁ : IsLogPlaneSolutionOn f g W₁ (logExterior a))
    (hW₂ : IsLogPlaneSolutionOn f g W₂ (logExterior a))
    (hE₁ : HasAsymptoticExpansion (Core.logSectorFilter (-π) π (Complex.log (l₂ - l₁)))
      (rankOneScale l₁ (rankOneExponent fs gs l₁) (Complex.log (l₂ - l₁)))
      (rankOneCoeff fs gs l₁) W₁)
    (hE₂ : HasAsymptoticExpansion (Core.logSectorFilter 0 (2 * π) (Complex.log (l₂ - l₁)))
      (rankOneScale l₂ (rankOneExponent fs gs l₂) (Complex.log (l₂ - l₁)))
      (rankOneCoeff fs gs l₂) W₂) :
    ∃ C₁ C₂ : ℂ, ∀ ζ ∈ logExterior a,
      W₁ ζ = exp (2 * π * I * rankOneExponent fs gs l₁) * W₁ (ζ - 2 * π * I) + C₁ * W₂ ζ ∧
      W₂ ζ = exp (-(2 * π * I * rankOneExponent fs gs l₂)) * W₂ (ζ + 2 * π * I) + C₂ * W₁ ζ := by
  set c := log (l₂ - l₁)
  set μ₁ := rankOneExponent fs gs l₁
  set μ₂ := rankOneExponent fs gs l₂
  let k : ℂ := 2 * π * I
  have hk : exp k = 1 := exp_two_pi_mul_I
  have hk₁ : ((-(2 * π) : ℝ) : ℂ) * I = -k := by simp [k, ofReal_mul]
  have hk₂ : (((2 * π) : ℝ) : ℂ) * I = k := by simp [k, ofReal_mul]
  have hk' : exp (((-(2 * π) : ℝ) : ℂ) * I) = 1 := by rw [hk₁, exp_neg, hk, inv_one]
  have hlog : exp c = l₂ - l₁ := exp_log (sub_ne_zero.mpr h.roots_ne.symm)
  have hc : (l₂ - l₁) * exp (-c) = 1 := by
    rw [exp_neg, hlog, mul_inv_cancel₀ (sub_ne_zero.mpr h.roots_ne.symm)]
  have hphase₀ : ((l₁ - l₂) * exp (((0 : ℝ) : ℂ) * I - c)).re = -1 := by
    rw [ofReal_zero, zero_mul, zero_sub, show l₁ - l₂ = -(l₂ - l₁) by ring, neg_mul, hc]
    simp
  have hphaseπ : ((l₂ - l₁) * exp ((π : ℂ) * I - c)).re = -1 := by
    rw [show exp ((π : ℂ) * I - c) = -exp (-c) by
      rw [sub_eq_add_neg, exp_add, exp_pi_mul_I, neg_one_mul], mul_neg, hc]
    simp
  have hπ := Real.pi_pos
  have h1₀ := tendsto_stokes_normalized_solution (θ := 0) (by linarith) hπ.le hE₁
  have h2₀ := tendsto_stokes_normalized_solution (θ := 0) le_rfl (by linarith) hE₂
  have h1r := tendsto_stokes_recessive_solution (θ := 0) (μ := μ₂)
    (by linarith) hπ.le hE₁ hphase₀
  have h2r := tendsto_stokes_recessive_solution (θ := π) (μ := μ₁)
    hπ.le (by linarith) hE₂ hphaseπ
  obtain ⟨z, hz, hdet⟩ := exists_logPlane_basis_point h hW₁ hW₂
    (eventually_ne_zero_of_normalized_limit h1₀) h1r h2₀
  have hdet' : W₂ z * deriv W₁ z - W₁ z * deriv W₂ z ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  obtain ⟨C₁, hC₁⟩ := exists_stokes_multiplier_of_seam h hW₁ hW₂ hz hdet
    (θ := π) hk' (by linarith) le_rfl (by linarith) (by linarith) hE₁ h2r
  obtain ⟨C₂, hC₂⟩ := exists_stokes_multiplier_of_seam h hW₂ hW₁ hz hdet'
    (θ := 0) (show exp ((((2 * π) : ℝ) : ℂ) * I) = 1 by rw [hk₂, hk])
    le_rfl (by linarith) (by linarith) (by linarith) hE₂ h1r
  rw [hk₁, show -μ₁ * -k = k * μ₁ by ring] at hC₁
  rw [hk₂, show -μ₂ * k = -(k * μ₂) by ring] at hC₂
  exact ⟨C₁, C₂, fun z hz => ⟨hC₁ z hz, hC₂ z hz⟩⟩

/-- DLMF 2.7.12–2.7.13 with 2.7.18 (resurgence of the late coefficients): with the Stokes
multipliers `C₁, C₂` of 2.7.17 and `Λ₁ = -i e^{(μ₂-μ₁)πi} C₁/(2π)`, `Λ₂ = i C₂/(2π)`,
`a_{s,1} = Λ₁ (λ₁-λ₂)^{-s} (∑_{j<J} a_{j,2} (λ₁-λ₂)^j Γ(s+μ₂-μ₁-j)
  + O(Γ(s+μ₂-μ₁-J)))` as `s → ∞`, and symmetrically for `a_{s,2}`. The bound below is
`O(|λ₁-λ₂|^{-s} |Γ(s+μ₂-μ₁-J)|)`, without the factor `Λ₁`. -/
@[dlmf 2.7.E12, dlmf 2.7.E13, dlmf 2.7.E18]
theorem rankOne_late_coefficients {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {a : ℝ} {l₁ l₂ : ℂ}
    (h : IsRankOneAtInfinity f g fs gs a l₁ l₂) {W₁ W₂ : ℂ → ℂ}
    (hW₁ : IsLogPlaneSolutionOn f g W₁ (logExterior a))
    (hW₂ : IsLogPlaneSolutionOn f g W₂ (logExterior a))
    (hE₁ : HasAsymptoticExpansion (Core.logSectorFilter (-π) π (Complex.log (l₂ - l₁)))
      (rankOneScale l₁ (rankOneExponent fs gs l₁) (Complex.log (l₂ - l₁)))
      (rankOneCoeff fs gs l₁) W₁)
    (hE₂ : HasAsymptoticExpansion (Core.logSectorFilter 0 (2 * π) (Complex.log (l₂ - l₁)))
      (rankOneScale l₂ (rankOneExponent fs gs l₂) (Complex.log (l₂ - l₁)))
      (rankOneCoeff fs gs l₂) W₂)
    {C₁ C₂ : ℂ}
    (hC : ∀ ζ ∈ logExterior a,
      W₁ ζ = exp (2 * π * I * rankOneExponent fs gs l₁) * W₁ (ζ - 2 * π * I) + C₁ * W₂ ζ ∧
      W₂ ζ = exp (-(2 * π * I * rankOneExponent fs gs l₂)) * W₂ (ζ + 2 * π * I) + C₂ * W₁ ζ)
    (J : ℕ) :
    let μ₁ := rankOneExponent fs gs l₁
    let μ₂ := rankOneExponent fs gs l₂
    let Λ₁ := -I * exp ((μ₂ - μ₁) * π * I) * C₁ / (2 * π)
    let Λ₂ := I * C₂ / (2 * π)
    (fun s : ℕ => rankOneCoeff fs gs l₁ s - Λ₁ / (l₁ - l₂) ^ s *
        ∑ j ∈ Finset.range J, rankOneCoeff fs gs l₂ j * (l₁ - l₂) ^ j * Gamma (s + μ₂ - μ₁ - j))
      =O[atTop] (fun s : ℕ => ‖Gamma (s + μ₂ - μ₁ - J)‖ / ‖l₁ - l₂‖ ^ s) ∧
    (fun s : ℕ => rankOneCoeff fs gs l₂ s - Λ₂ / (l₂ - l₁) ^ s *
        ∑ j ∈ Finset.range J, rankOneCoeff fs gs l₁ j * (l₂ - l₁) ^ j * Gamma (s + μ₁ - μ₂ - j))
      =O[atTop] (fun s : ℕ => ‖Gamma (s + μ₁ - μ₂ - J)‖ / ‖l₁ - l₂‖ ^ s) := by
  sorry

/-- DLMF 2.7.19 (Fabry's transformation): if `w` solves 2.7.1 on an open set `U`, then
`W(t) = e^{f₀ t²/2} w(t²)` (that is, `w = e^{-f₀ z/2} W`, `t = z^{1/2}`) solves
`W'' + F(t) W' + G(t) W = 0` with `F(t) = 2t (f(t²) - f₀) - 1/t` and
`G(t) = 4t² (g(t²) - f₀ f(t²)/2 + f₀²/4)`, on `{t ≠ 0 : t² ∈ U}`. -/
@[dlmf 2.7.E19]
theorem fabry_transformation {f g w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw : AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0 w U) (f₀ : ℂ) :
    AlgebraicAnalytic.IsLinearODE2SolutionOn (fun t => 2 * t * (f (t ^ 2) - f₀) - 1 / t)
      (fun t => 4 * t ^ 2 * (g (t ^ 2) - f₀ * f (t ^ 2) / 2 + f₀ ^ 2 / 4)) 0
      (fun t => exp (f₀ * t ^ 2 / 2) * w (t ^ 2)) {t : ℂ | t ≠ 0 ∧ t ^ 2 ∈ U} := by
  have hT : IsOpen {t : ℂ | t ≠ 0 ∧ t ^ 2 ∈ U} :=
    isOpen_ne_fun continuous_id continuous_const |>.inter
      (hU.preimage (by fun_prop))
  have hs (t : ℂ) : HasDerivAt (fun t : ℂ => t ^ 2) (2 * t) t := by
    convert! (hasDerivAt_id t).pow 2 using 1; simp
  have he (t : ℂ) : HasDerivAt (fun t : ℂ => exp (f₀ * t ^ 2 / 2))
      (exp (f₀ * t ^ 2 / 2) * (f₀ * t)) t := by
    convert (((hs t).const_mul f₀).div_const 2).cexp using 1; ring
  rw [isLinearODE2SolutionOn_iff_isODE2SolutionOn] at hw ⊢
  refine DLMF.Painleve.isODE2SolutionOn_of_hasDerivAt hT
    (v := fun t => exp (f₀ * t ^ 2 / 2) *
      (f₀ * t * w (t ^ 2) + 2 * t * deriv w (t ^ 2))) ?_ ?_
  · intro t ht
    have hwt : HasDerivAt (fun s : ℂ => w (s ^ 2))
        (deriv w (t ^ 2) * (2 * t)) t :=
      (hw.hasDerivAt (z := t ^ 2) ht.2).comp (h := fun s : ℂ => s ^ 2) t (hs t)
    refine ((he t).mul hwt).congr_deriv ?_
    ring
  · intro t ht
    have hwt : HasDerivAt (fun s : ℂ => w (s ^ 2))
        (deriv w (t ^ 2) * (2 * t)) t :=
      (hw.hasDerivAt (z := t ^ 2) ht.2).comp (h := fun s : ℂ => s ^ 2) t (hs t)
    have hw't : HasDerivAt (fun s : ℂ => deriv w (s ^ 2))
        (-(f (t ^ 2) * deriv w (t ^ 2) + g (t ^ 2) * w (t ^ 2)) * (2 * t)) t :=
      (hw.hasDerivAt_deriv (t ^ 2) ht.2).comp (h := fun s : ℂ => s ^ 2) t (hs t)
    have hlinear (c : ℂ) : HasDerivAt (fun t : ℂ => c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    refine ((he t).mul (((hlinear f₀).mul hwt).add
      ((hlinear 2).mul hw't))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    field_simp [ht.1]
    ring


/-- DLMF 2.7.ii (Fabry's transformation, the dichotomy): if `f₀² = 4g₀`, the coefficients of
the transformed equation of 2.7.19 have the expansions
`t F(t) = (2f₁ - 1) + ∑_{s≥1} 2 f_{s+1} t^{-2s}` and
`G(t) = ∑_{s≥0} 4 (g_{s+1} - f₀ f_{s+1}/2) t^{-2s}`, so its characteristic equation is
`λ² + 4(g₁ - f₀f₁/2) = 0`: either `g₁ ≠ f₀f₁/2` and the roots are unequal, or `t F(t)` and
`t² G(t)` are power series in `t⁻¹` and `t = ∞` is a regular singularity.
The variable `t` is nonzero, as in Fabry’s transformation; the totalized value at zero
does not satisfy these series identities. -/
@[dlmf 2.7.ii]
theorem fabry_coefficients {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {a : ℝ}
    (hf : ∀ z : ℂ, a < ‖z‖ → HasSum (fun s => fs s * z⁻¹ ^ s) (f z))
    (hg : ∀ z : ℂ, a < ‖z‖ → HasSum (fun s => gs s * z⁻¹ ^ s) (g z))
    (h0 : fs 0 ^ 2 = 4 * gs 0) {t : ℂ} (ht : a < ‖t ^ 2‖) (ht0 : t ≠ 0) :
    HasSum (fun s => (if s = 0 then 2 * fs 1 - 1 else 2 * fs (s + 1)) * (t⁻¹ ^ 2) ^ s)
        (t * (2 * t * (f (t ^ 2) - fs 0) - 1 / t)) ∧
      HasSum (fun s => 4 * (gs (s + 1) - fs 0 * fs (s + 1) / 2) * (t⁻¹ ^ 2) ^ s)
        (4 * t ^ 2 * (g (t ^ 2) - fs 0 * f (t ^ 2) / 2 + fs 0 ^ 2 / 4)) := by
  have htail (c : ℕ → ℂ) (v : ℂ)
      (hc : HasSum (fun s => c s * (t ^ 2)⁻¹ ^ s) v) :
      HasSum (fun s => c (s + 1) * (t⁻¹ ^ 2) ^ s) (t ^ 2 * (v - c 0)) := by
    have hs := ((hasSum_nat_add_iff' 1).mpr hc).mul_left (t ^ 2)
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hs
    convert! hs using 1
    ext s
    rw [pow_succ ((t ^ 2)⁻¹) s, inv_pow]
    field_simp
  have hfs := htail fs (f (t ^ 2)) (hf _ ht)
  have hgs := htail gs (g (t ^ 2)) (hg _ ht)
  constructor
  · have hs := (hfs.mul_left 2).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    convert! hs using 1
    · ext s
      by_cases hs0 : s = 0 <;> simp [hs0]; ring
    · field_simp
  · have hs := (hgs.sub (hfs.mul_left (fs 0 / 2))).mul_left 4
    convert! hs using 1
    · ext s
      ring
    · linear_combination -(t ^ 2) * h0


/-! ### §2.7(iv) Numerically satisfactory solutions -/

/-- DLMF 2.7.35–2.7.36: `e^z` and `e^{-z}` solve `w'' = w`, and every entire solution is
`w = A e^z + B e^{-z}`. -/
@[dlmf 2.7.E35, dlmf 2.7.E36]
theorem eq_exp_combination {w : ℂ → ℂ}
    (hw : AlgebraicAnalytic.IsLinearODE2SolutionOn (fun _ => 0) (fun _ => -1) 0 w univ) :
    ∃ A B : ℂ, ∀ z, w z = A * exp z + B * exp (-z) := by
  have hd : ∀ z, HasDerivAt w (deriv w z) z := fun z => (hw.differentiableAt z trivial).hasDerivAt
  have hdd : ∀ z, HasDerivAt (deriv w) (w z) z := fun z => by
    have := hw.hasDerivAt_deriv z trivial
    simpa using this
  -- `u = (w + w') e^{-z}` and `v = (w - w') e^{z}` are constant
  have hu : ∀ z, HasDerivAt (fun z => (w z + deriv w z) * exp (-z)) 0 z := fun z => by
    have h1 := ((hd z).add (hdd z)).mul ((hasDerivAt_neg z).cexp)
    convert h1 using 1
    simp only [Pi.add_apply]
    ring
  have hv : ∀ z, HasDerivAt (fun z => (w z - deriv w z) * exp z) 0 z := fun z => by
    have h1 := ((hd z).sub (hdd z)).mul (hasDerivAt_exp z)
    convert h1 using 1
    simp only [Pi.sub_apply]
    ring
  have cu := is_const_of_deriv_eq_zero (fun z => (hu z).differentiableAt)
    (fun z => (hu z).deriv)
  have cv := is_const_of_deriv_eq_zero (fun z => (hv z).differentiableAt)
    (fun z => (hv z).deriv)
  refine ⟨(w 0 + deriv w 0) / 2, (w 0 - deriv w 0) / 2, fun z => ?_⟩
  have e1 := cu z 0
  have e2 := cv z 0
  simp only [neg_zero, Complex.exp_zero, mul_one] at e1 e2
  have hz : exp z * exp (-z) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (exp z / 2) * e1 + (exp (-z) / 2) * e2 -
    (w z / 2 + deriv w z / 2) * hz + (deriv w z / 2 - w z / 2) * hz

/-- DLMF 2.7.35, 2.7.37: `cosh z` and `sinh z` also form a basis: every entire solution of
`w'' = w` is `w = C cosh z + D sinh z`. -/
@[dlmf 2.7.E37]
theorem eq_cosh_sinh_combination {w : ℂ → ℂ}
    (hw : AlgebraicAnalytic.IsLinearODE2SolutionOn (fun _ => 0) (fun _ => -1) 0 w univ) :
    ∃ C D : ℂ, ∀ z, w z = C * cosh z + D * sinh z := by
  obtain ⟨A, B, h⟩ := eq_exp_combination hw
  refine ⟨A + B, A - B, fun z => ?_⟩
  rw [h z, Complex.cosh, Complex.sinh]
  ring

/-- DLMF 2.7.iv: `w₁ = e^z` is recessive and `w₂ = e^{-z}` dominant as `ℜz → -∞`:
`w₁/w₂ = e^{2z} → 0`; and vice versa as `ℜz → +∞`. -/
@[dlmf 2.7.iv]
theorem exp_div_exp_neg_tendsto :
    Tendsto (fun z : ℂ => exp z / exp (-z)) (comap re atBot) (𝓝 0) ∧
      Tendsto (fun z : ℂ => exp (-z) / exp z) (comap re atTop) (𝓝 0) := by
  constructor
  · have : (fun z : ℂ => exp z / exp (-z)) = fun z => exp (2 * z) := by
      funext z; rw [div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]; ring_nf
    rw [this, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    have h2 : Tendsto (fun z : ℂ => (2 * z).re) (comap re atBot) atBot := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      exact (tendsto_comap.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
    exact Real.tendsto_exp_atBot.comp h2
  · have : (fun z : ℂ => exp (-z) / exp z) = fun z => exp (-(2 * z)) := by
      funext z; rw [div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]; ring_nf
    rw [this, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    have h2 : Tendsto (fun z : ℂ => (-(2 * z)).re) (comap re atTop) atBot := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero]
      exact tendsto_neg_atTop_atBot.comp
        (tendsto_comap.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact Real.tendsto_exp_atBot.comp h2

end DLMF.AsymptoticApproximations
