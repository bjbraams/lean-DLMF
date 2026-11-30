/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.OfScalars

/-!
# A single Frobenius root under the exact nonresonance condition

The normalized analytic factor uses the existing canonical `frobeniusCoeff`.
Only the shifted indicial denominators for this root must be nonzero; one need not
assume that the difference of the two roots is nonintegral. This is Kristensson,
*Second Order Differential Equations*, Chapter 2, Theorem 2.3, pp. 18–20;
Olver, *Asymptotics and Special Functions*, Chapter 5, Theorem 4.1, pp. 148–151;
and Andrews–Askey–Roy, *Special Functions*, Appendix F, §F.2.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- The normalized analytic factor of a Frobenius solution about `z0`, using the
canonical coefficient recursion. Outside its convergence disc this is the totalized
sum; convergence theorems always specify the disc and indicial denominators. -/
@[expose]
def frobeniusAnalyticFactor (fs gs : ℕ → ℂ) (α z₀ z : ℂ) : ℂ :=
  ∑' n : ℕ, frobeniusCoeff fs gs α n * (z - z₀) ^ n

/-- The defining coefficient sum of the analytic Frobenius factor. -/
theorem frobeniusAnalyticFactor_def (fs gs : ℕ → ℂ) (α z₀ z : ℂ) :
    frobeniusAnalyticFactor fs gs α z₀ z =
      ∑' n : ℕ, frobeniusCoeff fs gs α n * (z - z₀) ^ n := rfl

/-- The canonical Frobenius factor is normalized to one at its center, independently
of convergence elsewhere. -/
@[simp] theorem frobeniusAnalyticFactor_self (fs gs : ℕ → ℂ) (α z₀ : ℂ) :
    frobeniusAnalyticFactor fs gs α z₀ z₀ = 1 := by
  simp only [frobeniusAnalyticFactor, sub_self]
  rw [tsum_eq_single 0]
  · simp [frobeniusCoeff]
  · intro n hn
    simp [zero_pow hn]

/-- The defining Frobenius recursion satisfies the shifted-indicial coefficient equation
whenever the selected shifted denominator is nonzero. -/
theorem frobeniusCoeff_recurrence {fs gs : ℕ → ℂ} {α : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hden : indicialPoly (fs 0) (gs 0) (α + n) ≠ 0) :
    indicialPoly (fs 0) (gs 0) (α + n) * frobeniusCoeff fs gs α n =
      -∑ j ∈ Finset.range n, frobeniusCoeff fs gs α j *
        ((α + j) * fs (n - j) + gs (n - j)) := by
  rcases n with _ | n
  · omega
  rw [frobeniusCoeff]
  simp only [← Nat.cast_add_one]
  rw [mul_div_cancel₀ _ hden]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Let `p(z) = Σ fₙ zⁿ` and `q(z) = Σ gₙ zⁿ` converge for `‖z‖ < R`, let `α` be a root of the
indicial polynomial `α(α - 1) + f₀ α + g₀`, and suppose no `α + n` with `n ≥ 1` is a root. Then
the Frobenius coefficients `aₙ` of the recursion converge in the series `Σ aₙ (z - z₀)ⁿ` for
`‖z - z₀‖ < R`. Stronger than the sources, which also assume `R > 0` (that follows from the
evaluation point). Kristensson, Theorem 2.3, pp. 18–20; Olver, Chapter 5, Theorem 4.1,
pp. 148–151; AAR Appendix F, §F.2. -/
theorem summable_frobeniusCoeff_of_nonresonant' {fs gs : ℕ → ℂ}
    {α z₀ : ℂ} {R : ℝ}
    (hfs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => fs n * z ^ n))
    (hgs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => gs n * z ^ n))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0)
    {z : ℂ} (hz : ‖z - z₀‖ < R) :
    Summable (fun n => frobeniusCoeff fs gs α n * (z - z₀) ^ n) := by
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hzr
  have hrz : ‖(r : ℂ)‖ < R := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR
  have hp : Summable (fun n => ‖fs n‖ * r ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] using
      (hfs (r : ℂ) hrz).norm
  have hqseries : Summable (fun n => (α * fs n + gs n) * (r : ℂ) ^ n) := by
    convert ((hfs (r : ℂ) hrz).mul_left α).add (hgs (r : ℂ) hrz) using 1
    funext n
    ring
  have hq : Summable (fun n => ‖α * fs n + gs n‖ * r ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] using
      hqseries.norm
  let δ := 1 - fs 0 - 2 * α
  have hfactor (n : ℕ) : indicialPoly (fs 0) (gs 0) (α + n) =
      (n : ℂ) * ((n : ℂ) - δ) := by
    dsimp only [indicialPoly, δ]
    dsimp only [indicialPoly] at hroot
    linear_combination hroot
  have hδ : ∀ n : ℕ, 1 ≤ n → δ ≠ (n : ℂ) := by
    intro n hn heq
    have ht := hfactor n
    rw [heq, sub_self, mul_zero] at ht
    exact hnonres n hn ht
  obtain ⟨c, hc, hden⟩ := RCLike.exists_pos_mul_natCast_sq_le_norm_natCast_mul_sub hδ
  have hrec (n : ℕ) (hn : 1 ≤ n) :
      indicialPoly (fs 0) (gs 0) (α + n) * frobeniusCoeff fs gs α n =
        -∑ j ∈ Finset.range n, frobeniusCoeff fs gs α j *
          ((α + j) * fs (n - j) + gs (n - j)) :=
    frobeniusCoeff_recurrence hn (hnonres n hn)
  obtain ⟨C, hC, hbound⟩ := exists_pos_norm_le_div_pow_of_convolution_recurrence
    hr hc hp hq (fun n hn => (hfactor n) ▸ hden n hn) hrec
  have hratio : ‖z - z₀‖ / r < 1 := (div_lt_one hr).mpr hzr
  have hgeo := (summable_geometric_of_lt_one
    (by positivity : 0 ≤ ‖z - z₀‖ / r) hratio).mul_left C
  refine hgeo.of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖frobeniusCoeff fs gs α n‖ * ‖z - z₀‖ ^ n ≤
        (C / r ^ n) * ‖z - z₀‖ ^ n :=
      mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ = C * (‖z - z₀‖ / r) ^ n := by rw [div_pow]; ring

/-- Let `p(z) = Σ fₙ zⁿ` and `q(z) = Σ gₙ zⁿ` converge for `‖z‖ < R` with `R > 0`, let `α` be a
root of the indicial polynomial, and suppose no `α + n` with `n ≥ 1` is a root. Then the
Frobenius series `Σ aₙ (z - z₀)ⁿ` converges for `‖z - z₀‖ < R`. Kristensson, Theorem 2.3,
pp. 18–20; Olver, Chapter 5, Theorem 4.1, pp. 148–151; AAR Appendix F, §F.2. -/
theorem summable_frobeniusCoeff_of_nonresonant {fs gs : ℕ → ℂ}
    {α z₀ : ℂ} {R : ℝ} (_hR : 0 < R)
    (hfs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => fs n * z ^ n))
    (hgs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => gs n * z ^ n))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0)
    {z : ℂ} (hz : ‖z - z₀‖ < R) :
    Summable (fun n => frobeniusCoeff fs gs α n * (z - z₀) ^ n) :=
  summable_frobeniusCoeff_of_nonresonant' hfs hgs hroot hnonres hz

/-- The full coefficient disc carries the canonical Frobenius power series centered at
its singular point. The branch-dependent power is excluded from this analytic factor. -/
theorem hasFPowerSeriesOnBall_frobeniusAnalyticFactor {fs gs : ℕ → ℂ}
    {α z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hfs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => fs n * z ^ n))
    (hgs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => gs n * z ^ n))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0) :
    HasFPowerSeriesOnBall (frobeniusAnalyticFactor fs gs α z₀)
      (FormalMultilinearSeries.ofScalars ℂ (frobeniusCoeff fs gs α)) z₀ (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (frobeniusCoeff fs gs α)
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hrR
    apply p.le_radius_of_summable_norm
    have hr : (r : ℝ) < R := ENNReal.coe_lt_ofReal.mp hrR
    have hz : ‖(z₀ + (r : ℂ)) - z₀‖ < R := by
      simpa only [add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_nonneg r.coe_nonneg] using hr
    have hs := (summable_frobeniusCoeff_of_nonresonant hR hfs hgs hroot hnonres hz).norm
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, add_sub_cancel_left,
      norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg] using hs
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {y} hy => ?_⟩
  have hyR : ‖(z₀ + y) - z₀‖ < R := by
    have ht : ‖y‖₊ < ENNReal.ofReal R := by
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hy
    simpa only [add_sub_cancel_left, coe_nnNorm] using ENNReal.coe_lt_ofReal.mp ht
  have hs := (summable_frobeniusCoeff_of_nonresonant hR hfs hgs hroot hnonres hyR).hasSum
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    frobeniusAnalyticFactor, add_sub_cancel_left] using hs

/-- The single-root Frobenius factor is analytic throughout the full coefficient
disc. Kristensson, Theorem 2.3, pp. 18–20; Olver, Chapter 5, Theorem 4.1,
pp. 148–151. -/
theorem analyticOnNhd_frobeniusAnalyticFactor {fs gs : ℕ → ℂ}
    {α z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hfs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => fs n * z ^ n))
    (hgs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => gs n * z ^ n))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0) :
    AnalyticOnNhd ℂ (frobeniusAnalyticFactor fs gs α z₀) (Metric.ball z₀ R) := by
  simpa only [Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_frobeniusAnalyticFactor
      (z₀ := z₀) hR hfs hgs hroot hnonres).analyticOnNhd

/-- The canonical analytic factor satisfies the regularized Frobenius equation throughout
its coefficient disc, including the regularized value at the singular center. -/
theorem frobeniusAnalyticFactor_normalized_equation {fs gs : ℕ → ℂ}
    {α : ℂ} {R : ℝ} (hR : 0 < R)
    (hfs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => fs n * z ^ n))
    (hgs : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => gs n * z ^ n))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) :
    let Y := frobeniusAnalyticFactor fs gs α 0
    let F := ∑' n : ℕ, fs n * z ^ n
    let G := ∑' n : ℕ, gs n * z ^ n
    z ^ 2 * deriv (deriv Y) z + z * (2 * α + F) * deriv Y z +
      (α * (α - 1) + α * F + G) * Y z = 0 := by
  intro Y F G
  let a := frobeniusCoeff fs gs α
  have hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a)
      0 (ENNReal.ofReal R) :=
    hasFPowerSeriesOnBall_frobeniusAnalyticFactor hR hfs hgs hroot hnonres
  have hball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_ofReal, coe_nnNorm] using hz
  have h0 := hY.hasSum_mul_pow hball
  have h1 := hY.hasSum_z_mul_deriv hball
  have hz2 := hY.deriv_ofScalars.hasSum_z_mul_deriv hball
  have h2 : HasSum (fun n : ℕ => (n : ℂ) * (n - 1) * a n * z ^ n)
      (z ^ 2 * deriv (deriv Y) z) := by
    have hs : HasSum (fun n : ℕ =>
        (n + 1 : ℂ) * ((n + 1 : ℂ) - 1) * a (n + 1) * z ^ n)
        (z * deriv (deriv Y) z) := by
      convert hz2 using 1
      funext n
      ring
    have ht := HasSum.mul_pow_shift (c := fun n => (n : ℂ) * (n - 1) * a n)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hs) (by simp)
    convert ht using 1
    ring
  have hE : HasSum (fun n : ℕ => (α + n) * a n * z ^ n)
      (z * deriv Y z + α * Y z) := by
    convert h1.add (h0.mul_left α) using 1
    funext n
    ring
  have hD : HasSum (fun n : ℕ => (α + n) * (α + n - 1) * a n * z ^ n)
      (z ^ 2 * deriv (deriv Y) z + 2 * α * (z * deriv Y z) + α * (α - 1) * Y z) := by
    convert (h2.add (h1.mul_left (2 * α))).add (h0.mul_left (α * (α - 1))) using 1
    funext n
    ring
  have hF := (hfs z hz).hasSum
  have hG := (hgs z hz).hasSum
  have hPE := hasSum_sum_range_mul_of_summable_norm hE.summable.norm hF.summable.norm
  have hQY := hasSum_sum_range_mul_of_summable_norm h0.summable.norm hG.summable.norm
  rw [hE.tsum_eq, hF.tsum_eq] at hPE
  rw [h0.tsum_eq, hG.tsum_eq] at hQY
  have hcoeff (n : ℕ) : (α + n) * (α + n - 1) * a n +
      ∑ j ∈ Finset.range (n + 1), a j * ((α + j) * fs (n - j) + gs (n - j)) = 0 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, add_zero, a,
        frobeniusCoeff, mul_one]
      dsimp only [indicialPoly] at hroot
      linear_combination hroot
    · have ht := frobeniusCoeff_recurrence hn (hnonres n hn)
      rw [Finset.sum_range_succ]
      dsimp only [a]
      dsimp only [indicialPoly] at ht
      simp only [Nat.sub_self]
      linear_combination ht
  have hzero : HasSum (fun _ : ℕ => (0 : ℂ))
      (z ^ 2 * deriv (deriv Y) z + 2 * α * (z * deriv Y z) + α * (α - 1) * Y z +
        ((z * deriv Y z + α * Y z) * F + Y z * G)) := by
    convert hD.add (hPE.add hQY) using 1
    funext n
    have hconv :
        (∑ j ∈ Finset.range (n + 1), ((α + j) * a j * z ^ j) * (fs (n - j) * z ^ (n - j))) +
        (∑ j ∈ Finset.range (n + 1), (a j * z ^ j) * (gs (n - j) * z ^ (n - j))) =
        (∑ j ∈ Finset.range (n + 1), a j * ((α + j) * fs (n - j) + gs (n - j))) * z ^ n := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hpow : z ^ j * z ^ (n - j) = z ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      calc
        _ = a j * ((α + j) * fs (n - j) + gs (n - j)) *
            (z ^ j * z ^ (n - j)) := by ring
        _ = _ := by rw [hpow]
    rw [hconv, ← add_mul, hcoeff, zero_mul]
  have he := hzero.unique hasSum_zero
  linear_combination he

/-- An arbitrary analytic logarithm branch gives the same Frobenius construction
with its explicitly chosen power. Olver, Chapter 5, Theorem 4.1, pp. 148–151. -/
theorem frobeniusAnalyticFactor_exp_log_isLinearODE2SolutionOn
    {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {α z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun n => fs n * (z - z₀) ^ n) ((z - z₀) * f z))
    (hg : ∀ z : ℂ, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun n => gs n * (z - z₀) ^ n) ((z - z₀) ^ 2 * g z))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hdisc : U ⊆ Metric.ball z₀ R \ {z₀})
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = z - z₀) :
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0
      (fun z => exp (α * L z) * frobeniusAnalyticFactor fs gs α z₀ z) U := by
  have hfs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => fs n * t ^ n) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      convert (hasSum_ite_eq 0 (fs 0)).summable using 1
      funext n
      cases n <;> simp
    · have hne : z₀ + t ≠ z₀ := by intro he; exact ht0 (by linear_combination he)
      have hs := (hf (z₀ + t) hne (by simpa only [add_sub_cancel_left] using ht)).summable
      simpa only [add_sub_cancel_left] using hs
  have hgs : ∀ t : ℂ, ‖t‖ < R → Summable (fun n => gs n * t ^ n) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      convert (hasSum_ite_eq 0 (gs 0)).summable using 1
      funext n
      cases n <;> simp
    · have hne : z₀ + t ≠ z₀ := by intro he; exact ht0 (by linear_combination he)
      have hs := (hg (z₀ + t) hne (by simpa only [add_sub_cancel_left] using ht)).summable
      simpa only [add_sub_cancel_left] using hs
  let Y := frobeniusAnalyticFactor fs gs α 0
  let φ := fun z : ℂ => z - z₀
  let A := fun z => exp (α * L z)
  let W := fun z => A z * Y (φ z)
  have hAA : AnalyticOnNhd ℂ A U := fun z hz => (analyticAt_const.mul (hL z hz)).cexp
  have hYY : AnalyticOnNhd ℂ Y (Metric.ball 0 R) :=
    analyticOnNhd_frobeniusAnalyticFactor hR hfs hgs hroot hnonres
  have hφne (z : ℂ) (hz : z ∈ U) : φ z ≠ 0 := by
    dsimp only [φ]
    rw [← hexp z hz]
    exact exp_ne_zero _
  have hφbound (z : ℂ) (hz : z ∈ U) : ‖φ z‖ < R := by
    simpa only [φ, Metric.mem_ball, dist_eq_norm] using (hdisc hz).1
  have hYat (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ Y (φ z) :=
    hYY _ (by simpa only [Metric.mem_ball, dist_zero_right] using hφbound z hz)
  have hφa (z : ℂ) : AnalyticAt ℂ φ z := analyticAt_id.sub analyticAt_const
  have hWa : AnalyticOnNhd ℂ W U := fun z hz =>
    (hAA z hz).mul ((hYat z hz).comp (f := φ) (hφa z))
  have hLd (z : ℂ) (hz : z ∈ U) : deriv L z = (φ z)⁻¹ := by
    have heq : (fun w => exp (L w)) =ᶠ[𝓝 z] (fun w => w - z₀) :=
      eventually_of_mem (hU.mem_nhds hz) hexp
    have he := heq.deriv_eq
    have hid : deriv (fun w : ℂ => w - z₀) z = 1 := by
      simpa only [id_eq, sub_zero] using ((hasDerivAt_id z).sub_const z₀).deriv
    rw [((hL z hz).differentiableAt.hasDerivAt.cexp).deriv, hid, hexp z hz] at he
    calc
      deriv L z = (φ z)⁻¹ * ((z - z₀) * deriv L z) := by
        dsimp only [φ]
        field_simp [show z - z₀ ≠ 0 from hφne z hz]
      _ = (φ z)⁻¹ := by rw [he, mul_one]
  have hAd (z : ℂ) (hz : z ∈ U) : deriv A z = α / φ z * A z := by
    calc
      deriv A z = exp (α * L z) * (α * deriv L z) :=
        (((hL z hz).differentiableAt.hasDerivAt.const_mul α).cexp).deriv
      _ = α / φ z * A z := by rw [hLd z hz]; dsimp only [A]; ring
  have hAdd (z : ℂ) (hz : z ∈ U) :
      deriv (deriv A) z = α * (α - 1) / φ z ^ 2 * A z := by
    have he : deriv A =ᶠ[𝓝 z] fun w => α / φ w * A w :=
      eventually_of_mem (hU.mem_nhds hz) hAd
    rw [he.deriv_eq]
    have hd := (((hasDerivAt_const z α).div
      ((hasDerivAt_id z).sub_const z₀) (hφne z hz)).mul
        (hAA z hz).differentiableAt.hasDerivAt)
    simp only [Pi.mul_def, Pi.div_def, id_eq] at hd
    dsimp only [φ]
    rw [hd.deriv, hAd z hz]
    dsimp only [φ]
    field_simp
    ring
  have hφd (z : ℂ) : deriv φ z = 1 := by
    simpa only [φ, id_eq, sub_zero] using ((hasDerivAt_id z).sub_const z₀).deriv
  have hφdd (z : ℂ) : deriv (deriv φ) z = 0 := by
    have he : deriv φ = fun _ => 1 := funext hφd
    rw [he, deriv_const]
  have hWd (z : ℂ) (hz : z ∈ U) :
      deriv W z = (α / φ z * A z) * Y (φ z) + A z * deriv Y (φ z) := by
    have hd := (hAA z hz).differentiableAt.hasDerivAt.mul
      ((hYat z hz).differentiableAt.hasDerivAt.comp z
        ((hasDerivAt_id z).sub_const z₀))
    simp only [Function.comp_def, mul_one] at hd
    exact hd.deriv.trans (by rw [hAd z hz])
  have hWfun : (fun z => exp (α * L z) * frobeniusAnalyticFactor fs gs α z₀ z) = W := by
    funext z
    simp only [W, A, Y, φ, frobeniusAnalyticFactor, sub_zero]
  rw [hWfun]
  refine AlgebraicAnalytic.IsLinearODE2SolutionOn.of_homogeneous
    (fun z hz => (hWa z hz).differentiableAt) ?_
  intro z hz
  have hn := frobeniusAnalyticFactor_normalized_equation hR hfs hgs hroot hnonres
    (hφbound z hz)
  dsimp only at hn
  have hz0 : z ≠ z₀ := sub_ne_zero.mp (hφne z hz)
  rw [(hf z hz0 (hφbound z hz)).tsum_eq,
    (hg z hz0 (hφbound z hz)).tsum_eq] at hn
  have hsecond := deriv_deriv_smul_scomp (hAA z hz).contDiffAt (hφa z).contDiffAt
    (hYat z hz).contDiffAt
  simp only [smul_eq_mul] at hsecond
  have hres : deriv (deriv W) z + f z * deriv W z + g z * W z = 0 := by
    calc
      deriv (deriv W) z + f z * deriv W z + g z * W z =
          (A z / φ z ^ 2) * (φ z ^ 2 * deriv (deriv Y) (φ z) +
            φ z * (2 * α + φ z * f z) * deriv Y (φ z) +
            (α * (α - 1) + α * (φ z * f z) + φ z ^ 2 * g z) * Y (φ z)) := by
        rw [hsecond, hWd z hz, hφd, hφdd, hAd z hz, hAdd z hz]
        dsimp only [W]
        field_simp [hφne z hz]
        ring
      _ = 0 := by rw [hn, mul_zero]
  exact ((hWa z hz).deriv.differentiableAt.hasDerivAt).congr_deriv
    (by linear_combination hres)


/-- The normalized single-root solution solves the equation on the principal slit
disc. The coefficient values at the singular point may be totalized arbitrarily;
only their punctured Laurent expansions occur. Olver, Chapter 5, Theorem 4.1,
pp. 148–151; Kristensson, Theorem 2.3, pp. 18–20; AAR Appendix F, §F.2. -/
theorem frobeniusAnalyticFactor_isLinearODE2SolutionOn
    {f g : ℂ → ℂ} {fs gs : ℕ → ℂ} {α z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun n => fs n * (z - z₀) ^ n) ((z - z₀) * f z))
    (hg : ∀ z : ℂ, z ≠ z₀ → ‖z - z₀‖ < R →
      HasSum (fun n => gs n * (z - z₀) ^ n) ((z - z₀) ^ 2 * g z))
    (hroot : indicialPoly (fs 0) (gs 0) α = 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → indicialPoly (fs 0) (gs 0) (α + n) ≠ 0) :
    AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0
      (fun z => (z - z₀) ^ α * frobeniusAnalyticFactor fs gs α z₀ z)
      (slitDisc z₀ R) := by
  have hS : IsOpen (slitDisc z₀ R) :=
    (isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hdisc : slitDisc z₀ R ⊆ Metric.ball z₀ R \ {z₀} := by
    intro z hz
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_eq_norm] using hz.2
    · simpa only [Set.mem_singleton_iff] using sub_ne_zero.mp (slitPlane_ne_zero hz.1)
  have hlog : AnalyticOnNhd ℂ (fun z => log (z - z₀)) (slitDisc z₀ R) :=
    fun z hz => (analyticAt_id.sub analyticAt_const).clog hz.1
  have hb := frobeniusAnalyticFactor_exp_log_isLinearODE2SolutionOn hR hf hg hroot hnonres
    hS hdisc hlog (fun z hz => exp_log (slitPlane_ne_zero hz.1))
  intro z hz
  have hs : (fun w => (w - z₀) ^ α * frobeniusAnalyticFactor fs gs α z₀ w) =ᶠ[𝓝 z]
      (fun w => exp (α * log (w - z₀)) * frobeniusAnalyticFactor fs gs α z₀ w) := by
    filter_upwards [hS.mem_nhds hz] with w hw
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw.1), mul_comm (log (w - z₀)) α]
  refine ⟨hs.differentiableAt_iff.mpr (hb z hz).1, ?_⟩
  exact ((hb z hz).2.congr_of_eventuallyEq hs.deriv).congr_deriv
    (by dsimp only; rw [hs.deriv_eq, hs.eq_of_nhds])


end DLMF.AsymptoticApproximations
