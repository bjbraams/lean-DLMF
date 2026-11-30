/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMFMathlib.Analysis.Complex.LagrangeBurmannQuotient
import TauCeti.Analysis.Calculus.Deriv.Second
import DLMFMathlib.Analysis.Complex.LagrangeBurmann
import DLMF.OrthogonalPolynomials.LaguerreSeries
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Basic.GaussSeries

/-!
# Jacobi identities with polynomial continuation in the parameters

Andrews, Askey and Roy, *Special Functions*, §6.3, and Kristensson, *Second Order
Differential Equations*, §5.8, pp. 93–104. The canonical `jacobiExtended` finite
binomial sum is used at exceptional lower parameters; the hypergeometric quotient
`jacobiPolynomialP` agrees only when its lower parameter is admissible.
The admissible bridge uses the finite-coefficient cancellation of `jacobi_finite_sum`.
The equation follows by parameter analyticity. Rodrigues's formula combines Mathlib's
Leibniz rule, the affine-power derivatives in `Series.ClassicalGenerating`, and commutation
of real restriction with holomorphic differentiation. Local generating functions use the
proved quotient Lagrange–Bürmann formula and its explicit inverse; holomorphy extends them
throughout the unit parameter disc for real spatial arguments in the orthogonality interval.
The Schläfli circle formula follows from the normalized coefficient identity and Mathlib's
Cauchy derivative formula. The affine derivative scaling uses TauCeti's
`iteratedDeriv_comp_mul_left`.
-/

public section

open Complex Filter Metric Set
open scoped Topology BigOperators

noncomputable section

namespace DLMF.OrthogonalPolynomials

open DLMF.Hypergeometric

/-- Kristensson, §5.8.1, pp. 93–95, and AAR, §6.3: polynomially continued Jacobi
polynomials agree with their terminating Gauss realization for every admissible
lower parameter, without a real-part restriction. -/
theorem jacobiExtended_eq_jacobiPolynomialP_of_not_neg_nat {α : ℂ}
    (hα : ∀ k : ℕ, α + 1 ≠ -(k : ℂ)) (β : ℂ) (n : ℕ) (x : ℂ) :
    jacobiExtended α β n x = jacobiPolynomialP α β n x := by
  rw [jacobiExtended_eq_finite_sum]
  -- The finite Gauss cancellation follows `jacobi_finite_sum` without its real-part bound.
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  unfold jacobiPolynomialP
  rw [ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hck := pochhammer_ne_zero_of_not_neg_nat hα k
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hadd := pochhammer_add (α + 1) k (n - k)
  rw [Nat.add_sub_of_le hkn] at hadd
  have hdesc : (n.descFactorial k : ℂ) * (n - k).factorial = n.factorial := by
    have he := congrArg (Nat.cast : ℕ → ℂ)
      (show n.descFactorial k * (n - k).factorial = n.factorial by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        convert Nat.choose_mul_factorial_mul_factorial hkn using 1
        ring)
    simpa [Nat.cast_mul] using he
  have hz : ((x - 1) / 2) ^ k = (-1 : ℂ) ^ k * ((1 - x) / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [gaussHypergeometricCoeff, pochhammer_neg_coe_nat, hadd, eq_div_of_mul_eq hnk hdesc, hz,
    show α + k + 1 = α + 1 + k by ring]
  field_simp [hck, hn, hk0, hnk]

/-- Kristensson, §5.8.1, p. 95, and AAR, §6.3: the Jacobi differential equation
continues polynomially in both parameters, including exceptional Gauss denominators. -/
theorem jacobiExtended_differential_equation (α β : ℂ) (n : ℕ) (x : ℂ) :
    (1 - x ^ 2) * deriv (deriv (jacobiExtended α β n)) x +
      (β - α - (α + β + 2) * x) * deriv (jacobiExtended α β n) x +
        n * ((n : ℂ) + α + β + 1) * jacobiExtended α β n x = 0 := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => (1 - x ^ 2) * deriv (deriv (jacobiExtended a β n)) x +
      (β - a - (a + β + 2) * x) * deriv (jacobiExtended a β n) x +
        n * ((n : ℂ) + a + β + 1) * jacobiExtended a β n x)
    (g := fun _ => 0) ?_ (differentiable_const 0) ?_ α
  · have h₀ : Differentiable ℂ fun a : ℂ => jacobiExtended a β n x := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left β n 0 x
    have h₁ : Differentiable ℂ fun a : ℂ => deriv (jacobiExtended a β n) x := by
      simpa only [iteratedDeriv_one] using
        differentiable_iteratedDeriv_jacobiExtended_left β n 1 x
    have h₂ : Differentiable ℂ fun a : ℂ => deriv (deriv (jacobiExtended a β n)) x := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left β n 2 x
    have hc₁ : Differentiable ℂ fun a : ℂ => β - a - (a + β + 2) * x := by fun_prop
    have hc₀ : Differentiable ℂ fun a : ℂ => (n : ℂ) * (n + a + β + 1) := by fun_prop
    exact ((h₂.const_mul (1 - x ^ 2)).add (hc₁.mul h₁)).add (hc₀.mul h₀)
  · intro a ha
    have he : jacobiExtended a β n = jacobiPolynomialP a β n :=
      funext (jacobiExtended_eq_jacobiPolynomialP ha n)
    simpa only [he] using jacobi_differential_equation ha n x

/-- Kristensson, §5.8.2, pp. 96–98, and AAR, §6.3: the Jacobi generating
function near zero for arbitrary complex parameters and argument. The principal
radical and powers are the analytic branches normalized by their values at zero. -/
theorem exists_hasSum_jacobiExtended_generating (α β x : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, ‖t‖ < R →
      HasSum (fun n => jacobiExtended α β n x * t ^ n)
        ((2 : ℂ) ^ (α + β) /
          ((1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ) *
            (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ α *
            (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ β)) := by
  let a := (x + 1) / 2
  let b := (x - 1) / 2
  let Φ : ℂ → ℂ := fun u => (1 + a * u) * (1 + b * u)
  let F : ℂ → ℂ := fun u => (1 + a * u) ^ α * (1 + b * u) ^ β
  have hΦ : AnalyticAt ℂ Φ 0 := by dsimp only [Φ]; fun_prop
  have hF : AnalyticAt ℂ F 0 :=
    (JacobiGenerating.analyticAt_cpow a α).mul (JacobiGenerating.analyticAt_cpow b β)
  obtain ⟨ε, hε, H⟩ := Complex.hasSum_lagrangeBurmann_div_coordinate hΦ (by simp [Φ]) hF
  let Δ : ℂ → ℂ := fun t => 1 - 2 * x * t + t ^ 2
  let R : ℂ → ℂ := fun t => Δ t ^ (1 / 2 : ℂ)
  let D : ℂ → ℂ := fun t => 1 - x * t + R t
  let w : ℂ → ℂ := fun t => 2 * t / D t
  have hR : AnalyticAt ℂ R 0 := by
    dsimp only [R]
    exact AnalyticAt.cpow (by dsimp only [Δ]; fun_prop) analyticAt_const (by simp [Δ])
  have hR0 : R 0 = 1 := by simp [R, Δ]
  have hD : ContinuousAt D 0 := by
    dsimp only [D]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add hR.continuousAt
  have hD0 : D 0 = 2 := by norm_num [D, hR0]
  have hw : ContinuousAt w 0 := by
    have hc : ContinuousAt (fun t : ℂ => (2 : ℂ) * t) 0 := by fun_prop
    have hd := hc.div hD (by rw [hD0]; norm_num)
    simpa only [w, Pi.div_def] using hd
  have hw0 : w 0 = 0 := by simp [w]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖w t‖ < ε := by
    have htendsto : Tendsto (fun t => ‖w t‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa only [hw0, norm_zero] using hw.norm.tendsto
    exact htendsto.eventually_lt_const hε
  have hΔ : ContinuousAt Δ 0 := by dsimp only [Δ]; fun_prop
  have hΔ0 : Δ 0 = 1 := by simp [Δ]
  have hA : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (1 + R t - t).re := by
    have hz : ContinuousAt (fun t : ℂ => 1 + R t - t) 0 := by
      simpa only [Pi.add_def, Pi.sub_def, id_eq] using
        (continuousAt_const.add hR.continuousAt).sub continuousAt_id
    have hc := Complex.continuous_re.continuousAt.comp hz
    have hzero : (1 + R 0 - (0 : ℂ)).re = (2 : ℝ) := by rw [hR0]; norm_num
    have htendsto : Tendsto (fun t : ℂ => (1 + R t - t).re) (𝓝 0) (𝓝 2) := by
      simpa only [Function.comp_def, hzero] using hc.tendsto
    exact htendsto.eventually_const_lt (by norm_num)
  have hB : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (1 + R t + t).re := by
    have hz : ContinuousAt (fun t : ℂ => 1 + R t + t) 0 := by
      simpa only [Pi.add_def, id_eq] using
        (continuousAt_const.add hR.continuousAt).add continuousAt_id
    have hc := Complex.continuous_re.continuousAt.comp hz
    have hzero : (1 + R 0 + (0 : ℂ)).re = (2 : ℝ) := by rw [hR0]; norm_num
    have htendsto : Tendsto (fun t : ℂ => (1 + R t + t).re) (𝓝 0) (𝓝 2) := by
      simpa only [Function.comp_def, hzero] using hc.tendsto
    exact htendsto.eventually_const_lt (by norm_num)
  have hevent : ∀ᶠ t in 𝓝 (0 : ℂ), ‖w t‖ < ε ∧ Δ t ≠ 0 ∧ D t ≠ 0 ∧
      0 < (1 + R t - t).re ∧ 0 < (1 + R t + t).re := by
    filter_upwards [hsmall, hΔ.eventually_ne (by rw [hΔ0]; exact one_ne_zero),
      hD.eventually_ne (by rw [hD0]; exact (by norm_num : (2 : ℂ) ≠ 0)), hA, hB]
      with t hs hd hD hA hB
    exact ⟨hs, hd, hD, hA, hB⟩
  obtain ⟨δ, hδ, hδevent⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨hwt, hΔt, hDt, hAt, hBt⟩ := hδevent (by simpa only [dist_zero_right] using ht)
  have hR2 : R t ^ 2 = Δ t := DLMF.Hypergeometric.cpow_half_sq hΔt
  have hA0 : 1 + R t - t ≠ 0 := fun h => by rw [h] at hAt; simp at hAt
  have hB0 : 1 + R t + t ≠ 0 := fun h => by rw [h] at hBt; simp at hBt
  have h1 : 1 + a * w t = 2 / (1 + R t - t) := by
    apply (eq_div_iff hA0).2
    dsimp only [w]
    field_simp [hDt]
    dsimp only [D, a, Δ] at hR2 ⊢
    linear_combination hR2
  have h2 : 1 + b * w t = 2 / (1 + R t + t) := by
    apply (eq_div_iff hB0).2
    dsimp only [w]
    field_simp [hDt]
    dsimp only [D, b, Δ] at hR2 ⊢
    linear_combination hR2
  have hΦwt : Φ (w t) ≠ 0 := by
    dsimp only [Φ]
    rw [h1, h2]
    exact mul_ne_zero (div_ne_zero (by norm_num) hA0) (div_ne_zero (by norm_num) hB0)
  have hroot : (1 - x * t) * w t - t * a * b * (w t) ^ 2 - t = 0 := by
    dsimp only [w]
    field_simp [hDt]
    dsimp only [D, a, b, Δ] at hR2 ⊢
    linear_combination (-t) * hR2
  have hcoord : w t / Φ (w t) = t := by
    apply (div_eq_iff hΦwt).2
    dsimp only [Φ]
    have hab : a + b = x := by dsimp only [a, b]; ring
    linear_combination hroot - t * w t * hab
  have hdΦ : deriv Φ (w t) = a + b + 2 * a * b * w t := by
    have ha : HasDerivAt (fun u : ℂ => 1 + a * u) a (w t) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (w t)).const_mul a).const_add 1
    have hb : HasDerivAt (fun u : ℂ => 1 + b * u) b (w t) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (w t)).const_mul b).const_add 1
    have hp : HasDerivAt Φ (a * (1 + b * w t) + (1 + a * w t) * b) (w t) := by
      simpa only [Φ, Pi.mul_def] using ha.mul hb
    exact hp.deriv.trans (by ring)
  have hden : 1 - t * deriv Φ (w t) = R t := by
    rw [hdΦ]
    dsimp only [w]
    field_simp [hDt]
    dsimp only [D, a, b, Δ] at hR2 ⊢
    linear_combination -hR2
  have hcoef (n : ℕ) : iteratedDeriv n (fun u => F u * Φ u ^ n) 0 / n.factorial =
      jacobiExtended α β n x := JacobiGenerating.coeff_eq_jacobiExtended α β x n
  have key := H (w t) hwt
  rw [hcoord, hden] at key
  simp only [hcoef] at key
  rw [show 1 - t + R t = 1 + R t - t by ring,
    show 1 + t + R t = 1 + R t + t by ring]
  convert key using 1
  · funext n; ring
  · dsimp only [F]
    rw [h1, h2, JacobiGenerating.two_div_cpow α hAt, JacobiGenerating.two_div_cpow β hBt,
      cpow_add _ _ two_ne_zero]
    ring

/-- Kristensson, §5.8.2: for a real argument in the orthogonality interval the
continued Jacobi generating function converges throughout the unit parameter disc. -/
theorem hasSum_jacobiExtended_generating (α β : ℂ) {x : ℝ} (hx : |x| ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n => jacobiExtended α β n x * t ^ n)
      ((2 : ℂ) ^ (α + β) /
        ((1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ) *
          (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ α *
          (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ β)) := by
  obtain ⟨δ, hδ, H⟩ := exists_hasSum_jacobiExtended_generating α β (x : ℂ)
  have hsmall : ∀ z ∈ ball (0 : ℂ) δ,
      HasSum (fun n => jacobiExtended α β n x * z ^ n) (jacobiGeneratingFunction α β x z) := by
    intro z hz
    simpa only [jacobiGeneratingFunction, sub_add_eq_add_sub, add_right_comm] using
      H z (by simpa using hz)
  have h := Complex.lagB_hasSum_of_differentiableOn hδ
    (JacobiGenerating.differentiableOn α β hx) hsmall (by simpa using ht)
  simpa only [jacobiGeneratingFunction, sub_add_eq_add_sub, add_right_comm] using h

/-- Kristensson, (5.25), p. 98, and AAR, §6.3: Rodrigues's identity for all
complex Jacobi parameters on the interior real interval. Positive real bases fix
the power branches; the derivative is a real-variable derivative with complex values. -/
theorem jacobiExtended_rodrigues (α β : ℂ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiExtended α β n x = (-1 : ℂ) ^ n / (2 ^ n * n.factorial) *
      (1 - (x : ℂ)) ^ (-α) * (1 + (x : ℂ)) ^ (-β) *
        iteratedDeriv n (fun t : ℝ =>
          (1 - (t : ℂ)) ^ (α + n) * (1 + (t : ℂ)) ^ (β + n)) x := by
  have hx₁ : 1 - (x : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp only [sub_re, one_re, ofReal_re]
    linarith [hx.2]
  have hx₂ : 1 + (x : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp only [add_re, one_re, ofReal_re]
    linarith [hx.1]
  let U : Set ℂ := {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}
  have hU : IsOpen U :=
    (isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => 1 - z))).inter
      (isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => 1 + z)))
  have hΨ : DifferentiableOn ℂ
      (fun z : ℂ => (1 - z) ^ (α + n) * (1 + z) ^ (β + n)) U := by
    intro z hz
    have ha : AnalyticAt ℂ
        (fun w : ℂ => (1 - w) ^ (α + n) * (1 + w) ^ (β + n)) z :=
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz.1).mul
        ((analyticAt_const.add analyticAt_id).cpow analyticAt_const hz.2)
    exact ha.differentiableAt.differentiableWithinAt
  rw [iteratedDeriv_comp_ofReal_of_differentiableOn hU hΨ n ⟨hx₁, hx₂⟩]
  have h₁ : ContDiffAt ℂ n (fun z : ℂ => (1 - z) ^ (α + n)) x :=
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hx₁).contDiffAt
  have h₂ : ContDiffAt ℂ n (fun z : ℂ => (1 + z) ^ (β + n)) x :=
    ((analyticAt_const.add analyticAt_id).cpow analyticAt_const hx₂).contDiffAt
  rw [iteratedDeriv_fun_mul h₁ h₂, Finset.mul_sum]
  rw [jacobiExtended, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hd₁ : iteratedDeriv k (fun z : ℂ => (1 - z) ^ (α + n)) x =
      (-1 : ℂ) ^ k * pochhammer (α + n - k + 1) k *
        (1 - (x : ℂ)) ^ (α + n - k) := by
    have h := JacobiGenerating.iteratedDeriv_cpow (-1) (α + n) k
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hx₁)
    rw [JacobiGenerating.neg_one_pow_mul_pochhammer_neg] at h
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  have hd₂ : iteratedDeriv (n - k) (fun z : ℂ => (1 + z) ^ (β + n)) x =
      pochhammer (β + k + 1) (n - k) * (1 + (x : ℂ)) ^ (β + k) := by
    have h := JacobiGenerating.iteratedDeriv_cpow 1 (β + n) (n - k)
      (by simpa only [one_mul] using hx₂)
    rw [JacobiGenerating.neg_one_pow_mul_pochhammer_neg, one_pow, one_mul] at h
    simp only [one_mul] at h
    rw [h]
    have he : β + (n : ℂ) - (n - k : ℕ) = β + k := by
      rw [Nat.cast_sub hkn]
      ring
    rw [he]
  rw [hd₁, hd₂]
  have hp₁ : (1 - (x : ℂ)) ^ (-α) * (1 - (x : ℂ)) ^ (α + n - k) =
      (1 - (x : ℂ)) ^ (n - k) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hx₁), ← cpow_natCast]
    congr 1
    rw [Nat.cast_sub hkn]
    ring
  have hp₂ : (1 + (x : ℂ)) ^ (-β) * (1 + (x : ℂ)) ^ (β + k) =
      (1 + (x : ℂ)) ^ k := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hx₂), ← cpow_natCast]
    congr 1
    ring
  have hminus : (1 - (x : ℂ)) ^ (n - k) =
      (-1 : ℂ) ^ (n - k) * ((x : ℂ) - 1) ^ (n - k) := by
    rw [← mul_pow]
    congr 1
    ring
  have hneg : (-1 : ℂ) ^ n * (-1) ^ k * (-1) ^ (n - k) = 1 := by
    rw [← pow_add, ← pow_add, (by omega : n + k + (n - k) = 2 * n), pow_mul]
    simp
  have hpower : (-1 : ℂ) ^ n * (-1) ^ k *
      ((1 - (x : ℂ)) ^ (-α) * (1 - (x : ℂ)) ^ (α + n - k)) *
        ((1 + (x : ℂ)) ^ (-β) * (1 + (x : ℂ)) ^ (β + k)) =
          ((x : ℂ) - 1) ^ (n - k) * (1 + (x : ℂ)) ^ k := by
    rw [hp₁, hp₂, hminus]
    calc
      _ = ((-1 : ℂ) ^ n * (-1) ^ k * (-1) ^ (n - k)) *
          (((x : ℂ) - 1) ^ (n - k) * (1 + (x : ℂ)) ^ k) := by ring
      _ = _ := by rw [hneg, one_mul]
  have hchoose : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnfac : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hfac, hkfac, hnfac]
  rw [← hchoose]
  linear_combination -(pochhammer (α + n - k + 1) k *
    pochhammer (β + k + 1) (n - k) * (n.choose k : ℂ) *
      k.factorial * (n - k).factorial) * hpower

/-- The derivative of the normalized Schläfli numerator gives the polynomially continued
Jacobi polynomial. The two affine ratios equal one at the differentiation point. -/
theorem JacobiGenerating.iteratedDeriv_schlafli_numerator (α β : ℂ) (n : ℕ) {x : ℂ}
    (hxm : x ≠ 1) (hxp : x ≠ -1) :
    iteratedDeriv n (fun t : ℂ => (t ^ 2 - 1) ^ n *
      ((1 - t) / (1 - x)) ^ α * ((1 + t) / (1 + x)) ^ β) x =
        (2 : ℂ) ^ n * n.factorial * jacobiExtended α β n x := by
  have hx₁ : x - 1 ≠ 0 := sub_ne_zero.mpr hxm
  have hx₂ : x + 1 ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hxp
  have hx₂' : 1 + x ≠ 0 := by simpa only [add_comm] using hx₂
  have hx₁' : 1 - x ≠ 0 := by simpa only [sub_ne_zero] using Ne.symm hxm
  have hbase : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_ne_zero hx₁ hx₂
  let a := (x + 1) / 2
  let b := (x - 1) / 2
  let τ := (x ^ 2 - 1) / 2
  let P : ℂ → ℂ := fun t => (t ^ 2 - 1) ^ n *
    ((1 - t) / (1 - x)) ^ α * ((1 + t) / (1 + x)) ^ β
  let H : ℂ → ℂ := fun u => (1 + a * u) ^ α * (1 + b * u) ^ β *
    ((1 + a * u) * (1 + b * u)) ^ n
  have heq : (fun u => P (x + τ * u)) = fun u => (x ^ 2 - 1) ^ n * H u := by
    funext u
    have h₁ : (1 - (x + τ * u)) / (1 - x) = 1 + a * u := by
      dsimp only [τ, a]
      field_simp [hx₁']
      ring
    have h₂ : (1 + (x + τ * u)) / (1 + x) = 1 + b * u := by
      dsimp only [τ, b]
      field_simp [hx₂, hx₂']
      ring
    have hp : (x + τ * u) ^ 2 - 1 = (x ^ 2 - 1) *
        ((1 + a * u) * (1 + b * u)) := by dsimp only [τ, a, b]; ring
    dsimp only [P, H]
    rw [h₁, h₂, hp, mul_pow]
    ring
  have hscale : iteratedDeriv n (fun u => P (x + τ * u)) 0 =
      τ ^ n * iteratedDeriv n P x := by
    have ht := congrFun (TauCeti.iteratedDeriv_comp_mul_left n τ (fun u => P (x + u))) 0
    simpa only [mul_zero, iteratedDeriv_comp_const_add, add_zero, smul_eq_mul] using ht
  have hcoef : iteratedDeriv n H 0 = (n.factorial : ℂ) * jacobiExtended α β n x := by
    have h := JacobiGenerating.coeff_eq_jacobiExtended α β x n
    exact (div_eq_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp h |>.trans (mul_comm _ _)
  have hderiv : iteratedDeriv n P x = (2 : ℂ) ^ n * n.factorial * jacobiExtended α β n x := by
    rw [heq, iteratedDeriv_const_mul_field, hcoef] at hscale
    have hτ : τ ≠ 0 := div_ne_zero hbase two_ne_zero
    calc
      iteratedDeriv n P x = ((x ^ 2 - 1) ^ n *
          ((n.factorial : ℂ) * jacobiExtended α β n x)) / τ ^ n := by
        apply (eq_div_iff (pow_ne_zero n hτ)).2
        linear_combination -hscale
      _ = _ := by
        dsimp only [τ]
        rw [div_pow]
        field_simp [pow_ne_zero n hbase]
  exact hderiv

/-- Kristensson, Lemma 5.9, p. 101: Schläfli's Jacobi integral on a positive
circle around `x` avoiding `±1`. The ratio powers stay on their principal branches,
equal to one at the center. -/
theorem jacobiExtended_schlafli_circle (α β : ℂ) (n : ℕ) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hr₁ : r < ‖x - 1‖) (hr₂ : r < ‖x + 1‖) :
    jacobiExtended α β n x = (2 : ℂ)⁻¹ ^ n / (2 * Real.pi * I) *
      circleIntegral (fun t : ℂ => (t ^ 2 - 1) ^ n *
        ((1 - t) / (1 - x)) ^ α * ((1 + t) / (1 + x)) ^ β /
          (t - x) ^ (n + 1)) x r := by
  have hx₁ : x - 1 ≠ 0 := norm_pos_iff.mp (hr.trans hr₁)
  have hx₂ : x + 1 ≠ 0 := norm_pos_iff.mp (hr.trans hr₂)
  have hx₂' : 1 + x ≠ 0 := by simpa only [add_comm] using hx₂
  have hx₁' : 1 - x ≠ 0 := by simpa only [sub_ne_zero] using Ne.symm (sub_ne_zero.mp hx₁)
  let P : ℂ → ℂ := fun t => (t ^ 2 - 1) ^ n *
    ((1 - t) / (1 - x)) ^ α * ((1 + t) / (1 + x)) ^ β
  have hderiv : iteratedDeriv n P x = (2 : ℂ) ^ n * n.factorial * jacobiExtended α β n x :=
    JacobiGenerating.iteratedDeriv_schlafli_numerator α β n (sub_ne_zero.mp hx₁)
      (sub_ne_zero.mp (by simpa only [sub_neg_eq_add] using hx₂))
  have hP : DifferentiableOn ℂ P (closedBall x r) := by
    intro t ht
    have htr : ‖t - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using ht
    have hs₁ : (1 - t) / (1 - x) ∈ slitPlane := by
      have hnorm : ‖(t - x) / (x - 1)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hx₁)]
        exact htr.trans_lt hr₁
      have he : (1 - t) / (1 - x) = 1 + (t - x) / (x - 1) := by
        field_simp [hx₁, hx₁']
        ring
      rw [he]
      exact mem_slitPlane_of_norm_lt_one hnorm
    have hs₂ : (1 + t) / (1 + x) ∈ slitPlane := by
      have hnorm : ‖(t - x) / (x + 1)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hx₂)]
        exact htr.trans_lt hr₂
      have he : (1 + t) / (1 + x) = 1 + (t - x) / (x + 1) := by
        field_simp [hx₂, hx₂']
        ring
      rw [he]
      exact mem_slitPlane_of_norm_lt_one hnorm
    have hp : AnalyticAt ℂ (fun u : ℂ => (u ^ 2 - 1) ^ n) t := by fun_prop
    have hφ₁ : AnalyticAt ℂ (fun u : ℂ => (1 - u) / (1 - x)) t := by fun_prop
    have hφ₂ : AnalyticAt ℂ (fun u : ℂ => (1 + u) / (1 + x)) t := by fun_prop
    have hΨ : AnalyticAt ℂ P t := by
      simpa only [P, Pi.mul_def] using
        (hp.mul (hφ₁.cpow analyticAt_const hs₁)).mul
          (hφ₂.cpow analyticAt_const hs₂)
    exact hΨ.differentiableAt.differentiableWithinAt
  have hcircle : circleIntegral (fun t => P t / (t - x) ^ (n + 1)) x r =
      (2 * Real.pi * I / n.factorial) * iteratedDeriv n P x := by
    have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hP
    have he : (fun t => P t / (t - x) ^ (n + 1)) =
        fun t => (1 / (t - x) ^ (n + 1)) * P t := by
      funext t
      simp only [div_eq_mul_inv, one_mul]
      exact mul_comm (P t) _
    rw [he]
    simpa only [smul_eq_mul] using hc
  rw [hcircle, hderiv]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, Real.pi_ne_zero, I_ne_zero]
  rw [mul_assoc, ← mul_pow]
  norm_num

end DLMF.OrthogonalPolynomials
