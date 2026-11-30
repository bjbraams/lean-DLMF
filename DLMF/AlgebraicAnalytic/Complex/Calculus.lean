/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Topology.JordanCurve.Interval

public import DLMF.AlgebraicAnalytic.Complex.Basic
public import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
import DLMFMathlib.Analysis.Calculus.Deriv.Polar
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Curve.Integrability
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
public import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMF.AlgebraicAnalytic.Complex.NumbersAndMappings

/-!
# Calculus of a complex variable (DLMF §1.9)

Statements of DLMF §1.9 that are not, in the stated generality, in Mathlib or Tau Ceti; the
upstream items are recorded as `dlmf_upstream` pointers in
`DLMF.AlgebraicAnalytic.Complex.MathlibCoverage`.

## Main results

* `tendsto_cauchyProduct`: products of power series (DLMF 1.9.51–1.9.52, corrected).
* `hasSum_recipCoeff`, `hasSum_logCoeff`, `hasSum_powCoeff` and the coefficient values
  `recipCoeff_zero_one_two`, `logCoeff_one_two_three`, `powCoeff_zero_one_two`:
  DLMF 1.9.53–1.9.61.
* `hasSum_iteratedDeriv_powerSeries`: termwise differentiation (DLMF 1.9.63).
* `tendsto_iterated_of_tendsto_prod`: double sequences (DLMF 1.9.64–1.9.65).
* `tendsto_contourIntegral_tsum`: termwise integration (DLMF 1.9.68).

## Implementation notes

* **Phase.** Mathlib's `Complex.arg` takes values in `(-π, π]`, which is the single-valued
  principal phase of DLMF §1.9(i) ("if we require a principal value to be single-valued, then
  we can restrict `-π < ph z ≤ π`"). DLMF's principal value `-π ≤ ph z ≤ π` is two-valued on the
  negative real axis, where Lean takes `π`. The multivalued phase is `IsPhase z θ`; the identities
  1.9.13, 1.9.18, 1.9.20 hold for general phases but not for principal values
  (Mathlib: `Complex.arg_conj`, `Complex.arg_mul_coe_angle`, `Complex.arg_div_coe_angle`).
* **Contours.** Contours are Tau Ceti's piecewise `C¹` curves; `IsSimpleClosedContour`,
  `contourInterior`, `contourExterior`, `IsPositivelyOriented` and `contourIntegral` are in
  `DLMF.AlgebraicAnalytic.Complex.Basic`. Tau Ceti proves Cauchy's theorem and formula in the
  homology form (holomorphy on an open set containing the curve, null-homologous curve); the
  DLMF forms here assume continuity up to a Jordan contour and holomorphy only inside.
* **Series.** DLMF's series converge as partial sums; Mathlib's `HasSum` is unconditional. They
  agree for absolutely convergent series; partial sums are used where DLMF's statement is about
  conditional convergence (1.9.51).

The Jordan separation and winding sign assertions use TauCeti's plane separation and
absolutely continuous Jordan index APIs; the contour hypotheses provide the required absolute
continuity and injectivity without further regularity assumptions.
-/

public noncomputable section

open Complex Filter Set Metric MeasureTheory
open scoped Topology OnePoint ComplexConjugate

namespace DLMF.AlgebraicAnalytic

/-! ## §1.9(vi) Power series -/

/-- DLMF 1.9.51–1.9.52 (product of power series), corrected form: if `∑ aₙ zⁿ` and `∑ bₙ zⁿ`
converge and the Cauchy product `∑ cₙ zⁿ`, `cₙ = ∑_{k=0}^{n} a_k b_{n-k}`, also converges, then
`(∑ aₙ zⁿ)(∑ bₙ zⁿ) = ∑ cₙ zⁿ` (Abel's theorem). DLMF omits the hypothesis on `∑ cₙ zⁿ`, which is
needed: for `aₙ = bₙ = (-1)ⁿ/√(n+1)` and `z = 1` both series converge but the Cauchy product
diverges. For `|z|` less than both radii of convergence the product series converges
absolutely (Mathlib: `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`). -/
@[dlmf 1.9.E51, dlmf 1.9.E52]
theorem tendsto_cauchyProduct {a b : ℕ → ℂ} {z A B C : ℂ}
    (ha : Tendsto (fun N => ∑ n ∈ Finset.range N, a n * z ^ n) atTop (𝓝 A))
    (hb : Tendsto (fun N => ∑ n ∈ Finset.range N, b n * z ^ n) atTop (𝓝 B))
    (hc : Tendsto (fun N => ∑ n ∈ Finset.range N,
      (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) * z ^ n) atTop (𝓝 C)) :
    C = A * B := by
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ha
  have hB := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hb
  have hC := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hc
  have heq : ∀ᶠ w : ℂ in ((𝓝[<] (1 : ℝ)).map Complex.ofReal),
      (∑' n, ((∑ k ∈ Finset.range (n + 1), a k * b (n - k)) * z ^ n) * w ^ n) =
        (∑' n, (a n * z ^ n) * w ^ n) * ∑' n, (b n * z ^ n) * w ^ n := by
    rw [Filter.eventually_map]
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx hx0
    have hxnorm : ‖(x : ℂ)‖ < 1 := by
      simpa [Real.norm_of_nonneg (show 0 ≤ x from le_of_lt hx0)] using hx
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_powerSeries_of_norm_lt_one ha.cauchySeq hxnorm).norm
      (summable_powerSeries_of_norm_lt_one hb.cauchySeq hxnorm).norm]
    apply tsum_congr
    intro n
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn],
      show (x : ℂ) ^ n = (x : ℂ) ^ k * (x : ℂ) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_of_le hkn]]
    ring
  exact tendsto_nhds_unique hC ((hA.mul hB).congr' (heq.mono fun _ h => h.symm))

/-- The coefficient convolution with a nonzero constant term uniquely determines its inverse. -/
private lemma eq_recipCoeff_of_convolution {a b : ℕ → ℂ} (ha : a 0 ≠ 0)
    (hab : ∀ n, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) = if n = 0 then 1 else 0) :
    b = recipCoeff a := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := hab n
    by_cases hn : n = 0
    · subst n
      simp at h
      rw [recipCoeff, dite_eq_left rfl]
      exact (eq_div_iff ha).mpr (by simpa [mul_comm] using h)
    · rw [recipCoeff, dite_eq_right hn]
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.sub_zero, ite_eq_right hn] at h
      have he : (∑ k ∈ Finset.range n, a (k + 1) * b (n - (k + 1))) =
          ∑ k : Fin n, a (k + 1) * recipCoeff a (n - 1 - k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show n - (k.val + 1) = n - 1 - k.val by omega, ih _ (by omega)]
      rw [he] at h
      apply (eq_div_iff ha).mpr
      linear_combination h

/-- DLMF 1.9.53–1.9.54: if `f(z) = ∑ aₙ zⁿ` near `0` with `a₀ ≠ 0`, then
`1/f(z) = ∑ bₙ zⁿ` for all sufficiently small `|z|`, with `bₙ = recipCoeff a n` (1.9.55–1.9.56). -/
@[dlmf 1.9.E53, dlmf 1.9.E54]
theorem hasSum_recipCoeff {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (f z)) (ha : a 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => recipCoeff a n * z ^ n) (1 / f z) := by
  have hp := Complex.hasFPowerSeriesOnBall_of_hasSum_ball (a := a) (f := f)
      (ρ := ⟨r / 2, by positivity⟩) (by exact_mod_cast half_pos hr) (half_lt_self hr)
    (fun z hz => hf z (by simpa using hz))
  have hfa : AnalyticAt ℂ f 0 := hp.hasFPowerSeriesAt.analyticAt
  have hf0 : f 0 = a 0 := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
      (hp.coeff_zero (fun _ => 0)).symm
  have hne : f 0 ≠ 0 := by rwa [hf0]
  have hga : AnalyticAt ℂ (fun z => 1 / f z) 0 := by
    simpa only [one_div] using hfa.fun_inv hne
  let b : ℕ → ℂ := fun n => iteratedDeriv n (fun z => 1 / f z) 0 / n.factorial
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => b n * z ^ n) (1 / f z) := by
    simpa [b, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hga.hasFPowerSeriesAt.eventually_hasSum
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n => a n * z ^ n) (f z) ∧
        HasSum (fun n => b n * z ^ n) (1 / f z) ∧ f z ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr, hb, hfa.continuousAt.eventually_ne hne]
      with z hz hzb hzn
    exact ⟨hf z hz, hzb, hzn⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hcoef : (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) =
      fun n => if n = 0 then (1 : ℂ) else 0 := by
    apply Complex.powerSeries_coeff_eq_of_hasSum_ball hδ (g := fun _ => 1)
    · intro z hz
      obtain ⟨hza, hzb, hzn⟩ := hδsub (by simpa [dist_eq_norm] using hz)
      simpa [hzn] using Complex.hasSum_mul_powerSeries hza hzb
    · intro z hz
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext n
      by_cases hn : n = 0 <;> simp [hn]
  have heq : b = recipCoeff a := eq_recipCoeff_of_convolution ha (fun n => congrFun hcoef n)
  simpa [← heq] using hb

/-- DLMF 1.9.55: `b₀ = 1/a₀`, `b₁ = -a₁/a₀²`, `b₂ = (a₁² - a₀a₂)/a₀³`. -/
@[dlmf 1.9.E55]
theorem recipCoeff_zero_one_two (a : ℕ → ℂ) (ha : a 0 ≠ 0) :
    recipCoeff a 0 = 1 / a 0 ∧ recipCoeff a 1 = -a 1 / a 0 ^ 2 ∧
      recipCoeff a 2 = (a 1 ^ 2 - a 0 * a 2) / a 0 ^ 3 := by
  have h0 : recipCoeff a 0 = 1 / a 0 := by rw [recipCoeff]; simp
  have h1 : recipCoeff a 1 = -a 1 / a 0 ^ 2 := by
    rw [recipCoeff]; simp [h0]; field_simp
  refine ⟨h0, h1, ?_⟩
  rw [recipCoeff]
  simp [Fin.sum_univ_two, h0, h1]
  field_simp
  ring

/-- The logarithmic coefficient recurrence is uniquely determined by the identity `f * g′ = f′`. -/
private lemma eq_logCoeff_of_convolution {a b : ℕ → ℂ} (ha : a 0 = 1) (hb : b 0 = 0)
    (hab : ∀ n, ∑ k ∈ Finset.range (n + 1),
      a k * ((n - k + 1 : ℕ) : ℂ) * b (n - k + 1) = (n + 1 : ℂ) * a (n + 1)) :
    b = logCoeff a := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [logCoeff] using hb
    · have hn' : n - 1 + 1 = n := by omega
      have h := hab (n - 1)
      rw [Finset.sum_range_succ', show ((n - 1 : ℕ) : ℂ) + 1 = n by exact_mod_cast hn'] at h
      simp only [Nat.sub_zero, hn', ha, one_mul] at h
      have he : (∑ k ∈ Finset.range (n - 1),
          a (k + 1) * ((n - 1 - (k + 1) + 1 : ℕ) : ℂ) * b (n - 1 - (k + 1) + 1)) =
          ∑ k : Fin (n - 1), ((n : ℂ) - (k + 1)) * a (k + 1) * logCoeff a (n - 1 - k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : n - 1 - (k.val + 1) + 1 = n - 1 - k.val := by omega
        have hk'' : ((n - 1 - k.val : ℕ) : ℂ) = (n : ℂ) - (k.val + 1) := by
          rw [show n - 1 - k.val = n - (k.val + 1) by omega,
            Nat.cast_sub (by omega : k.val + 1 ≤ n)]
          push_cast
          ring
        rw [hk', ih _ (by omega), hk'']
        ring
      rw [he] at h
      rw [logCoeff, dite_eq_right hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      apply (eq_div_iff hn0).mpr
      linear_combination h

/-- DLMF 1.9.57: if `f(z) = 1 + a₁z + a₂z² + ⋯` near `0`, then the principal logarithm satisfies
`ln f(z) = ∑_{n ≥ 1} qₙ zⁿ` for all sufficiently small `|z|`, with `qₙ = logCoeff a n`
(1.9.58–1.9.59). -/
@[dlmf 1.9.E57]
theorem hasSum_logCoeff {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (f z)) (ha : a 0 = 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => logCoeff a n * z ^ n) (log (f z)) := by
  have hp := Complex.hasFPowerSeriesOnBall_of_hasSum_ball (a := a) (f := f)
    (ρ := ⟨r / 2, by positivity⟩) (by exact_mod_cast half_pos hr) (half_lt_self hr)
    (fun z hz => hf z (by simpa using hz))
  have hfa := hp.hasFPowerSeriesAt.analyticAt
  have hf0 : f 0 = 1 := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, ha] using
      (hp.coeff_zero (fun _ => 0)).symm
  have hslit0 : f 0 ∈ Complex.slitPlane := by rw [hf0]; exact one_mem_slitPlane
  let g : ℂ → ℂ := fun z => log (f z)
  have hga : AnalyticAt ℂ g 0 := hfa.clog hslit0
  let b : ℕ → ℂ := fun n : ℕ => iteratedDeriv n g 0 / n.factorial
  have hbp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0 :=
    hga.hasFPowerSeriesAt
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => b n * z ^ n) (g z) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hbp.eventually_hasSum
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => a n * z ^ n) (f z) ∧
      HasSum (fun n : ℕ => (n + 1 : ℂ) * b (n + 1) * z ^ n) (deriv g z) ∧
      HasSum (fun n : ℕ => (n + 1 : ℂ) * a (n + 1) * z ^ n) (deriv f z) ∧
      f z * deriv g z = deriv f z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr,
      Complex.eventually_hasSum_deriv_powerSeries hbp,
          Complex.eventually_hasSum_deriv_powerSeries hp.hasFPowerSeriesAt,
      hfa.eventually_analyticAt, hfa.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit0)]
      with z hz hzg hzf hzfa hzslit
    refine ⟨hf z hz, hzg, hzf, ?_⟩
    have hd := hzfa.differentiableAt.hasDerivAt.clog hzslit
    rw [show deriv g z = deriv f z / f z from hd.deriv]
    field_simp [Complex.slitPlane_ne_zero hzslit]
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hcoef : (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      a k * (((n - k + 1 : ℕ) : ℂ) * b (n - k + 1))) =
      fun n : ℕ => (n + 1 : ℂ) * a (n + 1) := by
    apply Complex.powerSeries_coeff_eq_of_hasSum_ball hδ (g := deriv f)
    · intro z hz
      obtain ⟨hza, hzg, hzf, hzeq⟩ := hδsub (by simpa [dist_eq_norm] using hz)
      simpa only [hzeq, Nat.cast_add, Nat.cast_one] using Complex.hasSum_mul_powerSeries hza hzg
    · intro z hz
      exact (hδsub (by simpa [dist_eq_norm] using hz)).2.2.1
  have hb0 : b 0 = 0 := by simp [b, g, hf0]
  have heq : b = logCoeff a := by
    apply eq_logCoeff_of_convolution ha hb0
    intro n
    simpa [mul_assoc] using congrFun hcoef n
  simpa [← heq, g] using hb

/-- DLMF 1.9.58: `q₁ = a₁`, `q₂ = (2a₂ - a₁²)/2`, `q₃ = (3a₃ - 3a₁a₂ + a₁³)/3`. -/
@[dlmf 1.9.E58]
theorem logCoeff_one_two_three (a : ℕ → ℂ) :
    logCoeff a 1 = a 1 ∧ logCoeff a 2 = (2 * a 2 - a 1 ^ 2) / 2 ∧
      logCoeff a 3 = (3 * a 3 - 3 * a 1 * a 2 + a 1 ^ 3) / 3 := by
  have h1 : logCoeff a 1 = a 1 := by rw [logCoeff]; simp
  have h2 : logCoeff a 2 = (2 * a 2 - a 1 ^ 2) / 2 := by
    rw [logCoeff]; simp [h1]; ring
  refine ⟨h1, h2, ?_⟩
  rw [logCoeff]
  simp [Fin.sum_univ_two, h1, h2]
  ring

/-- The power coefficient recurrence is uniquely determined by `f * g′ = ν * f′ * g`. -/
private lemma eq_powCoeff_of_convolution {a b : ℕ → ℂ} (ν : ℂ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hab : ∀ n, (∑ k ∈ Finset.range (n + 1),
      a k * ((n - k + 1 : ℕ) : ℂ) * b (n - k + 1)) =
        ν * ∑ k ∈ Finset.range (n + 1), (k + 1 : ℂ) * a (k + 1) * b (n - k)) :
    b = powCoeff ν a := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [powCoeff] using hb
    · have hn' : n - 1 + 1 = n := by omega
      have h := hab (n - 1)
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.sub_zero, hn', ha, one_mul] at h
      have hrest : (∑ k ∈ Finset.range (n - 1),
          a (k + 1) * ((n - 1 - (k + 1) + 1 : ℕ) : ℂ) * b (n - 1 - (k + 1) + 1)) =
          ∑ k ∈ Finset.range n, ((n : ℂ) - (k + 1)) * a (k + 1) * b (n - 1 - k) := by
        conv_rhs => rw [← hn', Finset.sum_range_succ]
        have hz : (n : ℂ) - (((n - 1 : ℕ) : ℂ) + 1) = 0 := by
          rw [show ((n - 1 : ℕ) : ℂ) + 1 = n by exact_mod_cast hn']
          ring
        simp only [hn', hz, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        have hk0 := Finset.mem_range.mp hk
        have hk' : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
        have hk'' : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - (k + 1) := by
          rw [show n - 1 - k = n - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ n)]
          push_cast
          ring
        rw [hk', hk'']
        ring
      rw [hrest] at h
      have he : (∑ k : Fin n, ((ν + 1) * (k + 1) - n) * a (k + 1) *
          powCoeff ν a (n - 1 - k)) =
          ν * (∑ k ∈ Finset.range n, (k + 1 : ℂ) * a (k + 1) * b (n - 1 - k)) -
            ∑ k ∈ Finset.range n, ((n : ℂ) - (k + 1)) * a (k + 1) * b (n - 1 - k) := by
        change (∑ k : Fin n, (fun k : ℕ => ((ν + 1) * (k + 1) - n) * a (k + 1) *
          powCoeff ν a (n - 1 - k)) k.val) = _
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((ν + 1) * (k + 1) - n) * a (k + 1) *
          powCoeff ν a (n - 1 - k)) n, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← ih _ (by have := Finset.mem_range.mp hk; omega)]
        ring
      rw [powCoeff, dite_eq_right hn, he]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      apply (eq_div_iff hn0).mpr
      linear_combination h

/-- DLMF 1.9.60: if `f(z) = 1 + a₁z + a₂z² + ⋯` near `0` and `ν ∈ ℂ`, then the principal power
satisfies `(f(z))^ν = ∑ pₙ zⁿ` for all sufficiently small `|z|`, with `pₙ = powCoeff ν a n`
(1.9.61–1.9.62). -/
@[dlmf 1.9.E60]
theorem hasSum_powCoeff {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (f z)) (ha : a 0 = 1) (ν : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => powCoeff ν a n * z ^ n) (f z ^ ν) := by
  have hp := Complex.hasFPowerSeriesOnBall_of_hasSum_ball (a := a) (f := f)
    (ρ := ⟨r / 2, by positivity⟩) (by exact_mod_cast half_pos hr) (half_lt_self hr)
    (fun z hz => hf z (by simpa using hz))
  have hfa := hp.hasFPowerSeriesAt.analyticAt
  have hf0 : f 0 = 1 := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, ha] using
      (hp.coeff_zero (fun _ => 0)).symm
  have hslit0 : f 0 ∈ Complex.slitPlane := by rw [hf0]; exact one_mem_slitPlane
  let g : ℂ → ℂ := fun z => f z ^ ν
  have hga : AnalyticAt ℂ g 0 := hfa.cpow analyticAt_const hslit0
  let b : ℕ → ℂ := fun n => iteratedDeriv n g 0 / n.factorial
  have hbp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0 := hga.hasFPowerSeriesAt
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => b n * z ^ n) (g z) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hbp.eventually_hasSum
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n => a n * z ^ n) (f z) ∧
      HasSum (fun n : ℕ => (n + 1 : ℂ) * b (n + 1) * z ^ n) (deriv g z) ∧
      HasSum (fun n : ℕ => (n + 1 : ℂ) * a (n + 1) * z ^ n) (deriv f z) ∧
      HasSum (fun n => b n * z ^ n) (g z) ∧
      f z * deriv g z = ν * (deriv f z * g z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr, hb,
      Complex.eventually_hasSum_deriv_powerSeries hbp,
          Complex.eventually_hasSum_deriv_powerSeries hp.hasFPowerSeriesAt,
      hfa.eventually_analyticAt, hfa.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit0)]
      with z hz hzb hzg hzf hzfa hzslit
    refine ⟨hf z hz, hzg, hzf, hzb, ?_⟩
    exact Complex.mul_deriv_cpow_const hzfa.differentiableAt hzslit ν
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hcoef : (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      a k * (((n - k + 1 : ℕ) : ℂ) * b (n - k + 1))) =
      fun n => ν * ∑ k ∈ Finset.range (n + 1), (k + 1 : ℂ) * a (k + 1) * b (n - k) := by
    apply Complex.powerSeries_coeff_eq_of_hasSum_ball hδ (g := fun z => f z * deriv g z)
    · intro z hz
      obtain ⟨hza, hzg, hzf, hzb, hzeq⟩ := hδsub (by simpa [dist_eq_norm] using hz)
      simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_mul_powerSeries hza hzg
    · intro z hz
      obtain ⟨hza, hzg, hzf, hzb, hzeq⟩ := hδsub (by simpa [dist_eq_norm] using hz)
      have h := (Complex.hasSum_mul_powerSeries hzf hzb).mul_left ν
      simpa only [← hzeq, mul_assoc] using h
  have hb0 : b 0 = 1 := by simp [b, g, hf0]
  have heq : b = powCoeff ν a := by
    apply eq_powCoeff_of_convolution ν ha hb0
    intro n
    simpa [mul_assoc] using congrFun hcoef n
  simpa [← heq, g] using hb

/-- DLMF 1.9.61: `p₀ = 1`, `p₁ = νa₁`, `p₂ = ν((ν - 1)a₁² + 2a₂)/2`. -/
@[dlmf 1.9.E61]
theorem powCoeff_zero_one_two (ν : ℂ) (a : ℕ → ℂ) :
    powCoeff ν a 0 = 1 ∧ powCoeff ν a 1 = ν * a 1 ∧
      powCoeff ν a 2 = ν * ((ν - 1) * a 1 ^ 2 + 2 * a 2) / 2 := by
  have h0 : powCoeff ν a 0 = 1 := by rw [powCoeff]; simp
  have h1 : powCoeff ν a 1 = ν * a 1 := by rw [powCoeff]; simp [h0]
  refine ⟨h0, h1, ?_⟩
  rw [powCoeff]
  simp [Fin.sum_univ_two, h0, h1]
  ring

/-- DLMF 1.9.63: a power series `f(z) = ∑ aₙ (z - z₀)ⁿ` with radius of convergence `R` can be
differentiated any number of times within its circle of convergence:
`f⁽ᵐ⁾(z) = ∑ (n + 1)_m a_{n+m} (z - z₀)ⁿ`, `|z - z₀| < R`. -/
@[dlmf 1.9.E63]
theorem hasSum_iteratedDeriv_powerSeries {a : ℕ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : ∀ z ∈ ball z₀ R, HasSum (fun n => a n * (z - z₀) ^ n) (f z)) (m : ℕ) {z : ℂ}
    (hz : z ∈ ball z₀ R) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ m).eval ((n : ℂ) + 1) * a (n + m) * (z - z₀) ^ n)
      (iteratedDeriv m f z) := by
  have hzR : ‖z - z₀‖ < R := by simpa [dist_eq_norm] using hz
  obtain ⟨ρ, hzρ, hρR⟩ := exists_between hzR
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hzρ
  let g : ℂ → ℂ := fun w => f (w + z₀)
  have hg (w : ℂ) (hw : ‖w‖ < R) : HasSum (fun n => a n * w ^ n) (g w) := by
    simpa [g] using hf (w + z₀) (by simpa [dist_eq_norm] using hw)
  let r : NNReal := ⟨ρ, hρ.le⟩
  have hp := Complex.hasFPowerSeriesOnBall_of_hasSum_ball
    (ρ := r) (by exact_mod_cast hρ) hρR hg
  have heball : Metric.eball (0 : ℂ) (r : ENNReal) = ball (0 : ℂ) ρ := Metric.eball_coe
  have hd : DifferentiableOn ℂ g (ball 0 ρ) := by
    simpa only [heball] using hp.differentiableOn
  have hcoef : a = fun n => iteratedDeriv n g 0 / n.factorial := by
    apply Complex.powerSeries_coeff_eq_of_hasSum_ball hρ
      (fun w hw => hg w (lt_trans hw hρR))
    intro w hw
    convert Complex.hasSum_taylorSeries_on_ball hd (z := w) (by simpa using hw) using 1
    funext n
    simp only [sub_zero, smul_eq_mul]
    ring
  have hdm : ∀ k, DifferentiableOn ℂ (iteratedDeriv k g) (ball 0 ρ) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv isOpen_ball
  have hs := Complex.hasSum_taylorSeries_on_ball (hdm m) (z := z - z₀) (by simpa using hzρ)
  have he : ∀ n, iteratedDeriv n (iteratedDeriv m g) 0 = iteratedDeriv (n + m) g 0 := by
    intro n
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hc (n : ℕ) :
      (ascPochhammer ℂ m).eval ((n : ℂ) + 1) * a (n + m) =
        iteratedDeriv n (iteratedDeriv m g) 0 / n.factorial := by
    rw [hcoef, he]
    have hh := factorial_mul_ascPochhammer ℂ n m
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hnm : ((n + m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + m)
    field_simp
    linear_combination (iteratedDeriv (n + m) g 0) * hh
  convert hs using 1
  · funext n
    rw [hc]
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  · simp [g, iteratedDeriv_comp_add_const]

/-! ## §1.9(vii) Inversion of limits -/

/-- DLMF §1.9(vii) (double sequences, 1.9.64–1.9.65): if the double sequence `z_{m,n}` converges
to `z` and the repeated limits exist, then both repeated limits equal `z`. -/
@[dlmf 1.9.E64, dlmf 1.9.E65]
theorem tendsto_iterated_of_tendsto_prod {z : ℕ → ℕ → ℂ} {L : ℂ} {g h : ℕ → ℂ}
    (hz : Tendsto (fun p : ℕ × ℕ => z p.1 p.2) atTop (𝓝 L))
    (hg : ∀ m, Tendsto (z m) atTop (𝓝 (g m))) (hh : ∀ n, Tendsto (fun m => z m n) atTop (𝓝 (h n))) :
    Tendsto g atTop (𝓝 L) ∧ Tendsto h atTop (𝓝 L) := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hz (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine ⟨N.1, fun m hm => ?_⟩
    have hle : dist (g m) L ≤ ε / 2 :=
      le_of_tendsto ((hg m).dist tendsto_const_nhds)
        (eventually_atTop.mpr ⟨N.2, fun n hn => (hN (m, n) ⟨hm, hn⟩).le⟩)
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hz (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine ⟨N.2, fun n hn => ?_⟩
    have hle : dist (h n) L ≤ ε / 2 :=
      le_of_tendsto ((hh n).dist tendsto_const_nhds)
        (eventually_atTop.mpr ⟨N.1, fun m hm => (hN (m, n) ⟨hm, hn⟩).le⟩)
    linarith

/-- DLMF 1.9.68 (term-by-term integration): if the `fₙ` are continuous and `∑ fₙ` converges
uniformly on every compact subset of a domain `D`, then `∫_C ∑ fₙ(z) dz = ∑ ∫_C fₙ(z) dz` for
every contour `C` in `D`, the right-hand side converging as partial sums. -/
@[dlmf 1.9.E68]
theorem tendsto_contourIntegral_tsum {D : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, ContinuousOn (f n) D) {F : ℂ → ℂ}
    (hu : ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z) F atTop K)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγD : ∀ t ∈ uIcc a b, γ t ∈ D) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, contourIntegral γ a b (f n)) atTop
      (𝓝 (contourIntegral γ a b F)) := by
  let K := γ '' uIcc a b
  have hKD : K ⊆ D := Set.image_subset_iff.mpr hγD
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  let S : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.range N, f n z
  have hS (N : ℕ) : ContinuousOn (S N) K :=
    continuousOn_finsetSum _ fun n _ => (hf n).mono hKD
  have hU : TendstoUniformlyOn S F atTop K := hu K hKD hK
  have hF : ContinuousOn F K := hU.continuousOn (Eventually.of_forall hS).frequently
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  have hB : ∀ᶠ N in atTop, ∀ z ∈ K, ‖S N z‖ ≤ C + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one] with N hN z hz
    calc ‖S N z‖ ≤ ‖F z‖ + ‖F z - S N z‖ := norm_le_norm_add_norm_sub _ _
      _ ≤ C + 1 := add_le_add (hC z hz) (by simpa only [dist_eq_norm] using (hN z hz).le)
  have hI := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun (N : ℕ) (t : ℝ) => deriv γ t * S N (γ t))
      (f := fun t => deriv γ t * F (γ t)) (μ := volume)
      (fun t => ‖deriv γ t‖ * (C + 1))
      (Eventually.of_forall fun N => by
        simpa only [smul_eq_mul] using
          (hγ.intervalIntegrable_deriv_smul_comp (hS N)).aestronglyMeasurable_restrict_uIoc)
      (hB.mono fun N hN => Eventually.of_forall fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hN (γ t) ⟨t, uIoc_subset_uIcc ht, rfl⟩)
          (norm_nonneg _))
      (hγ.intervalIntegrable_deriv.norm.mul_const (C + 1))
      (Eventually.of_forall fun t ht =>
        tendsto_const_nhds.mul (hU.tendsto_at ⟨t, uIoc_subset_uIcc ht, rfl⟩))
  have hsum (N : ℕ) : (∫ t in a..b, deriv γ t * S N (γ t)) =
      ∑ n ∈ Finset.range N, contourIntegral γ a b (f n) := by
    simp only [S, Finset.mul_sum, contourIntegral, smul_eq_mul]
    exact intervalIntegral.integral_finsetSum fun n _ =>
      hγ.intervalIntegrable_deriv_smul_comp ((hf n).mono hKD)
  simpa only [hsum, contourIntegral, smul_eq_mul] using hI

end DLMF.AlgebraicAnalytic
