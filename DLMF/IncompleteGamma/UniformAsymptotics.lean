/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ErrorFunctions.Basic.Functions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Topology.Covering.Basic
import DLMF.IncompleteGamma.ContinuedProperties
import DLMFMathlib.Analysis.Complex.StarPrimitive
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Proper
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RemovableSingularity
import DLMF.IncompleteGamma.Asymptotics.ParisCoefficients
import DLMF.ErrorFunctions.Relations
public import DLMF.IncompleteGamma.UniformCoefficients
public import DLMF.IncompleteGamma.Asymptotics.UniformCoordinates
public import DLMF.IncompleteGamma.Asymptotics.UniformDiagonal
import DLMF.IncompleteGamma.Asymptotics.MedianLocalMass
import DLMFMathlib.Analysis.Asymptotics.AnalyticPairComposition
import DLMFMathlib.Analysis.Complex.ImplicitCalculus

/-!
# Uniform incomplete-Gamma expansions and inversion, DLMF §8.12

Temme's uniform asymptotic expansions of the incomplete Gamma functions for large parameter,
in terms of the complementary error function and the saddle-point coordinate `η`, together
with the coefficient recursions, Paris's transition expansion and the inversion of `Q(a,x)`
(DLMF §8.12). The scaled Gamma function, the coordinate `η`, the exact representations
8.12.3–8.12.6, the expansion 8.12.7 and the coefficient formula 8.12.9 live in
`DLMF.IncompleteGamma.UniformCoefficients`.

## Main definitions

* `gammaUniformInverseLog`, `gammaUniformAlpha`, `gammaUniformD`: the inverse of `η`, the
  inverse series coefficients `α_n` and the Maclaurin coefficients `d_{k,n}`.
* `gammaParisD`, `gammaParisA`, `gammaParisB`: Paris's transition function `d(χ)` and
  coefficients `A_k(χ)`, `B_k(χ)` (DLMF 8.12.19).
* `gammaQInverse`: the inverse of `Q(a,·)`, including `x = ∞` at `q = 0` (DLMF 8.12.21).

## Main results

* `gammaUniformT_uniform_expansion`: the uniform expansion DLMF 8.12.8.
* `gammaUniformInverseLog_spec`, `gammaUniformAlpha_hasSum`: the inverse coordinate and
  its full-disk λ series, DLMF 8.12.13.
* `gammaUniformC_maclaurin_zero`, `gammaUniformD_zero_zero`, `gammaUniformD_zero_succ`:
  the full-disk series and inverse-series coefficients for `c₀`.
* `gammaUniformAlpha_printed`: the inverse-coordinate coefficients of DLMF 8.12.14.
  The all-order coefficient series, recurrence and central values are in
  `DLMF.IncompleteGamma.GammaTransitionCoordinates`.
* `regularizedIncompleteGammaQ_diagonal_uniform_asymptotic`,
  `regularizedIncompleteGammaQ_negative_diagonal_asymptotic`: DLMF 8.12.15 and 8.12.16.
* `gammaParis_uniform_expansion`, `gammaParisA_gammaParisB_zero_one`: DLMF 8.12.18 and 8.12.20.
* `gammaQInverse_spec`, `gammaQInverse_median_asymptotic`: DLMF 8.12.21 and 8.12.22.

## Implementation notes

The analytic inverse of `η` near zero comes from Mathlib's analytic inverse-function theorem,
and its series from `Complex.hasSum_taylorSeries_on_ball`. It continues to the full Maclaurin
disk through Mathlib's covering-space lifting theorem and TauCeti's proper
local-homeomorphism criterion (`TauCeti.Topology.Covering.Proper`); compact sublevel estimates
keep its preimages inside the zero-free strip `|Im w| < 2π`. In DLMF 8.12.5 the reflection
formula cancels the quotient by `sin(πa)`, so integral `a` is included. Uniformity in
DLMF 8.12.18 is for bounded transition variable `χ` and closed right-half-plane sectors.
-/

public noncomputable section
open Complex
open Topology Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat ENNReal
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- Formula under the stated hypotheses: `IsBigO (gammaUniformFilter (π-δ) (2*π-ε)) (fun p =>
Real.sqrt (2*π)*exp (p.1/2)*exp (-exp p.1*gammaUniformEtaOnLog p.2^2/2)*gammaUniformT (exp
p.1) p.2-∑ k ∈ Finset.range N, (-1 : ℂ)^k*gammaUniformC k p.2*exp (-(k : ℂ)*p.1)) (fun p =>
exp (-(N : ℂ)*p.1))`. -/
@[dlmf 8.12.E8]
theorem gammaUniformT_uniform_expansion {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < π) (hε : 0 < ε)
    (hε1 : ε < 2*π) (N : ℕ) :
    IsBigO (gammaUniformFilter (π-δ) (2*π-ε))
        (fun p => Real.sqrt (2*π)*exp (p.1/2)*exp
        (-exp p.1*gammaUniformEtaOnLog p.2^2/2)*gammaUniformT (exp p.1) p.2-∑ k ∈ Finset.range N,
        (-1 : ℂ)^k*gammaUniformC k p.2*exp (-(k : ℂ)*p.1)) (fun p => exp (-(N : ℂ)*p.1)) := by
  sorry

/-- The parabolic transition function d(χ). -/
@[expose,
  dlmf 8.12.E19]
def gammaParisD (χ : ℂ) : ℂ :=
  Real.sqrt (π/2)*exp (χ^2/2)*erfc (χ/Real.sqrt 2)

/-- Transition coefficients extracted in the positive square-root variable. -/
@[expose]
def gammaParisRawCoeff (upper : Bool) (χ : ℂ) (k : ℕ) : ℂ :=
  asymptoticCoeff (fun t : ℝ => let z : ℂ := t^2; let a := z-χ*t;
      Gamma a*z^(1/2-a)*exp
      z*(if upper then regularizedIncompleteGammaQ a z else regularizedGamma a z)) k

/-- The coefficients A_k(χ) fixed by the two complementary transitions. -/
@[expose]
def gammaParisA (k : ℕ) (χ : ℂ) : ℂ :=
  (gammaParisRawCoeff true χ k+gammaParisRawCoeff false χ k)/(gammaParisD χ+gammaParisD (-χ))

/-- The coefficients B_k(χ). -/
@[expose]
def gammaParisB (k : ℕ) (χ : ℂ) : ℂ :=
  gammaParisD χ*gammaParisA k χ-gammaParisRawCoeff true χ k

/-- The first two Paris coefficients are Gaussian moment combinations with the chosen sign. -/
private theorem gammaParisRawCoeff_zero_one (upper : Bool) (χ : ℂ) :
    let σ : ℝ := if upper then 1 else -1
    gammaParisRawCoeff upper χ 0 = ParisTransition.gaussianMoment 0 ((σ : ℂ) * χ) ∧
      gammaParisRawCoeff upper χ 1 =
        -(σ : ℂ) ^ 3 / 6 * ParisTransition.gaussianMoment 3 ((σ : ℂ) * χ) := by
  intro σ
  let F (m : ℝ) : ℂ :=
    let z : ℂ := (m : ℂ) ^ 2
    let a := z - χ * m
    Gamma a * z ^ (1 / 2 - a) * exp z *
      (if upper then regularizedIncompleteGammaQ a z else regularizedGamma a z)
  have hσ : σ = 1 ∨ σ = -1 := by cases upper <;> simp [σ]
  have hEq : F =ᶠ[atTop] ParisTransition.normalizedIntegral σ χ := by
    filter_upwards [eventually_ge_atTop (|χ.re| + 1)] with m hm
    have hm0 : 0 < m := by linarith [abs_nonneg χ.re]
    have ha : 0 < (↑(m ^ 2 : ℝ) - χ * m).re := by
      rw [sub_re, ofReal_re, re_mul_ofReal]
      have h := mul_pos hm0 (show 0 < m - χ.re by linarith [le_abs_self χ.re])
      nlinarith only [h]
    simpa only [ofReal_pow, F, σ] using ParisTransition.normalized_gamma_eq_integral upper χ hm0 ha
  have hT := (ParisTransition.tendsto_normalizedIntegral hσ χ).congr' hEq.symm
  have h0 : asymptoticCoeff F 0 = ParisTransition.gaussianMoment 0 ((σ : ℂ) * χ) :=
    (asymptoticCoeff_zero F).trans hT.limUnder_eq
  refine ⟨h0, ?_⟩
  have hU := ParisTransition.tendsto_normalizedIntegral_first_correction hσ χ
  have h := hU.congr'
    (hEq.symm.mono fun m hm => by rw [hm])
  change asymptoticCoeff F 1 = _
  rw [asymptoticCoeff_succ F 0]
  simpa only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Int.natCast_zero,
    neg_zero, zpow_zero, mul_one, pow_one, h0] using h.limUnder_eq

/-- The sum of the two opposite Paris factors never vanishes. -/
private theorem gammaParisD_add_neg_ne_zero (χ : ℂ) :
    gammaParisD χ + gammaParisD (-χ) ≠ 0 := by
  have he : gammaParisD χ + gammaParisD (-χ) =
      (Real.sqrt (π / 2) : ℂ) * exp (χ ^ 2 / 2) * 2 := by
    simp only [gammaParisD, neg_sq, neg_div, erfc_neg]
    ring
  rw [he]
  exact mul_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') (exp_ne_zero _))
    two_ne_zero

/-- The first Paris coefficients (DLMF 8.12.20): `A₀(χ) = 1`, `B₀(χ) = 0`,
`A₁(χ) = χ/2 + χ³/6` and `B₁(χ) = 1/3 + χ²/6`, for every complex `χ`. -/
@[dlmf 8.12.E20]
theorem gammaParisA_gammaParisB_zero_one (χ : ℂ) :
    gammaParisA 0 χ=1 ∧ gammaParisB 0 χ=0 ∧ gammaParisA 1 χ=χ/2+χ^3/6 ∧
        gammaParisB 1 χ=1/3+χ^2/6 := by
  let A := χ / 2 + χ ^ 3 / 6
  let B := 1 / 3 + χ ^ 2 / 6
  have hD (w : ℂ) : ParisTransition.gaussianMoment 0 w = gammaParisD w :=
    ParisTransition.gaussianMoment_zero w
  have hUp := gammaParisRawCoeff_zero_one true χ
  have hLo := gammaParisRawCoeff_zero_one false χ
  simp only [Bool.false_eq_true, ↓reduceIte, ofReal_one, ofReal_neg, one_mul, neg_one_mul,
    hD, ParisTransition.gaussianMoment_three] at hUp hLo
  obtain ⟨hu0, hu1⟩ := hUp
  obtain ⟨hl0, hl1⟩ := hLo
  have hu : gammaParisRawCoeff true χ 1 = gammaParisD χ * A - B := by
    rw [hu1]
    dsimp only [A, B]
    ring
  have hl : gammaParisRawCoeff false χ 1 = gammaParisD (-χ) * A + B := by
    rw [hl1]
    dsimp only [A, B]
    ring
  have hn := gammaParisD_add_neg_ne_zero χ
  have h0 : gammaParisA 0 χ = 1 := by
    rw [gammaParisA, hu0, hl0, div_self hn]
  have h1 : gammaParisA 1 χ = A := by
    rw [gammaParisA, hu, hl]
    apply (div_eq_iff hn).mpr
    ring
  refine ⟨h0, ?_, h1, ?_⟩
  · rw [gammaParisB, h0, hu0, mul_one, sub_self]
  · rw [gammaParisB, h1, hu]
    dsimp only [A, B]
    ring

/-- Paris's uniform expansions DLMF 8.12.18 of `Q(a, x)` (`upper = true`) and `P(a, x)`
(`upper = false`) in the transition region `a = z - χ√z`, written with `z = exp w`:
`Γ(a) z^{1/2-a} e^z Q(a, z) = d(χ) ∑_{k<N} A_k(χ) z^{-k/2} - ∑_{k<N} B_k(χ) z^{-k/2}
+ O(z^{-N/2})`, and the corresponding expansion of `P` with `d(-χ)` and the opposite sign of the
`B_k` sum, as `z → ∞` in the sector `|ph z| ≤ π/2 - δ`, uniformly for `‖χ‖ ≤ B` on the side
`Re(χ√z) ≥ 0` (for `Q`) or `Re(χ√z) ≤ 0` (for `P`). Here `d` is `gammaParisD` and `A_k`, `B_k`
are `gammaParisA`, `gammaParisB`. -/
@[dlmf 8.12.E18]
theorem gammaParis_uniform_expansion (upper : Bool) {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ < π/2)
    (hB : 0 < B) (N : ℕ) :
    IsBigO (comap (fun p : ℂ × ℂ => Real.exp p.1.re) atTop ⊓ 𝓟
        {p : ℂ × ℂ | |p.1.im| ≤ π/2-δ ∧ ‖p.2‖ ≤ B ∧
                                (if upper then 0 ≤ (p.2*exp (p.1/2)).re else (p.2*exp (p.1/2)).re ≤
                                0)}) (fun p => let a := exp p.1-p.2*exp (p.1/2);
        let ε : ℂ := if upper then 1 else -1;
        Gamma a*exp ((1/2-a)*p.1+exp p.1)*(if upper then
            regularizedIncompleteGammaQ a (exp p.1) else
        regularizedGamma a (exp p.1))-gammaParisD
        (ε*p.2)*(∑ k ∈ Finset.range N, gammaParisA k p.2*exp (-(k : ℂ)*p.1/2))+ε*(∑ k ∈
        Finset.range N, gammaParisB k p.2*exp (-(k : ℂ)*p.1/2)))
        (fun p => exp (-(N : ℂ)*p.1/2)) := by
  sorry

/-- The inverse `x = Q⁻¹(a, q)` of the regularized upper incomplete Gamma function in its second
argument (DLMF 8.12.21), with values in `[0, ∞]`: it is `∞` at `q = 0` and `0` at `q = 1`, and
otherwise a solution `x ≥ 0` of `Q(a, x) = q`, chosen by `Classical.epsilon`. For `a > 0` and
`0 < q < 1` the solution exists and is unique, since `x ↦ Q(a, x)` decreases strictly from `1` to
`0`. Outside this range (`a ≤ 0`, `q ∉ [0, 1]`, or no solution) the value is
`ENNReal.ofReal` of an unspecified real. -/
@[expose,
  dlmf 8.12.E21]
def gammaQInverse (a q : ℝ) : ℝ≥0∞ :=
  if q=0 then ∞ else if q=1 then 0 else
      ENNReal.ofReal (Classical.epsilon
          (fun x : ℝ => 0 ≤ x ∧ (regularizedIncompleteGammaQ a x).re=q))

/-- `Q⁻¹(a, 0) = ∞`. -/
@[simp]
theorem gammaQInverse_zero (a : ℝ) : gammaQInverse a 0 = ∞ := by
  simp [gammaQInverse]

/-- `Q⁻¹(a, 1) = 0`. -/
@[simp]
theorem gammaQInverse_one (a : ℝ) : gammaQInverse a 1 = 0 := by
  simp [gammaQInverse]

/-- The continued `P(a,x)` for real `a > 0`, `x ≥ 0` is TauCeti's regularized lower Gamma. -/
theorem IncompleteGammaUniform.regularizedGamma_ofReal {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) :
    regularizedGamma a x = ((TauCeti.lowerIncompleteGamma a x / Real.Gamma a : ℝ) : ℂ) := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right a le_rfl, regularizedGamma,
      ofReal_zero, zero_cpow (ofReal_ne_zero.mpr ha.ne')]
    simp
  · have ha' : ∀ n : ℕ, (a:ℂ) ≠ -n := fun n h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [regularizedGamma_eq ha',
        lowerIncompleteGamma_ofReal ha h0,
      Complex.Gamma_ofReal]
    push_cast; rfl

/-- Existence of a real point `x ≥ 0` with `Q(a,x) = q` for `0 < q < 1`. -/
theorem IncompleteGammaUniform.exists_re_regularizedIncompleteGammaQ_eq {a : ℝ} (ha : 0 < a)
    {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) :
    ∃ x : ℝ, 0 ≤ x ∧ (regularizedIncompleteGammaQ a x).re = q := by
  set f : ℝ → ℝ := fun x => TauCeti.lowerIncompleteGamma a x / Real.Gamma a
  have hf : Continuous f := (TauCeti.continuous_lowerIncompleteGamma a).div_const _
  have hG := Real.Gamma_pos_of_pos ha
  have hlim : Tendsto f atTop (𝓝 1) := by
    have := (TauCeti.tendsto_lowerIncompleteGamma_atTop ha).div_const (Real.Gamma a)
    rwa [div_self hG.ne'] at this
  obtain ⟨R, hR⟩ := (hlim.eventually
      (lt_mem_nhds (show 1-q < 1 by linarith))).exists_forall_of_atTop
  set R' := max R 0
  have hR' := hR R' (le_max_left _ _)
  have h0 : f 0 = 0 := by
    simp [f]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (le_max_right R 0) hf.continuousOn
    ⟨by rw [h0]; linarith, hR'.le⟩
  refine ⟨x, hx.1, ?_⟩
  rw [regularizedIncompleteGammaQ, IncompleteGammaUniform.regularizedGamma_ofReal ha hx.1, sub_re,
      one_re, ofReal_re]
  change 1 - f x = q
  rw [hfx]; ring

/-- DLMF 8.12.21: for `a > 0` and `0 ≤ q ≤ 1`, `x = Q⁻¹(a, q)` solves `Q(a, x) = q`; it is finite
for `q ≠ 0` (and the left side is read as `0` when `x = ∞`, the case `q = 0`). -/
@[dlmf 8.12.E21]
theorem gammaQInverse_spec {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (if gammaQInverse a q=∞ then 0 else
        (regularizedIncompleteGammaQ a (gammaQInverse a q).toReal).re)=q
        ∧ (q ≠ 0 → gammaQInverse a q ≠ ∞) := by
  rcases hq.eq_or_lt with h0 | h0
  · subst h0; simp [gammaQInverse]
  rcases hq1.eq_or_lt with h1 | h1
  · subst h1
    have : gammaQInverse a 1 = 0 := by simp [gammaQInverse]
    simp only [this, ENNReal.zero_ne_top, ite_false, ENNReal.toReal_zero, ofReal_zero,
      regularizedIncompleteGammaQ, regularizedGamma, zero_cpow (ofReal_ne_zero.mpr ha.ne')]
    simp
  have hex := IncompleteGammaUniform.exists_re_regularizedIncompleteGammaQ_eq ha h0 h1
  have hs := Classical.epsilon_spec
      (p := fun x : ℝ => 0 ≤ x ∧ (regularizedIncompleteGammaQ a x).re = q) hex
  have hg : gammaQInverse a q =
      ENNReal.ofReal (Classical.epsilon
      (fun x : ℝ => 0 ≤ x ∧ (regularizedIncompleteGammaQ a x).re=q)) := by
    simp [gammaQInverse, h0.ne', h1.ne]
  rw [hg]
  simp only [ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hs.1]
  exact ⟨hs.2, fun _ => ENNReal.ofReal_ne_top⟩


section Median

open PowerSeries Finset IncompleteGammaAsymptotics IncompleteGammaUniform

/-- At positive shape the centered mass equals the scaled deficit of the lower Gamma value from
half the total. -/
private theorem gammaMedianCenter_eq_lower {a : ℝ} (ha : 0 < a) :
    gammaMedianCenter a = Real.exp (a - (a - 1) * Real.log a) *
      (Real.Gamma a / 2 - TauCeti.lowerIncompleteGamma a a) := by
  have ha' (n : ℕ) : (a : ℂ) ≠ -(n : ℂ) := by
    intro hn
    have he := congrArg Complex.re hn
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := congrArg Complex.re (lowerIncompleteGamma_add_upperIncompleteGamma ha'
    (ofReal_ne_zero.mpr ha.ne'))
  simp only [add_re, lowerIncompleteGamma_ofReal ha ha, ofReal_re, Complex.Gamma_ofReal] at he
  unfold gammaMedianCenter
  congr 1
  linarith

/-- Matching the centered mass at a positive shifted point identifies the median offset. -/
private theorem gammaMedian_same_of_mass {a d : ℝ} (ha : 0 < a) (hd : 0 < a + d)
    (h : medianLocalMass (a⁻¹, d) = gammaMedianCenter a) :
    (gammaQInverse a (1 / 2)).toReal - a = d := by
  rw [medianLocalMass_eq_lowerGamma ha hd, gammaMedianCenter_eq_lower ha] at h
  have he := (mul_right_inj' (Real.exp_pos (a - (a - 1) * Real.log a)).ne').mp h
  have hC : TauCeti.lowerIncompleteGamma a (a + d) = Real.Gamma a / 2 := by linarith
  have hs := gammaQInverse_spec (a := a) (q := 1 / 2) ha (by norm_num) (by norm_num)
  have hne := hs.2 (by norm_num)
  let x := (gammaQInverse a (1 / 2)).toReal
  have hQ : (regularizedIncompleteGammaQ a x).re = 1 / 2 := by
    simpa only [hne, ite_false, x] using hs.1
  rw [regularizedIncompleteGammaQ_def, IncompleteGammaUniform.regularizedGamma_ofReal ha
    ENNReal.toReal_nonneg,
    sub_re, one_re, ofReal_re] at hQ
  have hX : TauCeti.lowerIncompleteGamma a x = Real.Gamma a / 2 := by
    have he := (div_eq_iff (Real.Gamma_pos_of_pos ha).ne').mp
      (show TauCeti.lowerIncompleteGamma a x / Real.Gamma a = 1 / 2 by linarith)
    linarith
  have hi : x = a + d := (TauCeti.strictMonoOn_lowerIncompleteGamma ha).injOn
    (mem_Ici.mpr ENNReal.toReal_nonneg) (mem_Ici.mpr hd.le) (hX.trans hC.symm)
  change x - a = d
  rw [hi]; ring

/-- The median offset has an inverse-shape expansion with four explicit leading coefficients. -/
private theorem gammaMedian_offset_expansion :
    ∃ P : ℝ⟦X⟧,
      (∀ k < 4, coeff k P = ([-1/3, 8/405, 184/25515, 2248/3444525] : List ℝ)[k]!) ∧
      HasAsymptoticPowerSeries atTop (fun a : ℝ => a⁻¹) P
        (fun a => (gammaQInverse a (1 / 2)).toReal - a) := by
  let B : ℝ⟦X⟧ := PowerSeries.mk fun k => (IncompleteGammaAsymptotics.diagonalCoeff (2 * k + 1)).re
  let u : ℝ → ℝ := Inv.inv
  have hB := hasAsymptoticPowerSeries_gammaMedianCenter
  have h0 : constantCoeff B = -1 / 3 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa only [B, coeff_mk, List.getElem!_cons_zero] using diagonalCoeff_odd_lt_four (n
      := 0) (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hune : ∀ᶠ a : ℝ in atTop, u a ≠ 0 := (eventually_ne_atTop 0).mono (fun a ha =>
    inv_ne_zero ha)
  have hF := analyticAt_medianLocalMass (-1 / 3)
  have hD : deriv (fun d => medianLocalMass (0, d)) (-1 / 3) ≠ 0 := by
    rw [show (fun d => medianLocalMass (0, d)) = (fun t : ℝ => t) from funext medianLocalMass_zero,
      deriv_id'']
    exact one_ne_zero
  obtain ⟨G, hg, hg0, hgR, hgL⟩ := hF.exists_inverse_snd hD
  rw [medianLocalMass_zero] at hg hg0 hgR
  let d (a : ℝ) := G (u a, gammaMedianCenter a)
  have hbt : Tendsto gammaMedianCenter atTop (𝓝 (-1 / 3)) := by
    simpa only [← h0, u, B] using hB.tendsto hu
  have hpair := hu.prodMk_nhds hbt
  have ht : Tendsto d atTop (𝓝 (-1 / 3)) := by
    simpa only [d, Function.comp_def, hg0] using hg.continuousAt.tendsto.comp hpair
  have hSol : ∀ᶠ a : ℝ in atTop, medianLocalMass (u a, d a) = gammaMedianCenter a :=
    hpair.eventually hgR
  have hSame : d =ᶠ[atTop] fun a => (gammaQInverse a (1 / 2)).toReal - a := by
    have hp := ht.eventually (eventually_gt_nhds (show (-1 : ℝ) < -1 / 3 by norm_num))
    filter_upwards [hSol, hp, eventually_gt_atTop (1 : ℝ)] with a hsol hd ha
    exact (gammaMedian_same_of_mass (by linarith) (by linarith) hsol).symm
  have hGa : AnalyticAt ℝ G (0, constantCoeff B) := by rwa [h0]
  obtain ⟨P, hP⟩ := hB.exists_analytic_prod_comp hu hune hGa
  refine ⟨P, ?_, hP.congr' hSame⟩
  let p : ℝ → ℝ := fun a => printedOffset (u a)
  have hpt : Tendsto p atTop (𝓝 (-1 / 3)) := by
    simpa only [p, Function.comp_def, printedOffset_zero] using
      continuous_printedOffset.continuousAt.tendsto.comp hu
  have hu0 : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu,
    (eventually_gt_atTop 0).mono (fun _ ha => inv_pos.mpr ha)⟩
  have hmass := (medianLocalMass_printedOffset.comp_tendsto hu0)
  have hcenter : (fun a => gammaMedianCenter a - printedCenter (u a)) =O[atTop] fun a =>
    u a ^ 4 := by
    have hh := hB.remainder 4
    refine hh.congr_left fun a => ?_
    rw [Polynomial.eval, eval₂_trunc_eq_sum_range]
    have hcc : (IncompleteGammaAsymptotics.diagonalCoeff 1).re = -1 / 3 := by
      simpa using diagonalCoeff_odd_lt_four (n := 0) (by norm_num)
    simp only [coeff_mk, RingHom.id_apply]
    norm_num [Finset.sum_range_succ, diagonalCoeff_odd_lt_four (by decide : 1 < 4),
      diagonalCoeff_odd_lt_four (by decide : 2 < 4), diagonalCoeff_odd_lt_four (by decide : 3 < 4),
      printedCenter, hcc, u]
    ring
  have hO : (fun a => gammaMedianCenter a - medianLocalMass (u a, p a)) =O[atTop] fun a
    => u a ^ 4 :=
    (hcenter.sub hmass).congr_left (fun _ => by simp [p])
  obtain ⟨K, U, hU, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  have hLp := hu.prodMk_nhds hpt
  have hMp : Tendsto (fun a => medianLocalMass (u a, p a)) atTop (𝓝 (-1 / 3)) := by
    simpa only [Function.comp_def, medianLocalMass_zero] using hF.continuousAt.tendsto.comp hLp
  have hLm := hu.prodMk_nhds hMp
  have hGl : ∀ᶠ a : ℝ in atTop, G (u a, medianLocalMass (u a, p a)) = p a := hLp.eventually hgL
  have hDp : (fun a => d a - p a) =O[atTop] fun a => u a ^ 4 := by
    have hBnd : (fun a => d a - p a) =O[atTop] fun a =>
        gammaMedianCenter a - medianLocalMass (u a, p a) := by
      refine IsBigO.of_bound (K : ℝ) ?_
      have H1 : ∀ᶠ a in atTop, (u a, gammaMedianCenter a) ∈ U := hpair.eventually hU
      have H2 : ∀ᶠ a in atTop, (u a, medianLocalMass (u a, p a)) ∈ U := hLm.eventually hU
      filter_upwards [hGl, H1, H2] with a ha h1 h2
      have h := hLip.dist_le_mul (u a, gammaMedianCenter a) h1
        (u a, medianLocalMass (u a, p a)) h2
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, ha, dist_eq_norm, dist_eq_norm] at h
      exact h
    exact hBnd.trans hO
  let P0 : ℝ⟦X⟧ := C (-1/3) + C (8/405) * X + C (184/25515) * X ^ 2 + C (2248/3444525) * X ^ 3
  have hP0first (k : ℕ) (hk : k < 4) :
      coeff k P0 = ([-1/3, 8/405, 184/25515, 2248/3444525] : List ℝ)[k]! := by
    interval_cases k <;> norm_num [P0, coeff_C_mul, coeff_X_pow, coeff_X]
  have hP0 : HasAsymptoticPowerSeries atTop u P0 p := by
    have hv := hasAsymptoticPowerSeries_var hu
    have hk (c : ℝ) := hasAsymptoticPowerSeries_const hu c
    exact (((hk (-1/3)).add (hv.const_mul hu (8/405))).add
      ((hv.pow hu 2).const_mul hu (184/25515))).add
      ((hv.pow hu 3).const_mul hu (2248/3444525)) |>.congr' (.of_forall fun _ => rfl)
  intro k hk
  exact (Asymptotics.power_series_coeff_eq_of_remainder hu hune hP hP0 hDp hk).trans (hP0first k hk)


/-- DLMF 8.12.22: the median `x = Q⁻¹(a, 1/2)` has the asymptotic expansion
`x ∼ a (1 - 1/(3a) + 8/(405a²) + 184/(25515a³) + 2248/(3444525a⁴) + ⋯)` as `a → ∞`, with the five
printed coefficients. -/
@[dlmf 8.12.E22]
theorem gammaQInverse_median_asymptotic  :
    ∃ c : ℕ → ℝ, (∀ n < 5, c n=([1, -1/3, 8/405, 184/25515, 2248/3444525] : List ℝ)[n]!) ∧
        HasAsymptoticExpansion atTop (fun n (a : ℝ) => a^((1 : ℤ)-n)) c
        (fun a => (gammaQInverse a (1/2)).toReal) := by
  obtain ⟨P, hc, hP⟩ := gammaMedian_offset_expansion
  let c : ℕ → ℝ := fun n => match n with | 0 => 1 | k + 1 => coeff k P
  refine ⟨c, ?_, ?_⟩
  · intro n hn
    rcases n with _ | k
    · rfl
    · exact hc k (by omega)
  intro n
  have hR := hasAsymptoticPowerSeries_inv_iff.mp hP
  rcases n with _ | n
  · have hlim := hP.tendsto (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have he := hlim.isBigO_one ℝ
    have h1 : (fun _ : ℝ => (1 : ℝ)) =O[atTop] id := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
      simp only [id_eq, norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans ha)]
      exact ha
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zpow_one]
    have hb := ((he.trans h1).add (isBigO_refl (id : ℝ → ℝ) atTop))
    exact hb.congr_left fun a => by dsimp; ring
  · have hsum (a : ℝ) :
        ∑ k ∈ range (n + 1), a ^ ((1 : ℤ) - k) • c k =
          a + ∑ k ∈ range n, a ^ (-(k : ℤ)) • coeff k P := by
      rw [Finset.sum_range_succ', show (1 : ℤ) - ↑(0 : ℕ) = 1 by norm_num, zpow_one]
      simp only [c, smul_eq_mul, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring]
    have hh : (fun a => (gammaQInverse a (1 / 2)).toReal -
        ∑ k ∈ range (n + 1), a ^ ((1 : ℤ) - k) • c k) =O[atTop]
        (fun a : ℝ => a ^ (-(n : ℤ))) :=
      (hR n).congr_left (fun a => by dsimp only; rw [hsum]; ring)
    simpa only [Nat.cast_add, Nat.cast_one, show ∀ k : ℤ, 1 - (k + 1) = -k from fun k => by ring]
      using hh

end Median


end DLMF.Confluent
