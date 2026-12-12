/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
import DLMF.IncompleteGamma.Representations.LowerBarnes
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Confluent.IntegralRepresentations.BarnesAndConnections
import DLMF.Confluent.IntegralRepresentations.Barnes
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.Gamma.VerticalBounds
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import DLMF.IncompleteGamma.Representations.UpperBarnesTools

/-!
# The continued upper incomplete Gamma Barnes integral

The Mellin–Barnes representation of the upper incomplete Gamma function on the logarithmic
plane, DLMF 8.6.12, with explicit residues for the poles crossed by the separating contour. The
Gamma strip bounds and the integrand live in
`DLMF.IncompleteGamma.Representations.UpperBarnesTools`.

## Main definitions

* `IncompleteGammaBarnes.correctedIntegral`, `IncompleteGammaBarnes.canonicalIntegral`: the
  residue-corrected line integral and its value on a canonical admissible line
  `IncompleteGammaBarnes.canonicalLine`.
* `gammaBarnesResidueSum`: the finitely many residues recording the indentation past
  right-hand Gamma poles.

## Main results

* `IncompleteGammaBarnes.base`: DLMF 8.6.12 in the base regime `Re a < 1 + c`, from the Barnes
  integral for `U` (DLMF 13.4.17).
* `IncompleteGammaBarnes.canonicalIntegral_differentiableAt`: holomorphy of the residue-corrected
  integral in `a`.
* `upperIncompleteGamma_mellinBarnes_continued`: DLMF 8.6.12 on the logarithmic plane with explicit
  separating-contour residues.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- The 8.6.12 line integral is holomorphic in `w` on the strip `|Im w| < 3π/2`. -/
theorem IncompleteGammaBarnes.integral_differentiableOn_w (a : ℂ) {c : ℝ} (hs : Real.sin (π*c) ≠ 0)
    (hav : ∀ n : ℕ, a.re - 1 - n ≠ c) :
    DifferentiableOn ℂ (fun w => ∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I))
      {w : ℂ | |w.im| < 3*π/2} := by
  have hU : IsOpen {w : ℂ | |w.im| < 3*π/2} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  obtain ⟨C, K, hC, h⟩ :=
      IncompleteGammaBarnes.Gamma_bound_point (x := c+1-a.re) (fun n h => hav n (by linarith))
  have hS : 0 < |Real.sin (π*c)|/2 := by positivity
  refine Complex.differentiableOn_integral_of_locally_dominated hU
    (fun w hw => (IncompleteGammaBarnes.continuous_integrand hs hav).aestronglyMeasurable)
    (Eventually.of_forall fun y w hw =>
        IncompleteGammaBarnes.integrand_differentiableAt_w.differentiableWithinAt) ?_
  intro w₀ hw₀
  have hw₀' : |w₀.im| < 3*π/2 := hw₀
  set θ : ℝ := (|w₀.im| + 3*π/2)/2
  have harg : ∀ᶠ w in 𝓝 w₀, |w.im| < θ :=
    (continuous_abs.comp continuous_im).continuousAt.eventually_lt continuousAt_const
      (by show |w₀.im| < θ; simp only [θ]; linarith)
  have hre : ∀ᶠ w in 𝓝 w₀, |w.re - w₀.re| < 1 := by
    have : Continuous fun w : ℂ => |w.re - w₀.re| := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  refine ⟨_, harg.and hre, fun y => C * (1+|a.im|)^K * Real.exp (π*|a.im|/2) *
      (π/(|Real.sin (π*c)|/2)) * Real.exp (|c| * (|w₀.re| + 1)) *
      ((1+|y|)^K * Real.exp (-((3*π/2 - θ)*|y|))),
    (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (by simp only [θ]; linarith) K).const_mul _,
    Eventually.of_forall fun y w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hw
  refine (IncompleteGammaBarnes.norm_integrand_le c y hC hS (h _)
      (Complex.BarnesResidue.abs_sin_mul_exp_le_norm_sin c y)).trans ?_
  have hx : Real.exp (-(c*w.re)) ≤ Real.exp (|c| * (|w₀.re| + 1)) := by
    apply Real.exp_le_exp.mpr
    have h3 : |w.re| ≤ |w₀.re| + 1 := by
      have := abs_sub_abs_le_abs_sub w.re w₀.re; linarith
    have := neg_abs_le (c*w.re); rw [abs_mul] at this
    nlinarith [abs_nonneg c, abs_nonneg w.re]
  have he : Real.exp (-((3*π/2 - |w.im|)*|y|)) ≤ Real.exp (-((3*π/2 - θ)*|y|)) := by
    apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg y]
  dsimp only
  gcongr

/-- DLMF 8.6.12 in the base regime `Re a < 1 + c` (no crossed poles). -/
theorem IncompleteGammaBarnes.base {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c < 0)
    (hac : a.re < 1 + c) {w : ℂ} (hw : |w.im| < 3*π/2) :
    ∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I) =
        2*π*IncompleteGammaBarnes.upperRhs a w := by
  have hs := IncompleteGammaBarnes.sin_ne_zero_strip hc0 hc1
  have hav : ∀ n : ℕ, a.re - 1 - n ≠ c := fun n h => by
    linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  set U : Set ℂ := {w : ℂ | |w.im| < 3*π/2}
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hF := (IncompleteGammaBarnes.integral_differentiableOn_w a hs hav).analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun w => 2*π*IncompleteGammaBarnes.upperRhs a w) U := by
    refine DifferentiableOn.analyticOnNhd (fun w _ => ?_) hUo
    unfold IncompleteGammaBarnes.upperRhs
    exact (((differentiableAt_const _).mul (by fun_prop)).mul
      (hasDerivAt_upperIncompleteGammaOnLog a w).differentiableAt).const_mul
          _ |>.differentiableWithinAt
  have h0 : (0:ℂ) ∈ U := by simp [U, Real.pi_pos]
  have hfreq : ∃ᶠ v in 𝓝[≠] (0:ℂ), (∫ y : ℝ, IncompleteGammaBarnes.integrand a v (c + y*I)) =
      2*π*IncompleteGammaBarnes.upperRhs a v := by
    have hmap : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      have := continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {(0:ℝ)}ᶜ)
        (t := {(0:ℂ)}ᶜ) (x := 0) (fun x hx h => hx (by simp at h ⊢; exact_mod_cast h))
      simpa using this
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ),
        (∫ y : ℝ, IncompleteGammaBarnes.integrand a (x:ℂ) (c + y*I)) =
        2*π*IncompleteGammaBarnes.upperRhs a x := Eventually.of_forall fun x =>
            IncompleteGammaBarnes.base_real ha hc0 hc1 hac x
    exact hmap.frequently hev.frequently
  have hconv : Convex ℝ U := by
    have : U = im ⁻¹' Ioo (-(3*π/2)) (3*π/2) := by
      ext v; simp [U, abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage imLm
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hconv.isPreconnected h0 hfreq hw

/-- A natural-number ceiling is determined by the naturals below it. -/
theorem IncompleteGammaBarnes.ceil_eq_of_iff {x : ℝ} {k : ℕ}
    (h : ∀ n : ℕ, (n:ℝ) < x ↔ n < k) : ⌈x⌉₊ = k := by
  apply le_antisymm
  · by_contra h'
    push Not at h'
    have := (h k).mp (Nat.lt_ceil.mp h')
    exact lt_irrefl _ this
  · by_contra h'
    push Not at h'
    exact lt_irrefl _ (Nat.lt_ceil.mpr ((h _).mpr h'))

/-- The residue-corrected 8.6.12 line integral. -/
@[expose]
def IncompleteGammaBarnes.correctedIntegral (a w : ℂ) (c : ℝ) : ℂ :=
  (∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I)) + 2*π*∑ n ∈ Finset.range ⌈a.re-1-c⌉₊,
      IncompleteGammaBarnes.residue a w n

/-- Formula under the stated hypotheses: `∀ x ∈ Icc c₁ c₂, Real.sin (π*x) ≠ 0`. -/
theorem IncompleteGammaBarnes.sin_strip_Icc {c₁ c₂ : ℝ} (h1 : -1 < c₁) (h2 : c₂ < 0) :
    ∀ x ∈ Icc c₁ c₂, Real.sin (π*x) ≠ 0 := fun x hx =>
  IncompleteGammaBarnes.sin_ne_zero_strip (by linarith [hx.1]) (by linarith [hx.2])

/-- For `|Im w| < 3π/2` and `-1 < c₁ ≤ c₂ < 0` with neither line through a pole `a - 1 - n`, the
residue-corrected 8.6.12 integrals over the lines `Re s = c₁` and `Re s = c₂` agree. -/
theorem IncompleteGammaBarnes.correctedIntegral_eq_of_le {a w : ℂ} (hw : |w.im| < 3*π/2)
    {c₁ c₂ : ℝ} (h1 : -1 < c₁)
    (h12 : c₁ ≤ c₂) (h2 : c₂ < 0) (hav₁ : ∀ n : ℕ, a.re - 1 - n ≠ c₁)
    (hav₂ : ∀ n : ℕ, a.re - 1 - n ≠ c₂) : IncompleteGammaBarnes.correctedIntegral a w c₁ =
        IncompleteGammaBarnes.correctedIntegral a w c₂ := by
  rcases eq_or_lt_of_le h12 with h | h12'
  · rw [h]
  have hsin := IncompleteGammaBarnes.sin_strip_Icc h1 h2
  by_cases hex : ∃ n₀ : ℕ, a.re - 1 - n₀ ∈ Icc c₁ c₂
  · obtain ⟨n₀, hn₀⟩ := hex
    have hp1 : c₁ < a.re - 1 - n₀ := lt_of_le_of_ne hn₀.1 (hav₁ n₀).symm
    have hp2 : a.re - 1 - n₀ < c₂ := lt_of_le_of_ne hn₀.2 (hav₂ n₀)
    have hno : ∀ m : ℕ, m ≠ n₀ → a.re - 1 - m ∉ Icc c₁ c₂ := by
      intro m hm hmI
      rcases lt_or_gt_of_ne hm with h' | h'
      · have : (m:ℝ) + 1 ≤ n₀ := by exact_mod_cast h'
        linarith [hmI.2]
      · have : (n₀:ℝ) + 1 ≤ m := by exact_mod_cast h'
        linarith [hmI.1]
    have hsh := IncompleteGammaBarnes.shift_one hw hsin hp1 hp2 hno
    have hN1 : ⌈a.re - 1 - c₁⌉₊ = n₀ + 1 := IncompleteGammaBarnes.ceil_eq_of_iff fun n => by
      constructor
      · intro hn
        by_contra h'
        have : (n₀:ℝ) + 1 ≤ n := by exact_mod_cast (show n₀ + 1 ≤ n by omega)
        linarith
      · intro hn
        have : (n:ℝ) ≤ n₀ := by exact_mod_cast (show n ≤ n₀ by omega)
        linarith
    have hN2 : ⌈a.re - 1 - c₂⌉₊ = n₀ := IncompleteGammaBarnes.ceil_eq_of_iff fun n => by
      constructor
      · intro hn
        by_contra h'
        have : (n₀:ℝ) ≤ n := by exact_mod_cast (show n₀ ≤ n by omega)
        linarith
      · intro hn
        have : (n:ℝ) + 1 ≤ n₀ := by exact_mod_cast (show n + 1 ≤ n₀ by omega)
        linarith
    unfold IncompleteGammaBarnes.correctedIntegral
    rw [hN1, hN2, Finset.sum_range_succ]
    linear_combination -hsh
  · push Not at hex
    have hN : ⌈a.re - 1 - c₁⌉₊ = ⌈a.re - 1 - c₂⌉₊ :=
        IncompleteGammaBarnes.ceil_eq_of_iff fun n => by
      rw [Nat.lt_ceil]
      constructor
      · intro hn
        by_contra h'
        exact hex n ⟨by linarith, by linarith⟩
      · intro hn; linarith
    unfold IncompleteGammaBarnes.correctedIntegral
    rw [hN, IncompleteGammaBarnes.shift_none hw h12' hsin hex]

/-- For `|Im w| < 3π/2` and `c₁, c₂ ∈ (-1, 0)` with neither line through a pole `a - 1 - n`, the
residue-corrected 8.6.12 integral does not depend on the line. -/
theorem IncompleteGammaBarnes.correctedIntegral_eq {a w : ℂ} (hw : |w.im| < 3*π/2) {c₁ c₂ : ℝ}
    (h1 : -1 < c₁) (h1' : c₁ < 0)
    (h2 : -1 < c₂) (h2' : c₂ < 0) (hav₁ : ∀ n : ℕ, a.re - 1 - n ≠ c₁)
    (hav₂ : ∀ n : ℕ, a.re - 1 - n ≠ c₂) : IncompleteGammaBarnes.correctedIntegral a w c₁ =
        IncompleteGammaBarnes.correctedIntegral a w c₂ := by
  rcases le_total c₁ c₂ with h | h
  · exact IncompleteGammaBarnes.correctedIntegral_eq_of_le hw h1 h h2' hav₁ hav₂
  · exact (IncompleteGammaBarnes.correctedIntegral_eq_of_le hw h2 h h1' hav₂ hav₁).symm

/-- A canonical admissible line in `(-1, 0)`. -/
@[expose]
def IncompleteGammaBarnes.canonicalLine (a : ℂ) : ℝ :=
  if Int.fract a.re < 1/2 then (Int.fract a.re - 1)/2 else (Int.fract a.re - 2)/2

/-- The canonical line `c = canonicalLine a` lies in `(-1, 0)`, and `Re a - 1 - c` lies in
`[m + 1/4, m + 3/4]` for some integer `m`, so the line stays a quarter away from the poles. -/
theorem IncompleteGammaBarnes.canonicalLine_spec (a : ℂ) : ∃ m : ℤ, -1 <
    IncompleteGammaBarnes.canonicalLine a ∧ IncompleteGammaBarnes.canonicalLine a < 0 ∧
    (m:ℝ) + 1/4 ≤ a.re - 1 - IncompleteGammaBarnes.canonicalLine a ∧ a.re - 1 -
        IncompleteGammaBarnes.canonicalLine a ≤ m + 3/4 := by
  have h0 := Int.fract_nonneg a.re
  have h1 := Int.fract_lt_one a.re
  have he : a.re = ⌊a.re⌋ + Int.fract a.re := (Int.floor_add_fract a.re).symm
  unfold IncompleteGammaBarnes.canonicalLine
  split_ifs with h
  · exact ⟨⌊a.re⌋ - 1, by linarith, by linarith, by push_cast; linarith, by push_cast; linarith⟩
  · push Not at h
    exact ⟨⌊a.re⌋, by linarith, by linarith, by linarith, by linarith⟩

/-- Nonvanishing under the stated hypotheses: `(n:ℝ) ≠ x`. -/
theorem IncompleteGammaBarnes.no_nat {m : ℤ} {x : ℝ} (h1 : (m:ℝ) < x) (h2 : x < m + 1) (n : ℕ) :
    (n:ℝ) ≠ x := by
  intro h
  rw [← h] at h1 h2
  have : (m:ℤ) < n := by exact_mod_cast h1
  have : (n:ℤ) < m + 1 := by exact_mod_cast h2
  omega

/-- Two reals `x`, `y` in the same open interval `(m, m+1)` have the same natural ceiling. -/
theorem IncompleteGammaBarnes.ceil_near {m : ℤ} {x y : ℝ} (hx1 : (m:ℝ) < x) (hx2 : x < m + 1)
    (hy1 : (m:ℝ) < y)
    (hy2 : y < m + 1) : ⌈x⌉₊ = ⌈y⌉₊ :=
  IncompleteGammaBarnes.ceil_eq_of_iff fun n => by
    rw [Nat.lt_ceil]
    have key : ∀ u : ℝ, (m:ℝ) < u → u < m + 1 → ((n:ℝ) < u ↔ (n:ℤ) ≤ m) := by
      intro u hu1 hu2
      constructor
      · intro hn
        have : ((n:ℤ):ℝ) < m + 1 := by push_cast; linarith
        exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
      · intro hn
        have : ((n:ℤ):ℝ) ≤ m := by exact_mod_cast hn
        push_cast at this; linarith
    rw [key x hx1 hx2, key y hy1 hy2]

/-- On `[m + 1/8, m + 7/8]`, `|sin πx|` is bounded below by a positive constant. -/
theorem IncompleteGammaBarnes.sin_lower (m : ℤ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Icc ((m:ℝ) + 1/8) (m + 7/8), δ ≤ |Real.sin (π*x)| := by
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_Icc (a := (m:ℝ) + 1/8) (b := m + 7/8)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) ((Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).abs.continuousOn)
  refine ⟨|Real.sin (π*x₁)|, abs_pos.mpr fun h => ?_, fun x hx => hmin hx⟩
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hxk : x₁ = k := by
    have := Real.pi_pos
    have h2 : ((k:ℝ) - x₁) * π = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  rw [hxk] at hx₁
  have h1 : (m:ℝ) < k := by linarith [hx₁.1]
  have h2 : (k:ℝ) < m + 1 := by linarith [hx₁.2]
  have : m < k := by exact_mod_cast h1
  have : k < m + 1 := by exact_mod_cast h2
  omega

/-- If `|Re a - Re a₀| < 1/8`, then for the canonical line `c` of `a₀` both `Re a - 1 - c` and
`Re a₀ - 1 - c` lie in the same interval `(m + 1/8, m + 7/8)`, so the line is admissible for `a`. -/
theorem IncompleteGammaBarnes.canonicalLine_near {a₀ a : ℂ} (h : |a.re - a₀.re| < 1/8) : ∃ m : ℤ,
    (m:ℝ) + 1/8 < a.re - 1 - IncompleteGammaBarnes.canonicalLine a₀ ∧ a.re - 1 -
        IncompleteGammaBarnes.canonicalLine a₀ < m + 7/8 ∧
    (m:ℝ) + 1/8 < a₀.re - 1 - IncompleteGammaBarnes.canonicalLine a₀ ∧ a₀.re - 1 -
        IncompleteGammaBarnes.canonicalLine a₀ < m + 7/8 := by
  obtain ⟨m, -, -, h1, h2⟩ := IncompleteGammaBarnes.canonicalLine_spec a₀
  have := abs_lt.mp h
  exact ⟨m, by linarith, by linarith, by linarith, by linarith⟩

/-- Nonvanishing under the stated hypotheses:
`a.re - 1 - n ≠ IncompleteGammaBarnes.canonicalLine a₀`. -/
theorem IncompleteGammaBarnes.canonicalLine_avoid {a₀ a : ℂ} (h : |a.re - a₀.re| < 1/8) (n : ℕ) :
    a.re - 1 - n ≠ IncompleteGammaBarnes.canonicalLine a₀ := by
  obtain ⟨m, h1, h2, -, -⟩ := IncompleteGammaBarnes.canonicalLine_near h
  intro he
  exact IncompleteGammaBarnes.no_nat (m := m)
      (x := a.re - 1 - IncompleteGammaBarnes.canonicalLine a₀) (by linarith) (by linarith) n
    (by linarith)

/-- On the canonical line of `a₀` the 8.6.12 integral is holomorphic in `a` near `a₀`. -/
theorem IncompleteGammaBarnes.integral_differentiableOn_a {w : ℂ} (hw : |w.im| < 3*π/2) (a₀ : ℂ) :
    DifferentiableOn ℂ (fun a => ∫ y : ℝ,
        IncompleteGammaBarnes.integrand a w (IncompleteGammaBarnes.canonicalLine a₀ + y*I))
      (Metric.ball a₀ (1/8)) := by
  set c₀ := IncompleteGammaBarnes.canonicalLine a₀ with hc₀
  obtain ⟨m, hcm1, hcm2, -, -⟩ := IncompleteGammaBarnes.canonicalLine_spec a₀
  have hs := IncompleteGammaBarnes.sin_ne_zero_strip hcm1 hcm2
  have hre : ∀ a ∈ Metric.ball a₀ (1/8), |a.re - a₀.re| < 1/8 := fun a ha => by
    have := abs_re_le_norm (a - a₀)
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simp only [sub_re] at this; linarith
  have him : ∀ a ∈ Metric.ball a₀ (1/8), |a.im| ≤ |a₀.im| + 1/8 := fun a ha => by
    have := abs_im_le_norm (a - a₀)
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simp only [sub_im] at this
    have := abs_sub_abs_le_abs_sub a.im a₀.im; linarith
  obtain ⟨m', hm'1, hm'2, hm'3, hm'4⟩ :=
      IncompleteGammaBarnes.canonicalLine_near (a₀ := a₀) (a := a₀) (by simp)
  obtain ⟨C, K, hC, h⟩ := IncompleteGammaBarnes.Gamma_bound (|(m':ℝ)| + 2)
  obtain ⟨δ, hδ, hδx⟩ := IncompleteGammaBarnes.sin_lower (-m'-1)
  have hS : 0 < |Real.sin (π*c₀)|/2 := by positivity
  set M : ℝ := |a₀.im| + 1/8
  set b : ℝ := 3*π/2 - |w.im|
  have hb : 0 < b := by simp only [b]; linarith
  set K0 : ℝ := C/δ * (1+M)^K * Real.exp (π*M/2) * (π/(|Real.sin (π*c₀)|/2)) *
    Real.exp (-(c₀*w.re))
  have hbound : ∀ a ∈ Metric.ball a₀ (1/8), ∀ y : ℝ,
      ‖IncompleteGammaBarnes.integrand a w (c₀ + y*I)‖ ≤ K0 *
          ((1+|y|)^K * Real.exp (-(b*|y|))) := by
    intro a ha y
    obtain ⟨m, h1, h2, h3, h4⟩ := IncompleteGammaBarnes.canonicalLine_near (hre a ha)
    have hmm : m = m' := by
      have e1 : (m:ℝ) < m' + 1 := by linarith
      have e2 : (m':ℝ) < m + 1 := by linarith
      have : m < m' + 1 := by exact_mod_cast e1
      have : m' < m + 1 := by exact_mod_cast e2
      omega
    subst hmm
    have hxI : c₀ + 1 - a.re ∈ Icc (((-m-1 : ℤ):ℝ) + 1/8) (((-m-1 : ℤ):ℝ) + 7/8) := by
      push_cast; constructor <;> linarith
    have hxX : c₀ + 1 - a.re ∈ Icc (-(|(m:ℝ)| + 2)) (|(m:ℝ)| + 2) := by
      have := le_abs_self (m:ℝ); have := neg_abs_le (m:ℝ)
      push_cast at hxI
      constructor <;> linarith [hxI.1, hxI.2]
    have hsx := hδx _ hxI
    have hG : ‖Gamma ((c₀+1-a.re : ℝ) + I*(y - a.im : ℝ))‖ ≤
        C/δ * (1+|y - a.im|)^K * Real.exp (-(π*|y - a.im|)/2) := by
      have h' := (h _ hxX (y - a.im)).1
      have h'' : ‖Gamma ((c₀+1-a.re : ℝ) + I*(y - a.im : ℝ))‖ * δ ≤
          C * (1+|y - a.im|)^K * Real.exp (-(π*|y - a.im|)/2) :=
        le_trans (mul_le_mul_of_nonneg_left hsx (norm_nonneg _)) h'
      rw [← le_div_iff₀ hδ] at h''
      exact h''.trans (le_of_eq (by ring))
    refine (IncompleteGammaBarnes.norm_integrand_le c₀ y (by positivity) hS hG
      (Complex.BarnesResidue.abs_sin_mul_exp_le_norm_sin c₀ y)).trans ?_
    have hAim := him a ha
    simp only [K0, b, M]
    gcongr
  have hav : ∀ a ∈ Metric.ball a₀ (1/8), ∀ n : ℕ, a.re - 1 - n ≠ c₀ := fun a ha =>
    IncompleteGammaBarnes.canonicalLine_avoid (hre a ha)
  refine Complex.differentiableOn_integral_of_locally_dominated Metric.isOpen_ball
    (fun a ha => (IncompleteGammaBarnes.continuous_integrand hs (hav a ha)).aestronglyMeasurable)
    (Eventually.of_forall fun y a ha =>
      (IncompleteGammaBarnes.integrand_differentiableAt_param
          (IncompleteGammaBarnes.ne_pole (hav a ha) y)).differentiableWithinAt)
    (fun a ha => ⟨_, Metric.isOpen_ball.mem_nhds ha,
      fun y => K0 * ((1+|y|)^K * Real.exp (-(b*|y|))),
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hb _).const_mul _,
      Eventually.of_forall fun y a' ha' => hbound a' ha' y⟩)

/-- Nonvanishing under the stated hypotheses: `Complex.sin (π*(a-1-n)) ≠ 0`. -/
theorem IncompleteGammaBarnes.sin_residue_ne {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1) {c : ℝ}
    (hc : -1 < c) {n : ℕ}
    (hn : c < a.re - 1 - n) : Complex.sin (π*(a-1-n)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : a - 1 - n = k := by
    have := hk; rw [mul_comm (k:ℂ)] at this; exact mul_left_cancel₀ hpi this
  have hre := congrArg re hk'
  simp at hre
  have hk0 : 0 ≤ k := by
    have : (-1:ℝ) < k := by linarith
    have : (-1:ℤ) < k := by exact_mod_cast this
    omega
  apply ha (k.toNat + n)
  have : ((k.toNat : ℕ) : ℂ) = k := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
  push_cast
  rw [this]
  linear_combination hk'

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (fun a => IncompleteGammaBarnes.residue a w n) a₀`. -/
theorem IncompleteGammaBarnes.residue_differentiableAt (w : ℂ) {a₀ : ℂ} {n : ℕ}
    (hs : Complex.sin (π*(a₀-1-n)) ≠ 0) :
    DifferentiableAt ℂ (fun a => IncompleteGammaBarnes.residue a w n) a₀ := by
  have h1 : DifferentiableAt ℂ (fun a : ℂ => Complex.sin (π*(a-1-n))) a₀ :=
    ((differentiableAt_const (π:ℂ)).mul ((differentiableAt_id.sub_const 1).sub_const
      (n:ℂ))).csin
  have h2 : DifferentiableAt ℂ (fun a : ℂ => exp (-(a-1-n)*w)) a₀ :=
    (((differentiableAt_id.sub_const 1).sub_const (n:ℂ)).neg.mul_const w).cexp
  unfold IncompleteGammaBarnes.residue
  exact ((differentiableAt_const _).mul ((differentiableAt_const (π:ℂ)).div h1 hs)).mul h2

/-- The canonical-line value of the residue-corrected 8.6.12 integral. -/
@[expose]
def IncompleteGammaBarnes.canonicalIntegral (w a : ℂ) : ℂ :=
    IncompleteGammaBarnes.correctedIntegral a w (IncompleteGammaBarnes.canonicalLine a)

/-- For `|Im w| < 3π/2` and any line `Re s = c` with `-1 < c < 0` that avoids the poles
`a - 1 - n`, the residue-corrected 8.6.12 integral equals its canonical-line value. -/
theorem IncompleteGammaBarnes.canonicalIntegral_eq_correctedIntegral {w : ℂ} (hw : |w.im| < 3*π/2)
    (a : ℂ) {c : ℝ} (hc0 : -1 < c) (hc1 : c < 0)
    (hav : ∀ n : ℕ, a.re - 1 - n ≠ c) : IncompleteGammaBarnes.correctedIntegral a w c =
        IncompleteGammaBarnes.canonicalIntegral w a := by
  obtain ⟨m, h1, h2, -, -⟩ := IncompleteGammaBarnes.canonicalLine_spec a
  exact IncompleteGammaBarnes.correctedIntegral_eq hw hc0 hc1 h1 h2 hav
      (IncompleteGammaBarnes.canonicalLine_avoid (by simp))

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (IncompleteGammaBarnes.canonicalIntegral w) a₀`. -/
theorem IncompleteGammaBarnes.canonicalIntegral_differentiableAt {w : ℂ}
    (hw : |w.im| < 3*π/2) {a₀ : ℂ}
    (ha : ∀ n : ℕ, a₀ ≠ n+1) : DifferentiableAt ℂ
        (IncompleteGammaBarnes.canonicalIntegral w) a₀ := by
  obtain ⟨m₀, hc1, hc2, -, -⟩ := IncompleteGammaBarnes.canonicalLine_spec a₀
  set H : ℂ → ℂ := fun a =>
      (∫ y : ℝ, IncompleteGammaBarnes.integrand a w
      (IncompleteGammaBarnes.canonicalLine a₀ + y*I)) +
    2*π*∑ n ∈ Finset.range ⌈a₀.re-1-IncompleteGammaBarnes.canonicalLine a₀⌉₊,
        IncompleteGammaBarnes.residue a w n
  have hre : ∀ a ∈ Metric.ball a₀ (1/8), |a.re - a₀.re| < 1/8 := fun a ha' => by
    have := abs_re_le_norm (a - a₀)
    rw [Metric.mem_ball, dist_eq_norm] at ha'
    simp only [sub_re] at this; linarith
  have heq : IncompleteGammaBarnes.canonicalIntegral w =ᶠ[𝓝 a₀] H := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/8))]
      with a ha'
    rw [← IncompleteGammaBarnes.canonicalIntegral_eq_correctedIntegral hw a hc1 hc2
        (IncompleteGammaBarnes.canonicalLine_avoid (hre a ha'))]
    obtain ⟨m, h1, h2, h3, h4⟩ := IncompleteGammaBarnes.canonicalLine_near (hre a ha')
    unfold IncompleteGammaBarnes.correctedIntegral
    rw [IncompleteGammaBarnes.ceil_near (m := m)
        (x := a.re - 1 - IncompleteGammaBarnes.canonicalLine a₀)
        (y := a₀.re - 1 - IncompleteGammaBarnes.canonicalLine a₀)
      (by linarith) (by linarith) (by linarith) (by linarith)]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.add ?_ ((DifferentiableAt.fun_sum fun n hn =>
    IncompleteGammaBarnes.residue_differentiableAt w
        (IncompleteGammaBarnes.sin_residue_ne (n := n) ha hc1 (by
      have := Nat.lt_ceil.mp (Finset.mem_range.mp hn); linarith))).const_mul _)
  exact (IncompleteGammaBarnes.integral_differentiableOn_a hw a₀).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

/-- Finitely many residues recording indentation past right-hand Gamma poles. -/
@[expose]
def gammaBarnesResidueSum (a w : ℂ) (c : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈a.re-1-c⌉₊,
      limUnder (𝓝[≠] (a-1-n)) (fun s : ℂ => (s-(a-1-n))*Gamma (s+1-a)*π/sin (π*s)*exp (-s*w))

/-- Formula under the stated hypotheses: `gammaBarnesResidueSum a w c = ∑ n ∈ Finset.range
⌈a.re-1-c⌉₊, IncompleteGammaBarnes.residue a w n`. -/
theorem IncompleteGammaBarnes.residueSum_eq {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1) (w : ℂ) {c : ℝ}
    (hc0 : -1 < c) :
    gammaBarnesResidueSum a w c = ∑ n ∈ Finset.range ⌈a.re-1-c⌉₊,
        IncompleteGammaBarnes.residue a w n := by
  unfold gammaBarnesResidueSum
  refine Finset.sum_congr rfl fun n hn =>
      IncompleteGammaBarnes.limUnder_residue (IncompleteGammaBarnes.sin_residue_ne ha hc0 ?_)
  have := Nat.lt_ceil.mp (Finset.mem_range.mp hn); linarith

/-- Logarithmic-plane formula with explicit separating-contour residues. -/
@[dlmf 8.6.E12]
theorem upperIncompleteGamma_mellinBarnes_continued {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1) (w : ℂ)
    (hw : |w.im| < 3*π/2) {c : ℝ} (hc0 : -1 < c) (hc1 : c < 0) (hca : ∀ n : ℕ, a.re-1-n ≠ c) :
    HasIntegralWholeLine (fun y : ℝ => let s : ℂ := c+y*I; Gamma (s+1-a)*π/sin (π*s)*exp (-s*w))
        (2*π*(-Gamma (1-a)*exp ((1-a)*w+exp w)*upperIncompleteGammaOnLog a
        w-gammaBarnesResidueSum a w c)) := by
  set D : Set ℂ := {a : ℂ | ∀ n : ℕ, a ≠ n+1}
  set E : Set ℂ := {b : ℂ | ∀ n : ℕ, b ≠ 0 - n}
  have hDE : D = (fun a : ℂ => 1 - a) ⁻¹' E := by
    ext b; simp only [D, E, mem_ofPred_eq, mem_preimage]
    exact forall_congr' fun n => not_congr ⟨fun h => by linear_combination -h,
      fun h => by linear_combination -h⟩
  have hDE' : D = (fun b : ℂ => 1 - b) '' E := by
    ext b; constructor
    · intro hb; refine ⟨1 - b, ?_, by ring⟩
      have : b ∈ (fun a : ℂ => 1 - a) ⁻¹' E := hDE ▸ hb
      exact this
    · rintro ⟨e, he, rfl⟩
      rw [hDE]; show 1 - (1 - e) ∈ E; rw [show 1 - (1 - e) = e by ring]; exact he
  have hDo : IsOpen D := hDE ▸ (Complex.BarnesResidue.isOpen_ne_sub_nat 0).preimage (by fun_prop)
  have hDc : IsPreconnected D :=
    hDE' ▸ (Complex.BarnesResidue.isPreconnected_ne_sub_nat 0).image _ (by fun_prop)
  have hGa : AnalyticOnNhd ℂ (IncompleteGammaBarnes.canonicalIntegral w) D :=
      DifferentiableOn.analyticOnNhd
    (fun b hb => (IncompleteGammaBarnes.canonicalIntegral_differentiableAt hw
        hb).differentiableWithinAt) hDo
  have hWa : AnalyticOnNhd ℂ (fun b => 2*π*IncompleteGammaBarnes.upperRhs b w) D := by
    refine DifferentiableOn.analyticOnNhd (fun b hb => ?_) hDo
    have hG : ∀ m : ℕ, 1 - b ≠ -m := fun m h => hb m (by linear_combination -h)
    unfold IncompleteGammaBarnes.upperRhs
    exact ((((differentiableAt_Gamma _ hG).comp b (by fun_prop)).neg.mul (by fun_prop)).mul
      (differentiable_upperIncompleteGammaOnLog_parameter w b)).const_mul
          _ |>.differentiableWithinAt
  have hpos : ∀ b : ℂ, b.re < 1/2 → IncompleteGammaBarnes.canonicalIntegral w b =
      2*π*IncompleteGammaBarnes.upperRhs b w := by
    intro b hb
    have hbD : ∀ n : ℕ, b ≠ n+1 := fun n h => by
      have := congrArg re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hav : ∀ n : ℕ, b.re - 1 - n ≠ -1/2 := fun n h => by
      linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    rw [← IncompleteGammaBarnes.canonicalIntegral_eq_correctedIntegral hw b (by norm_num)
        (by norm_num) hav]
    unfold IncompleteGammaBarnes.correctedIntegral
    rw [Nat.ceil_eq_zero.mpr (by linarith), Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero]
    exact IncompleteGammaBarnes.base hbD (by norm_num) (by norm_num) (by linarith) hw
  have h0 : (0:ℂ) ∈ D := fun n h => by
    have := congrArg re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hev : IncompleteGammaBarnes.canonicalIntegral w =ᶠ[𝓝 0] fun b =>
      2*π*IncompleteGammaBarnes.upperRhs b w := by
    have ho : IsOpen {b : ℂ | b.re < 1/2} := isOpen_lt continuous_re continuous_const
    filter_upwards [ho.mem_nhds (by simp)] with b hb
    exact hpos b hb
  have hEq := hGa.eqOn_of_preconnected_of_eventuallyEq hWa hDc h0 hev ha
  have hJ := IncompleteGammaBarnes.canonicalIntegral_eq_correctedIntegral hw a hc0 hc1 hca
  rw [hEq] at hJ
  have hfun : (fun y : ℝ => let s : ℂ := c+y*I; Gamma (s+1-a)*π/sin (π*s)*exp (-s*w)) =
      fun y : ℝ => IncompleteGammaBarnes.integrand a w (c + y*I) := rfl
  rw [hfun, IncompleteGammaBarnes.residueSum_eq ha w hc0]
  have hint := IncompleteGammaBarnes.integrable_integrand hw
      (IncompleteGammaBarnes.sin_ne_zero_strip hc0 hc1) hca
  have hv : ∫ y : ℝ, IncompleteGammaBarnes.integrand a w (c + y*I) =
      2*π*(-Gamma (1-a)*exp ((1-a)*w+exp w)*
      upperIncompleteGammaOnLog a w - ∑ n ∈ Finset.range ⌈a.re-1-c⌉₊,
          IncompleteGammaBarnes.residue a w n) := by
    unfold IncompleteGammaBarnes.correctedIntegral at hJ;
        unfold IncompleteGammaBarnes.upperRhs at hJ
    linear_combination hJ
  rw [← hv]
  exact IncompleteGammaBarnes.hasIntegralWholeLine hint

end DLMF.Confluent

end
