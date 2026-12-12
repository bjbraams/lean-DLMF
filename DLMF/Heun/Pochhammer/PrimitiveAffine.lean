module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.Path
import all DLMF.Heun.Pochhammer.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An affine relation between continued contour integrals

For a germ `f` continued around the Pochhammer loop, suppose `(c₀ + c₁ z) f(z)` has a continued
primitive with equal endpoint values. Then `continuedPathIntegral_affine_relation` shows that
the integrals of `f` and `z f` have zero linear combination with coefficients `c₀, c₁`.
-/

noncomputable section

open Set Filter MeasureTheory TauCeti
open scoped Topology Interval

namespace DLMF.Heun

/-- The four integrable arc contributions give an integrable function on the full loop. -/
private theorem intervalIntegrable_pochhammer {p₁ p₂ ζ : ℂ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun t => f t * deriv (pochhammerLoop p₁ p₂ ζ) t) volume 0 1 := by
  let G (t : ℝ) := f t * deriv (pochhammerLoop p₁ p₂ ζ) t
  have H (j : Fin 4) : IntervalIntegrable G volume (arcStart j) (arcEnd j) :=
    intervalIntegrable_pochhammerArc hf j
  have h₀ : IntervalIntegrable G volume 0 (1 / 4) := by
    convert H 0 using 1 <;> norm_num [arcStart, arcEnd]
  have h₁ : IntervalIntegrable G volume (1 / 4) (1 / 2) := by
    convert H 1 using 1 <;> norm_num [arcStart, arcEnd]
  have h₂ : IntervalIntegrable G volume (1 / 2) (3 / 4) := by
    convert H 2 using 1 <;> norm_num [arcStart, arcEnd]
  have h₃ : IntervalIntegrable G volume (3 / 4) 1 := by
    convert H 3 using 1 <;> norm_num [arcStart, arcEnd]
  exact ((h₀.trans h₁).trans h₂).trans h₃

/-- A closed primitive for `(c₀ + c₁ z) f` gives a linear relation between the periods of `f` and
`z f`. -/
private theorem continuedPathIntegral_affine_relation {p₁ p₂ ζ c₀ c₁ : ℂ}
    {f : ℂ → ℂ} {F W : ℝ → ℂ → ℂ}
    (hF : IsAnalyticContinuationAlong F (pochhammerLoop p₁ p₂ ζ) (Icc 0 1))
    (hW : IsAnalyticContinuationAlong W (pochhammerLoop p₁ p₂ ζ) (Icc 0 1))
    (h₀ : F 0 =ᶠ[𝓝 (pochhammerLoop p₁ p₂ ζ 0)] f) (hclose : W 1 ζ = W 0 ζ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, let z := pochhammerLoop p₁ p₂ ζ t;
      deriv (W t) z = (c₀ + c₁ * z) * F t z) :
    c₀ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ) f +
      c₁ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ) (fun z => z * f z) = 0 := by
  let γ := pochhammerLoop p₁ p₂ ζ
  let G (t : ℝ) (z : ℂ) := z * F t z
  have hG : IsAnalyticContinuationAlong G γ (Icc 0 1) :=
    (IsAnalyticContinuationAlong.const hF.continuousOn (fun _ _ => analyticAt_id)).mul hF
  have h₀' : G 0 =ᶠ[𝓝 (γ 0)] fun z => z * f z :=
    h₀.mono fun z hz => congrArg (fun w => z * w) hz
  have hI₀ : IntervalIntegrable (fun t => F t (γ t) * deriv γ t) volume 0 1 :=
    intervalIntegrable_pochhammer (continuousOn_apply_of_isAnalyticContinuationAlong hF)
  have hI₁ : IntervalIntegrable (fun t => G t (γ t) * deriv γ t) volume 0 1 :=
    intervalIntegrable_pochhammer (continuousOn_apply_of_isAnalyticContinuationAlong hG)
  rw [continuedPathIntegral_eq_integral hF h₀, continuedPathIntegral_eq_integral hG h₀',
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hI₀.const_mul c₀) (hI₁.const_mul c₁)]
  have H := integral_continued_derivative_pochhammer hW
  rw [hclose, sub_self] at H
  refine Eq.trans (intervalIntegral.integral_congr fun t ht => ?_) H
  rw [uIcc_of_le zero_le_one] at ht
  change _ = deriv (W t) (γ t) * deriv γ t
  rw [hd t ht]
  dsimp only [G, γ]
  ring

end DLMF.Heun
