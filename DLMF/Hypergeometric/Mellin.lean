/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch

/-!
# Mellin integral of the Gauss hypergeometric function

The Mellin transform of `t ↦ 𝐅(a, b; c; -t)` on `(0, ∞)`, Temme, *Special Functions* (1996),
Chapter 5, §5.6, pp. 119–121. The regularized Gauss function is its principal continuation on the
negative real axis, not a totalized power series beyond the unit disk.

## Main results

* `integrableOn_and_integral_cpow_mul_regularizedGaussHypergeometric_neg`: integrability and
  value `Γ(s) Γ(a - s) Γ(b - s) / (Γ(a) Γ(b) Γ(c - s))` for `0 < re s < min (re a) (re b)`.
-/

public noncomputable section
open Complex MeasureTheory Set
namespace DLMF.Hypergeometric

/-- The Mellin transform of the principal regularized Gauss function on the negative real ray
(Temme, *Special Functions*, Chapter 5, §5.6, pp. 119–121): for `0 < re s < min (re a) (re b)`,
`t ↦ t^(s-1) 𝐅(a, b; c; -t)` is integrable on `(0, ∞)` and
`∫₀^∞ t^(s-1) 𝐅(a, b; c; -t) dt = Γ(s) Γ(a - s) Γ(b - s) / (Γ(a) Γ(b) Γ(c - s))`.

Stronger than Temme, which also assumes `0 < re (c - b)` for the Euler-integral derivation; the
regularized function is entire in `c`, so the identity holds for every `c`. -/
theorem integrableOn_and_integral_cpow_mul_regularizedGaussHypergeometric_neg
    {a b c s : ℂ} (hs : 0 < s.re) (has : 0 < (a - s).re) (hbs : 0 < (b - s).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) =
      Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c - s)) := by
  sorry

end DLMF.Hypergeometric
