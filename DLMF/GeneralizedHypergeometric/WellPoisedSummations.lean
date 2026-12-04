/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.WellPoisedFiniteSummations
public import DLMF.GeneralizedHypergeometric.UnitArgumentDougallLimit

/-!
# Canceled very-well-poised summations

Andrews, Askey and Roy, *Special Functions*, §§3.4–3.5, pp. 143–150.
The apparent factor `(a/2+1)_k/(a/2)_k` is canceled against `(a)_k`
before evaluation. Conditional minus-one sums use ordered partial sums.

## Main results

* `coefficient_def`: The defining canceled coefficient formula
* `bailey_terminating_fiveFFour`: Bailey's terminating well-poised five-to-four transformation
* `sum_veryWellPoised_fiveFFour`: The terminating very-well-poised five-over-four summation with
  canceled parameters
* `sum_veryWellPoised_dougall`: Dougall's balanced terminating seven-over-six sum in the canceled
  convention
* `hasSum_veryWellPoised_dougall`: Dougall's nonterminating five-over-four sum, after cancellation
  of the artificial `a/2` singularity
* `tendsto_sum_veryWellPoised_minus_one`: The very-well-poised minus-one summation in its ordinary
  convergence half-space
* `tendsto_sum_veryWellPoised_minus_one_threeFTwo`: Whipple's minus-one transformation into a
  convergent three-over-two unit sum
* `sum_veryWellPoised_whipple`: Whipple's terminating `7F6` transformation with the central `a/2`
  factor canceled
-/

public noncomputable section

open Finset Filter Complex

namespace DLMF.Hypergeometric

/-- The very-well-poised minus-one summation in its ordinary convergence half-space.
Andrews–Askey–Roy, *Special Functions*, Corollary 3.5.3, p. 149. Conditional convergence is an
ordered limit. -/
theorem tendsto_sum_veryWellPoised_minus_one (a c d : ℂ)
    (hregular : LowerParametersRegular {1 + a - c, 1 + a - d})
    (hconv : -1 < (1 + a - 2 * c - 2 * d).re) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      VeryWellPoised.coefficient a {c, d} k * (-1 : ℂ) ^ k)
      atTop (nhds (Gamma (1 + a - c) * Gamma (1 + a - d) /
        (Gamma (1 + a) * Gamma (1 + a - c - d)))) := by
  sorry

/-- Whipple's minus-one transformation into a convergent three-over-two unit sum.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.4.6, p. 146. -/
theorem tendsto_sum_veryWellPoised_minus_one_threeFTwo (a b c d e : ℂ)
    (hregular : LowerParametersRegular {1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e})
    (hleft : -1 < (3 + 3 * a - 2 * (b + c + d + e)).re)
    (hright : 0 < (1 + a - d - e).re) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      VeryWellPoised.coefficient a {b, c, d, e} k * (-1 : ℂ) ^ k)
      atTop (nhds (Gamma (1 + a - d) * Gamma (1 + a - e) /
        (Gamma (1 + a) * Gamma (1 + a - d - e)) *
          generalizedHypergeometric {1 + a - b - c, d, e} {1 + a - b, 1 + a - c} 1)) := by
  sorry


end DLMF.Hypergeometric
