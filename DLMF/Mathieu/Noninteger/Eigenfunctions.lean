/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Noninteger.EigenfunctionData

import all DLMF.Mathieu.Noninteger.OrderDiscontinuity
import all DLMF.Mathieu.Noninteger.RootCounting

/-!
# Characteristic roots and discontinuity in Mathieu order (DLMF §28.12(i))

The characteristic equation gives the values labelled by a Floquet exponent. For real nonzero
`q`, the continuation labelling jumps at nonzero integer orders because orders reflected across
an integer give distinct values with the same discriminant.
-/

public noncomputable section

open scoped Real Topology

namespace DLMF.Mathieu

/-- **The roots of 28.2.16** (DLMF §28.12(i)): for `ν ∉ ℤ`, if `q` is normal along the segment
with respect to every `ν + 2n`, the roots `a` of `cos(πν) = w_I(π; a, q)` are exactly the
values `λ_{ν+2n}(q)`, `n ∈ ℤ`. -/
@[dlmf 28.12.i]
theorem isMathieuCharExp_iff_exists_mathieuLambda {ν q a : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q) :
    IsMathieuCharExp a q ν ↔ ∃ n : ℤ, a = mathieuLambda (ν + 2 * n) q := by
  constructor
  · exact exists_mathieuLambda_index hν hq
  · rintro ⟨n, rfl⟩
    exact (isMathieuCharExp_add_two_mul_iff ν q _ n).mp
      (isMathieuCharExp_mathieuLambda (intCast_ne_add_two_mul_of_not_int hν n) (hq n))

/-- **Discontinuity in `ν`** (DLMF §28.12(i)): for fixed real `q ≠ 0`, `λ_ν(q)` is
discontinuous (as a function of real `ν`) at `ν = ±1, ±2, …`. -/
@[dlmf 28.12.i]
theorem not_continuousAt_mathieuLambda {q : ℝ} (hq : q ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ¬ ContinuousAt (fun ν : ℝ => mathieuLambda ν q) n :=
  mathieuLambda_discontinuous_integer hq hn

end DLMF.Mathieu
