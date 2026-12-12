/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Real polynomials evaluated at real points of `ℂ`

The complexification of a real polynomial takes real values at real points.

## Main results

* `Polynomial.eval_ofReal_map_algebraMap`: `(P.map ℝ→ℂ).eval x = P.eval x` for real `x`.
* `Polynomial.eval_ofReal_map_ofRealHom`: the same statement with `Complex.ofRealHom`.
-/

public section

namespace Polynomial

/-- Evaluating the complexification of a real polynomial at a real point gives the real
value: `(P.map ℝ→ℂ).eval x = P.eval x`. -/
theorem eval_ofReal_map_algebraMap (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- Evaluating the complexification of a real polynomial (through `Complex.ofRealHom`) at a real
point gives the real value. -/
theorem eval_ofReal_map_ofRealHom (P : ℝ[X]) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) :=
  eval_ofReal_map_algebraMap P x

end Polynomial
