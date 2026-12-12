/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Derivatives of linear combinations and of `k / (z - c)`

## Main results

* `deriv_const_mul_add_const_mul`, `deriv_const_mul_sub_const_mul`: the derivative of
  `c f + d g` and of `c f - d g`.
* `hasDerivAt_const_div_sub`: the derivative of `k / (z - c)` is `-k / (z - c)²`.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The derivative of a linear combination `c f + d g` of differentiable functions. -/
theorem deriv_const_mul_add_const_mul {f g : 𝕜 → 𝕜} {z : 𝕜} (hf : DifferentiableAt 𝕜 f z)
    (hg : DifferentiableAt 𝕜 g z) (c d : 𝕜) :
    deriv (fun x => c * f x + d * g x) z = c * deriv f z + d * deriv g z :=
  ((hf.hasDerivAt.const_mul c).add (hg.hasDerivAt.const_mul d)).deriv

/-- The derivative of a linear combination `c f - d g` of differentiable functions. -/
theorem deriv_const_mul_sub_const_mul {f g : 𝕜 → 𝕜} {z : 𝕜} (hf : DifferentiableAt 𝕜 f z)
    (hg : DifferentiableAt 𝕜 g z) (c d : 𝕜) :
    deriv (fun x => c * f x - d * g x) z = c * deriv f z - d * deriv g z :=
  ((hf.hasDerivAt.const_mul c).sub (hg.hasDerivAt.const_mul d)).deriv

/-- The derivative of `z ↦ k / (z - c)` at a point `z ≠ c` is `-k / (z - c)²`. -/
theorem hasDerivAt_const_div_sub (k c z : 𝕜) (h : z - c ≠ 0) :
    HasDerivAt (fun z => k / (z - c)) (-k / (z - c) ^ 2) z := by
  convert (((hasDerivAt_id z).sub_const c).inv h).const_mul k using 1
  · ext; simp [div_eq_mul_inv]
  · simp; ring
