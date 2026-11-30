/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# First and second derivatives through the squared cosine

For a twice continuously differentiable complex function on an open set, the map
`t ↦ C u(cos² t)` has the chain-rule derivatives at every point mapped into that set.
The proof uses Mathlib's `HasDerivAt.comp`, `Complex.hasDerivAt_cos` and
`Complex.hasDerivAt_sin`.

## Main results

* `Complex.deriv_const_mul_comp_cos_sq_and_deriv_deriv`: the paired derivative formulas.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-- Chain rule for `t ↦ C · u(cos² t)`: first and second derivatives. -/
theorem deriv_const_mul_comp_cos_sq_and_deriv_deriv {u : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℂ 2 u U)
    (C : ℂ) {t : ℂ} (ht : Complex.cos t ^ 2 ∈ U) :
    deriv (fun t' => C * u (Complex.cos t' ^ 2)) t =
        C * (deriv u (Complex.cos t ^ 2) * (-2 * Complex.cos t * Complex.sin t)) ∧
      deriv (deriv fun t' => C * u (Complex.cos t' ^ 2)) t =
        C * (deriv (deriv u) (Complex.cos t ^ 2) * (-2 * Complex.cos t * Complex.sin t) ^ 2 +
          deriv u (Complex.cos t ^ 2) * (2 * Complex.sin t ^ 2 - 2 * Complex.cos t ^ 2)) := by
  have hd : DifferentiableOn ℂ u U := hu.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℂ (deriv u) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).1 hu).2.2.differentiableOn (by norm_num)
  have hh : ∀ s, HasDerivAt (fun t' => Complex.cos t' ^ 2)
      (-2 * Complex.cos s * Complex.sin s) s := fun s => by
    convert (Complex.hasDerivAt_cos s).pow 2 using 1
    simp
  have hW : IsOpen {s : ℂ | Complex.cos s ^ 2 ∈ U} := hU.preimage (by fun_prop)
  have hD : ∀ s ∈ {s : ℂ | Complex.cos s ^ 2 ∈ U}, HasDerivAt (fun t' => C * u (Complex.cos t' ^ 2))
      (C * (deriv u (Complex.cos s ^ 2) * (-2 * Complex.cos s * Complex.sin s))) s :=
    fun s hs => ((hd.differentiableAt (hU.mem_nhds hs)).hasDerivAt.comp s (hh s)).const_mul C
  refine ⟨(hD t ht).deriv, ?_⟩
  have ev : deriv (fun t' => C * u (Complex.cos t' ^ 2)) =ᶠ[𝓝 t]
      fun s => C * (deriv u (Complex.cos s ^ 2) * (-2 * Complex.cos s * Complex.sin s)) :=
    eventually_of_mem (hW.mem_nhds ht) fun s hs => (hD s hs).deriv
  rw [ev.deriv_eq]
  have hc := ((Complex.hasDerivAt_cos t).const_mul (-2)).mul (Complex.hasDerivAt_sin t)
  have := (((hd2.differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp t (hh t)).mul hc).const_mul C
  refine this.deriv.trans ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  ring


end Complex
