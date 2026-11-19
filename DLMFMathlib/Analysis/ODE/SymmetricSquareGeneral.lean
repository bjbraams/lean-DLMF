/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The symmetric-square equation with a first-derivative coefficient

Olver, *Asymptotics and Special Functions*, Chapter 5, Exercise 11.1,
p. 169, synopsis O-5.17. A product of two solutions of
`y''+p*y'+q*y=0` satisfies the displayed third-order equation.
The elementary cyclic Wronskian identity is the algebraic basis for Chapter 13,
§11, (11.13), synopsis O-13.09.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ODE

/-- The product equation for a general second-order scalar differential equation,
including its first-derivative term. Olver, Chapter 5, Exercise 11.1,
p. 169, synopsis O-5.17. -/
theorem product_symmetricSquare_equation {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {U : Set 𝕜} (hU : IsOpen U) {p q f g : 𝕜 → 𝕜}
    (hp : DifferentiableOn 𝕜 p U) (hq : DifferentiableOn 𝕜 q U)
    (hf : ContDiffOn 𝕜 3 f U) (hg : ContDiffOn 𝕜 3 g U)
    (hfeq : ∀ z ∈ U, iteratedDeriv 2 f z + p z * deriv f z + q z * f z = 0)
    (hgeq : ∀ z ∈ U, iteratedDeriv 2 g z + p z * deriv g z + q z * g z = 0)
    {z : 𝕜} (hz : z ∈ U) :
    iteratedDeriv 3 (fun w => f w * g w) z +
      3 * p z * iteratedDeriv 2 (fun w => f w * g w) z +
      (2 * p z ^ 2 + deriv p z + 4 * q z) * deriv (fun w => f w * g w) z +
      (4 * p z * q z + 2 * deriv q z) * (f z * g z) = 0 := by
  have hfa : ContDiffAt 𝕜 3 f z := hf.contDiffAt (hU.mem_nhds hz)
  have hga : ContDiffAt 𝕜 3 g z := hg.contDiffAt (hU.mem_nhds hz)
  have hfd : DifferentiableAt 𝕜 f z := hfa.differentiableAt (by norm_num)
  have hgd : DifferentiableAt 𝕜 g z := hga.differentiableAt (by norm_num)
  have hthird (v : 𝕜 → 𝕜) (hv : ContDiffOn 𝕜 3 v U)
      (hveq : ∀ x ∈ U, iteratedDeriv 2 v x + p x * deriv v x + q x * v x = 0) :
      deriv (deriv (deriv v)) z =
        -(deriv p z * deriv v z + p z * deriv (deriv v) z) -
          (deriv q z * v z + q z * deriv v z) := by
    have hva := hv.contDiffAt (hU.mem_nhds hz)
    have hvd : DifferentiableAt 𝕜 v z := hva.differentiableAt (by norm_num)
    have hvdd : DifferentiableAt 𝕜 (deriv v) z :=
      (hva.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have he : deriv (deriv v) =ᶠ[𝓝 z] fun x => -p x * deriv v x - q x * v x := by
      filter_upwards [hU.mem_nhds hz] with x hx
      have ht := hveq x hx
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at ht
      linear_combination ht
    rw [he.deriv_eq]
    exact (((hp.differentiableAt (hU.mem_nhds hz)).hasDerivAt.neg.mul
      hvdd.hasDerivAt).sub ((hq.differentiableAt (hU.mem_nhds hz)).hasDerivAt.mul
        hvd.hasDerivAt)).deriv.trans (by simp only [Pi.neg_apply]; ring)
  have h2f := hfeq z hz
  have h2g := hgeq z hz
  have h3f := hthird f hf hfeq
  have h3g := hthird g hg hgeq
  have hp3 := iteratedDeriv_fun_mul (n := 3) hfa hga
  have hp2 := iteratedDeriv_fun_mul (n := 2) (hfa.of_le (by norm_num))
    (hga.of_le (by norm_num))
  have hp1 := (hfd.hasDerivAt.mul hgd.hasDerivAt).deriv
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hp3 hp2 h2f h2g
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  simp only [Pi.mul_def] at hp1
  rw [hp3, hp2, hp1, h3f, h3g]
  linear_combination
    (2 * p z * g z + 3 * deriv g z) * h2f +
      (2 * p z * f z + 3 * deriv f z) * h2g

/-- The three Wronskian cofactors give an exact pointwise linear relation for any three
functions. For solutions of one second-order ODE, Abel normalization makes these
cofactors constant connection coefficients. Olver, Chapter 13, (11.13), synopsis O-13.09. -/
theorem wronskian_cyclic_sum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing E] [NormedSpace 𝕜 E] (f g h : 𝕜 → E) (z : 𝕜) :
    wronskian g h z * f z + wronskian h f z * g z + wronskian f g z * h z = 0 := by
  simp only [wronskian]
  ring

end ODE
