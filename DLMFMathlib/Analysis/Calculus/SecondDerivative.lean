/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Second derivatives of scalar-rescaled compositions

The product and composition rules combine into the three coefficients of
`A(x) • W(z(x))`. The scalar-rescaled second derivative is valid over every
nontrivially normed field, with values in an arbitrary normed vector space.
The proof uses Mathlib's second-order Faà di Bruno and Leibniz formulas.
A real-power corollary displays the second derivative relative to the original
power; integer shifts of the exponent preserve both signs of nonzero real data.
The weighted derivative with a square-root prefactor has an explicit second-order
formula in any real normed space. Two prescribed derivative fields with continuous second
derivative also give `C²`
regularity on any open subset of a nontrivially normed field. A punctured derivative
limit gives differentiability at the missing real point, by Mathlib’s two one-sided
derivative-extension lemmas, without any target completeness assumption.
-/

public section
open Set

/-- The second derivative of a scalar-rescaled composition of twice continuously
differentiable functions, with a vector-valued outer function. -/
theorem deriv_deriv_smul_scomp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A z : 𝕜 → 𝕜} {W : 𝕜 → F} {x : 𝕜}
    (hA : ContDiffAt 𝕜 2 A x) (hz : ContDiffAt 𝕜 2 z x)
    (hW : ContDiffAt 𝕜 2 W (z x)) :
    deriv (deriv (fun t => A t • W (z t))) x =
      (A x * deriv z x ^ 2) • deriv (deriv W) (z x) +
        (2 * deriv A x * deriv z x + A x * deriv (deriv z) x) • deriv W (z x) +
        deriv (deriv A) x • W (z x) := by
  have hm := iteratedDerivWithin_smul (𝔸 := 𝕜) (F := F) (n := 2) (s := univ)
    (mem_univ x) uniqueDiffOn_univ hA.contDiffWithinAt (hW.comp x hz).contDiffWithinAt
  have hd := ((hW.differentiableAt (by norm_num)).hasDerivAt.scomp x
    (hz.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hc := iteratedDeriv_scomp_two hW hz
  simp only [iteratedDerivWithin_univ] at hm hc
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_succ,
    iteratedDeriv_one] at hm
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hc
  rw [hc, hd] at hm
  simpa only [Pi.smul_def', Function.comp_def] using hm.trans (by module)

open scoped Real
namespace Real

open Filter
open scoped Topology

/-- Differentiating a weighted derivative with a square-root prefactor. The weight
`B / D` cancels the terms involving both `D'` and the derivative of `f`. -/
theorem deriv_div_smul_deriv_sqrt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B D D' : ℝ → ℝ} {f : ℝ → F}
    {x b' d'' : ℝ} (hpos : 0 < D x)
    (hB : HasDerivAt B b' x) (hD : ∀ᶠ t in 𝓝 x, HasDerivAt D (D' t) t)
    (hD' : HasDerivAt D' d'' x) (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun t => (B t / D t) • deriv (fun t => Real.sqrt (D t) • f t) t) x =
      (B x / Real.sqrt (D x)) • deriv (deriv f) x +
        (b' / Real.sqrt (D x)) • deriv f x +
        ((b' * D' x + B x * d'') / (2 * Real.sqrt (D x) ^ 3) -
          3 * B x * D' x ^ 2 / (4 * Real.sqrt (D x) ^ 5)) • f x := by
  let r := fun t => Real.sqrt (D t)
  have hrpos : 0 < r x := Real.sqrt_pos.2 hpos
  have hr : HasDerivAt r (D' x / (2 * r x)) x := by
    simpa [r, Function.comp_def, div_eq_inv_mul, one_div] using
      (Real.hasDerivAt_sqrt hpos.ne').comp x hD.self_of_nhds
  have hright : (fun t => (B t / D t) • deriv (fun t => r t • f t) t) =ᶠ[𝓝 x]
        fun t => (B t / r t) • deriv f t + (B t * D' t / (2 * r t ^ 3)) • f t := by
    filter_upwards [hD, hD.self_of_nhds.continuousAt.tendsto.eventually_const_lt hpos,
      hf.eventually (by norm_num)] with t ht hp hft
    have hp' : 0 < r t := Real.sqrt_pos.2 hp
    have hr' : HasDerivAt r (D' t / (2 * r t)) t := by
      simpa [r, Function.comp_def, div_eq_inv_mul, one_div] using
        (Real.hasDerivAt_sqrt hp.ne').comp t ht
    have hu : HasDerivAt (fun t => r t • f t) _ t :=
      hr'.smul (hft.differentiableAt (by norm_num)).hasDerivAt
    rw [hu.deriv, ← show r t ^ 2 = D t from Real.sq_sqrt hp.le]
    match_scalars <;> field_simp [hp'.ne']
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have ha := hB.div hr hrpos.ne'
  have hc := (hB.mul hD').div ((hr.pow 3).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hrpos.ne'))
  have hadd : HasDerivAt (fun t => (B t / r t) • deriv f t +
      (B t * D' t / (2 * r t ^ 3)) • f t) _ x :=
    HasDerivAt.add (ha.smul hdf)
      (hc.smul (hf.differentiableAt (by norm_num)).hasDerivAt)
  rw [hright.deriv_eq, hadd.deriv]
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  change _ = (B x / r x) • deriv (deriv f) x + (b' / r x) • deriv f x +
    ((b' * D' x + B x * d'') / (2 * r x ^ 3) - 3 * B x * D' x ^ 2 / (4 * r x ^ 5)) • f x
  match_scalars <;> field_simp [hrpos.ne']
  all_goals ring

/-- The second derivative of a real power of nonzero twice differentiable data. -/
theorem deriv_deriv_rpow_const_comp {S : ℝ → ℝ} {x p : ℝ} (hS : ContDiffAt ℝ 2 S x) (hx : S x ≠ 0) :
    deriv (deriv (fun t => S t ^ p)) x =
      (p * (p - 1) * deriv S x ^ 2 / S x ^ 2 + p * deriv (deriv S) x / S x) * S x ^ p := by
  have hpow2 : deriv (deriv (fun t : ℝ => t ^ p)) (S x) =
      p * (p - 1) * S x ^ (p - 2) := by
    rw [deriv_rpow_const', deriv_const_mul_field, deriv_rpow_const]
    have he : p - 1 - 1 = p - 2 := by ring
    rw [he]
    ring
  have hc := iteratedDeriv_comp_two (contDiffAt_rpow_const_of_ne (p := p) hx) hS
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hc
  have hpow_sub_two : S x ^ (p - 2) = S x ^ p / S x ^ 2 := by
    simpa only [Nat.cast_ofNat] using rpow_sub_natCast hx p 2
  rw [hc, hpow2, deriv_rpow_const, hpow_sub_two, rpow_sub_one hx]
  field_simp

end Real

open scoped ContDiff

/-- Two successive derivative fields with continuous second derivative give `C²` regularity
on an open set. The scalar field and target normed space need not be complete. -/
theorem contDiffOn_two_of_hasDerivAt_of_hasDerivAt
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D : Set 𝕜} (hD : IsOpen D) {f g h : 𝕜 → F}
    (hf : ∀ x ∈ D, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ D, HasDerivAt g (h x) x) (hh : ContinuousOn h D) :
    ContDiffOn 𝕜 2 f D := by
  have hfd : DifferentiableOn 𝕜 f D := fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn 𝕜 g D := fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have hfg : EqOn (deriv f) g D := fun x hx => (hf x hx).deriv
  have hgh : EqOn (deriv g) h D := fun x hx => (hg x hx).deriv
  have hgc : ContDiffOn 𝕜 1 g D := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hD]
    exact ⟨hgd, by simp, contDiffOn_zero.mpr ((continuousOn_congr hgh).mpr hh)⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hD]
  exact ⟨hfd, by simp, (contDiffOn_congr hfg).mpr hgc⟩

open Filter
open scoped Topology

/-- A continuous function whose derivative has a punctured limit is differentiable at
that point, provided it is differentiable on a punctured neighborhood. -/
theorem hasDerivAt_of_continuousAt_of_tendsto_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a : ℝ} {v : F}
    (hc : ContinuousAt f a)
    (hd : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ f x)
    (hl : Tendsto (deriv f) (𝓝[≠] a) (𝓝 v)) : HasDerivAt f v a := by
  let S := {x | DifferentiableAt ℝ f x}
  have hD : DifferentiableOn ℝ f S := fun _ hx => hx.differentiableWithinAt
  have hr : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ fun x hx => hx.ne'
  have hleft : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_mono _ fun x hx => hx.ne
  have hR := hasDerivWithinAt_Ici_of_tendsto_deriv hD hc.continuousWithinAt
    (show S ∈ 𝓝[>] a from hr hd) (hl.mono_left hr)
  have hL := hasDerivWithinAt_Iic_of_tendsto_deriv hD hc.continuousWithinAt
    (show S ∈ 𝓝[<] a from hleft hd) (hl.mono_left hleft)
  simpa only [Ici_union_Iic, hasDerivWithinAt_univ] using hR.union hL
