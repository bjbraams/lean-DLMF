/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# The real digamma function

The real digamma function `ψ(x) = Γ'(x)/Γ(x)` (DLMF 5.2.2) is TauCeti's
`Real.digamma = logDeriv Real.Gamma`, totalized to `0` at the poles `0, -1, -2, …`. TauCeti
supplies the bridge `Complex.digamma_ofReal`, the derivative of `log ∘ Gamma`, the value
`ψ(1) = -γ` (DLMF 5.4.12) and the recurrence `ψ(x + 1) = ψ(x) + 1/x` (DLMF 5.5.2) with its
iterates. This file adds the remaining basic identities on the positive real axis.

## Main results

Unless stated otherwise, names are in the namespace `DLMF.Gamma.Real`.

* `ne_neg_natCast_of_pos`: positive reals are regular points of `Γ` and `ψ`.
* `digamma_eq_deriv_div`: `ψ(x) = Γ'(x)/Γ(x)` at every real `x`.
* `digamma_nat_add_one`: `ψ(n+1) = -γ + H_n` (DLMF 5.4.14).
* `digamma_one_sub`: the reflection formula `ψ(1-x) - ψ(x) = π cot(π x)` on `(0, 1)`.
* `DLMF.Gamma.differentiableAt_digamma`: the complex digamma function is differentiable away
  from the poles `0, -1, -2, …`.

## Implementation notes

The series `ψ(x) = -γ + ∑ (1/(k+1) - 1/(x+k))` and the trigamma function are in
`DLMF.Gamma.Digamma`.
-/

public section

open Filter Finset Set

open scoped Topology Real

noncomputable section

namespace DLMF.Gamma.Real

open _root_.Real

/-- The real digamma function; use TauCeti's `Real.digamma`. -/
@[deprecated _root_.Real.digamma (since := "2026-12-12")]
protected noncomputable alias digamma := _root_.Real.digamma

/-- A positive real is not a pole `0, -1, -2, …` of `Γ`; this is the regularity hypothesis of
TauCeti's digamma lemmas. -/
theorem ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) :=
  ((neg_nonpos.mpr m.cast_nonneg).trans_lt hx).ne'

/-- The real digamma function is `ψ(x) = Γ'(x)/Γ(x)` at every real `x`; at the poles both sides
are `0`. -/
theorem digamma_eq_deriv_div (x : ℝ) : digamma x = deriv Gamma x / Gamma x := by
  rw [digamma_def, logDeriv_apply]

/-- DLMF 5.4.14: `ψ(n+1) = -γ + H_n`. -/
@[dlmf 5.4.E14]
theorem digamma_nat_add_one (n : ℕ) :
    digamma (n + 1) = -eulerMascheroniConstant + (harmonic n : ℝ) := by
  have := digamma_apply_add_nat (ne_neg_natCast_of_pos one_pos) n
  simpa [digamma_one, harmonic, add_comm, add_left_comm] using this

/-- Reflection formula for the digamma function, AAR (1.2.18). -/
theorem digamma_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    digamma (1 - x) - digamma x = π * cot (π * x) := by
  have hint : ∀ n : ℤ, (x : ℂ) ≠ n := fun n h => by
    have hxn : x = n := by exact_mod_cast h
    have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  have h := Complex.digamma_one_sub hint
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.digamma_ofReal, ← Complex.digamma_ofReal]
  push_cast
  rw [h]
  ring

end DLMF.Gamma.Real

namespace DLMF.Gamma

open Complex

/-- The non-poles of `Γ` form an open set. -/
theorem isOpen_setOf_Gamma_ne_zero : IsOpen {z : ℂ | Gamma z ≠ 0} := by
  have : {z : ℂ | Gamma z ≠ 0} = (fun z : ℂ => (Gamma z)⁻¹) ⁻¹' {0}ᶜ := by
    ext z; simp
  rw [this]
  exact isOpen_compl_singleton.preimage Complex.differentiable_one_div_Gamma.continuous

/-- `Γ(z) ≠ 0` if and only if `z` is not a nonpositive integer. -/
theorem Gamma_ne_zero_iff {z : ℂ} : Gamma z ≠ 0 ↔ ∀ m : ℕ, z ≠ -(m : ℂ) := by
  rw [Ne, Gamma_eq_zero_iff]
  push Not
  rfl

/-- `ψ` is differentiable away from the poles. -/
theorem differentiableAt_digamma {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    DifferentiableAt ℂ digamma x := by
  have hU : {z : ℂ | Gamma z ≠ 0} ∈ 𝓝 x :=
    isOpen_setOf_Gamma_ne_zero.mem_nhds (Gamma_ne_zero_iff.mpr hx)
  have hdiff : DifferentiableOn ℂ Gamma {z : ℂ | Gamma z ≠ 0} := fun z hz =>
    (differentiableAt_Gamma z (Gamma_ne_zero_iff.mp hz)).differentiableWithinAt
  have han : AnalyticAt ℂ Gamma x :=
    hdiff.analyticAt hU
  have hd : DifferentiableAt ℂ (deriv Gamma) x := han.deriv.differentiableAt
  have : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact hd.div (differentiableAt_Gamma x hx) (Gamma_ne_zero hx)

end DLMF.Gamma
