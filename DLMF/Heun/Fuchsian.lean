/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
public import DLMF.Heun.Fuchsian.Polynomials
public import DLMF.Heun.Fuchsian.Completeness
public import DLMF.Heun.Fuchsian.VanVleckBound
import DLMF.Heun.Basic.Equation
import DLMFMathlib.Analysis.Complex.CpowLogDeriv
import DLMFMathlib.Analysis.Calculus.Deriv.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The general Fuchsian equation and Stieltjes polynomials (DLMF §§31.14–31.15)

## Main results

* `fuchsian_exponents_finite`, `fuchsian_exponents_infinity`, `fuchsian_indicial_infinity`:
  the exponents `{0, 1-γ_j}` at `a_j` and `{α, β}` at `∞` of the general Fuchsian equation
  31.14.1 (`IsFuchsianSolutionOn`), with 31.14.2.
* `isHeunSolutionOn_iff_isFuchsianSolutionOn`: Heun's equation is the case `N = 3`.
* `fuchsian_normalForm`, `fuchsianNormalQ_sum`, `fuchsianNormalQ_sum_eq_zero`: the normal form
  31.14.3–31.14.5 and `∑ q̃_j = 0`.
* `vanVleck_card_le`: the bound on the number of Van Vleck polynomials (§31.15(i)).
* `stieltjes_zeros_equilibrium`, `vanVleck_zeros`, `stieltjes_zeros_critical`: the equilibrium
  equations 31.15.2–31.15.3 and the critical points of `G` (31.15.4).
* `existsUnique_stieltjesOfIndex`, `stieltjes_card`: existence and uniqueness of `S_𝐦` under
  31.15.5–31.15.6.
* `stieltjes_accessory`: the accessory parameters, DLMF 31.15.7.
* `stieltjesProduct_orthogonal`, `stieltjesProduct_norm_pos`, `stieltjesProduct_complete`:
  orthogonality and completeness in `L²_ρ(Q)` of the products 31.15.8–31.15.12.

## Implementation notes

`fuchsianNormalQ_sum` holds without the condition `∑ q_j = 0` (stronger than DLMF). The real
configuration of §31.15(ii)–(iii) uses `N + 1` singular points `a_0 < ⋯ < a_N` (DLMF's `N`), so
the box `Q` has `N` factors and DLMF's count `(n+N-2 choose N-2)` becomes `(n+N-1 choose N-1)`.

The parameter count `3N - 3` (§31.14(i)) is a remark and Kovacic's algorithm (§31.14(ii)) is an
algorithm; neither is formalized. The electrostatic interpretation (§31.15(ii)) is the reading of
31.15.2 and is covered by it.
-/

public section

open Complex Filter Set Polynomial
open scoped Topology

noncomputable section

namespace DLMF.Heun

/-! ### The general Fuchsian equation (§31.14) -/

/-- Helper for DLMF 31.14.2: `(z - c)⁻¹ → 0` as `z → ∞` (in `ℂ`, any `c`). -/
private lemma tendsto_sub_inv_cobounded (c : ℂ) :
    Tendsto (fun z : ℂ => (z - c)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  have : Tendsto (fun z : ℂ => z - c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    simp [sub_eq_add_neg]
  exact tendsto_inv₀_cobounded.comp this

/-- Helper for DLMF 31.14.2: eventually `z - c ≠ 0` as `z → ∞` (in `ℂ`, any `c`). -/
private lemma eventually_sub_ne_zero_cobounded (c : ℂ) :
    ∀ᶠ z in Bornology.cobounded ℂ, z - c ≠ 0 := by
  filter_upwards [eventually_cobounded_le_norm (‖c‖ + 1)] with z hz h
  rw [sub_eq_zero] at h; subst h; linarith

/-- DLMF 31.14.1–31.14.2: at a finite singularity `a_j` (the `a_k` distinct) the indicial data
are `lim (z - a_j)p(z) = γ_j` and `lim (z - a_j)² r(z) = 0`, so the exponents are
`{0, 1 - γ_j}`. -/
@[dlmf 31.14.E1]
theorem fuchsian_exponents_finite {N : ℕ} {a : Fin N → ℂ} (ha : Function.Injective a)
    (γ q : Fin N → ℂ) (j : Fin N) :
    Tendsto (fun z => (z - a j) * fuchsianCoeffP a γ z) (𝓝[≠] a j) (𝓝 (γ j)) ∧
    Tendsto (fun z => (z - a j) ^ 2 * fuchsianCoeffR a q z) (𝓝[≠] a j) (𝓝 0) := by
  have hne : ∀ᶠ z in 𝓝[≠] a j, z - a j ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr hz
  have hc : ∀ k, k ≠ j → ContinuousAt (fun z => (z - a k)⁻¹) (a j) := by
    intro k hk
    exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (ha.ne hk.symm))
  constructor
  · have key : ∀ z, z - a j ≠ 0 → (z - a j) * fuchsianCoeffP a γ z =
        γ j + ∑ k ∈ Finset.univ.erase j, γ k * ((z - a j) * (z - a k)⁻¹) := by
      intro z hz
      simp only [fuchsianCoeffP, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_eq_mul_inv]; ring
    have hT : Tendsto (fun z => γ j + ∑ k ∈ Finset.univ.erase j,
        γ k * ((z - a j) * (z - a k)⁻¹)) (𝓝[≠] a j) (𝓝 (γ j + ∑ k ∈ Finset.univ.erase j,
        γ k * ((a j - a j) * (a j - a k)⁻¹))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k hk => ?_)
      exact (((continuousAt_id.sub continuousAt_const).mul
        (hc k (Finset.ne_of_mem_erase hk))).const_mul (γ k)).tendsto
    simp only [sub_self, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at hT
    exact hT.congr' (by filter_upwards [hne] with z hz using (key z hz).symm)
  · have key : ∀ z, z - a j ≠ 0 → (z - a j) ^ 2 * fuchsianCoeffR a q z =
        (z - a j) * q j + ∑ k ∈ Finset.univ.erase j, q k * ((z - a j) ^ 2 * (z - a k)⁻¹) := by
      intro z hz
      simp only [fuchsianCoeffR, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_eq_mul_inv]; ring
    have hT : Tendsto (fun z => (z - a j) * q j + ∑ k ∈ Finset.univ.erase j,
        q k * ((z - a j) ^ 2 * (z - a k)⁻¹)) (𝓝[≠] a j) (𝓝 ((a j - a j) * q j +
        ∑ k ∈ Finset.univ.erase j, q k * ((a j - a j) ^ 2 * (a j - a k)⁻¹))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      refine (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).tendsto).add
        (tendsto_finsetSum _ fun k hk => ?_)
      exact ((((continuousAt_id.sub continuousAt_const).pow 2).mul
        (hc k (Finset.ne_of_mem_erase hk))).const_mul (q k)).tendsto
    simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero] at hT
    exact hT.congr' (by filter_upwards [hne] with z hz using (key z hz).symm)

/-- DLMF 31.14.2: for `∑ q_j = 0` the indicial data at `∞` are `lim z p(z) = ∑ γ_j` and
`lim z² r(z) = ∑ a_j q_j`, so the exponents `{α, β}` at `∞` (solutions `~ z^{-α}, z^{-β}`)
satisfy `α + β + 1 = ∑ γ_j`, `αβ = ∑ a_j q_j`. -/
@[dlmf 31.14.E2, dlmf 31.14.E1]
theorem fuchsian_exponents_infinity {N : ℕ} (a γ q : Fin N → ℂ) (hq : ∑ j, q j = 0) :
    Tendsto (fun z => z * fuchsianCoeffP a γ z) (Bornology.cobounded ℂ) (𝓝 (∑ j, γ j)) ∧
    Tendsto (fun z => z ^ 2 * fuchsianCoeffR a q z) (Bornology.cobounded ℂ)
      (𝓝 (∑ j, a j * q j)) := by
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, ∀ j, z - a j ≠ 0 :=
    Filter.eventually_all.mpr fun j => eventually_sub_ne_zero_cobounded (a j)
  constructor
  · have : Tendsto (fun z => ∑ j, γ j * (1 + a j * (z - a j)⁻¹)) (Bornology.cobounded ℂ)
        (𝓝 (∑ j, γ j)) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
        ((tendsto_sub_inv_cobounded (a j)).const_mul (a j)).const_add 1 |>.const_mul (γ j)
      simpa using this
    refine this.congr' ?_
    filter_upwards [hev] with z hz
    simp only [fuchsianCoeffP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hz j]
    ring
  · have : Tendsto (fun z => ∑ j, (a j * q j + q j * a j ^ 2 * (z - a j)⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (∑ j, a j * q j)) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
        ((tendsto_sub_inv_cobounded (a j)).const_mul (q j * a j ^ 2)).const_add (a j * q j)
      simpa using this
    refine this.congr' ?_
    filter_upwards [hev] with z hz
    have h0 : z ^ 2 * fuchsianCoeffR a q z =
        z * ∑ j, q j + ∑ j, (a j * q j + q j * a j ^ 2 * (z - a j)⁻¹) := by
      simp only [fuchsianCoeffR, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hz j]
      ring
    rw [h0, hq]; ring

/-- DLMF 31.14.2: the indicial polynomial at `∞`, `ρ(ρ + 1) - (∑ γ_j)ρ + ∑ a_j q_j`, has the
roots `α, β` exactly when `α + β + 1 = ∑ γ_j` and `αβ = ∑ a_j q_j`. -/
@[dlmf 31.14.E2]
theorem fuchsian_indicial_infinity {N : ℕ} (a γ q : Fin N → ℂ) {α β : ℂ}
    (h₁ : α + β + 1 = ∑ j, γ j) (h₂ : α * β = ∑ j, a j * q j) (ρ : ℂ) :
    ρ * (ρ + 1) - (∑ j, γ j) * ρ + ∑ j, a j * q j = (ρ - α) * (ρ - β) := by
  rw [← h₁, ← h₂]; ring

/-- DLMF §31.14(i): Heun's equation is the case `N = 3` of 31.14.1, with
`(a_1, a_2, a_3) = (0, 1, a)`, `(γ_1, γ_2, γ_3) = (γ, δ, ε)` and accessory parameters
`q_1 = -q/a`, `q_2 = (αβ - q)/(1 - a)`, `q_3 = (αβa - q)/(a(a - 1))`; these satisfy
`∑ q_j = 0` and `∑ a_j q_j = αβ` (31.14.2). Off the singular points the two equations coincide. -/
@[dlmf 31.14.E1, dlmf 31.14.E2]
theorem isHeunSolutionOn_iff_isFuchsianSolutionOn {a q α β γ δ ε : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    {w : ℂ → ℂ} {s : Set ℂ} (hs : ∀ z ∈ s, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a) :
    let qs : Fin 3 → ℂ := ![-q / a, (α * β - q) / (1 - a), (α * β * a - q) / (a * (a - 1))]
    (∑ j, qs j = 0 ∧ ∑ j, (![0, 1, a] : Fin 3 → ℂ) j * qs j = α * β) ∧
    (IsHeunSolutionOn a q α β γ δ ε w s ↔ IsFuchsianSolutionOn ![0, 1, a] ![γ, δ, ε] qs w s) := by
  intro qs
  have ha1' : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have ha1'' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hP : ∀ z, fuchsianCoeffP ![0, 1, a] ![γ, δ, ε] z = heunCoeffP a γ δ ε z := by
    intro z
    simp [fuchsianCoeffP, heunCoeffP, Fin.sum_univ_three]
  have hR : ∀ z ∈ s, fuchsianCoeffR ![0, 1, a] qs z = heunCoeffR a q α β z := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := hs z hz
    have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h2' : z - a ≠ 0 := sub_ne_zero.mpr h2
    simp only [fuchsianCoeffR, heunCoeffR, Fin.sum_univ_three, qs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ⟨fun h => IsLinearODE2On.mk (h.differentiableAt) (fun z hz => ?_), fun h =>
      IsLinearODE2On.mk (h.differentiableAt) (fun z hz => ?_)⟩⟩
  · simp only [Fin.sum_univ_three, qs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · simp only [Fin.sum_univ_three, qs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · rw [hP, hR z hz]; exact h.hasDerivAt_deriv z hz
  · rw [← hP, ← hR z hz]; exact h.hasDerivAt_deriv z hz

/-- DLMF 31.14.4–31.14.5: `∑_j q̃_j = -∑_j q_j`; in particular `∑_j q̃_j = 0` when
`∑_j q_j = 0` (31.14.4). No distinctness of the `a_j` is needed. -/
@[dlmf 31.14.E4, dlmf 31.14.E5]
theorem fuchsianNormalQ_sum {N : ℕ} (a γ q : Fin N → ℂ) :
    ∑ j, fuchsianNormalQ a γ q j = -∑ j, q j := by
  have hS : ∑ j, ∑ k ∈ Finset.univ.erase j, γ j * γ k / (a j - a k) = 0 := by
    have h1 : ∀ j, ∑ k ∈ Finset.univ.erase j, γ j * γ k / (a j - a k) =
        ∑ k, γ j * γ k / (a j - a k) := by
      intro j
      rw [Finset.sum_erase _ (by simp)]
    simp_rw [h1]
    have h2 : ∑ j, ∑ k, γ j * γ k / (a j - a k) = -∑ j, ∑ k, γ j * γ k / (a j - a k) := by
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← neg_sub, div_neg]; ring
    linear_combination (1 / 2 : ℂ) * h2
  simp only [fuchsianNormalQ, Finset.sum_sub_distrib, ← Finset.mul_sum, hS]
  ring

/-- DLMF 31.14.4 (with 31.14.5): `∑_j q̃_j = 0` when `∑_j q_j = 0`. -/
@[dlmf 31.14.E4]
theorem fuchsianNormalQ_sum_eq_zero {N : ℕ} (a γ q : Fin N → ℂ) (hq : ∑ j, q j = 0) :
    ∑ j, fuchsianNormalQ a γ q j = 0 := by
  rw [fuchsianNormalQ_sum, hq, neg_zero]

/-- Algebraic identity behind 31.14.4: with `L = ∑ (γ_j/2)/(z - a_j)`,
`L² + L' - ∑ q_j/(z - a_j)` is the normal-form coefficient. -/
private lemma fuchsianCoeffR_eq_normalForm {N : ℕ} {a γ q : Fin N → ℂ} (ha : Function.Injective a)
    {z : ℂ} (hz : ∀ j, z - a j ≠ 0) :
    fuchsianCoeffR a q z = -fuchsianNormalCoeff a γ q z + 0 * (∑ j, γ j / 2 / (z - a j)) +
      (∑ j, γ j / 2 / (z - a j)) ^ 2 + -∑ j, γ j / 2 / (z - a j) ^ 2 := by
  set A : Fin N → ℂ := fun j => 1 / (z - a j) with hA
  set s : Fin N → ℂ := fun j => γ j / 2 with hs
  have hpair : ∀ j k, s j * s k * (A j * A k) =
      (if j = k then s j ^ 2 * A j ^ 2 else 0) + s j * s k * (A j - A k) / (a j - a k) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · have hne : a j - a k ≠ 0 := sub_ne_zero.2 (ha.ne hjk)
      rw [ite_eq_right_iff.2 (fun h => absurd h hjk), zero_add]
      simp only [hA]
      field_simp [hz j, hz k]
      ring
  have hsq : (∑ j, s j * A j) ^ 2 = ∑ j, s j ^ 2 * A j ^ 2 +
      2 * ∑ j, ∑ k, s j * s k * A j / (a j - a k) := by
    rw [sq, Finset.sum_mul_sum]
    have e1 : ∀ j k, s j * A j * (s k * A k) = s j * s k * (A j * A k) := fun j k => by ring
    simp_rw [e1, hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e2 : ∀ j k, s j * s k * (A j - A k) / (a j - a k) =
        s j * s k * A j / (a j - a k) - s j * s k * A k / (a j - a k) := fun j k => by ring
    simp_rw [e2, Finset.sum_sub_distrib]
    have e3 : ∑ j, ∑ k, s j * s k * A k / (a j - a k) =
        -∑ j, ∑ k, s j * s k * A j / (a j - a k) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← neg_sub (a k), div_neg]; ring
    rw [e3]; ring
  have hL : ∑ j, γ j / 2 / (z - a j) = ∑ j, s j * A j := by
    simp only [hA, hs]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hL' : ∑ j, γ j / 2 / (z - a j) ^ 2 = ∑ j, s j * A j ^ 2 := by
    simp only [hA, hs]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
  have hQ : ∀ j, fuchsianNormalQ a γ q j = 2 * ∑ k, s j * s k / (a j - a k) - q j := by
    intro j
    simp only [fuchsianNormalQ, hs]
    rw [Finset.sum_erase _ (by simp)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hN : fuchsianNormalCoeff a γ q z = ∑ j, (s j * (s j - 1)) * A j ^ 2 +
      ∑ j, (2 * ∑ k, s j * s k / (a j - a k) - q j) * A j := by
    simp only [fuchsianNormalCoeff, fuchsianNormalGamma, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hA, hs]
    field_simp
  have hR : fuchsianCoeffR a q z = ∑ j, q j * A j := by
    simp only [fuchsianCoeffR, hA]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hL, hL', hsq, hN, hR]
  have e6 : ∑ j, (2 * ∑ k, s j * s k / (a j - a k) - q j) * A j =
      2 * ∑ j, ∑ k, s j * s k * A j / (a j - a k) - ∑ j, q j * A j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have e5 : ∑ j, s j * (s j - 1) * A j ^ 2 = ∑ j, s j ^ 2 * A j ^ 2 - ∑ j, s j * A j ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e6, e5]
  ring

/-- DLMF 31.14.3–31.14.5: if `w` solves the Fuchsian equation on an open set `U`,
its singular points `a_j` are distinct and every `z - a_j` lies in the principal slit plane,
then `W(z) = ∏_j (z - a_j)^(γ_j/2) w(z)` solves the normal-form equation
`W'' = ∑_j (γ̃_j/(z - a_j)² + q̃_j/(z - a_j)) W`.
The inverse transformation uses the opposite principal powers, as in 31.14.3.
Coinciding singular points can invalidate the normal form
(`not_fuchsian_normalForm_of_not_injective`). -/
@[dlmf 31.14.E3, dlmf 31.14.E4, dlmf 31.14.E5]
theorem fuchsian_normalForm {N : ℕ} {a γ q : Fin N → ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (ha : Function.Injective a)
    (hU : IsOpen U) (hUa : ∀ z ∈ U, ∀ j, z - a j ∈ slitPlane)
    (hw : IsFuchsianSolutionOn a γ q w U) :
    IsLinearODE2On 0 (fun z => -fuchsianNormalCoeff a γ q z)
      (fun z => (∏ j, (z - a j) ^ (γ j / 2)) * w z) U := by
  classical
  have hz0 : ∀ z ∈ U, ∀ j, z - a j ≠ 0 := fun z hz j => slitPlane_ne_zero (hUa z hz j)
  refine isLinearODE2On_gauge_mul (L := fun z => ∑ j, γ j / 2 / (z - a j))
    (L' := fun z => -∑ j, γ j / 2 / (z - a j) ^ 2) hU (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => fuchsianCoeffR_eq_normalForm ha (hz0 z hz)) hw
  · have hf : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasDerivAt (fun z => (z - a i) ^ (γ i / 2))
        (γ i / 2 * 1 / (z - a i) * (z - a i) ^ (γ i / 2)) z := fun i _ =>
      HasDerivAt.cpow_const_logDeriv ((hasDerivAt_id z).sub_const (a i)) (hUa z hz i)
    have h := HasDerivAt.fun_finsetProd hf
    convert h using 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    ring
  · have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      hasDerivAt_const_div_sub (γ i / 2) (a i) z (hz0 z hz i))
    convert h using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [fuchsianCoeffP, Pi.zero_apply, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `fuchsian_normalForm` (DLMF 31.14.3–31.14.5) fails without distinct singular points:
for `a = (0, 0)`, `γ = (2, 2)`, `q = 0`, `w = 1` on `slitPlane`, `W = z²` but the junk
`1/(a_j - a_k) = 0` makes the right-hand side `0`. -/
private lemma not_fuchsian_normalForm_of_not_injective :
    ¬ ∀ (N : ℕ) (a γ q : Fin N → ℂ) (w : ℂ → ℂ) (U : Set ℂ), IsOpen U →
      (∀ z ∈ U, ∀ j, z - a j ∈ slitPlane) → IsFuchsianSolutionOn a γ q w U →
      IsLinearODE2On 0 (fun z => -fuchsianNormalCoeff a γ q z)
        (fun z => (∏ j, (z - a j) ^ (γ j / 2)) * w z) U := by
  intro h
  have hw : IsFuchsianSolutionOn (0 : Fin 2 → ℂ) (fun _ => 2) 0 (fun _ => 1) slitPlane :=
    IsLinearODE2On.mk (fun z _ => differentiableAt_const _) (fun z _ => by
      simpa [fuchsianCoeffR] using hasDerivAt_const z (0 : ℂ))
  have := (h 2 0 (fun _ => 2) 0 (fun _ => 1) slitPlane isOpen_slitPlane
    (fun z hz _ => by simpa using hz) hw).hasDerivAt_deriv 1 one_mem_slitPlane
  have hW : (fun z : ℂ => (∏ j : Fin 2, (z - (0 : Fin 2 → ℂ) j) ^ ((2 : ℂ) / 2)) * 1) =
      fun z => z ^ 2 := by
    funext z; simp [sq]
  have hd : deriv (fun z : ℂ => z ^ 2) = fun z => 2 * z := by
    funext z; simp
  rw [hW, hd] at this
  have h2 := this.unique ((hasDerivAt_id 1).const_mul 2)
  simp [fuchsianNormalCoeff, fuchsianNormalGamma, fuchsianNormalQ] at h2

end DLMF.Heun
