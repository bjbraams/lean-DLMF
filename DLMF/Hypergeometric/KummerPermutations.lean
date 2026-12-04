/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussEquation
public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The finite algorithm for Kummer's twenty-four expressions

A permutation orders the three marked points `0,1,infinity`; two independent
binary choices select the exponents to remove at the first two points. The
resulting formulas use the canonical continued regularized Gauss function.
The number twenty-four counts symbolic expressions, not distinct solutions.
Source: Kristensson, *Second Order Differential Equations*, Chapter 5,
Theorem 5.2, pp. 73–76; DLMF §15.10(ii).

## Main results

* `exponents_def`: The defining three exponent pairs
* `coordinate_def`: The six defining coordinate cases
* `selectedExponent_def`: The defining binary exponent choice
* `parameters_def`: The explicit transformed-parameter algorithm
* `gauge_def`: The defining two powers of the gauge
* `solution_def`: The defining continued Gauss expression
* `card_indices`: There are twenty-four symbolic indices: six permutations and four exponent choices
* `gaussOperator_solution`: Every expression in the finite algorithm solves the original Gauss
  equation on its common analytic branch domain
* `solution_eq_ordinary`: Inside the transformed series disc and at an admissible lower parameter,
  the regularized expression is exactly the ordinary expression divided by Gamma(C)
-/

public noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Hypergeometric.KummerPermutations

/-- The exponent pairs at `0,1,infinity`, indexed in that order.
Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
@[expose]
def exponents (a b c : ℂ) : Fin 3 → ℂ × ℂ := ![(0, 1 - c), (0, c - a - b), (a, b)]

/-- The defining three exponent pairs. -/
theorem exponents_def (a b c : ℂ) :
    exponents a b c = ![(0, 1 - c), (0, c - a - b), (a, b)] := rfl

/-- The unique one of the six standard Möbius maps taking the marked points
`σ 0,σ 1,σ 2` to `0,1,infinity`, respectively. The index `2` denotes infinity.
Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
@[expose]
def coordinate (σ : Equiv.Perm (Fin 3)) (z : ℂ) : ℂ :=
  if σ 0 = 0 then if σ 1 = 1 then z else z / (z - 1)
  else if σ 0 = 1 then if σ 1 = 0 then 1 - z else (z - 1) / z
  else if σ 1 = 0 then 1 / (1 - z) else 1 / z

/-- The six defining coordinate cases. -/
theorem coordinate_def (σ : Equiv.Perm (Fin 3)) (z : ℂ) : coordinate σ z =
    if σ 0 = 0 then if σ 1 = 1 then z else z / (z - 1)
    else if σ 0 = 1 then if σ 1 = 0 then 1 - z else (z - 1) / z
    else if σ 1 = 0 then 1 / (1 - z) else 1 / z := rfl

/-- The identity permutation gives the original coordinate. -/
@[simp] theorem coordinate_refl (z : ℂ) : coordinate (Equiv.refl (Fin 3)) z = z := by
  simp [coordinate]

/-- Select one exponent from a pair; false selects the first, true the second. -/
@[expose]
def selectedExponent (p : ℂ × ℂ) (second : Bool) : ℂ := if second then p.2 else p.1

/-- The defining binary exponent choice. -/
theorem selectedExponent_def (p : ℂ × ℂ) (second : Bool) :
    selectedExponent p second = if second then p.2 else p.1 := rfl

/-- The transformed upper and lower parameters `(A,B,C)` in the finite algorithm.
Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
@[expose]
def parameters (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) : ℂ × ℂ × ℂ :=
  let p := exponents a b c
  let r := selectedExponent (p (σ 0)) first
  let r' := selectedExponent (p (σ 0)) (!first)
  let s := selectedExponent (p (σ 1)) second
  ((p (σ 2)).1 + r + s, (p (σ 2)).2 + r + s, 1 + r - r')

/-- The explicit transformed-parameter algorithm. -/
theorem parameters_def (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) :
    parameters a b c σ first second =
      let p := exponents a b c
      let r := selectedExponent (p (σ 0)) first
      let r' := selectedExponent (p (σ 0)) (!first)
      let s := selectedExponent (p (σ 1)) second
      ((p (σ 2)).1 + r + s, (p (σ 2)).2 + r + s, 1 + r - r') := rfl

/-- The explicit gauge multiplying the transformed Gauss function. Principal
powers are used only on the stated common branch domain in the ODE theorem.
Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
@[expose]
def gauge (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) (z : ℂ) : ℂ :=
  coordinate σ z ^ selectedExponent (exponents a b c (σ 0)) first *
    (1 - coordinate σ z) ^ selectedExponent (exponents a b c (σ 1)) second

/-- The defining two powers of the gauge. -/
theorem gauge_def (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) (z : ℂ) :
    gauge a b c σ first second z =
      coordinate σ z ^ selectedExponent (exponents a b c (σ 0)) first *
        (1 - coordinate σ z) ^ selectedExponent (exponents a b c (σ 1)) second := rfl

/-- The continued regularized expression belonging to one of the twenty-four
indices. At admissible `C`, multiplication by `Gamma(C)` recovers the book's
ordinary normalization. Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
@[expose]
def solution (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) (z : ℂ) : ℂ :=
  let p := parameters a b c σ first second
  gauge a b c σ first second z * regularizedGaussHypergeometric p.1 p.2.1 p.2.2 (coordinate σ z)

/-- The defining continued Gauss expression. -/
theorem solution_def (a b c : ℂ) (σ : Equiv.Perm (Fin 3)) (first second : Bool) (z : ℂ) :
    solution a b c σ first second z =
      let p := parameters a b c σ first second
      gauge a b c σ first second z *
        regularizedGaussHypergeometric p.1 p.2.1 p.2.2 (coordinate σ z) := rfl

/-- There are twenty-four symbolic indices: six permutations and four exponent
choices. The assertion does not count distinct functions. Kristensson,
Chapter 5, Theorem 5.2, pp. 73–76. -/
theorem card_indices : Fintype.card (Equiv.Perm (Fin 3) × Bool × Bool) = 24 := by
  decide

/-- First and second derivatives of a two-power gauge times a holomorphic function. -/
private theorem derivs_gauge_mul {r s t : ℂ} {F : ℂ → ℂ}
    (ht : t ∈ slitPlane) (ht' : 1 - t ∈ slitPlane) (hF : AnalyticAt ℂ F t) :
    let G := fun u : ℂ => u ^ r * (1 - u) ^ s
    let L := r / t - s / (1 - t)
    let L' := -r / t ^ 2 - s / (1 - t) ^ 2
    deriv (fun u => G u * F u) t = G t * (deriv F t + L * F t) ∧
    deriv (deriv (fun u => G u * F u)) t =
      G t * (deriv (deriv F) t + 2 * L * deriv F t + (L ^ 2 + L') * F t) := by
  dsimp only
  let G := fun u : ℂ => u ^ r * (1 - u) ^ s
  let L := fun u : ℂ => r / u - s / (1 - u)
  have hG (u : ℂ) (hu : u ∈ slitPlane) (hu' : 1 - u ∈ slitPlane) :
      HasDerivAt G (G u * L u) u := by
    have h₀ := slitPlane_ne_zero hu
    have h₁ := slitPlane_ne_zero hu'
    have h₁u : HasDerivAt (fun v : ℂ => 1 - v) (-1) u := by
      change HasDerivAt ((fun _ : ℂ => 1) - id) (-1) u
      simpa using (hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u)
    have hU := (hasDerivAt_id u).cpow_const (c := r) hu
    have hV := h₁u.cpow_const (c := s) hu'
    have hr : u ^ (r - 1) = u ^ r / u := by rw [cpow_sub _ _ h₀, cpow_one]
    have hs : (1 - u) ^ (s - 1) = (1 - u) ^ s / (1 - u) := by
      rw [cpow_sub _ _ h₁, cpow_one]
    convert hU.mul hV using 1 <;> first
      | rfl
      | dsimp [G, L]
        rw [hr, hs]
        ring
  have h₀ := slitPlane_ne_zero ht
  have h₁ := slitPlane_ne_zero ht'
  have h₁t : HasDerivAt (fun v : ℂ => 1 - v) (-1) t := by
    change HasDerivAt ((fun _ : ℂ => 1) - id) (-1) t
    simpa using (hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t)
  have hL : HasDerivAt L (-r / t ^ 2 - s / (1 - t) ^ 2) t := by
    convert ((hasDerivAt_const t r).div (hasDerivAt_id t) h₀).sub
      ((hasDerivAt_const t s).div h₁t h₁) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hD (u : ℂ) (hu : u ∈ slitPlane) (hu' : 1 - u ∈ slitPlane)
      (huF : AnalyticAt ℂ F u) :
      deriv (fun v => G v * F v) u = G u * (deriv F u + L u * F u) := by
    change deriv (G * F) u = _
    rw [((hG u hu hu').mul huF.differentiableAt.hasDerivAt).deriv]
    ring
  have hE : deriv (fun v => G v * F v) =ᶠ[𝓝 t]
      fun u => G u * (deriv F u + L u * F u) := by
    filter_upwards [isOpen_slitPlane.mem_nhds ht,
      (continuousAt_const.sub continuousAt_id).tendsto (isOpen_slitPlane.mem_nhds ht'),
      hF.eventually_analyticAt] with u hu hu' huF
    exact hD u hu hu' huF
  change _ = G t * (deriv F t + L t * F t) ∧ _
  refine ⟨hD t ht ht' hF, ?_⟩
  have h₂ := (hG t ht ht').mul
    (hF.deriv.differentiableAt.hasDerivAt.add (hL.mul hF.differentiableAt.hasDerivAt))
  rw [hE.deriv_eq]
  change deriv (G * (deriv F + L * F)) t = _
  rw [h₂.deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  change _ = G t * (deriv (deriv F) t + 2 * L t * deriv F t +
    (L t ^ 2 + _) * F t)
  ring

/-- Compose two derivatives, with the second written as a derivative of the first. -/
private theorem derivs_comp {T F : ℂ → ℂ} {z v w : ℂ}
    (hT : AnalyticAt ℂ T z) (hF : AnalyticAt ℂ F (T z))
    (hv : HasDerivAt T v z) (hw : HasDerivAt (deriv T) w z) :
    deriv (fun u => F (T u)) z = deriv F (T z) * v ∧
    deriv (deriv (fun u => F (T u))) z =
      deriv (deriv F) (T z) * v ^ 2 + deriv F (T z) * w := by
  have he : deriv (fun u => F (T u)) =ᶠ[𝓝 z] fun u => deriv F (T u) * deriv T u := by
    filter_upwards [hT.eventually_analyticAt,
      hT.continuousAt.tendsto.eventually hF.eventually_analyticAt] with u hu huF
    exact (huF.differentiableAt.hasDerivAt.comp u hu.differentiableAt.hasDerivAt).deriv
  refine ⟨(hF.differentiableAt.hasDerivAt.comp z hv).deriv, ?_⟩
  rw [he.deriv_eq]
  change deriv (deriv F ∘ T * deriv T) z = _
  rw [((hF.deriv.differentiableAt.hasDerivAt.comp z hv).mul hw).deriv, hv.deriv]
  simp only [Function.comp_apply]
  ring

/-- Derivatives of the fractional linear coordinate. -/
private theorem derivs_fraction {A B C D z : ℂ} (h : C * z + D ≠ 0) :
    let T := fun u => (A * u + B) / (C * u + D)
    AnalyticAt ℂ T z ∧
    HasDerivAt T ((A * D - B * C) / (C * z + D) ^ 2) z ∧
    HasDerivAt (deriv T) (-2 * C * (A * D - B * C) / (C * z + D) ^ 3) z := by
  dsimp only
  let T := fun u : ℂ => (A * u + B) / (C * u + D)
  have hnum (u : ℂ) : HasDerivAt (fun x : ℂ => A * x + B) A u := by
    simpa using ((hasDerivAt_id u).const_mul A).add_const B
  have hden (u : ℂ) : HasDerivAt (fun x : ℂ => C * x + D) C u := by
    simpa using ((hasDerivAt_id u).const_mul C).add_const D
  have ha (u : ℂ) (hu : C * u + D ≠ 0) :
      HasDerivAt T ((A * D - B * C) / (C * u + D) ^ 2) u := by
    convert (hnum u).div (hden u) hu using 1
    ring
  have hn : ∀ᶠ u in 𝓝 z, C * u + D ≠ 0 :=
    (hden z).continuousAt.tendsto.eventually_ne h
  have he : deriv T =ᶠ[𝓝 z] fun u => (A * D - B * C) / (C * u + D) ^ 2 := by
    filter_upwards [hn] with u hu using (ha u hu).deriv
  refine ⟨(by fun_prop (disch := assumption)), ha z h, ?_⟩
  rw [he.hasDerivAt_iff]
  convert (hasDerivAt_const z (A * D - B * C)).div ((hden z).pow 2)
    (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply]
  field_simp [h]
  ring

/-- ODE transport for a fractional linear coordinate and the regularized Gauss function. -/
private theorem gaussOperator_gauge_fraction {a b c A B C r s z m₀₀ m₀₁ m₁₀ m₁₁ μ : ℂ}
    {T : ℂ → ℂ} (hT : T = fun u => (m₀₀ * u + m₀₁) / (m₁₀ * u + m₁₁))
    (hden : m₁₀ * z + m₁₁ ≠ 0) (ht : T z ∈ slitPlane) (ht' : 1 - T z ∈ slitPlane)
    (hcoeff :
      let t := T z
      let L := r / t - s / (1 - t)
      let L' := -r / t ^ 2 - s / (1 - t) ^ 2
      let Δ := m₀₀ * m₁₁ - m₀₁ * m₁₀
      let v := Δ / (m₁₀ * z + m₁₁) ^ 2
      let w := -2 * m₁₀ * Δ / (m₁₀ * z + m₁₁) ^ 3
      let p := z * (1 - z) * v ^ 2
      let q := z * (1 - z) * w + (c - (a + b + 1) * z) * v
      p = μ * (t * (1 - t)) ∧
        2 * L * p + q = μ * (C - (A + B + 1) * t) ∧
        (L ^ 2 + L') * p + L * q - a * b = μ * (-(A * B))) :
    gaussOperator a b c
      (fun u => (T u ^ r * (1 - T u) ^ s) * regularizedGaussHypergeometric A B C (T u)) z = 0 := by
  have hc : T z ∈ cutPlane := mem_cutPlane.mpr ht'
  have hF := analyticAt_regularizedGaussHypergeometric A B C hc
  have hode : gaussOperator A B C (regularizedGaussHypergeometric A B C) (T z) = 0 := by
    rw [gaussOperator, iteratedDeriv_regularizedGaussHypergeometric _ _ _ 2 hc,
      deriv_regularizedGaussHypergeometric _ _ _ hc]
    exact regularizedGaussHypergeometric_ode A B C hc
  subst T
  obtain ⟨hTa, hv, hw⟩ := derivs_fraction hden
  let T := fun u : ℂ => (m₀₀ * u + m₀₁) / (m₁₀ * u + m₁₁)
  let F := regularizedGaussHypergeometric A B C
  let G := fun u : ℂ => u ^ r * (1 - u) ^ s
  let H := fun u => G u * F u
  let t := T z
  let L := r / t - s / (1 - t)
  let L' := -r / t ^ 2 - s / (1 - t) ^ 2
  have hH : AnalyticAt ℂ H t :=
    (((analyticAt_id.cpow analyticAt_const ht).mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const ht'))).mul hF
  obtain ⟨hd₁, hd₂⟩ := derivs_comp (T := T) hTa hH hv hw
  obtain ⟨hg₁, hg₂⟩ := derivs_gauge_mul (r := r) (s := s) (F := F) ht ht' hF
  have hg₁' : deriv H t = G t * (deriv F t + L * F t) := hg₁
  have hg₂' : deriv (deriv H) t =
      G t * (deriv (deriv F) t + 2 * L * deriv F t + (L ^ 2 + L') * F t) := hg₂
  change gaussOperator a b c (fun u => H (T u)) z = 0
  rw [gaussOperator, iteratedDeriv_succ, iteratedDeriv_one, hd₁, hd₂, hg₁', hg₂']
  dsimp only at hcoeff
  obtain ⟨hp, hq, hr⟩ := hcoeff
  rw [gaussOperator, iteratedDeriv_succ, iteratedDeriv_one] at hode
  linear_combination G t * (μ * hode + deriv (deriv F) t * hp + deriv F t * hq + F t * hr)

/-- Every expression in the finite algorithm solves the original Gauss equation
on its common analytic branch domain. The regularized equation also makes sense
at exceptional lower parameters, although a logarithmic basis may then be needed.
Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
theorem gaussOperator_solution (a b c : ℂ) (σ : Equiv.Perm (Fin 3))
    (first second : Bool) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1)
    (hT : coordinate σ z ∈ slitPlane) (h₁T : 1 - coordinate σ z ∈ slitPlane) :
    gaussOperator a b c (solution a b c σ first second) z = 0 := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; contradiction
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; contradiction
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; contradiction
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz₁
  have hcomp₂ : 1 - z / (z - 1) = -(z - 1)⁻¹ := by
    field_simp [hz1]
    ring
  have hcomp₄ : 1 - (z - 1) / z = z⁻¹ := by
    field_simp [hz₀]
    ring
  have hcomp₅ : 1 - (1 - z)⁻¹ = -(z / (1 - z)) := by
    field_simp [h1z]
    ring
  have hcomp₆ : 1 - z⁻¹ = (z - 1) / z := by field_simp [hz₀]
  change gaussOperator a b c (fun u =>
    let p := parameters a b c σ first second
    gauge a b c σ first second u *
      regularizedGaussHypergeometric p.1 p.2.1 p.2.2 (coordinate σ u)) z = 0
  dsimp only [gauge, parameters]
  generalize hi : σ 0 = i at h01 h02 ⊢
  generalize hj : σ 1 = j at h01 h12 ⊢
  generalize hk : σ 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  case' «0».«1».«2» =>
    refine gaussOperator_gauge_fraction (m₀₀ := 1) (m₀₁ := 0) (m₁₀ := 0) (m₁₁ := 1)
        (μ := 1) (by funext u; simp [coordinate, hi, hj]) (by simp) hT h₁T ?_
  case' «0».«2».«1» =>
    refine gaussOperator_gauge_fraction (m₀₀ := 1) (m₀₁ := 0) (m₁₀ := 1) (m₁₁ := -1)
        (μ := 1 / (z - 1)) (by funext u; simp [coordinate, hi, hj, sub_eq_add_neg])
        (by simpa [sub_eq_add_neg] using hz1) hT h₁T ?_
  case' «1».«0».«2» =>
    refine gaussOperator_gauge_fraction (m₀₀ := -1) (m₀₁ := 1) (m₁₀ := 0) (m₁₁ := 1)
        (μ := 1) (by funext u; simp [coordinate, hi, hj, sub_eq_add_neg, add_comm])
        (by simp) hT h₁T ?_
  case' «1».«2».«0» =>
    refine gaussOperator_gauge_fraction (m₀₀ := 1) (m₀₁ := -1) (m₁₀ := 1) (m₁₁ := 0)
        (μ := -1 / z) (by funext u; simp [coordinate, hi, hj, sub_eq_add_neg])
        (by simpa using hz₀) hT h₁T ?_
  case' «2».«0».«1» =>
    refine gaussOperator_gauge_fraction (m₀₀ := 0) (m₀₁ := 1) (m₁₀ := -1) (m₁₁ := 1)
        (μ := -1 / (1 - z)) (by funext u; simp [coordinate, hi, hj, sub_eq_add_neg, add_comm])
        (by simpa [sub_eq_add_neg, add_comm] using h1z) hT h₁T ?_
  case' «2».«1».«0» =>
    refine gaussOperator_gauge_fraction (m₀₀ := 0) (m₀₁ := 1) (m₁₀ := 1) (m₁₁ := 0)
        (μ := -1 / z) (by funext u; simp [coordinate, hi, hj])
        (by simpa using hz₀) hT h₁T ?_
  all_goals
    have hden₁ : -z + 1 = 1 - z := by ring
    have hden₂ : z + (-1) = z - 1 := by ring
    cases first <;> cases second
    all_goals
      dsimp only
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [coordinate, hi, hj, exponents, selectedExponent, hcomp₂, hcomp₄, hcomp₅, hcomp₆,
          hden₁, hden₂] <;>
        field_simp [hz₀, hz₁, hz1, h1z] <;> ring

/-- Inside the transformed series disc and at an admissible lower parameter,
the regularized expression is exactly the ordinary expression divided by Gamma(C).
This bridge is not used to assign ordinary totalized series continuation outside
its disc. Kristensson, Chapter 5, Theorem 5.2, pp. 73–76. -/
theorem solution_eq_ordinary (a b c : ℂ) (σ : Equiv.Perm (Fin 3))
    (first second : Bool) {z : ℂ} (hz : ‖coordinate σ z‖ < 1)
    (hC : ∀ n : ℕ, (parameters a b c σ first second).2.2 ≠ -(n : ℂ)) :
    solution a b c σ first second z =
      let p := parameters a b c σ first second
      gauge a b c σ first second z *
        ordinaryHypergeometric p.1 p.2.1 p.2.2 (coordinate σ z) / Gamma p.2.2 := by
  dsimp only [solution]
  rw [ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hC hz]
  field_simp [Gamma_ne_zero hC]

end DLMF.Hypergeometric.KummerPermutations
