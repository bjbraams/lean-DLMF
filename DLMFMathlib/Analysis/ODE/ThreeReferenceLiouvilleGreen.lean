/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenSingularCoefficients
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The actual three-reference Liouville–Green connection network

Olver, *Asymptotics and Special Functions*, Chapter 13, §§11.2–11.4
and Exercise 11.1, pp. 504–506-13.09. Inputs are
analytic coefficient branches and actual progressive paths with common prescribed
tails. Canonical solutions, endpoint error limits, symmetry and the three-solution
identity are conclusions. No connection coefficient is postulated as input data.
-/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped Topology Real BigOperators

namespace Complex.ThreeReferenceLiouvilleGreen

/-- Analytic three-branch geometry, actual reference infinities and progressive joins.
The quarter-root amplitudes are separately normalized by their explicit nonzero constants.
Olver, Chapter 13, §§11.1–11.3. -/
structure Data (u : ℂ) where
  parameter_ne_zero : u ≠ 0
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  simplyConnected_domain : IsSimplyConnected domain
  coefficient : ℂ → ℂ
  perturbation : ℂ → ℂ
  analyticOnNhd_coefficient : AnalyticOnNhd ℂ coefficient domain
  analyticOnNhd_perturbation : AnalyticOnNhd ℂ perturbation domain
  turningPoint : ℂ
  turningPoint_mem : turningPoint ∈ domain
  coefficient_zero : coefficient turningPoint = 0
  coefficient_deriv_ne_zero : deriv coefficient turningPoint ≠ 0
  coefficient_ne_zero : ∀ z ∈ domain, z ≠ turningPoint → coefficient z ≠ 0
  branchDomain : Fin 3 → Set ℂ
  principalDomain : Fin 3 → Set ℂ
  isOpen_branchDomain : ∀ j, IsOpen (branchDomain j)
  simplyConnected_branchDomain : ∀ j, IsSimplyConnected (branchDomain j)
  branchDomain_subset : ∀ j, branchDomain j ⊆ domain \ {turningPoint}
  principalDomain_subset : ∀ j k, principalDomain j ⊆ branchDomain k
  amplitude : Fin 3 → ℂ → ℂ
  phase : Fin 3 → ℂ → ℂ
  control : Fin 3 → ℂ → ℂ
  multiplier : Fin 3 → ℂ
  multiplier_ne_zero : ∀ j, multiplier j ≠ 0
  branchData : ∀ j, IsComplexLiouvilleGreenData coefficient perturbation
    (amplitude j) (phase j) (control j) (branchDomain j)
  positive_phase : ∀ j z, z ∈ principalDomain j → 0 < (u * phase j z).re
  cyclic_phase : ∀ j z, z ∈ principalDomain j →
    phase (j + 1) z = -phase j z ∧ phase (j + 2) z = -phase j z
  cyclic_amplitude : ∀ j z, z ∈ principalDomain j →
    multiplier (j + 1) * amplitude (j + 1) z =
      exp (π * I / 6) * (multiplier j * amplitude j z) ∧
    multiplier (j + 2) * amplitude (j + 2) z =
      exp (-π * I / 6) * (multiplier j * amplitude j z)
  reference : Fin 3 → ℝ → ℂ
  continuousOn_reference : ∀ j, ContinuousOn (reference j) (Ici 1)
  regular_reference : ∀ j R, 1 < R → TauCeti.IsPiecewiseC1On (reference j) 1 R
  reference_mem : ∀ j t, 1 ≤ t → reference j t ∈ principalDomain j
  progressive_reference : ∀ j,
    MonotoneOn (fun t => (u * phase j (reference j t)).re) (Ici 1)
  reference_phase : ∀ j, Tendsto (fun t => (u * phase j (reference j t)).re) atTop atTop
  reference_variation : ∀ j, BoundedVariationOn (control j ∘ reference j) (Ici 1)
  join : Fin 3 → Fin 3 → ℝ → ℂ
  continuous_join : ∀ j k, j ≠ k → Continuous (join j k)
  regular_join : ∀ j k R, j ≠ k → 0 < R → TauCeti.IsPiecewiseC1On (join j k) (-R) R
  join_mem : ∀ j k t, j ≠ k → join j k t ∈ branchDomain j ∩ branchDomain k
  initial_tail : ∀ j k t, j ≠ k → t ≤ -1 → join j k t = reference j (-t)
  terminal_tail : ∀ j k t, j ≠ k → 1 ≤ t → join j k t = reference k t
  opposite_phase_join : ∀ j k t, j ≠ k → phase j (join j k t) = -phase k (join j k t)
  progressive_join : ∀ j k, j ≠ k → Monotone (fun t => -(u * phase j (join j k t)).re)
  join_variation : ∀ j k, j ≠ k → BoundedVariationOn (control j ∘ join j k) univ

namespace Data

variable {u : ℂ}

/-- The actually normalized source amplitude on the jth principal branch. -/
def sourceAmplitude (D : Data u) (j : Fin 3) (z : ℂ) : ℂ :=
  D.multiplier j * D.amplitude j z

/-- The defining nonzero constant normalization of the quarter-root branch. -/
theorem sourceAmplitude_def (D : Data u) (j : Fin 3) (z : ℂ) :
    D.sourceAmplitude j z = D.multiplier j * D.amplitude j z := rfl

/-- Actual total control variation on the prescribed pairwise progressive join. -/
def joinVariation (D : Data u) (j k : Fin 3) : ℝ :=
  (eVariationOn (D.control j ∘ D.join j k) univ).toReal

/-- The defining finite control-variation cost. -/
theorem joinVariation_def (D : Data u) (j k : Fin 3) :
    D.joinVariation j k = (eVariationOn (D.control j ∘ D.join j k) univ).toReal := rfl

/-- The actual relative error of a supplied global solution on a source branch. -/
def relativeError (D : Data u) (W : Fin 3 → ℂ → ℂ) (j : Fin 3) (z : ℂ) : ℂ :=
  W j z / (D.sourceAmplitude j z * exp (-u * D.phase j z)) - 1

/-- The defining source-relative solution error. -/
theorem relativeError_def (D : Data u) (W : Fin 3 → ℂ → ℂ) (j : Fin 3) (z : ℂ) :
    D.relativeError W j z = W j z / (D.sourceAmplitude j z * exp (-u * D.phase j z)) - 1 := rfl

/-- A supplied family is canonical when it solves the actual equation globally and its
value and normalized derivative errors vanish at the three prescribed references. -/
def IsCanonicalFamily (D : Data u) (W : Fin 3 → ℂ → ℂ) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (W j) D.domain ∧
    (∀ z ∈ D.domain, deriv (deriv (W j)) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * W j z) ∧
    Tendsto (D.relativeError W j ∘ D.reference j) atTop (𝓝 0) ∧
    Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv (D.relativeError W j) (D.reference j t) / u) atTop (𝓝 0)

/-- The defining actual equation and endpoint normalizations. -/
theorem isCanonicalFamily_iff (D : Data u) (W : Fin 3 → ℂ → ℂ) :
    D.IsCanonicalFamily W ↔ ∀ j, AnalyticOnNhd ℂ (W j) D.domain ∧
      (∀ z ∈ D.domain, deriv (deriv (W j)) z =
        (u ^ 2 * D.coefficient z + D.perturbation z) * W j z) ∧
      Tendsto (D.relativeError W j ∘ D.reference j) atTop (𝓝 0) ∧
      Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError W j) (D.reference j t) / u) atTop (𝓝 0) := Iff.rfl

/-- The three global analytic solutions are selected at their actual reference infinities.
All opposite endpoint limits, their symmetry, their sharp bounds and the cyclic exact
connection identity are derived together from that normalization.
Olver, Chapter 13, (11.07)–(11.15)-13.09. -/
theorem exists_canonical_network (D : Data u) :
    ∃ (W ε : Fin 3 → ℂ → ℂ) (δ : Fin 3 → Fin 3 → ℂ),
      (∀ j, AnalyticOnNhd ℂ (W j) D.domain ∧
        (∀ z ∈ D.domain, deriv (deriv (W j)) z =
          (u ^ 2 * D.coefficient z + D.perturbation z) * W j z) ∧
        AnalyticOnNhd ℂ (ε j) (D.branchDomain j) ∧
        (∀ z ∈ D.branchDomain j,
          W j z = D.sourceAmplitude j z * exp (-u * D.phase j z) * (1 + ε j z)) ∧
        Tendsto (ε j ∘ D.reference j) atTop (𝓝 0) ∧
        Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
          deriv (ε j) (D.reference j t) / u) atTop (𝓝 0)) ∧
      (∀ j k, δ j k = δ k j ∧ δ j j = 0 ∧
        Tendsto (ε j ∘ D.reference k) atTop (𝓝 (δ j k)) ∧
        Tendsto (fun t => D.amplitude j (D.reference k t) ^ 2 *
          deriv (ε j) (D.reference k t) / u) atTop (𝓝 0) ∧
        (j ≠ k → ‖δ j k‖ ≤ (Real.exp (D.joinVariation j k / ‖u‖) - 1) / 2)) ∧
      (∀ z ∈ D.domain,
        (1 + δ 1 2) * W 0 z + exp (-2 * π * I / 3) * (1 + δ 2 0) * W 1 z +
          exp (2 * π * I / 3) * (1 + δ 0 1) * W 2 z = 0) ∧
      (∀ j (path : ℝ → ℂ), ContinuousOn path (Ioc 0 1) →
        (∀ t ∈ Ioo (0 : ℝ) 1, TauCeti.IsPiecewiseC1On path t 1) →
        (∀ t ∈ Ioc (0 : ℝ) 1, path t ∈ D.branchDomain j) →
        (∀ᶠ t : ℝ in 𝓝[>] 0, path t = D.reference j t⁻¹) →
        MonotoneOn (fun t => -(u * D.phase j (path t)).re) (Ioc 0 1) →
        BoundedVariationOn (D.control j ∘ path) (Ioc 0 1) →
        ‖ε j (path 1)‖ ≤
          Real.exp ((eVariationOn (D.control j ∘ path) (Ioc 0 1)).toReal / ‖u‖) - 1 ∧
        ‖D.amplitude j (path 1) ^ 2 * deriv (ε j) (path 1) / u‖ ≤
          Real.exp ((eVariationOn (D.control j ∘ path) (Ioc 0 1)).toReal / ‖u‖) - 1) := by
  sorry

/-- Endpoint-normalized original-variable coefficient sequences have symmetric actual
opposite-end coefficients. These are the higher normalized connection coefficients,
not unspecified constants inserted into an asymptotic formula.
Olver, Chapter 13, Exercise 11.1, p. 506. -/
theorem normalized_coefficient_endpoint_symmetry (D : Data u)
    {A : Fin 3 → ℕ → ℂ → ℂ}
    (hA : ∀ j, IsOriginalVariableLiouvilleGreenCoefficientSequence
      (fun z => -(D.amplitude j z ^ 2)) D.perturbation (A j) (D.branchDomain j))
    (hnorm : ∀ j n, 0 < n → Tendsto (A j n ∘ D.reference j) atTop (𝓝 0))
    (hvar : ∀ j k n, j ≠ k → BoundedVariationOn (A j n ∘ D.join j k) univ) :
    ∃ c : ℕ → Fin 3 → Fin 3 → ℂ,
      (∀ j k n, Tendsto (A j n ∘ D.reference k) atTop (𝓝 (c n j k)) ∧
        c n j k = c n k j) ∧
      (∀ j k, c 0 j k = 1) ∧ (∀ j n, 0 < n → c n j j = 0) := by
  sorry

/-- Fixed progressive geometry gives uniform large-positive-parameter connection errors
and the complete higher-order endpoint coefficient expansions. The endpoint coefficients
are actual limits of the normalized original-variable recursion and inherit pair symmetry.
Olver, Chapter 13, §11.4 and Exercise 11.1, p. 506. -/
theorem exists_positive_parameter_connection_expansions (D : Data 1)
    {A : Fin 3 → ℕ → ℂ → ℂ}
    (hA : ∀ j, IsOriginalVariableLiouvilleGreenCoefficientSequence
      (fun z => -(D.amplitude j z ^ 2)) D.perturbation (A j) (D.branchDomain j))
    (hnorm : ∀ j n, 0 < n → Tendsto (A j n ∘ D.reference j) atTop (𝓝 0))
    (hvar : ∀ j k n, j ≠ k → BoundedVariationOn (A j n ∘ D.join j k) univ) :
    ∃ (W : ℝ → Fin 3 → ℂ → ℂ) (δ : ℝ → Fin 3 → Fin 3 → ℂ)
        (c : ℕ → Fin 3 → Fin 3 → ℂ),
      (∀ j k n, Tendsto (A j n ∘ D.reference k) atTop (𝓝 (c n j k)) ∧
        c n j k = c n k j) ∧
      (∀ v > 0, ∀ j,
        AnalyticOnNhd ℂ (W v j) D.domain ∧
        (∀ z ∈ D.domain, deriv (deriv (W v j)) z =
          (((v : ℂ) ^ 2) * D.coefficient z + D.perturbation z) * W v j z) ∧
        (∀ k, Tendsto (fun t => W v j (D.reference k t) /
          (D.sourceAmplitude j (D.reference k t) *
            exp (-(v : ℂ) * D.phase j (D.reference k t))) - 1)
              atTop (𝓝 (δ v j k))) ∧ δ v j j = 0) ∧
      (∀ v > 0, ∀ j k, δ v j k = δ v k j ∧
        (j ≠ k → ‖δ v j k‖ ≤ (Real.exp (D.joinVariation j k / v) - 1) / 2)) ∧
      (∀ v > 0, ∀ z ∈ D.domain,
        (1 + δ v 1 2) * W v 0 z + exp (-2 * π * I / 3) * (1 + δ v 2 0) * W v 1 z +
          exp (2 * π * I / 3) * (1 + δ v 0 1) * W v 2 z = 0) ∧
      (∀ j k N, (fun v : ℝ => 1 + δ v j k -
        ∑ n ∈ Finset.range N, c n j k / (v : ℂ) ^ n)
          =O[atTop] (fun v : ℝ => v ^ (-(N : ℤ)))) := by
  sorry

/-- Two solutions of the equation have a constant Wronskian on the (connected) domain. -/
theorem wronskian_eq_of_mem {u : ℂ} (D : Data u) {W V : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W D.domain) (hV : AnalyticOnNhd ℂ V D.domain)
    (hWode : ∀ z ∈ D.domain, deriv (deriv W) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * W z)
    (hVode : ∀ z ∈ D.domain, deriv (deriv V) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * V z)
    {z w : ℂ} (hz : z ∈ D.domain) (hw : w ∈ D.domain) :
    W z * deriv V z - deriv W z * V z = W w * deriv V w - deriv W w * V w := by
  have hd : ∀ x ∈ D.domain, HasDerivAt (fun z => W z * deriv V z - deriv W z * V z)
      (deriv W x * deriv V x + W x * deriv (deriv V) x -
        (deriv (deriv W) x * V x + deriv W x * deriv V x)) x := fun x hx =>
    (HasDerivAt.mul (hW x hx).differentiableAt.hasDerivAt
      (hV.deriv x hx).differentiableAt.hasDerivAt).sub
      (HasDerivAt.mul (hW.deriv x hx).differentiableAt.hasDerivAt
        (hV x hx).differentiableAt.hasDerivAt)
  refine IsOpen.is_const_of_deriv_eq_zero D.isOpen_domain
    D.simplyConnected_domain.isPathConnected.isConnected.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hz hw
  rw [(hd x hx).deriv, hWode x hx, hVode x hx, Pi.zero_apply]
  ring

/-- The Wronskian of `W = P (1 + ε)` and `V = P (1 + η)` is `P² ((1 + ε) η' - ε' (1 + η))`. -/
theorem wronskian_eq_sq_mul_relative {P W V : ℂ → ℂ} {z : ℂ} (hP : DifferentiableAt ℂ P z)
    (hPz : P z ≠ 0) (hW : DifferentiableAt ℂ W z) (hV : DifferentiableAt ℂ V z) :
    W z * deriv V z - deriv W z * V z = P z ^ 2 *
      ((1 + (W z / P z - 1)) * deriv (fun w => V w / P w - 1) z -
        deriv (fun w => W w / P w - 1) z * (1 + (V z / P z - 1))) := by
  have hv : HasDerivAt (fun w => V w / P w - 1)
      ((deriv V z * P z - V z * deriv P z) / P z ^ 2) z :=
    (HasDerivAt.div hV.hasDerivAt hP.hasDerivAt hPz).sub_const 1
  have hw : HasDerivAt (fun w => W w / P w - 1)
      ((deriv W z * P z - W z * deriv P z) / P z ^ 2) z :=
    (HasDerivAt.div hW.hasDerivAt hP.hasDerivAt hPz).sub_const 1
  rw [hv.deriv, hw.deriv]
  field_simp
  ring

/-- The source amplitude of a branch is nonzero on its branch domain. -/
theorem sourceAmplitude_ne_zero_of_mem {u : ℂ} (D : Data u) {j : Fin 3} {z : ℂ}
    (hz : z ∈ D.branchDomain j) : D.sourceAmplitude j z ≠ 0 := by
  refine mul_ne_zero (D.multiplier_ne_zero j) fun h => ?_
  have := (D.branchData j).amplitude_fourth_mul z hz
  simp [h] at this

/-- The source amplitude-phase factor is differentiable on its branch domain. -/
theorem differentiableAt_sourceFactor_of_mem {u : ℂ} (D : Data u) {j : Fin 3} {z : ℂ}
    (hz : z ∈ D.branchDomain j) :
    DifferentiableAt ℂ (fun w => D.sourceAmplitude j w * exp (-u * D.phase j w)) z :=
  (DifferentiableAt.const_mul ((D.branchData j).analytic_amplitude z hz).differentiableAt _).mul
    (DifferentiableAt.const_mul ((D.branchData j).analytic_phase z hz).differentiableAt _).cexp

/-- On a branch domain, the Wronskian of two solutions in relative-error form. -/
theorem wronskian_eq_relativeError_of_mem {u : ℂ} (D : Data u) {W V : ℂ → ℂ} {j : Fin 3}
    {z : ℂ} (hz : z ∈ D.branchDomain j) (hW : DifferentiableAt ℂ W z)
    (hV : DifferentiableAt ℂ V z) :
    W z * deriv V z - deriv W z * V z = D.multiplier j ^ 2 * exp (-u * D.phase j z) ^ 2 *
      ((1 + D.relativeError (fun _ => W) j z) *
          (D.amplitude j z ^ 2 * deriv (D.relativeError (fun _ => V) j) z) -
        D.amplitude j z ^ 2 * deriv (D.relativeError (fun _ => W) j) z *
          (1 + D.relativeError (fun _ => V) j z)) := by
  have h := wronskian_eq_sq_mul_relative (D.differentiableAt_sourceFactor_of_mem hz)
    (mul_ne_zero (D.sourceAmplitude_ne_zero_of_mem hz) (exp_ne_zero _)) hW hV
  have hr : ∀ X : ℂ → ℂ, D.relativeError (fun _ => X) j =
      fun w => X w / (D.sourceAmplitude j w * exp (-u * D.phase j w)) - 1 := fun X => rfl
  rw [h, hr, hr, show (D.sourceAmplitude j z * exp (-u * D.phase j z)) ^ 2 =
    D.multiplier j ^ 2 * exp (-u * D.phase j z) ^ 2 * D.amplitude j z ^ 2 by
      rw [Data.sourceAmplitude_def]; ring]
  ring

/-- The Wronskian of two solutions that are both normalized at the `j`th reference
vanishes: along the reference the recessive factor `exp (-2 u ξ)` is bounded. -/
theorem wronskian_eq_zero_of_reference {u : ℂ} (D : Data u) {W V : ℂ → ℂ} (j : Fin 3)
    (hW : AnalyticOnNhd ℂ W D.domain) (hV : AnalyticOnNhd ℂ V D.domain)
    (hWode : ∀ z ∈ D.domain, deriv (deriv W) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * W z)
    (hVode : ∀ z ∈ D.domain, deriv (deriv V) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * V z)
    (hε : Tendsto (D.relativeError (fun _ => W) j ∘ D.reference j) atTop (𝓝 0))
    (hη : Tendsto (D.relativeError (fun _ => V) j ∘ D.reference j) atTop (𝓝 0))
    (hε' : Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv (D.relativeError (fun _ => W) j) (D.reference j t)) atTop (𝓝 0))
    (hη' : Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv (D.relativeError (fun _ => V) j) (D.reference j t)) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ D.domain) : W z * deriv V z - deriv W z * V z = 0 := by
  have hmem : ∀ t, 1 ≤ t → D.reference j t ∈ D.branchDomain j := fun t ht =>
    D.principalDomain_subset j j (D.reference_mem j t ht)
  have hdom : ∀ t, 1 ≤ t → D.reference j t ∈ D.domain := fun t ht =>
    (D.branchDomain_subset j (hmem t ht)).1
  have hB : Tendsto (fun t => (1 + (D.relativeError (fun _ => W) j ∘ D.reference j) t) *
      (D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => V) j) (D.reference j t)) -
      D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => W) j) (D.reference j t) *
      (1 + (D.relativeError (fun _ => V) j ∘ D.reference j) t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add hε).mul hη').sub (hε'.mul (tendsto_const_nhds.add hη))
  have hc : Tendsto (fun _ : ℝ => W z * deriv V z - deriv W z * V z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB.norm.const_mul (‖D.multiplier j‖ ^ 2))
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [D.wronskian_eq_of_mem hW hV hWode hVode hz (hdom t ht),
      D.wronskian_eq_relativeError_of_mem (hmem t ht) (hW _ (hdom t ht)).differentiableAt
        (hV _ (hdom t ht)).differentiableAt, norm_mul, norm_mul, norm_pow, norm_pow]
    have he : ‖exp (-u * D.phase j (D.reference j t))‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff, neg_mul, neg_re]
      exact neg_nonpos.mpr (D.positive_phase j _ (D.reference_mem j t ht)).le
    have h1 : ‖exp (-u * D.phase j (D.reference j t))‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) he
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1)
      (norm_nonneg _)
  exact tendsto_nhds_unique tendsto_const_nhds hc


/-- Two solutions that are both normalized at the `j`th reference infinity coincide:
their Wronskian vanishes, so they are proportional, and the normalization fixes the
constant. -/
theorem eqOn_of_reference_tendsto {u : ℂ} (D : Data u) {W V : ℂ → ℂ} (j : Fin 3)
    (hW : AnalyticOnNhd ℂ W D.domain) (hV : AnalyticOnNhd ℂ V D.domain)
    (hWode : ∀ z ∈ D.domain, deriv (deriv W) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * W z)
    (hVode : ∀ z ∈ D.domain, deriv (deriv V) z =
      (u ^ 2 * D.coefficient z + D.perturbation z) * V z)
    (hε : Tendsto (D.relativeError (fun _ => W) j ∘ D.reference j) atTop (𝓝 0))
    (hη : Tendsto (D.relativeError (fun _ => V) j ∘ D.reference j) atTop (𝓝 0))
    (hε' : Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv (D.relativeError (fun _ => W) j) (D.reference j t)) atTop (𝓝 0))
    (hη' : Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv (D.relativeError (fun _ => V) j) (D.reference j t)) atTop (𝓝 0)) :
    EqOn W V D.domain := by
  have hdom : ∀ t, 1 ≤ t → D.reference j t ∈ D.domain := fun t ht =>
    (D.branchDomain_subset j (D.principalDomain_subset j j (D.reference_mem j t ht))).1
  obtain ⟨t₀, h₀, ht₀⟩ := ((hε.eventually (Metric.ball_mem_nhds 0 one_pos)).and
    (eventually_ge_atTop 1)).exists
  have hz₀ := hdom t₀ ht₀
  rw [Function.comp_apply] at h₀
  generalize D.reference j t₀ = z₀ at h₀ hz₀
  have hW₀ : W z₀ ≠ 0 := by
    intro h
    simp [Data.relativeError_def, h] at h₀
  have hwr := D.wronskian_eq_zero_of_reference j hW hV hWode hVode hε hη hε' hη' hz₀
  obtain ⟨c, hcdef⟩ : ∃ c, V z₀ / W z₀ = c := ⟨_, rfl⟩
  have hq : AnalyticAt ℂ (fun z => u ^ 2 * D.coefficient z + D.perturbation z) z₀ :=
    (analyticAt_const.mul (D.analyticOnNhd_coefficient z₀ hz₀)).add
      (D.analyticOnNhd_perturbation z₀ hz₀)
  have hcW : EqOn V (fun z => c * W z) D.domain := by
    refine ODE.eqOn_of_ode D.isOpen_domain
      D.simplyConnected_domain.isPathConnected.isConnected.isPreconnected hV
      (fun z hz => analyticAt_const.mul (hW z hz)) hz₀ (contDiffAt_const (c := (0 : ℂ)))
      hq.contDiffAt
      (fun x hx => ?_) (fun x hx => ?_) (by rw [← hcdef, div_mul_cancel₀ _ hW₀]) ?_
    · rw [hVode x hx]; ring
    · simp only [deriv_const_mul_field']
      rw [hWode x hx]; ring
    · rw [deriv_const_mul_field', ← hcdef]
      beta_reduce
      rw [div_mul_eq_mul_div, eq_div_iff hW₀]
      linear_combination hwr
  have hc : c = 1 := by
    have h1 : Tendsto (fun t => c * ((D.relativeError (fun _ => W) j ∘ D.reference j) t + 1) - 1)
        atTop (𝓝 0) := by
      refine hη.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      simp only [Function.comp_apply, Data.relativeError_def, hcW (hdom t ht)]
      ring
    have h2 := ((hε.add_const 1).const_mul c).sub_const 1
    rw [zero_add, mul_one] at h2
    exact sub_eq_zero.mp (tendsto_nhds_unique h2 h1)
  intro z hz
  rw [hcW hz, hc]
  simp


/-- On a branch domain, the relative error of a solution in source form is its error. -/
theorem relativeError_eq_of_eq (D : Data u) {W ε : ℂ → ℂ} {j : Fin 3} {z : ℂ}
    (hz : z ∈ D.branchDomain j)
    (hW : W z = D.sourceAmplitude j z * exp (-u * D.phase j z) * (1 + ε z)) :
    D.relativeError (fun _ => W) j z = ε z := by
  rw [relativeError_def, hW, mul_div_cancel_left₀ _
    (mul_ne_zero (D.sourceAmplitude_ne_zero_of_mem hz) (exp_ne_zero _)), add_sub_cancel_left]

/-- The canonical family of `exists_canonical_network` is normalized at its references in
the relative-error form of `eqOn_of_reference_tendsto`. -/
theorem tendsto_relativeError_of_eq (D : Data u) {W ε : ℂ → ℂ} (j : Fin 3)
    (hW : ∀ z ∈ D.branchDomain j,
      W z = D.sourceAmplitude j z * exp (-u * D.phase j z) * (1 + ε z))
    (hε : Tendsto (ε ∘ D.reference j) atTop (𝓝 0))
    (hε' : Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
      deriv ε (D.reference j t) / u) atTop (𝓝 0)) :
    Tendsto (D.relativeError (fun _ => W) j ∘ D.reference j) atTop (𝓝 0) ∧
      Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => W) j) (D.reference j t)) atTop (𝓝 0) := by
  have hmem : ∀ t, 1 ≤ t → D.reference j t ∈ D.branchDomain j := fun t ht =>
    D.principalDomain_subset j j (D.reference_mem j t ht)
  have hd : ∀ t, 1 ≤ t → deriv (D.relativeError (fun _ => W) j) (D.reference j t) =
      deriv ε (D.reference j t) := fun t ht =>
    Filter.EventuallyEq.deriv_eq (eventually_of_mem
      ((D.isOpen_branchDomain j).mem_nhds (hmem t ht))
        fun z hz => D.relativeError_eq_of_eq hz (hW z hz))
  constructor
  · refine hε.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (D.relativeError_eq_of_eq (hmem t ht) (hW _ (hmem t ht))).symm
  · have h := hε'.mul_const u
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [div_mul_cancel₀ _ D.parameter_ne_zero, hd t ht]

/-- Any actual canonically normalized family has the same symmetric endpoint limits
and cyclic connection coefficients. This interface takes only the differential equation
and its boundary normalizations as hypotheses, never the desired delta outcomes.
Olver, Chapter 13, §11-13.09. -/
theorem IsCanonicalFamily.connection_limits {D : Data u} {W : Fin 3 → ℂ → ℂ}
    (hW : D.IsCanonicalFamily W) :
    ∃ δ : Fin 3 → Fin 3 → ℂ,
      (∀ j k, δ j k = δ k j ∧ δ j j = 0 ∧
        Tendsto (D.relativeError W j ∘ D.reference k) atTop (𝓝 (δ j k)) ∧
        (j ≠ k → ‖δ j k‖ ≤ (Real.exp (D.joinVariation j k / ‖u‖) - 1) / 2)) ∧
      ∀ z ∈ D.domain,
        (1 + δ 1 2) * W 0 z + exp (-2 * π * I / 3) * (1 + δ 2 0) * W 1 z +
          exp (2 * π * I / 3) * (1 + δ 0 1) * W 2 z = 0 := by
  obtain ⟨W', ε, δ, hW', hδ, hcyc, -⟩ := D.exists_canonical_network
  have hcan : ∀ j, Tendsto (D.relativeError (fun _ => W j) j ∘ D.reference j) atTop (𝓝 0) ∧
      Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => W j) j) (D.reference j t)) atTop (𝓝 0) := by
    intro j
    refine ⟨(hW j).2.2.1, ?_⟩
    have h := (hW j).2.2.2.mul_const u
    rw [zero_mul] at h
    refine h.congr fun t => ?_
    rw [div_mul_cancel₀ _ D.parameter_ne_zero]
    rfl
  have heq : ∀ j, EqOn (W j) (W' j) D.domain := fun j => by
    obtain ⟨h1, h2⟩ := D.tendsto_relativeError_of_eq j (hW' j).2.2.2.1 (hW' j).2.2.2.2.1
      (hW' j).2.2.2.2.2
    exact D.eqOn_of_reference_tendsto j (hW j).1 (hW' j).1 (hW j).2.1 (hW' j).2.1
      (hcan j).1 h1 (hcan j).2 h2
  refine ⟨δ, fun j k => ⟨(hδ j k).1, (hδ j k).2.1, ?_, (hδ j k).2.2.2.2⟩, fun z hz => ?_⟩
  · refine (hδ j k).2.2.1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hm := D.principalDomain_subset k j (D.reference_mem k t ht)
    have hW'z := (hW' j).2.2.2.1 _ hm
    rw [← heq j (D.branchDomain_subset j hm).1] at hW'z
    exact (D.relativeError_eq_of_eq hm hW'z).symm
  · rw [heq 0 hz, heq 1 hz, heq 2 hz]
    exact hcyc z hz

end Data
end Complex.ThreeReferenceLiouvilleGreen
