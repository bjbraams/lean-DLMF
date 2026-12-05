/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ThreeReferenceLiouvilleGreen
import DLMFMathlib.Analysis.Complex.AmplitudePhaseError
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real connection formulas extracted from the canonical complex network

Olver, *Asymptotics and Special Functions*, Chapter 13, §§14.1–14.3,
pp. 510–513. The actual canonical solutions and their
source endpoint vanishing conditions are retained. Schwarz symmetry is used
only with the explicit branch and reference normalizations. Amplitude and phase
bounds reuse `Complex.exists_amplitude_phase_error`.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory ComplexConjugate
open scoped Topology Real

namespace Complex.ThreeReferenceLiouvilleGreen

/-- The actual real-symmetric geometry and the source's canonical quarter-root phases.
These are coefficient/branch normalizations, not assumptions on connection errors. -/
structure IsRealGeometry {u : ℝ} (D : Data (u : ℂ)) : Prop where
  turningPoint_eq_zero : D.turningPoint = 0
  real_mem : ∀ x : ℝ, (x : ℂ) ∈ D.domain
  conj_mem : ∀ z ∈ D.domain, conj z ∈ D.domain
  coefficient_conj : ∀ z ∈ D.domain, D.coefficient (conj z) = conj (D.coefficient z)
  perturbation_conj : ∀ z ∈ D.domain, D.perturbation (conj z) = conj (D.perturbation z)
  coefficient_sign : ∀ x : ℝ, x ≠ 0 → 0 < x * (D.coefficient x).re
  positive_mem : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ D.principalDomain 0
  negative_mem : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ D.branchDomain 1 ∩ D.branchDomain 2
  reference_real : ∀ t ≥ 1, (D.reference 0 t).im = 0 ∧ 0 < (D.reference 0 t).re
  reference_conj : ∀ t ≥ 1, D.reference 2 t = conj (D.reference 1 t)
  first_branch_conj : ∀ z ∈ D.branchDomain 0, conj z ∈ D.branchDomain 0 ∧
    D.sourceAmplitude 0 (conj z) = conj (D.sourceAmplitude 0 z) ∧
    D.phase 0 (conj z) = conj (D.phase 0 z)
  other_branches_conj : ∀ z ∈ D.branchDomain 1, conj z ∈ D.branchDomain 2 ∧
    D.sourceAmplitude 2 (conj z) = conj (D.sourceAmplitude 1 z) ∧
    D.phase 2 (conj z) = conj (D.phase 1 z)
  positive_amplitude : ∀ x : ℝ, 0 < x →
    D.sourceAmplitude 0 x = ((D.coefficient x).re ^ (-(1 : ℝ) / 4) : ℝ)
  positive_phase : ∀ x : ℝ, 0 < x →
    D.phase 0 x = (∫ t : ℝ in 0..x, Real.sqrt (D.coefficient t).re : ℝ)
  negative_amplitude : ∀ x : ℝ, x < 0 →
    D.sourceAmplitude 1 x = exp (-π * I / 12) * (|(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ)
  negative_phase : ∀ x : ℝ, x < 0 →
    D.phase 1 x = I * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)


/-- A supplied solution equals its source amplitude-phase form times one plus its relative
error, wherever the source amplitude is nonzero. -/
theorem Data.eq_mul_one_add_relativeError {u : ℂ} (D : Data u) (W : Fin 3 → ℂ → ℂ)
    (j : Fin 3) {z : ℂ} (hz : D.sourceAmplitude j z ≠ 0) :
    W j z = D.sourceAmplitude j z * exp (-u * D.phase j z) * (1 + D.relativeError W j z) := by
  rw [Data.relativeError_def, add_sub_cancel, mul_div_cancel₀]
  exact mul_ne_zero hz (exp_ne_zero _)

/-- On the positive axis the coefficient of a real geometry has positive real part. -/
theorem IsRealGeometry.coefficient_re_pos {u : ℝ} {D : Data (u : ℂ)} (hreal : IsRealGeometry D)
    {x : ℝ} (hx : 0 < x) : 0 < (D.coefficient x).re :=
  (pos_iff_pos_of_mul_pos (hreal.coefficient_sign x hx.ne')).mp hx

/-- On the negative axis the coefficient of a real geometry has negative real part. -/
theorem IsRealGeometry.coefficient_re_neg {u : ℝ} {D : Data (u : ℂ)} (hreal : IsRealGeometry D)
    {x : ℝ} (hx : x < 0) : (D.coefficient x).re < 0 :=
  neg_of_mul_pos_right (hreal.coefficient_sign x hx.ne) hx.le

/-- On the positive axis the rotated second canonical solution is the real growing
Liouville–Green form times one plus the relative error. -/
theorem IsRealGeometry.rotate_W_one_of_pos {u : ℝ} {D : Data (u : ℂ)}
    (hreal : IsRealGeometry D) (W : Fin 3 → ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    exp (-π * I / 6) * W 1 x = (((D.coefficient x).re ^ (-(1 : ℝ) / 4) *
      Real.exp (u * (∫ t : ℝ in 0..x, Real.sqrt (D.coefficient t).re)) : ℝ) : ℂ) *
        (1 + D.relativeError W 1 x) := by
  have hmem := hreal.positive_mem x hx
  have hamp : D.sourceAmplitude 1 x = exp (π * I / 6) * D.sourceAmplitude 0 x :=
    (D.cyclic_amplitude 0 x hmem).1
  have hph : D.phase 1 x = -D.phase 0 x := (D.cyclic_phase 0 x hmem).1
  have hc := hreal.coefficient_re_pos hx
  have hne : D.sourceAmplitude 1 x ≠ 0 := by
    rw [hamp, hreal.positive_amplitude x hx]
    exact mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne')
  rw [D.eq_mul_one_add_relativeError W 1 hne, hamp, hph, hreal.positive_amplitude x hx,
    hreal.positive_phase x hx, ofReal_mul, ofReal_exp, ofReal_mul, neg_mul_neg]
  have h1 : exp (-π * I / 6) * exp (π * I / 6) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  linear_combination (((D.coefficient x).re ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
    exp ((u : ℂ) * ((∫ t : ℝ in 0..x, Real.sqrt (D.coefficient t).re : ℝ) : ℂ)) *
      (1 + D.relativeError W 1 x) * h1

/-- On the negative axis the rotated second canonical solution is the oscillatory
Liouville–Green form with phase `u Φ + π/4` times one plus the relative error. -/
theorem IsRealGeometry.rotate_W_one_of_neg {u : ℝ} {D : Data (u : ℂ)}
    (hreal : IsRealGeometry D) (W : Fin 3 → ℂ → ℂ) {x : ℝ} (hx : x < 0) :
    exp (-π * I / 6) * W 1 x = ((|(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
      exp (-(((u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4 : ℝ) : ℂ)
        * I)) * (1 + D.relativeError W 1 x) := by
  have hc := hreal.coefficient_re_neg hx
  have hne : D.sourceAmplitude 1 x ≠ 0 := by
    rw [hreal.negative_amplitude x hx]
    refine mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ?_ _).ne')
    exact abs_pos.mpr hc.ne
  rw [D.eq_mul_one_add_relativeError W 1 hne, hreal.negative_amplitude x hx,
    hreal.negative_phase x hx]
  have h1 : exp (-π * I / 6) * exp (-π * I / 12) *
      exp (-(u : ℂ) * (I * ((∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ) : ℂ))) =
      exp (-(((u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4 : ℝ) : ℂ)
        * I)) := by
    rw [← exp_add, ← exp_add]; push_cast; ring_nf
  linear_combination ((|(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
    (1 + D.relativeError W 1 x) * h1


/-- Two solutions of the equation have a constant Wronskian on the (connected) domain. -/
theorem Data.wronskian_eq {u : ℂ} (D : Data u) {W V : ℂ → ℂ}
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
theorem wronskian_eq_sq_mul {P W V : ℂ → ℂ} {z : ℂ} (hP : DifferentiableAt ℂ P z)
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
theorem Data.sourceAmplitude_ne_zero {u : ℂ} (D : Data u) {j : Fin 3} {z : ℂ}
    (hz : z ∈ D.branchDomain j) : D.sourceAmplitude j z ≠ 0 := by
  refine mul_ne_zero (D.multiplier_ne_zero j) fun h => ?_
  have := (D.branchData j).amplitude_fourth_mul z hz
  simp [h] at this

/-- The source amplitude-phase factor is differentiable on its branch domain. -/
theorem Data.differentiableAt_sourceFactor {u : ℂ} (D : Data u) {j : Fin 3} {z : ℂ}
    (hz : z ∈ D.branchDomain j) :
    DifferentiableAt ℂ (fun w => D.sourceAmplitude j w * exp (-u * D.phase j w)) z :=
  (DifferentiableAt.const_mul ((D.branchData j).analytic_amplitude z hz).differentiableAt _).mul
    (DifferentiableAt.const_mul ((D.branchData j).analytic_phase z hz).differentiableAt _).cexp

/-- On a branch domain, the Wronskian of two solutions in relative-error form. -/
theorem Data.wronskian_eq_relativeError {u : ℂ} (D : Data u) {W V : ℂ → ℂ} {j : Fin 3}
    {z : ℂ} (hz : z ∈ D.branchDomain j) (hW : DifferentiableAt ℂ W z)
    (hV : DifferentiableAt ℂ V z) :
    W z * deriv V z - deriv W z * V z = D.multiplier j ^ 2 * exp (-u * D.phase j z) ^ 2 *
      ((1 + D.relativeError (fun _ => W) j z) *
          (D.amplitude j z ^ 2 * deriv (D.relativeError (fun _ => V) j) z) -
        D.amplitude j z ^ 2 * deriv (D.relativeError (fun _ => W) j) z *
          (1 + D.relativeError (fun _ => V) j z)) := by
  have h := wronskian_eq_sq_mul (D.differentiableAt_sourceFactor hz)
    (mul_ne_zero (D.sourceAmplitude_ne_zero hz) (exp_ne_zero _)) hW hV
  have hr : ∀ X : ℂ → ℂ, D.relativeError (fun _ => X) j =
      fun w => X w / (D.sourceAmplitude j w * exp (-u * D.phase j w)) - 1 := fun X => rfl
  rw [h, hr, hr, show (D.sourceAmplitude j z * exp (-u * D.phase j z)) ^ 2 =
    D.multiplier j ^ 2 * exp (-u * D.phase j z) ^ 2 * D.amplitude j z ^ 2 by
      rw [Data.sourceAmplitude_def]; ring]
  ring

/-- The Wronskian of two solutions that are both normalized at the `j`th reference
vanishes: along the reference the recessive factor `exp (-2 u ξ)` is bounded. -/
theorem Data.wronskian_eq_zero_of_tendsto {u : ℂ} (D : Data u) {W V : ℂ → ℂ} (j : Fin 3)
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
    rw [D.wronskian_eq hW hV hWode hVode hz (hdom t ht),
      D.wronskian_eq_relativeError (hmem t ht) (hW _ (hdom t ht)).differentiableAt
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
theorem Data.eqOn_of_tendsto {u : ℂ} (D : Data u) {W V : ℂ → ℂ} (j : Fin 3)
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
  have hwr := D.wronskian_eq_zero_of_tendsto j hW hV hWode hVode hε hη hε' hη' hz₀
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


/-- The Schwarz reflection `conj ∘ W ∘ conj` of a solution is again a solution for a real
geometry. -/
theorem IsRealGeometry.conj_solution {u : ℝ} {D : Data (u : ℂ)} (hreal : IsRealGeometry D)
    {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W D.domain)
    (hWode : ∀ z ∈ D.domain, deriv (deriv W) z =
      ((u : ℂ) ^ 2 * D.coefficient z + D.perturbation z) * W z) :
    AnalyticOnNhd ℂ (conj ∘ W ∘ conj) D.domain ∧
      ∀ z ∈ D.domain, deriv (deriv (conj ∘ W ∘ conj)) z =
        ((u : ℂ) ^ 2 * D.coefficient z + D.perturbation z) * (conj ∘ W ∘ conj) z := by
  refine ⟨DifferentiableOn.analyticOnNhd (fun z hz => ?_) D.isOpen_domain, fun z hz => ?_⟩
  · exact (differentiableAt_conj_conj_iff.mpr
      (hW _ (hreal.conj_mem z hz)).differentiableAt).differentiableWithinAt
  · have hc := hreal.coefficient_conj _ (hreal.conj_mem z hz)
    have hp := hreal.perturbation_conj _ (hreal.conj_mem z hz)
    rw [conj_conj] at hc hp
    simp only [deriv_conj_conj, Function.comp_apply, hWode _ (hreal.conj_mem z hz), map_mul,
      map_add, map_pow, conj_ofReal, ← hc, ← hp]

/-- Relative errors of a reflected solution on a conjugate pair of branches. -/
theorem Data.relativeError_conj {u : ℝ} {D : Data (u : ℂ)} {j k : Fin 3}
    (hjk : ∀ z ∈ D.branchDomain k, conj z ∈ D.branchDomain j ∧
      D.sourceAmplitude j (conj z) = conj (D.sourceAmplitude k z) ∧
      D.phase j (conj z) = conj (D.phase k z))
    (W : ℂ → ℂ) {w : ℂ} (hw : conj w ∈ D.branchDomain k) :
    D.relativeError (fun _ => conj ∘ W ∘ conj) j w =
      conj (D.relativeError (fun _ => W) k (conj w)) := by
  obtain ⟨-, ha, hp⟩ := hjk _ hw
  rw [conj_conj] at ha hp
  simp only [Data.relativeError_def, Function.comp_apply, ha, hp, map_sub, map_one, map_div₀,
    map_mul, ← exp_conj, map_neg, conj_ofReal]

/-- Derivatives of relative errors of a reflected solution on a conjugate pair of branches. -/
theorem Data.deriv_relativeError_conj {u : ℝ} {D : Data (u : ℂ)} {j k : Fin 3}
    (hjk : ∀ z ∈ D.branchDomain k, conj z ∈ D.branchDomain j ∧
      D.sourceAmplitude j (conj z) = conj (D.sourceAmplitude k z) ∧
      D.phase j (conj z) = conj (D.phase k z))
    (W : ℂ → ℂ) {w : ℂ} (hw : conj w ∈ D.branchDomain k) :
    deriv (D.relativeError (fun _ => conj ∘ W ∘ conj) j) w =
      conj (deriv (D.relativeError (fun _ => W) k) (conj w)) := by
  have hev : D.relativeError (fun _ => conj ∘ W ∘ conj) j =ᶠ[𝓝 w]
      conj ∘ D.relativeError (fun _ => W) k ∘ conj := by
    have hn : conj ⁻¹' D.branchDomain k ∈ 𝓝 w :=
      (continuous_conj.isOpen_preimage _ (D.isOpen_branchDomain k)).mem_nhds hw
    filter_upwards [hn] with z hz using D.relativeError_conj hjk W hz
  rw [hev.deriv_eq, deriv_conj_conj, Function.comp_apply, Function.comp_apply]

/-- The reference normalization of a solution passes to its reflection on the conjugate
branch, when the two references are conjugate. -/
theorem Data.tendsto_conj_of_tendsto {u : ℝ} {D : Data (u : ℂ)} {j k : Fin 3}
    (hjk : ∀ z ∈ D.branchDomain k, conj z ∈ D.branchDomain j ∧
      D.sourceAmplitude j (conj z) = conj (D.sourceAmplitude k z) ∧
      D.phase j (conj z) = conj (D.phase k z))
    (href : ∀ t, 1 ≤ t → D.reference j t = conj (D.reference k t)) {W : ℂ → ℂ}
    (hε : Tendsto (D.relativeError (fun _ => W) k ∘ D.reference k) atTop (𝓝 0))
    (hε' : Tendsto (fun t => D.amplitude k (D.reference k t) ^ 2 *
      deriv (D.relativeError (fun _ => W) k) (D.reference k t)) atTop (𝓝 0)) :
    Tendsto (D.relativeError (fun _ => conj ∘ W ∘ conj) j ∘ D.reference j) atTop (𝓝 0) ∧
      Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => conj ∘ W ∘ conj) j) (D.reference j t))
          atTop (𝓝 0) := by
  have hmem : ∀ t, 1 ≤ t → conj (D.reference j t) ∈ D.branchDomain k := fun t ht => by
    rw [href t ht, conj_conj]
    exact D.principalDomain_subset k k (D.reference_mem k t ht)
  constructor
  · refine Tendsto.congr' ?_ (by simpa using (continuous_conj.tendsto 0).comp hε)
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [Function.comp_apply]
    rw [D.relativeError_conj hjk W (hmem t ht), href t ht, conj_conj]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr' ?_ (by simpa using (hε'.norm.const_mul
      ((‖D.multiplier k‖ / ‖D.multiplier j‖) ^ 2)))
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ha := congrArg norm (hjk _ (D.principalDomain_subset k k (D.reference_mem k t ht))).2.1
    rw [Data.sourceAmplitude_def, Data.sourceAmplitude_def, norm_conj, norm_mul, norm_mul,
      ← href t ht] at ha
    have hj := norm_pos_iff.mpr (D.multiplier_ne_zero j)
    have hamp : ‖D.amplitude j (D.reference j t)‖ =
        ‖D.multiplier k‖ / ‖D.multiplier j‖ * ‖D.amplitude k (D.reference k t)‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff hj.ne']
      linarith [ha]
    rw [D.deriv_relativeError_conj hjk W (hmem t ht), norm_mul, norm_pow, norm_conj, hamp,
      href t ht, conj_conj]
    ring


/-- The value and normalized derivative errors of a canonical family, in the form used by
`Data.eqOn_of_tendsto`. -/
theorem Data.IsCanonicalFamily.tendsto {u : ℂ} {D : Data u} {W : Fin 3 → ℂ → ℂ}
    (hW : D.IsCanonicalFamily W) (j : Fin 3) :
    Tendsto (D.relativeError (fun _ => W j) j ∘ D.reference j) atTop (𝓝 0) ∧
      Tendsto (fun t => D.amplitude j (D.reference j t) ^ 2 *
        deriv (D.relativeError (fun _ => W j) j) (D.reference j t)) atTop (𝓝 0) := by
  refine ⟨(hW j).2.2.1, ?_⟩
  have h := (hW j).2.2.2.mul_const u
  rw [zero_mul] at h
  refine h.congr fun t => ?_
  rw [div_mul_cancel₀ _ D.parameter_ne_zero]
  rfl

/-- Schwarz symmetry of a canonical family for a real geometry, on the whole domain. -/
theorem IsRealGeometry.eqOn_conj_of_canonical_family {u : ℝ} {D : Data (u : ℂ)}
    (hreal : IsRealGeometry D) {W : Fin 3 → ℂ → ℂ} (hW : D.IsCanonicalFamily W) :
    EqOn (W 0) (conj ∘ W 0 ∘ conj) D.domain ∧ EqOn (W 2) (conj ∘ W 1 ∘ conj) D.domain := by
  have h0 : EqOn (W 0) (conj ∘ W 0 ∘ conj) D.domain := by
    have hc := hreal.conj_solution (hW 0).1 (hW 0).2.1
    have ht := Data.tendsto_conj_of_tendsto (j := 0) (k := 0) hreal.first_branch_conj
      (fun t ht => (conj_eq_iff_im.mpr (hreal.reference_real t ht).1).symm)
      (hW.tendsto 0).1 (hW.tendsto 0).2
    exact D.eqOn_of_tendsto 0 (hW 0).1 hc.1 (hW 0).2.1 hc.2 (hW.tendsto 0).1 ht.1
      (hW.tendsto 0).2 ht.2
  have h2 : EqOn (W 2) (conj ∘ W 1 ∘ conj) D.domain := by
    have hc := hreal.conj_solution (hW 1).1 (hW 1).2.1
    have ht := Data.tendsto_conj_of_tendsto (j := 2) (k := 1) hreal.other_branches_conj
      hreal.reference_conj (hW.tendsto 1).1 (hW.tendsto 1).2
    exact D.eqOn_of_tendsto 2 (hW 2).1 hc.1 (hW 2).2.1 hc.2 (hW.tendsto 2).1 ht.1
      (hW.tendsto 2).2 ht.2
  exact ⟨h0, h2⟩

/-- Schwarz symmetry of a canonical family for a real geometry: the first solution is
real on the real axis and the other two are conjugate there. -/
theorem IsRealGeometry.symmetry_of_canonical_family {u : ℝ} {D : Data (u : ℂ)}
    (hreal : IsRealGeometry D) {W : Fin 3 → ℂ → ℂ} (hW : D.IsCanonicalFamily W) (x : ℝ) :
    (W 0 x).im = 0 ∧ W 2 x = conj (W 1 x) := by
  have hx := hreal.real_mem x
  obtain ⟨h0, h2⟩ := hreal.eqOn_conj_of_canonical_family hW
  refine ⟨conj_eq_iff_im.mp ?_, ?_⟩
  · have h := h0 hx
    simp only [Function.comp_apply, conj_ofReal] at h
    exact h.symm
  · rw [h2 hx]; simp


/-- On the negative axis, the cyclic identity with `δ₁₂ = 0`, `δ₂₀ = conj d`, `δ₀₁ = d` and
the conjugate symmetry give the real solution as twice a real part. -/
theorem IsRealGeometry.W_zero_eq_of_neg {u : ℝ} {D : Data (u : ℂ)} (hreal : IsRealGeometry D)
    {W : Fin 3 → ℂ → ℂ} (hsym : ∀ x : ℝ, W 2 x = conj (W 1 x)) {d : ℂ}
    (hcyc : ∀ x : ℝ, W 0 x + exp (-2 * π * I / 3) * (1 + conj d) * W 1 x +
      exp (2 * π * I / 3) * (1 + d) * W 2 x = 0) {x : ℝ} (hx : x < 0) :
    W 0 x = ((2 * |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
      ((exp (I * π / 4 - I * u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) *
        (1 + conj d) * (1 + D.relativeError W 1 x)).re : ℝ) := by
  have hne : D.sourceAmplitude 1 x ≠ 0 := by
    rw [hreal.negative_amplitude x hx]
    refine mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ?_ _).ne')
    exact abs_pos.mpr (hreal.coefficient_re_neg hx).ne
  set Φ : ℝ := ∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|
  set b : ℝ := |(D.coefficient x).re| ^ (-(1 : ℝ) / 4)
  set E := D.relativeError W 1 x
  have hW1 : W 1 x = exp (-π * I / 12) * b * exp (-(u : ℂ) * (I * Φ)) * (1 + E) := by
    rw [D.eq_mul_one_add_relativeError W 1 hne, hreal.negative_amplitude x hx,
      hreal.negative_phase x hx]
  have hconj : conj (exp (-2 * π * I / 3)) = exp (2 * π * I / 3) := by
    rw [← exp_conj]; congr 1; simp [map_div₀, conj_ofReal, map_ofNat]
  have hexp : exp (I * π / 4 - I * u * Φ) =
      -(exp (-2 * π * I / 3) * exp (-π * I / 12) * exp (-(u : ℂ) * (I * Φ))) := by
    rw [← exp_add, ← exp_add, ← mul_neg_one, ← exp_pi_mul_I, ← exp_add]
    congr 1; ring
  set Z := exp (-2 * π * I / 3) * (1 + conj d) * W 1 x
  have hZ : W 0 x = -Z + conj (-Z) := by
    have h := hcyc x
    rw [hsym x] at h
    simp only [Z, map_neg, map_mul, hconj, map_add, map_one, conj_conj]
    linear_combination h
  have hnegZ : -Z = (b : ℂ) * (exp (I * π / 4 - I * u * Φ) * (1 + conj d) * (1 + E)) := by
    rw [hexp]; simp only [Z, hW1]; ring
  rw [hZ, add_conj, hnegZ, re_ofReal_mul]
  push_cast
  ring


/-- The real part identity behind the amplitude-phase form of the real connection. -/
theorem amplitude_phase_real_part (b Φ u α ϑ p q : ℝ) :
    ((2 * b : ℝ) : ℂ) * ((exp (I * π / 4 - I * u * Φ) * ((1 + α : ℝ) * exp (-I * ϑ)) *
      ((1 + p : ℝ) * exp (-I * q))).re : ℝ) =
      ((2 * (1 + α) * (1 + p) * b * Real.sin (u * Φ + π / 4 + ϑ + q) : ℝ) : ℂ) := by
  have h : exp (I * π / 4 - I * u * Φ) * exp (-I * ϑ) * exp (-I * q) =
      exp (((π / 2 - (u * Φ + π / 4 + ϑ + q) : ℝ) : ℂ) * I) := by
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  have h' : exp (I * π / 4 - I * u * Φ) * ((1 + α : ℝ) * exp (-I * ϑ)) *
      ((1 + p : ℝ) * exp (-I * q)) = (((1 + α) * (1 + p) : ℝ) : ℂ) *
        exp (((π / 2 - (u * Φ + π / 4 + ϑ + q) : ℝ) : ℂ) * I) := by
    rw [← h]; push_cast; ring
  rw [h', re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
  push_cast
  ring

/-- The negative-axis limit of the real connection, from the twice-real-part form. -/
theorem IsRealGeometry.tendsto_W_zero_sub {u : ℝ} {D : Data (u : ℂ)}
    (hreal : IsRealGeometry D) {W : Fin 3 → ℂ → ℂ} {d : ℂ}
    (hW0 : ∀ x : ℝ, x < 0 → W 0 x = ((2 * |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
      ((exp (I * π / 4 - I * u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) *
        (1 + conj d) * (1 + D.relativeError W 1 x)).re : ℝ))
    (hE : Tendsto (fun x : ℝ => D.relativeError W 1 x) atBot (𝓝 0)) :
    Tendsto (fun x : ℝ =>
        (W 0 x).re * |(D.coefficient x).re| ^ ((1 : ℝ) / 4) -
          2 * (exp (I * π / 4 - I * u *
            (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) * (1 + conj d)).re)
              atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hE.norm.const_mul (2 * ‖1 + conj d‖))
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [hW0 x hx]
  set Y := exp (I * π / 4 - I * u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) *
    (1 + conj d) with hY
  have hb : |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) * |(D.coefficient x).re| ^ ((1 : ℝ) / 4)
      = 1 := by
    rw [neg_div, Real.rpow_neg (abs_nonneg _), inv_mul_cancel₀]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (hreal.coefficient_re_neg hx).ne) _).ne'
  have hYn : ‖Y‖ = ‖1 + conj d‖ := by
    rw [hY, norm_mul, norm_exp]; simp
  have key : (((2 * |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
      ((Y * (1 + D.relativeError W 1 x)).re : ℝ)).re * |(D.coefficient x).re| ^ ((1 : ℝ) / 4) -
      2 * Y.re = 2 * (Y * D.relativeError W 1 x).re := by
    rw [← ofReal_mul, ofReal_re, mul_add, mul_one, add_re]
    linear_combination 2 * (Y.re + (Y * D.relativeError W 1 x).re) * hb
  rw [key, Real.norm_eq_abs, abs_mul, abs_two]
  have h := abs_re_le_norm (Y * D.relativeError W 1 x)
  rw [norm_mul, hYn] at h
  linarith

/-- The complex three-solution relation gives the exact real amplitude-two connection,
its endpoint constant, and the source sharp amplitude/phase inequalities. The vanishing
hypotheses are actual relative errors of the canonical family, as in §14.1.
Olver, Chapter 13, (14.02)–(14.10). -/
theorem real_connection_of_canonical_family {u : ℝ} (hu : 0 < u)
    {D : Data (u : ℂ)} (hreal : IsRealGeometry D) {W : Fin 3 → ℂ → ℂ}
    (hW : D.IsCanonicalFamily W)
    (hvanish : Tendsto (D.relativeError W 1 ∘ D.reference 2) atTop (𝓝 0))
    (hnegative : ∀ j ∈ ({1, 2} : Set (Fin 3)),
      Tendsto (fun x : ℝ => D.relativeError W j x) atBot (𝓝 0)) :
    ∃ d : ℂ,
      Tendsto (D.relativeError W 1 ∘ D.reference 0) atTop (𝓝 d) ∧
      ‖d‖ ≤ (Real.exp (D.joinVariation 1 0 / u) - 1) / 2 ∧
      (∀ x : ℝ, (W 0 x).im = 0 ∧ W 2 x = conj (W 1 x)) ∧
      (∀ x : ℝ, x < 0 →
        W 0 x = ((2 * |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((exp (I * π / 4 - I * u *
            (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) *
              (1 + conj d) * (1 + D.relativeError W 1 x)).re : ℝ)) ∧
      Tendsto (fun x : ℝ =>
        (W 0 x).re * |(D.coefficient x).re| ^ ((1 : ℝ) / 4) -
          2 * (exp (I * π / 4 - I * u *
            (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re| : ℝ)) * (1 + conj d)).re)
              atBot (𝓝 0) ∧
      (‖d‖ ≤ 1 → ∃ α δ : ℝ, 0 ≤ 1 + α ∧ |α| ≤ ‖d‖ ∧
        |δ| ≤ Real.arcsin ‖d‖ ∧ Real.arcsin ‖d‖ ≤ π * ‖d‖ / 2 ∧
        ∀ x : ℝ, x < 0 → ‖D.relativeError W 1 x‖ ≤ 1 →
          ∃ p q : ℝ, 0 ≤ 1 + p ∧ |p| ≤ ‖D.relativeError W 1 x‖ ∧
            |q| ≤ Real.arcsin ‖D.relativeError W 1 x‖ ∧
            Real.arcsin ‖D.relativeError W 1 x‖ ≤ π * ‖D.relativeError W 1 x‖ / 2 ∧
            W 0 x = ((2 * (1 + α) * (1 + p) *
              |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) *
              Real.sin (u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) +
                π / 4 + δ + q) : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, hcyc⟩ := hW.connection_limits
  have hsym := hreal.symmetry_of_canonical_family hW
  obtain ⟨-, h2⟩ := hreal.eqOn_conj_of_canonical_family hW
  have h12 : δ 1 2 = 0 := tendsto_nhds_unique (hδ 1 2).2.2.1 hvanish
  have h20 : δ 2 0 = conj (δ 1 0) := by
    refine tendsto_nhds_unique (hδ 2 0).2.2.1 (Tendsto.congr' ?_
      (by simpa using (continuous_conj.tendsto _).comp (hδ 1 0).2.2.1))
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hrc : conj (D.reference 0 t) = D.reference 0 t :=
      conj_eq_iff_im.mpr (hreal.reference_real t ht).1
    have hmem : conj (D.reference 0 t) ∈ D.branchDomain 1 := by
      rw [hrc]; exact D.principalDomain_subset 0 1 (D.reference_mem 0 t ht)
    have hdom : D.reference 0 t ∈ D.domain := (D.branchDomain_subset 1 (hrc ▸ hmem)).1
    have he : D.relativeError W 2 (D.reference 0 t) =
        D.relativeError (fun _ => conj ∘ W 1 ∘ conj) 2 (D.reference 0 t) := by
      rw [Data.relativeError_def, Data.relativeError_def, h2 hdom]
    simp only [Function.comp_apply]
    rw [he, D.relativeError_conj hreal.other_branches_conj (W 1) hmem, hrc]
    rfl
  have hcyc' : ∀ x : ℝ, W 0 x + exp (-2 * π * I / 3) * (1 + conj (δ 1 0)) * W 1 x +
      exp (2 * π * I / 3) * (1 + δ 1 0) * W 2 x = 0 := fun x => by
    have h := hcyc x (hreal.real_mem x)
    rwa [h12, h20, (hδ 0 1).1, add_zero, one_mul] at h
  have hW0 := fun x (hx : x < 0) =>
    hreal.W_zero_eq_of_neg (fun x => (hsym x).2) hcyc' hx
  refine ⟨δ 1 0, (hδ 1 0).2.2.1, by simpa [abs_of_pos hu] using (hδ 1 0).2.2.2 (by decide),
    hsym, hW0, ?_, ?_⟩
  · exact hreal.tendsto_W_zero_sub hW0 (hnegative 1 (by simp))
  · intro hd1
    obtain ⟨α, ϑ, hα0, hαeq, hα, hϑ, hasin⟩ :=
      exists_amplitude_phase_error (ε := conj (δ 1 0)) (by rwa [norm_conj])
    rw [norm_conj] at hα hϑ hasin
    refine ⟨α, ϑ, hα0, hα, hϑ, hasin, fun x hx hE => ?_⟩
    obtain ⟨p, q, hp0, hpeq, hp, hq, hpasin⟩ := exists_amplitude_phase_error hE
    refine ⟨p, q, hp0, hp, hq, hpasin, ?_⟩
    rw [hW0 x hx, hαeq, hpeq]
    exact amplitude_phase_real_part _ _ _ _ _ _ _

/-- The selected real cosine solution has the exact growing-side relative error and
negative-side cosine phase. Its growing asymptotic alone would permit adding a recessive
solution; the definition here fixes that choice using the canonical complex solution.
Olver, Chapter 13, (14.11)–(14.13). -/
theorem cosine_connection_of_canonical_family {u : ℝ} (hu : 0 < u)
    {D : Data (u : ℂ)} (hreal : IsRealGeometry D) {W : Fin 3 → ℂ → ℂ}
    (hW : D.IsCanonicalFamily W)
    (hnegative : Tendsto (fun x : ℝ => D.relativeError W 1 x) atBot (𝓝 0)) :
    let C := fun x : ℝ => (exp (-π * I / 6) * W 1 x).re
    (∀ x : ℝ, 0 < x → C x = (D.coefficient x).re ^ (-(1 : ℝ) / 4) *
      Real.exp (u * (∫ t : ℝ in 0..x, Real.sqrt (D.coefficient t).re)) *
        (1 + (D.relativeError W 1 x).re)) ∧
    (∀ x : ℝ, x < 0 → ‖D.relativeError W 1 x‖ ≤ 1 → ∃ p q : ℝ,
      |p| ≤ ‖D.relativeError W 1 x‖ ∧ |q| ≤ Real.arcsin ‖D.relativeError W 1 x‖ ∧
      C x = (1 + p) * |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) *
        Real.cos (u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4 + q)) ∧
    Tendsto (fun x : ℝ => C x * |(D.coefficient x).re| ^ ((1 : ℝ) / 4) -
      Real.cos (u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4))
        atBot (𝓝 0) := by
  intro C
  refine ⟨fun x hx => ?_, fun x hx hε => ?_, ?_⟩
  · simp only [C, hreal.rotate_W_one_of_pos W hx, re_ofReal_mul, add_re, one_re]
  · obtain ⟨p, q, -, hpq, hp, hq, -⟩ := exists_amplitude_phase_error hε
    refine ⟨p, q, hp, hq, ?_⟩
    have h : exp (-(((u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4 : ℝ) : ℂ)
        * I)) * ((1 + p : ℝ) * exp (-I * q)) = ((1 + p : ℝ) : ℂ) *
        exp (((-(u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4 + q) : ℝ) :
          ℂ) * I) := by
      rw [mul_left_comm, ← exp_add]; push_cast; ring_nf
    simp only [C, hreal.rotate_W_one_of_neg W hx, mul_assoc, hpq, h, re_ofReal_mul,
      exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · refine squeeze_zero_norm' ?_ (by simpa using hnegative.norm)
    filter_upwards [eventually_lt_atBot 0] with x hx
    have hrot := hreal.rotate_W_one_of_neg W hx
    set θ := u * (∫ t : ℝ in x..0, Real.sqrt |(D.coefficient t).re|) + π / 4
    have hb : |(D.coefficient x).re| ^ (-(1 : ℝ) / 4) * |(D.coefficient x).re| ^ ((1 : ℝ) / 4)
        = 1 := by
      rw [neg_div, Real.rpow_neg (abs_nonneg _), inv_mul_cancel₀]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (hreal.coefficient_re_neg hx).ne) _).ne'
    have he : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    have key : C x * |(D.coefficient x).re| ^ ((1 : ℝ) / 4) - Real.cos θ =
        (exp (((-θ : ℝ) : ℂ) * I) * D.relativeError W 1 x).re := by
      simp only [C, hrot, he, mul_assoc, re_ofReal_mul, mul_add,
        mul_one, add_re, exp_ofReal_mul_I_re, Real.cos_neg]
      linear_combination (Real.cos θ + (exp (((-θ : ℝ) : ℂ) * I) *
        D.relativeError W 1 x).re) * hb
    rw [key, Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

end Complex.ThreeReferenceLiouvilleGreen
