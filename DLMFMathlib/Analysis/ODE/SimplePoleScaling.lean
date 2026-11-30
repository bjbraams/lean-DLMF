/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.ODE.TurningPointCoordinates
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Parameter scaling and the intrinsic cut at a simple pole

Olver, *Asymptotics and Special Functions*, Chapter 13, §§5–6,
pp. 487–491. The normalized coordinate is the square
of the action, so its derivative at the pole is four times the residue.
The scaled perturbation retains the double-pole exponent coefficient.
-/

@[expose] public noncomputable section
open Complex Set Filter
open scoped Topology
namespace ODE.SimplePoleScaling

/-- The perturbation after the dilation zeta=u²*x, for nonzero u. -/
def perturbation (ψ : ℂ → ℂ) (u z : ℂ) : ℂ := ψ (z / u ^ 2) / u ^ 2

/-- The defining parameter-dilated perturbation. -/
theorem perturbation_def (ψ : ℂ → ℂ) (u z : ℂ) :
    perturbation ψ u z = ψ (z / u ^ 2) / u ^ 2 := rfl

/-- Dilation converts the large-parameter simple-pole equation to unit
parameter without changing the double-pole coefficient. Olver, Chapter 13, §5.
The identity is a residual identity, so it applies before assuming the ODE. -/
theorem dilated_residual {W : ℂ → ℂ} {u z ν : ℂ} (hu : u ≠ 0) (hz : z ≠ 0)
    (hW : ContDiffAt ℂ 2 W (z / u ^ 2)) (ψ : ℂ → ℂ) :
    let V := fun t => W (t / u ^ 2)
    deriv (deriv V) z -
      (1 / (4 * z) + (ν ^ 2 - 1) / (4 * z ^ 2) + perturbation ψ u z / z) * V z =
      u⁻¹ ^ 4 * (deriv (deriv W) (z / u ^ 2) -
        (u ^ 2 / (4 * (z / u ^ 2)) +
          (ν ^ 2 - 1) / (4 * (z / u ^ 2) ^ 2) + ψ (z / u ^ 2) / (z / u ^ 2)) *
            W (z / u ^ 2)) := by
  have hinner : deriv (fun t : ℂ => t / u ^ 2) = fun _ => 1 / u ^ 2 := by
    funext t
    simpa only [id_eq] using ((hasDerivAt_id t).div_const (u ^ 2)).deriv
  have hchain := iteratedDeriv_comp_two (f := fun t : ℂ => t / u ^ 2) (x := z) hW
    (contDiffAt_id.div_const (u ^ 2) : ContDiffAt ℂ 2 (fun t : ℂ => t / u ^ 2) z)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def,
    hinner, deriv_const, mul_zero, add_zero] at hchain
  dsimp only
  rw [hchain]
  dsimp only [perturbation]
  field_simp [hu, hz]

/-- The principal cut is the inverse image of the negative action-square ray.
Its initial tangent is -1/(4*u²*F(z0)), not a cut imposed independently of the
pole residue. Olver, Chapter 13, §5, pp. 487–488. -/
theorem exists_local_principalCut_parameterization {F : ℂ → ℂ} {z₀ u : ℂ}
    (hF : AnalyticAt ℂ F z₀) (hFzero : F z₀ ≠ 0) (hu : u ≠ 0) :
    ∃ ζ X : ℂ → ℂ, ∃ ε : ℝ, 0 < ε ∧ AnalyticAt ℂ ζ z₀ ∧ AnalyticAt ℂ X 0 ∧
      ζ z₀ = 0 ∧ deriv ζ z₀ = 4 * u ^ 2 * F z₀ ∧ X 0 = z₀ ∧
      (fun z => (z - z₀) * deriv ζ z ^ 2) =ᶠ[𝓝 z₀]
        (fun z => 4 * u ^ 2 * F z * ζ z) ∧
      (fun z => X (ζ z)) =ᶠ[𝓝 z₀] id ∧
      (∀ t : ℝ, 0 < t → t < ε → ζ (X (-t)) = -t ∧ (sqrt (ζ (X (-t)))).re = 0) ∧
      Tendsto (fun t : ℝ => (X (-t) - z₀) / t) (𝓝[>] 0)
        (𝓝 (-(4 * u ^ 2 * F z₀)⁻¹)) := by
  have hc : (4 : ℂ) * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  obtain ⟨ζ, X, hζ, hX, hζzero, hd0, hXzero, heq, hright, hleft⟩ :=
    Complex.exists_analytic_simplePole_liouville_coordinate hF hFzero hc
  have hne : (4 : ℂ) * u ^ 2 * F z₀ ≠ 0 := mul_ne_zero hc hFzero
  have hζX : AnalyticAt ℂ ζ (X 0) := by simpa only [hXzero] using hζ
  have hcomp := (hζX.differentiableAt.hasDerivAt.comp 0 hX.differentiableAt.hasDerivAt).deriv
  simp only [Function.comp_def] at hcomp
  have hi := hright.deriv_eq
  rw [hcomp, deriv_id, hXzero, hd0] at hi
  have hdX : deriv X 0 = (4 * u ^ 2 * F z₀)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hne).2
    simpa only [mul_comm] using hi
  have hXreal : HasDerivAt (fun t : ℝ => X t) (deriv X 0) 0 := by
    simpa only [ofReal_zero] using hX.differentiableAt.hasDerivAt.comp_ofReal
  have hXneg : HasDerivAt (fun t : ℝ => X (-t)) (-(deriv X 0)) 0 := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
      exact (hasDerivAt_id (0 : ℝ)).neg
    have ho : HasDerivAt (fun t : ℝ => X t) (deriv X 0) ((fun t : ℝ => -t) 0) := by
      simpa only [neg_zero] using hXreal
    simpa only [Function.comp_def, ofReal_neg, neg_smul, one_smul] using ho.scomp 0 hneg
  have htangent : Tendsto (fun t : ℝ => (X (-t) - z₀) / t) (𝓝[>] 0)
      (𝓝 (-(4 * u ^ 2 * F z₀)⁻¹)) := by
    simpa only [zero_add, neg_zero, ofReal_zero, hXzero, Complex.real_smul,
      ofReal_inv, div_eq_mul_inv, mul_comm, hdX] using hXneg.tendsto_slope_zero_right
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hright
  refine ⟨ζ, X, ε, hε, hζ, hX, hζzero, hd0, hXzero, heq, hleft, ?_, htangent⟩
  intro t ht htε
  have hmem : (-t : ℂ) ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg, norm_real,
      Real.norm_of_nonneg ht.le] using htε
  have he : ζ (X (-t)) = -t := hball hmem
  refine ⟨he, ?_⟩
  rw [he]
  simp only [← ofReal_neg, Complex.re_sqrt_ofReal,
    Real.sqrt_eq_zero_of_nonpos (by linarith : -t ≤ 0)]

end ODE.SimplePoleScaling
