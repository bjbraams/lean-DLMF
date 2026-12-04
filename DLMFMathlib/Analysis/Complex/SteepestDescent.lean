/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Regular level tangents, contour deformation and Gaussian saddle integrals

Temme, *Special Functions* (1996), Chapter 2, pp. 34–38.
The contour theorem retains an actual analytic homotopy and the two vanishing joining
integrals; the local quadratic coordinate alone supplies no deformation theorem.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology

namespace Complex

/-- A regular constant-imaginary-part level curve has tangent parallel to the gradient
of the real part, represented by the conjugate complex derivative.
Temme, Chapter 2, pp. 34–38. -/
theorem tangent_level_im_eq_real_mul_conj_deriv {φ : ℂ → ℂ} {γ : ℝ → ℂ}
    {t : ℝ} {v : ℂ} (hφ : DifferentiableAt ℂ φ (γ t))
    (hγ : HasDerivAt γ v t) (hlevel : ∀ᶠ s : ℝ in 𝓝 t, (φ (γ s)).im = (φ (γ t)).im)
    (hregular : deriv φ (γ t) ≠ 0) :
    ∃ c : ℝ, v = c * star (deriv φ (γ t)) := by
  set d := deriv φ (γ t)
  have hcomp : HasDerivAt (fun s => φ (γ s)) (d * v) t := HasDerivAt.comp t hφ.hasDerivAt hγ
  have him : HasDerivAt (fun s => (φ (γ s)).im) (d * v).im t :=
    (HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt hcomp :)
  have hzero : (d * v).im = 0 :=
    him.unique ((hasDerivAt_const t (φ (γ t)).im).congr_of_eventuallyEq hlevel)
  have hd : (Complex.normSq d : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hregular).ne'
  refine ⟨(d * v).re / Complex.normSq d, ?_⟩
  have hdv : d * v = ((d * v).re : ℂ) := Complex.ext (by simp) (by simp [hzero])
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hd, ← hdv, ← Complex.mul_conj,
    Complex.star_def]
  ring

/-- A holomorphic contour deformation with joining arcs tending to zero preserves
an ordinary improper integral. The homotopy is given concretely by `H(s,t)`, with
`s∈[0,1]` and `t∈ℝ`; both oriented joining integrals are explicitly retained.
Temme, Chapter 2, pp. 34–38. -/
theorem tendsto_integral_homotopy_of_joining_arcs_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (himage : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ∈ Ω)
    (hupper : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, R)) * deriv (fun u : ℝ => H (u, R)) s) atTop (𝓝 0))
    (hlower : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, -R)) * deriv (fun u : ℝ => H (u, -R)) s) atTop (𝓝 0))
    {L : ℂ} (hlimit : Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (1, t)) * deriv (fun u : ℝ => H (1, u)) t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (0, t)) * deriv (fun u : ℝ => H (0, u)) t) atTop (𝓝 L) := by
  sorry

end Complex

namespace Asymptotics

/-- The full Gaussian saddle expansion for an analytic amplitude with an integrable
Gaussian-weighted tail. This tail assumption implies exponentially negligible outer
pieces after increasing the Laplace parameter. Temme, Chapter 2, pp. 34–38. -/
theorem hasAsymptoticExpansion_integral_gaussian_of_analyticAt {g : ℝ → ℂ}
    (hg : AnalyticAt ℝ g 0) {c : ℝ} (hc : 0 < c)
    (hi : Integrable (fun u : ℝ => (_root_.Real.exp (-c * u ^ 2) : ℂ) * g u)) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (w : ℝ) => (w : ℂ) ^ (-((n : ℂ) + 1 / 2)))
      (fun n => (_root_.Real.sqrt (2 * π) : ℂ) * iteratedDeriv (2 * n) g 0 /
        (2 ^ n * (n.factorial : ℂ)))
      (fun w : ℝ => ∫ u : ℝ, (_root_.Real.exp (-w * u ^ 2 / 2) : ℂ) * g u) := by
  sorry

end Asymptotics
