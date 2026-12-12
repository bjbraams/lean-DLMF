/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Uniform.PhasesAndPolynomials
public import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMFMathlib.Algebra.Polynomial.AntiderivativeAtZero
import DLMFMathlib.Analysis.Calculus.InverseSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Olver's coefficients for the uniform expansions

The coefficient functions of Olver's uniform large-parameter expansions (DLMF §12.10), the
uniform expansion predicates and normalizers, the Temme polynomials, and the Airy turning-point
coordinate and its inverse.

## Main definitions

* `parabolicCylinderOlverA`, `parabolicCylinderOlverB`, `parabolicCylinderOlverATilde`,
  `parabolicCylinderOlverBTilde`, `parabolicCylinderOlverUBar`,
  `parabolicCylinderOlverVBar`: the coefficient functions of DLMF 12.10.8, 12.10.24, 12.10.27,
  12.10.30.
* `HasCylinderUniformExpansion`: an expansion in even reciprocal powers of `μ`, uniform over
  a set, along `parabolicCylinderUniformFilter`.
* `IsCylinderGNormalizer`, `IsCylinderGBarNormalizer`: the normalization conditions
  DLMF 12.10.14 and 12.10.28.
* `parabolicCylinderKappa`, `parabolicCylinderChi`: the oscillatory phases `μ²η(t) ∓ π/4` (DLMF
  12.10.22).
* `parabolicCylinderTau`, `parabolicCylinderTemmePolynomial`: Temme's coordinate and polynomials
  (DLMF 12.10.32–12.10.34).
* `parabolicCylinderZeta`, `parabolicCylinderInverseZeta`: the Airy turning-point coordinate and its
  inverse
  (DLMF 12.10.39).

## Main results

* `parabolicCylinder_negative_parameter_uniform`: the uniform expansions DLMF 12.10.3–12.10.6 with a
  normalizer satisfying DLMF 12.10.14.
* `parabolicCylinder_oscillatory_parameter_uniform`: the oscillatory expansions DLMF
  12.10.18–12.10.21.
* `parabolicCylinderTemmePolynomial_initial`, `parabolicCylinderTemmePolynomial_recurrence`: DLMF
  12.10.34 and 12.10.33.
* `CylinderTurningPoint.eq_airyCoord`, `CylinderTurningPoint.zeta_strictMonoOn`,
  `parabolicCylinderInverseZeta_spec`: properties of the turning-point coordinate (DLMF 12.10.39).

## Implementation notes

The coefficient functions use the principal complex branch of `(t² - 1)^{3s/2}`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

open Polynomial

/-- The exterior uniform coefficient U divided by `(t²-1)^(3s/2)` on the principal complex branch.
-/
@[expose,
  dlmf 12.10.E8]
def parabolicCylinderOlverA (s : ℕ) (t : ℝ) : ℂ :=
  (((parabolicCylinderOlverU s).eval t:ℝ):ℂ)/(t^2-1:ℂ)^(3*(s:ℂ)/2)

/-- The interior uniform coefficient U divided by `(1-t²)^(3s/2)` on the principal complex branch.
-/
@[expose,
  dlmf 12.10.E24]
def parabolicCylinderOlverATilde (s : ℕ) (t : ℝ) : ℂ :=
  (((parabolicCylinderOlverU s).eval t:ℝ):ℂ)/(1-t^2:ℂ)^(3*(s:ℂ)/2)

/-- The positive-parameter U coefficient obtained by substituting `-it` in the Olver polynomial
and multiplying by `i^s`. -/
@[expose,
  dlmf 12.10.E27]
def parabolicCylinderOlverUBar (s : ℕ) (t : ℝ) : ℂ :=
  I^s*aeval (-I*t) (parabolicCylinderOlverU s)

/-- The exterior derivative coefficient V divided by `(t²-1)^(3s/2)`. -/
@[expose,
  dlmf 12.10.E8]
def parabolicCylinderOlverB (s : ℕ) (t : ℝ) : ℂ :=
  (((parabolicCylinderOlverV s).eval t:ℝ):ℂ)/(t^2-1:ℂ)^(3*(s:ℂ)/2)

/-- The interior derivative coefficient V divided by `(1-t²)^(3s/2)`. -/
@[expose,
  dlmf 12.10.E24]
def parabolicCylinderOlverBTilde (s : ℕ) (t : ℝ) : ℂ :=
  (((parabolicCylinderOlverV s).eval t:ℝ):ℂ)/(1-t^2:ℂ)^(3*(s:ℂ)/2)

/-- The positive-parameter V coefficient obtained by substituting `-it` in the Olver polynomial
and multiplying by `i^s`. -/
@[expose,
  dlmf 12.10.E30]
def parabolicCylinderOlverVBar (s : ℕ) (t : ℝ) : ℂ :=
  I^s*aeval (-I*t) (parabolicCylinderOlverV s)

/-- The large-parameter limit uniform over `t ∈ S`, expressed as a filter on the pair `(μ,t)`. -/
@[expose]
def parabolicCylinderUniformFilter (S : Set ℝ) : Filter (ℝ × ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | p.2 ∈ S}

/-- A cylinder expansion in even reciprocal powers of `μ`, with the remainder after every
truncation bounded uniformly for `t ∈ S`. -/
@[expose]
def HasCylinderUniformExpansion (F : ℝ → ℝ → ℂ) (C : ℕ → ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ N : ℕ, (fun p : ℝ × ℝ => F p.1 p.2-∑ s ∈ Finset.range N, C s p.2/(p.1:ℂ)^(2*s))
      =O[parabolicCylinderUniformFilter S] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))

/-- The normalization condition for the negative-parameter cylinder expansion, with the prescribed
Gamma coefficient series relative to `parabolicCylinderH`. -/
@[expose,
  dlmf 12.10.E14]
def IsCylinderGNormalizer (g : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, (fun μ : ℝ => g μ/parabolicCylinderH μ-1-1/2*∑ j ∈ Finset.range N,
      parabolicCylinderGammaCoeff (j+1)/(μ^2/2:ℂ)^(j+1))
      =O[atTop] (fun μ : ℝ => (μ:ℂ)^(-(2*(N+1):ℤ)))

/-- There is a cylinder normalizer for which U and its derivative have full uniform
reciprocal-power expansions in the exterior region `t ≥ 1+δ`. -/
@[dlmf 12.10.E3, dlmf 12.10.E4, dlmf 12.10.E5, dlmf 12.10.E6, dlmf 12.10.E14]
theorem parabolicCylinder_negative_parameter_uniform  :
    ∃ g : ℝ → ℂ, IsCylinderGNormalizer g ∧ ∀ δ : ℝ, 0 < δ →
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
            (μ*t*Real.sqrt 2)/(g μ*exp (-μ^2*parabolicCylinderXi t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => parabolicCylinderOlverA s t) (Ici (1+δ)) ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderUDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(-(μ:ℂ)/Real.sqrt 2*g μ*(t^2-1:ℂ)^(1/4:ℂ)*exp (-μ^2*parabolicCylinderXi
            t)))
        (fun s t => parabolicCylinderOlverB s t) (Ici (1+δ)) ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderV (-μ^2/2)
        (μ*t*Real.sqrt 2)/(2*g μ/Gamma (1/2+μ^2/2)*exp (μ^2*parabolicCylinderXi
            t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => (-1)^s*parabolicCylinderOlverA s t) (Ici (1+δ)) ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderVDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(Real.sqrt 2*μ*g μ/Gamma (1/2+μ^2/2)*(t^2-1:ℂ)^(1/4:ℂ)*exp
            (μ^2*parabolicCylinderXi t)))
        (fun s t => (-1)^s*parabolicCylinderOlverB s t) (Ici (1+δ)) := by
  sorry

/-- The oscillatory cylinder phase `μ² η(t) - π/4`. -/
@[expose,
  dlmf 12.10.E22]
def parabolicCylinderKappa (μ t : ℝ) : ℝ :=
  μ^2*parabolicCylinderEta t-π/4

/-- The companion oscillatory cylinder phase `μ² η(t) + π/4`. -/
@[expose,
  dlmf 12.10.E22]
def parabolicCylinderChi (μ t : ℝ) : ℝ :=
  μ^2*parabolicCylinderEta t+π/4

/-- There is a cylinder normalizer giving simultaneous sine and cosine expansions of U, V and
their derivatives, uniformly on closed subintervals of `(-1,1)`. -/
@[dlmf 12.10.E18, dlmf 12.10.E19, dlmf 12.10.E20, dlmf 12.10.E21]
theorem parabolicCylinder_oscillatory_parameter_uniform  :
    ∃ g : ℝ → ℂ, IsCylinderGNormalizer g ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ,
        (fun p : ℝ × ℝ => parabolicCylinderU (-p.1^2/2)
            (p.1*p.2*Real.sqrt 2)/(2*g p.1/(1-p.2^2:ℂ)^(1/4:ℂ))-∑ s ∈
        Finset.range N, Real.cos (parabolicCylinderKappa p.1 p.2+s*π/2)*parabolicCylinderOlverATilde
            s p.2/(p.1:ℂ)^(2*s))
        =O[parabolicCylinderUniformFilter (Icc (-1+δ) (1-δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))
            ∧
        (fun p : ℝ × ℝ => parabolicCylinderUDeriv (-p.1^2/2)
        (p.1*p.2*Real.sqrt 2)/(p.1*Real.sqrt 2*g p.1*(1-p.2^2:ℂ)^(1/4:ℂ))-∑ s ∈ Finset.range N,
        Real.sin (parabolicCylinderKappa p.1 p.2+s*π/2)*parabolicCylinderOlverBTilde s
            p.2/(p.1:ℂ)^(2*s))
        =O[parabolicCylinderUniformFilter (Icc (-1+δ) (1-δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))
            ∧
        (fun p : ℝ × ℝ => parabolicCylinderV (-p.1^2/2)
        (p.1*p.2*Real.sqrt 2)/(2*g p.1/(Gamma (1/2+p.1^2/2)*(1-p.2^2:ℂ)^(1/4:ℂ)))-∑ s ∈
        Finset.range N, Real.cos (parabolicCylinderChi p.1 p.2+s*π/2)*parabolicCylinderOlverATilde s
            p.2/(p.1:ℂ)^(2*s))
        =O[parabolicCylinderUniformFilter (Icc (-1+δ) (1-δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))
            ∧
        (fun p : ℝ × ℝ => parabolicCylinderVDeriv (-p.1^2/2)
        (p.1*p.2*Real.sqrt 2)/(p.1*Real.sqrt 2*g p.1*(1-p.2^2:ℂ)^(1/4:ℂ)/Gamma (1/2+p.1^2/2))-∑ s ∈
        Finset.range N, Real.sin (parabolicCylinderChi p.1 p.2+s*π/2)*parabolicCylinderOlverBTilde s
            p.2/(p.1:ℂ)^(2*s))
        =O[parabolicCylinderUniformFilter (Icc (-1+δ) (1-δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))
            := by
  sorry

/-- The positive-parameter cylinder normalizer condition, with the alternating Gamma coefficient
expansion of `g(μ) μ√2 H(μ)`. -/
@[expose,
  dlmf 12.10.E28]
def IsCylinderGBarNormalizer (g : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, (fun μ : ℝ => g μ*μ*Real.sqrt 2*parabolicCylinderH μ-1-1/2*∑ j ∈ Finset.range N,
      (-1)^(j+1)*parabolicCylinderGammaCoeff (j+1)/(μ^2/2:ℂ)^(j+1)) =O[atTop] (fun μ : ℝ =>
          (μ:ℂ)^(-(2*(N+1):ℤ)))

-- `parabolicCylinder_positive_parameter_uniform` (DLMF 12.10.25, 12.10.29) is stated and proved in
-- `DLMF/ParabolicCylinder/UniformLG2.lean`.

/-- The auxiliary exterior coordinate `(t/√(t²-1)-1)/2` for the uniform cylinder coefficient
recurrence. -/
@[expose,
  dlmf 12.10.E32]
def parabolicCylinderTau (t : ℝ) : ℝ :=
  (t/Real.sqrt (t^2-1)-1)/2

/-- Temme polynomials, with an explicit derivative-integral recursion. -/
@[expose]
def parabolicCylinderTemmePolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | s+1 => -C 4*X^2*(X+1)^2*derivative (parabolicCylinderTemmePolynomial s)-C
      (1/4:ℝ)*antiderivative
             ((C 20*X^2+C 20*X+C 3)*parabolicCylinderTemmePolynomial s)

/-- DLMF 12.10.34: `φ₁(τ) = -τ(20τ² + 30τ + 9)/12` and `φ₂(τ) = τ²(6160τ⁴ + 18480τ³ + 19404τ² +
8028τ + 945)/288`. -/
@[dlmf 12.10.E34]
theorem parabolicCylinderTemmePolynomial_initial  :
    parabolicCylinderTemmePolynomial 1=-C (1/12:ℝ)*X*(C 20*X^2+C 30*X+C 9) ∧
        parabolicCylinderTemmePolynomial 2=C (1/288:ℝ)*X^2*(C 6160*X^4+C 18480*X^3+C 19404*X^2+C
            8028*X+C 945) := by
  have h1 : parabolicCylinderTemmePolynomial 1 = -C (1/12:ℝ)*X*(C 20*X^2+C 30*X+C 9) := by
    rw [parabolicCylinderTemmePolynomial, parabolicCylinderTemmePolynomial, antiderivative_eq
        (P := C (20/3:ℝ)*X^3 + C 10*X^2 + C 3*X)]
    · apply Polynomial.funext; intro r; simp; ring
    · apply Polynomial.funext; intro r; simp; ring
    · simp
  refine ⟨h1, ?_⟩
  rw [show (2:ℕ) = 1 + 1 from rfl, parabolicCylinderTemmePolynomial, h1,
    antiderivative_eq (P := -C (1/12:ℝ) *
        (C (400/6:ℝ)*X^6 + C 200*X^5 + C 210*X^4 + C 90*X^3 + C (27/2:ℝ)*X^2))]
  · apply Polynomial.funext; intro r; simp; ring
  · apply Polynomial.funext; intro r; simp; ring
  · simp

/-- DLMF 12.10.33: `φ_{s+1}(τ) = -4τ²(τ + 1)² φₛ'(τ) - ¼ ∫₀^τ (20u² + 20u + 3) φₛ(u) du`. -/
@[dlmf 12.10.E33]
theorem parabolicCylinderTemmePolynomial_recurrence (s : ℕ) (τ : ℝ) :
    (parabolicCylinderTemmePolynomial (s+1)).eval τ=-4*τ^2*(τ+1)^2*(derivative
        (parabolicCylinderTemmePolynomial s)).eval τ-1/4*∫ u : ℝ in
        0..τ, (20*u^2+20*u+3)*(parabolicCylinderTemmePolynomial s).eval u := by
  set q := (C 20*X^2+C 20*X+C 3)*parabolicCylinderTemmePolynomial s
  have hint : ∫ u : ℝ in 0..τ, (20*u^2+20*u+3)*(parabolicCylinderTemmePolynomial s).eval u =
      (antiderivative q).eval τ := by
    have : ∀ u : ℝ, (20*u^2+20*u+3)*(parabolicCylinderTemmePolynomial s).eval u = q.eval u := fun u
        => by simp [q]
    simp_rw [this]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => (antiderivative q).eval
        u)
      (fun u _ =>
          by simpa [derivative_antiderivative] using (antiderivative q).hasDerivAt u)
      (q.continuous.intervalIntegrable _ _), eval_zero_antiderivative, sub_zero]
  rw [hint, parabolicCylinderTemmePolynomial]
  simp [q]

-- `parabolicCylinderU_temme_uniform` (DLMF 12.10.31) is stated and proved in
-- `DLMF/ParabolicCylinder/UniformLG2.lean`.

/-- The real Airy turning-point coordinate, positive for `t ≥ 1` and negative for `t < 1`, defined
from the exterior and interior cylinder phases. -/
@[expose,
  dlmf 12.10.E39]
def parabolicCylinderZeta (t : ℝ) : ℝ :=
  if 1 ≤ t then (3/2*parabolicCylinderXi t)^(2/3:ℝ) else -(3/2*parabolicCylinderEta t)^(2/3:ℝ)

/-- Inverse turning-point coordinate; its domain and uniqueness are asserted separately. -/
@[expose]
def parabolicCylinderInverseZeta (ζ : ℝ) : ℝ :=
  Classical.epsilon (fun t : ℝ => -1 < t ∧ parabolicCylinderZeta t=ζ)

/-- `ξ' = √(t²-1)` (DLMF 12.10.7). -/
theorem CylinderTurningPoint.hasDerivAt_xi {t : ℝ} (ht : 1 < t) :
    HasDerivAt parabolicCylinderXi (Real.sqrt (t^2-1)) t := by
  have hy : 0 < t^2-1 := by nlinarith
  set r := Real.sqrt (t^2-1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hr2 : r^2 = t^2-1 := Real.sq_sqrt hy.le
  have h1 : HasDerivAt (fun t : ℝ => t^2-1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (t^2-1)) (2*t / (2 * r)) t := h1.sqrt hy.ne'
  have htr : 0 < t + r := by linarith
  have hl : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t^2-1)))
      ((1 + 2*t/(2*r)) / (t + r)) t :=
    ((hasDerivAt_id t).add hs).log htr.ne'
  have := (((hasDerivAt_id t).mul hs).sub hl).div_const 2
  have e : parabolicCylinderXi = fun x => ((((id : ℝ → ℝ) * fun t : ℝ => Real.sqrt (t^2-1)) -
      fun t : ℝ => Real.log (t + Real.sqrt (t^2-1))) : ℝ → ℝ) x / 2 := by
    funext x; simp [parabolicCylinderXi]
  rw [e]
  convert this using 1
  simp only [id]
  field_simp
  rw [← hr]
  nlinarith [hr2]

/-- `η' = -√(1-t²)` (DLMF 12.10.23). -/
theorem CylinderTurningPoint.hasDerivAt_eta {t : ℝ} (ht : -1 < t) (ht1 : t < 1) :
    HasDerivAt parabolicCylinderEta (-Real.sqrt (1-t^2)) t := by
  have hy : 0 < 1-t^2 := by nlinarith
  set r := Real.sqrt (1-t^2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hr2 : r^2 = 1-t^2 := Real.sq_sqrt hy.le
  have h1 : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2)) (-(2*t) / (2 * r)) t := h1.sqrt hy.ne'
  have ha := Real.hasDerivAt_arccos ht.ne' ht1.ne
  have := ((ha.sub ((hasDerivAt_id t).mul hs))).div_const 2
  have e : parabolicCylinderEta = fun x =>
      (Real.arccos x - ((id : ℝ → ℝ) * fun t : ℝ => Real.sqrt (1-t^2)) x) / 2 := by
    funext x; simp [parabolicCylinderEta]
  rw [e]
  convert this using 1
  simp only [id]
  rw [← hr]
  field_simp
  nlinarith [hr2]

/-- `η` is continuous. -/
theorem CylinderTurningPoint.continuous_eta : Continuous parabolicCylinderEta := by
  unfold parabolicCylinderEta; fun_prop

/-- `ξ` is continuous on `[1, ∞)`. -/
theorem CylinderTurningPoint.continuousOn_xi : ContinuousOn parabolicCylinderXi (Ici 1) := by
  intro t ht
  have ht : (1:ℝ) ≤ t := ht
  have h0 : 0 < t + Real.sqrt (t^2-1) := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  unfold parabolicCylinderXi
  have hs : Continuous fun t : ℝ => Real.sqrt (t^2-1) := by fun_prop
  exact (((continuous_id.mul hs).continuousAt).sub
    ((continuous_id.add hs).continuousAt.log h0.ne')).div_const 2

/-- `ξ(t) = ∫₁ᵗ √(s²-1) ds`. -/
theorem CylinderTurningPoint.xi_eq_integral {t : ℝ} (ht : 1 ≤ t) :
    parabolicCylinderXi t = ∫ s in (1:ℝ)..t, Real.sqrt ((s - 1) * (s + 1)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (CylinderTurningPoint.continuousOn_xi.mono Icc_subset_Ici_self)
    (fun s hs => by
      rw [show (s - 1) * (s + 1) = s^2 - 1 by ring]; exact CylinderTurningPoint.hasDerivAt_xi hs.1)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [parabolicCylinderXi]

/-- `η(t) = ∫ₜ¹ √(1-s²) ds`. -/
theorem CylinderTurningPoint.eta_eq_integral {t : ℝ} (ht : -1 ≤ t) (ht1 : t ≤ 1) :
    parabolicCylinderEta t = ∫ s in t..1, Real.sqrt ((1 - s) * (s + 1)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1
    CylinderTurningPoint.continuous_eta.continuousOn
    (fun s hs => by
      have := CylinderTurningPoint.hasDerivAt_eta (lt_of_le_of_lt ht hs.1) hs.2
      rwa [show 1 - s^2 = (1 - s) * (s + 1) by ring] at this)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_neg] at h
  have h1 : parabolicCylinderEta 1 = 0 := by simp [parabolicCylinderEta]
  linarith

/-- On `[-1, ∞)` the turning-point coordinate of DLMF 12.10.39 is the Airy coordinate of
`t² - 1 = (t - 1)(t + 1)`. -/
theorem CylinderTurningPoint.eq_airyCoord {t : ℝ} (ht : -1 ≤ t) :
    parabolicCylinderZeta t = DoubleZeroSqrt.airyCoord (fun s => s + 1) 1 t := by
  rcases lt_trichotomy t 1 with h | h | h
  · rw [DoubleZeroSqrt.airyCoord_of_gt _ h, parabolicCylinderZeta,
      CylinderTurningPoint.eta_eq_integral ht h.le]
    simp only [not_le.2 h, ↓reduceIte]
  · subst h; simp [parabolicCylinderZeta, parabolicCylinderXi, DoubleZeroSqrt.airyCoord]
  · rw [DoubleZeroSqrt.airyCoord_of_lt _ h, parabolicCylinderZeta,
      CylinderTurningPoint.xi_eq_integral h.le]
    simp only [h.le, ↓reduceIte]

/-- `ζ` is continuous on `[-1, ∞)`. -/
theorem CylinderTurningPoint.continuousOn_zeta : ContinuousOn parabolicCylinderZeta (Ici (-1)) :=
  (DoubleZeroSqrt.continuous_airyCoord (continuous_id.add continuous_const) 1).continuousOn.congr
    fun _ ht => CylinderTurningPoint.eq_airyCoord ht

/-- `η` decreases strictly on `[-1, 1]`. -/
theorem CylinderTurningPoint.eta_strictAntiOn : StrictAntiOn parabolicCylinderEta (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      CylinderTurningPoint.continuous_eta.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(CylinderTurningPoint.hasDerivAt_eta ht.1 ht.2).deriv, neg_lt_zero]
  exact Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])

/-- `ξ` increases strictly on `[1, ∞)`. -/
theorem CylinderTurningPoint.xi_strictMonoOn : StrictMonoOn parabolicCylinderXi (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) CylinderTurningPoint.continuousOn_xi ?_
  intro t ht
  rw [interior_Ici] at ht
  have ht : (1:ℝ) < t := ht
  rw [(CylinderTurningPoint.hasDerivAt_xi ht).deriv]
  exact Real.sqrt_pos.2 (by nlinarith)

/-- `ξ(1) = 0`. -/
theorem CylinderTurningPoint.xi_one : parabolicCylinderXi 1 = 0 := by simp [parabolicCylinderXi]
/-- `η(1) = 0`. -/
theorem CylinderTurningPoint.eta_one : parabolicCylinderEta 1 = 0 := by simp [parabolicCylinderEta]

/-- `ζ` increases strictly on `[-1, ∞)`. -/
theorem CylinderTurningPoint.zeta_strictMonoOn : StrictMonoOn parabolicCylinderZeta (Ici (-1)) := by
  intro a ha b hb hab
  have ha : (-1:ℝ) ≤ a := ha
  have hb : (-1:ℝ) ≤ b := hb
  have e23 : (0:ℝ) < 2/3 := by norm_num
  by_cases hb1 : 1 ≤ b
  · have hxb : 0 ≤ parabolicCylinderXi b := by
      rcases hb1.lt_or_eq with h | h
      · exact (CylinderTurningPoint.xi_one ▸ CylinderTurningPoint.xi_strictMonoOn
            (le_refl (1:ℝ)) hb1 h).le
      · rw [← h, CylinderTurningPoint.xi_one]
    by_cases ha1 : 1 ≤ a
    · simp only [parabolicCylinderZeta, ha1, hb1, ↓reduceIte]
      have hxa : 0 ≤ parabolicCylinderXi a := by
        rcases ha1.lt_or_eq with h | h
        · exact (CylinderTurningPoint.xi_one ▸ CylinderTurningPoint.xi_strictMonoOn
              (le_refl (1:ℝ)) ha1 h).le
        · rw [← h, CylinderTurningPoint.xi_one]
      exact Real.rpow_lt_rpow (by positivity)
        (by linarith [CylinderTurningPoint.xi_strictMonoOn ha1 hb1 hab]) e23
    · simp only [parabolicCylinderZeta, ha1, hb1, ↓reduceIte]
      have hea : 0 < parabolicCylinderEta a := CylinderTurningPoint.eta_one ▸
        CylinderTurningPoint.eta_strictAntiOn ⟨ha, (not_le.1 ha1).le⟩
            ⟨by norm_num, le_refl _⟩ (not_le.1 ha1)
      have := Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 3/2 * parabolicCylinderEta a) (2/3)
      have := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 3/2 * parabolicCylinderXi b) (2/3)
      linarith
  · have ha1 : ¬ 1 ≤ a := fun h => hb1 (h.trans hab.le)
    simp only [parabolicCylinderZeta, ha1, hb1, ↓reduceIte, neg_lt_neg_iff]
    have hb1' : b < 1 := not_le.1 hb1
    have heb : 0 < parabolicCylinderEta b := CylinderTurningPoint.eta_one ▸
      CylinderTurningPoint.eta_strictAntiOn ⟨hb, hb1'.le⟩ ⟨by norm_num, le_refl _⟩ hb1'
    exact Real.rpow_lt_rpow (by positivity)
      (by linarith [CylinderTurningPoint.eta_strictAntiOn ⟨ha, (hab.trans hb1').le⟩
            ⟨hb, hb1'.le⟩ hab]) e23

/-- `ζ(-1) = -(3π/4)^{2/3}`. -/
theorem CylinderTurningPoint.zeta_neg_one : parabolicCylinderZeta (-1) = -(3*π/4)^(2/3:ℝ) := by
  simp only [parabolicCylinderZeta, show ¬ (1:ℝ) ≤ -1
      by norm_num, ↓reduceIte, parabolicCylinderEta, Real.arccos_neg_one]
  congr 2
  norm_num; ring

/-- A crude lower bound `ξ(t) ≥ (t-1)²/2`. -/
theorem CylinderTurningPoint.xi_ge {t : ℝ} (ht : 1 ≤ t) : (t - 1)^2/2 ≤ parabolicCylinderXi t := by
  rw [CylinderTurningPoint.xi_eq_integral ht]
  have h : ∫ s in (1:ℝ)..t, (s - 1) = (t - 1)^2/2 := by
    simp [intervalIntegral.integral_sub]; ring
  rw [← h]
  refine intervalIntegral.integral_mono_on ht (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
  exact Real.le_sqrt_of_sq_le (by nlinarith [hs.1])

/-- An exponent identity used for `ζ'`. -/
lemma CylinderTurningPoint.rpow_sub_one_sq_mul_rpow_eq_one {A : ℝ} (hA : 0 < A) :
    (A ^ (2/3 - 1 : ℝ)) ^ 2 *
    A ^ (2/3 : ℝ) = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]; norm_num

/-- Away from the turning point, `ζ' = d > 0` with `d² ζ = t² - 1`. -/
theorem CylinderTurningPoint.hasDerivAt_zeta {t : ℝ} (ht : -1 < t) (ht1 : t ≠ 1) :
    ∃ d : ℝ, 0 < d ∧ d^2 * parabolicCylinderZeta t = t^2 - 1 ∧ HasDerivAt parabolicCylinderZeta d t
        := by
  rcases lt_or_gt_of_ne ht1 with h | h
  · have hη : 0 < parabolicCylinderEta t := CylinderTurningPoint.eta_one ▸
      CylinderTurningPoint.eta_strictAntiOn ⟨ht.le, h.le⟩ ⟨by norm_num, le_refl _⟩ h
    have hA : 0 < 3/2 * parabolicCylinderEta t := by positivity
    have hr : 0 < Real.sqrt (1 - t^2) := Real.sqrt_pos.2 (by nlinarith)
    have hd := (((CylinderTurningPoint.hasDerivAt_eta ht h).const_mul (3/2)).rpow_const
      (p := 2/3) (Or.inl hA.ne')).neg
    refine ⟨-((3/2 * -Real.sqrt (1 - t^2)) * (2/3) * (3/2 * parabolicCylinderEta t) ^ (2/3 - 1 :
        ℝ)), ?_, ?_, ?_⟩
    · have := Real.rpow_pos_of_pos hA (2/3 - 1); nlinarith
    · have e := CylinderTurningPoint.rpow_sub_one_sq_mul_rpow_eq_one hA
      have hs := Real.sq_sqrt (show 0 ≤ 1 - t^2 by nlinarith)
      simp only [parabolicCylinderZeta, show ¬ 1 ≤ t from not_le.2 h, ↓reduceIte]
      linear_combination (-(1 - t^2)) * e +
        (-(((3/2 * parabolicCylinderEta t) ^ (2/3 - 1 : ℝ)) ^ 2 * (3/2 * parabolicCylinderEta t) ^
            (2/3 : ℝ))) * hs
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      simp only [parabolicCylinderZeta, show ¬ 1 ≤ s from not_le.2 hs, ↓reduceIte, Pi.neg_apply]
  · have hξ : 0 < parabolicCylinderXi t :=
        CylinderTurningPoint.xi_one ▸ CylinderTurningPoint.xi_strictMonoOn (le_refl (1:ℝ)) h.le h
    have hA : 0 < 3/2 * parabolicCylinderXi t := by positivity
    have hr : 0 < Real.sqrt (t^2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have hd := ((CylinderTurningPoint.hasDerivAt_xi h).const_mul (3/2)).rpow_const (p := 2/3)
        (Or.inl hA.ne')
    refine ⟨(3/2 * Real.sqrt (t^2 - 1)) * (2/3) * (3/2 * parabolicCylinderXi t) ^ (2/3 - 1 : ℝ), ?_,
        ?_, ?_⟩
    · have := Real.rpow_pos_of_pos hA (2/3 - 1); positivity
    · have e := CylinderTurningPoint.rpow_sub_one_sq_mul_rpow_eq_one hA
      have hs := Real.sq_sqrt (show 0 ≤ t^2 - 1 by nlinarith)
      simp only [parabolicCylinderZeta, h.le, ↓reduceIte]
      linear_combination (t^2 - 1) * e +
        (((3/2 * parabolicCylinderXi t) ^ (2/3 - 1 : ℝ)) ^ 2 * (3/2 * parabolicCylinderXi t) ^ (2/3
            : ℝ)) * hs
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp only [parabolicCylinderZeta, (le_of_lt hs : (1:ℝ) ≤ s), ↓reduceIte]

/-- DLMF 12.10.39: for `ζ > -(3π/4)^{2/3}`, `t = parabolicCylinderInverseZeta ζ` is the unique
`t > -1` with `ζ(t)
= ζ`. -/
@[dlmf 12.10.E39]
theorem parabolicCylinderInverseZeta_spec {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    -1 < parabolicCylinderInverseZeta ζ ∧ parabolicCylinderZeta (parabolicCylinderInverseZeta ζ)=ζ ∧
        ∀ t : ℝ, -1 < t → parabolicCylinderZeta t=ζ →
        t=parabolicCylinderInverseZeta ζ := by
  have hex : ∃ t : ℝ, -1 < t ∧ parabolicCylinderZeta t = ζ := by
    obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ ζ ≤ parabolicCylinderZeta T := by
      rcases le_or_gt ζ 0 with h | h
      · exact ⟨1, le_refl _, by simp [parabolicCylinderZeta, CylinderTurningPoint.xi_one]; exact h⟩
      · set c := ζ ^ (3/2:ℝ)
        have hc : 0 ≤ c := by positivity
        refine ⟨2 + 2*c, by linarith, ?_⟩
        have h2 := CylinderTurningPoint.xi_ge (show (1:ℝ) ≤ 2 + 2*c by linarith)
        simp only [parabolicCylinderZeta, show (1:ℝ) ≤ 2 + 2*c by linarith, ↓reduceIte]
        have h3 : c ≤ 3/2 * parabolicCylinderXi (2 + 2*c) := by nlinarith
        calc ζ = c ^ (2/3:ℝ) := by
              rw [← Real.rpow_mul h.le]; norm_num
          _ ≤ _ := Real.rpow_le_rpow hc h3 (by norm_num)
    have hIVT := intermediate_value_Icc (show (-1:ℝ) ≤ T by linarith)
      (CylinderTurningPoint.continuousOn_zeta.mono Icc_subset_Ici_self)
    obtain ⟨t, ht, hft⟩ := hIVT ⟨by rw [CylinderTurningPoint.zeta_neg_one]; exact hζ.le, hT⟩
    refine ⟨t, lt_of_le_of_ne ht.1 ?_, hft⟩
    rintro rfl
    rw [CylinderTurningPoint.zeta_neg_one] at hft
    linarith
  have hs := Classical.epsilon_spec hex
  refine ⟨hs.1, hs.2, fun t ht htz => ?_⟩
  exact CylinderTurningPoint.zeta_strictMonoOn.injOn (le_of_lt ht) (le_of_lt hs.1)
      (htz.trans hs.2.symm)

/-- `parabolicCylinderInverseZeta` is a left inverse of `parabolicCylinderZeta` on `(-1, ∞)`. -/
theorem CylinderTurningPoint.inverse_zeta {t : ℝ} (ht : -1 < t) : parabolicCylinderInverseZeta
    (parabolicCylinderZeta t) = t := by
  have hc : -(3*π/4)^(2/3:ℝ) < parabolicCylinderZeta t := by
    rw [← CylinderTurningPoint.zeta_neg_one];
        exact CylinderTurningPoint.zeta_strictMonoOn (le_refl (-1:ℝ)) ht.le ht
  exact ((parabolicCylinderInverseZeta_spec hc).2.2 t ht rfl).symm

end DLMF.Confluent

end
