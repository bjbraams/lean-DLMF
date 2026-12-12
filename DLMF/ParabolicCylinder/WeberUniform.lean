/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Uniform.ExpansionData
public import DLMF.ParabolicCylinder.Weber.Solutions
public import DLMF.Airy.Basic.Definitions
import DLMF.ParabolicCylinder.TurningPoint

/-!
# Uniform expansions of the Weber function `W(a,x)` (DLMF §12.14)

This file states the parameter scaling of the oscillatory Weber equation and the uniform
large-parameter expansions of `W(a,x)`, in elementary functions away from the turning points
and in Airy functions near them.

## Main definitions

* `parabolicCylinderWSigma`, `parabolicCylinderWSigmaBar`: the uniform phases `μ²ξ(t) + π/4` and
  `μ²ξ̄(t) + π/4`
  (DLMF 12.14.27, 12.14.36).
* `parabolicCylinderWOlverL`: the rotated cylinder normalizer (DLMF 12.14.28).
* `IsCylinderLNormalizer`: the normalizer expansion in reciprocal fourth powers of `μ`
  (DLMF 12.14.29–12.14.30).

## Main results

* `parabolicCylinderW_parameter_scaling`: the scaled equation DLMF 12.14.24.
* `parabolicCylinderW_elementary_uniform`: the elementary-function expansions DLMF
  12.14.25–12.14.26,
  12.14.31, 12.14.34–12.14.35.
* `parabolicCylinderW_airy_uniform`: the Airy-type expansions DLMF 12.14.32–12.14.33.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Confluent

/-- DLMF 12.14.24: `w(t) = W(μ²/2, μt√2)` satisfies `w'' = μ⁴ (1 - t²) w`. -/
@[dlmf 12.14.E24]
theorem parabolicCylinderW_parameter_scaling (μ : ℝ) (z : ℂ) :
    iteratedDeriv 2 (fun t : ℂ => parabolicCylinderW (μ^2/2) (μ*t*Real.sqrt 2))
        z=(μ:ℂ)^4*(1-z^2)*parabolicCylinderW (μ^2/2)
        (μ*z*Real.sqrt 2) := by
  have hs2 : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hf : Differentiable ℂ (parabolicCylinderW (μ^2/2)) := fun w => (hasDerivAt_parabolicCylinderW
      _ w).differentiableAt
  have hf2 : Differentiable ℂ (deriv (parabolicCylinderW (μ^2/2))) := by
    rw [deriv_parabolicCylinderW]; exact fun w => (hasDerivAt_parabolicCylinderWDeriv _
        w).differentiableAt
  have e : (fun t : ℂ => parabolicCylinderW (μ^2/2) (μ*t*Real.sqrt 2)) = fun t =>
      parabolicCylinderW (μ^2/2) ((μ*Real.sqrt 2)*t) := by
    funext t; ring_nf
  rw [e, iteratedDeriv_two_comp_const_mul hf hf2, show (μ:ℂ)*z*Real.sqrt 2 =
      (μ*Real.sqrt 2)*z by ring,
    show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_parabolicCylinderW,
    (hasDerivAt_parabolicCylinderWDeriv _ _).deriv]
  push_cast
  linear_combination (μ:ℂ)^4 * parabolicCylinderW (μ^2/2) ((μ*Real.sqrt 2)*z) *
      (1/2 - ((Real.sqrt 2:ℂ)^2+2)*z^2/4) * hs2

/-- The exterior uniform Weber phase `μ² ξ(t) + π/4`. -/
@[expose,
  dlmf 12.14.E27]
def parabolicCylinderWSigma (μ t : ℝ) : ℝ :=
  μ^2*parabolicCylinderXi t+π/4

/-- The positive-parameter uniform Weber phase `μ² ξBar(t) + π/4`. -/
@[expose,
  dlmf 12.14.E36]
def parabolicCylinderWSigmaBar (μ t : ℝ) : ℝ :=
  μ^2*parabolicCylinderXiBar t+π/4

/-- The rotated cylinder normalizer, including its exponential and Gamma-phase factors, used in
the uniform Weber expansions. -/
@[expose,
  dlmf 12.14.E28]
def parabolicCylinderWOlverL (g : ℂ → ℂ) (μ : ℝ) : ℂ :=
  Real.sqrt 2*exp (π*μ^2/8)*exp (I*(parabolicCylinderGammaPhase (μ^2/2)/2-π/8))*g (μ*exp (-π*I/4))

/-- The Weber normalizer expansion in reciprocal fourth powers of `μ`, with the first three
coefficients fixed by DLMF normalization. -/
@[expose,
  dlmf 12.14.E29, dlmf 12.14.E30]
def IsCylinderLNormalizer (l : ℝ → ℂ) (c : ℕ → ℂ) : Prop :=
  c 0=1 ∧ c 1=-1/1152 ∧ c 2=-16123/39813120 ∧ ∀ N : ℕ,
      (fun μ : ℝ => l μ/(2^(1/4:ℂ)*(μ:ℂ)^(-1/2:ℂ))-∑ s ∈ Finset.range N, c s/(μ:ℂ)^(4*s)) =O[atTop]
      (fun μ : ℝ => (μ:ℂ)^(-(4*N:ℤ)))

/-- DLMF 12.14.25–12.14.26, 12.14.31, 12.14.34–12.14.35: the uniform expansions of `W(±μ²/2, ±μt√2)`
and of `W'(-μ²/2, μt√2)` for large `μ`, in terms of elementary functions: in `t ≥ 1 + δ` with the
phase `σ(μ, t)` and the coefficients `Aₖ(t)`; in `-1 + δ ≤ t ≤ 1 - δ` with `e^{μ²η(t)}` and `Ãₛ(t)`;
and for all real `t` with negative parameter, with `σ̄(μ, t)` and the polynomials `ūₖ`, `v̄ₖ`. Each
remainder after `N` terms is `O(μ^{-2N})` uniformly, with the normalizing constants `l(μ)` of DLMF
12.14.28. -/
@[dlmf 12.14.E25, dlmf 12.14.E26, dlmf 12.14.E31, dlmf 12.14.E34, dlmf 12.14.E35]
theorem parabolicCylinderW_elementary_uniform  :
    ∃ g : ℂ → ℂ, ∃ c : ℕ → ℂ, IsCylinderGNormalizer (fun μ : ℝ => g μ) ∧
        IsCylinderLNormalizer (parabolicCylinderWOlverL g) c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
        let l:=parabolicCylinderWOlverL g;
        (∀ N : ℕ, (fun p : ℝ × ℝ =>
        parabolicCylinderW (p.1^2/2) (1*p.1*p.2*Real.sqrt 2)/(2^(-1/2:ℂ)*exp (-π*p.1^2/4)*l
        p.1/(p.2^2-1:ℂ)^(1/4:ℂ))-∑ k ∈ Finset.range N,
        Real.cos (parabolicCylinderWSigma p.1 p.2+k*π/2)*parabolicCylinderOlverA k
            p.2/(p.1:ℂ)^(2*k))
        =O[parabolicCylinderUniformFilter (Ici (1+δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))) ∧
        (∀ N : ℕ, (fun p : ℝ × ℝ =>
        parabolicCylinderW (p.1^2/2) (-1*p.1*p.2*Real.sqrt 2)/(2^(1/2:ℂ)*exp (π*p.1^2/4)*l
        p.1/(p.2^2-1:ℂ)^(1/4:ℂ))-∑ k ∈ Finset.range N,
        Real.sin (parabolicCylinderWSigma p.1 p.2+k*π/2)*parabolicCylinderOlverA k
            p.2/(p.1:ℂ)^(2*k))
        =O[parabolicCylinderUniformFilter (Ici (1+δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))) ∧
        (HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderW (μ^2/2)
        (μ*t*Real.sqrt 2)/(l μ*exp (μ^2*parabolicCylinderEta t)/(Real.sqrt 2*exp
            (π*μ^2/4)*(1-t^2:ℂ)^(1/4:ℂ))))
        (fun s t => (-1)^s*parabolicCylinderOlverATilde s t) (Icc (-1+δ) (1-δ))) ∧
        (∀ N : ℕ, (fun p : ℝ × ℝ =>
        parabolicCylinderW (-p.1^2/2) (p.1*p.2*Real.sqrt 2)/(l p.1/(p.2^2+1:ℂ)^(1/4:ℂ))-∑ k ∈
            Finset.range N,
        Real.cos (parabolicCylinderWSigmaBar p.1 p.2+k*π/2)*parabolicCylinderOlverUBar k
        p.2/((p.2^2+1:ℂ)^(3*(k:ℂ)/2)*(p.1:ℂ)^(2*k))) =O[parabolicCylinderUniformFilter univ]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))) ∧
        (∀ N : ℕ, (fun p : ℝ × ℝ =>
        (deriv (parabolicCylinderW (-p.1^2/2)))
        (p.1*p.2*Real.sqrt 2)/(-(p.1:ℂ)/Real.sqrt 2*l p.1*(p.2^2+1:ℂ)^(1/4:ℂ))-∑ k ∈ Finset.range N,
        Real.sin (parabolicCylinderWSigmaBar p.1 p.2+k*π/2)*parabolicCylinderOlverVBar k
        p.2/((p.2^2+1:ℂ)^(3*(k:ℂ)/2)*(p.1:ℂ)^(2*k))) =O[parabolicCylinderUniformFilter univ]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))) := by
  sorry

open DLMF.Airy

/-- DLMF 12.14.32–12.14.33: the Airy-type uniform expansions of `W(μ²/2, ±μt√2)` and of their
derivatives for large `μ`, uniformly in `t ≥ -1 + δ` (`0 < δ < 2`): `W` is approximated by
`Bi(-μ^{4/3}ζ) ∑ₖ (-1)ᵏ Aₖ(ζ)/μ^{4k} + Bi'(-μ^{4/3}ζ) μ^{-8/3} ∑ₖ (-1)ᵏ Bₖ(ζ)/μ^{4k}`, with
remainders `O(μ^{-4N})` relative to the Airy envelope. -/
@[dlmf 12.14.E32, dlmf 12.14.E33]
theorem parabolicCylinderW_airy_uniform  :
    ∃ g : ℂ → ℂ, ∃ c : ℕ → ℂ, IsCylinderGNormalizer (fun μ : ℝ => g μ) ∧
        IsCylinderLNormalizer (parabolicCylinderWOlverL g) c ∧ ∀ δ : ℝ, 0 < δ → δ < 2 → ∀ N : ℕ,
        let l:=parabolicCylinderWOlverL g;
        ((fun p : ℝ × ℝ => let μ:=p.1; let t:=p.2; let ζ:=parabolicCylinderZeta t;
        let u : ℂ:=-((μ^(4/3:ℝ):ℝ):ℂ)*ζ;
        parabolicCylinderW (μ^2/2) (1*μ*t*Real.sqrt 2)/(Real.sqrt π*(μ:ℂ)^(1/3:ℂ)*l
        μ/(2^(1/2:ℂ)*exp (1*π*μ^2/4))*parabolicCylinderPhi
        ζ)-(airyBi u*(∑ k ∈ Finset.range N, (-1)^k*parabolicCylinderAiryA k
            ζ/(μ:ℂ)^(4*k))+airyBiDeriv
        u/(μ:ℂ)^(8/3:ℂ)*(∑ k ∈ Finset.range N, (-1)^k*parabolicCylinderAiryB k ζ/(μ:ℂ)^(4*k))))
        =O[parabolicCylinderUniformFilter (Ici (-1+δ))]
        (fun p : ℝ × ℝ => p.1^(-(4*N:ℝ))*(‖airyBi
        (-((p.1^(4/3:ℝ):ℝ):ℂ)*parabolicCylinderZeta p.2)‖+p.1^(-8/3:ℝ)*‖airyBiDeriv
        (-((p.1^(4/3:ℝ):ℝ):ℂ)*parabolicCylinderZeta p.2)‖))) ∧
        ((fun p : ℝ × ℝ => let μ:=p.1; let t:=p.2; let ζ:=parabolicCylinderZeta t;
        let u : ℂ:=-((μ^(4/3:ℝ):ℝ):ℂ)*ζ;
        parabolicCylinderW (μ^2/2) (-1*μ*t*Real.sqrt 2)/(Real.sqrt π*(μ:ℂ)^(1/3:ℂ)*l
        μ/(2^(-1/2:ℂ)*exp (-1*π*μ^2/4))*parabolicCylinderPhi
        ζ)-(airyAi u*(∑ k ∈ Finset.range N, (-1)^k*parabolicCylinderAiryA k
            ζ/(μ:ℂ)^(4*k))+airyAiDeriv
        u/(μ:ℂ)^(8/3:ℂ)*(∑ k ∈ Finset.range N, (-1)^k*parabolicCylinderAiryB k ζ/(μ:ℂ)^(4*k))))
        =O[parabolicCylinderUniformFilter (Ici (-1+δ))]
        (fun p : ℝ × ℝ => p.1^(-(4*N:ℝ))*(‖airyAi
        (-((p.1^(4/3:ℝ):ℝ):ℂ)*parabolicCylinderZeta p.2)‖+p.1^(-8/3:ℝ)*‖airyAiDeriv
        (-((p.1^(4/3:ℝ):ℝ):ℂ)*parabolicCylinderZeta p.2)‖))) := by
  sorry

end DLMF.Confluent
