/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Heun.Integral.Quadratures
public import DLMF.Heun.Integral.Kernels

/-!
# Solutions via quadratures, integral equations and representations (DLMF §31.8, §31.10)

## Main results

* `heun_hermiteDarboux`: finite-gap (Hermite–Darboux) solutions for half-odd-integer exponent
  parameters (31.8.1),
  `w_± = √Ψ exp(±(iν/2) ∫ t^{m₁}(t-1)^{m₂}(t-a)^{m₃}/(Ψ √(t(t-1)(t-a))) dt)` (31.8.2), with `Ψ`
  a polynomial solution of degree `g` in `λ = -4q` of the third-order equation for products of
  solutions (31.8.3).
* `heun_hermiteDarboux_example₁`, `heun_hermiteDarboux_example₂`: the examples 31.8.4–31.8.5.
* `heun_integral_typeI`: the Type I integral equation and representation, DLMF 31.10.1–31.10.6.
* `heun_kernel_typeI_angles`, `heun_kernel_typeI_separable`: the kernel equation in the
  variables 31.10.7 (31.10.8, sign corrected; from `heun_kernel_typeI_angles'` in
  `DLMF.Heun.KernelAngles`) and its separable solutions 31.10.9.
* `heun_kernel_example₁_pde`, `heun_integralEquation_example₁`, `heun_kernel_example₂_pde`:
  the kernels of Examples 1 and 2 (31.10.10, 31.10.11).
* `heun_integral_typeII`: the Type II double-integral representation, DLMF 31.10.12–31.10.16,
  from `heun_integral_typeII'` (in `DLMF.Heun.IntegralPath`).
* `heun_kernel_typeII_uvw`, `heun_kernel_typeII_cylinder`: the kernel equation in the variables
  31.10.17 (corrected) and 31.10.18, and its solutions 31.10.19 in cylinder functions.
* `heun_kernel_typeII_spherical`, `heun_kernel_typeII_separable`: the spherical form
  31.10.20–31.10.21 and its separable solutions 31.10.22–31.10.23 (corrected).
* `heun_integral_typeI'`: the Type I theorem without Fuchs's relation, by differentiation under
  the integral sign and the Lagrange identity `integral_heunOperator_comp_path`.
* `heun_kernel_typeII_uvw'`, `heun_kernel_typeII_spherical'`: the same changes of variables
  without the superfluous hypotheses; both are proved by the second-order chain rule for
  `(u, v, w) ↦ 𝒦(u, v, w)` along coordinate curves.

## Implementation notes

In §31.8 the square root and the integral are represented by arbitrary analytic branches
`S² = Ψ`, `G' = integrand` on an open set, so no branch choice is imposed. The remarks on
Hermite's Lamé solutions, the finite-gap property, the limit at the gap ends and Kovacic's
algorithm are not formalized.

The integral theorems of §31.10 are stated for a single-valued branch `ρ` of the weight on an
open set (any `ρ` with the logarithmic derivative of `t^{γ-1}(t-1)^{δ-1}(t-a)^{ε-1}`) and a `C¹`
path in that set, with the boundary terms 31.10.5 (31.10.15–31.10.16) equal at the two ends.
DLMF's Pochhammer-contour cases need continuation of the branches along the contour and are
covered only in the example statements via `continuedPathIntegral`.

Corrections to DLMF (numerical evidence with mpmath, complex parameters):

* **31.10.8**: the coefficient of `∂𝒦/∂φ` is `(2δ - 1) cot φ - (2ε - 1) tan φ`, not
  `(1 - 2δ) cot φ - (1 - 2ε) tan φ`. Evidence: the verified kernel 31.10.10 (it satisfies
  `(𝒟_z - 𝒟_t)𝒦 = 0` to `10⁻³²`) written in `(θ, φ)` via 31.10.7 satisfies the corrected
  equation to `10⁻³¹` and the printed one with residual `1.18` (`|𝒦| ≈ 0.056`); the product
  31.10.9 of the two P-symbol solutions likewise (`4·10⁻²⁹` vs `258`). The P-symbol 31.10.9
  (exponents `{0, 1-ε}` at `cos²φ = 0`) is consistent only with the corrected sign.
* **31.10.17**: `u = (stz/a)^{1/2}`, not `(stz)^{1/2}/a`. Evidence: with the printed `u`, the
  kernels `u^{2-2γ}`, `u²/(2γ) - v²/(2δ)` and 31.10.19 (all solutions of 31.10.18) violate
  31.10.14 (residuals `2.7·10⁻⁴`, `10⁻²`); with `u = (stz/a)^{1/2}` all three satisfy it to
  `10⁻³²`. (Only with this `u` is `u² + v² + w²` free of the cubic term `stz`.)
* **31.10.22–31.10.23**: the printed P-symbol `P{0,1,∞; 0,0,a; ½(3-γ), c, b; cos²θ}` violates
  Fuchs's relation (the exponents sum to `γ/2`, not `1`) and the printed separable kernel does
  not satisfy 31.10.21 (residual `1.23`). The corrected data, derived from the indicial
  equations of 31.10.21 and checked numerically (residual `3·10⁻³⁰`), are: exponent `1 - γ`
  (not `½(3-γ)`) at `0`; `p² + (α+β-γ)p - σ₂/4 = 0`; `a + b = α + β + 2p`;
  `ab = p² + (α+β)p - σ₁/4`; `c = γ - α - β - 2p`; the other relations of 31.10.23 are correct.
* **§31.10(i), Example 2**: the Fuchs–Frobenius solution at `∞` with exponent `α` is
  `z^{-α} Hl(1/a, q_m/a - α(β-ε) - (α/a)(β-δ); α, α-γ+1, α-β+1, δ; 1/z)` (31.3.10), not
  `z^{-α} Hl(1/a, q_m; …)` as printed: the printed function is not a solution of Heun's equation
  with accessory parameter `q_m` (ODE residual `2.9·10⁻³` at `z = 5 + 3i`). The representation
  itself is not formalized (along the contour the kernel's `₂F₁(…; a/(zt))` must be continued
  beyond its disk of convergence); its kernel equation is `heun_kernel_example₂_pde`.

Example 31.8.5 follows the correction of DLMF 1.0.7.

## Submodules

* `DLMF.Heun.Integral.Quadratures`.
* `DLMF.Heun.Integral.Kernels`.
-/
