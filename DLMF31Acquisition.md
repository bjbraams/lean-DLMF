# DLMF Chapter 31 acquisition: Heun Functions

> Source paths and current layout notes were refreshed on 2026-10-30; generated per-entry
> statuses follow the compiled ledger refresh. Dated acquisition and proof counts
> describe their original batches.

This acquisition covers the definitions, numbered formulas and analytical assertions in prose
of [DLMF Chapter 31](https://dlmf.nist.gov/31), §§31.1–31.15, version 1.2.8, checked on
2026-10-26 (agent ACQ31). The applications §§31.16–31.17 and the computation section §31.18
are excluded; the pure mathematics of §31.16 is listed below. The Lean code is in
`DLMF/Heun/` (namespace `DLMF.Heun`, helper prefix `h31_`); the modules, in import order, are
[Basic](DLMF/Heun/Basic.lean) (all definitions),
[Equation](DLMF/Heun/Basic/Equation.lean) (§31.2(i)–(iii), (v); 31.10.4),
[LocalSolutions](DLMF/Heun/LocalSolutions.lean) (§31.3),
[HeunFunctions](DLMF/Heun/HeunFunctions.lean) (§§31.4–31.5, 31.9),
[Hypergeometric](DLMF/Heun/Hypergeometric.lean) (§31.7(i), §31.11),
[DoublyPeriodic](DLMF/Heun/DoublyPeriodic.lean) (§31.2(iv), §31.7(ii)),
[Integral](DLMF/Heun/Integral.lean) (§31.8, §31.10),
[Confluent](DLMF/Heun/Confluent.lean) (§31.12) and
[Fuchsian](DLMF/Heun/Fuchsian.lean) (§§31.14–31.15).

**Current layout (2026-10-30).**
`DLMF.Heun.Basic` contains the canonical definitions and uses Mathlib and TauCeti's
continuation definitions. The theorem developments use the foundation and import their
required result APIs explicitly. The hypergeometric and integral developments use the
Riemann-equation API, including the P-symbol operator `riemannNormalOperator`;
`DoublyPeriodic` uses Jacobi special-value and analytic-property
results together with Weierstrass invariant and relation theorems. There are no upstream
Heun-function pointers; Mathlib supplies the Gauss function `ordinaryHypergeometric`.

**Status after proof round 1 (2026-10-26).** Direct admissions in DLMF/Heun fell from 72 to 43. Proved: convergence of Hl and that it solves Heun's equation, the singularities, exponents, normal forms and homographies of §31.2, the local solutions of §31.3 (confirming DLMF's corrected 31.3.10–11), 31.3.13, the confluent forms' singularities and the Jacobi form. The normal form 31.14.3–5 gained the hypothesis that the singular points are distinct after a proved counterexample. Many results are proved only from the flagged existence theorems; see REVIEW.md, "Proof round 1 for Chapters 28–31 (2026-10-26)".

**Status after proof round 2 (2026-10-26).** Direct admissions in DLMF/Heun fell from 43 to 28. Proved: Heun polynomials 31.5.2 and that they solve the equation, 31.4.1 (from the admitted continuation lemma), the reductions 31.7.2–3, §31.7(ii) (Lamé, even and odd), the Fuchsian normal form 31.14.3–5, the Stieltjes equilibrium and critical-point results 31.15.2, 31.15.4, the Hermite–Darboux examples 31.8.4–5, and the kernel identities 31.10.9, 31.10.19 and the corrected 31.10.22–23. 31.11.2 was corrected after a proved counterexample (the errata report (reports/DLMFErrata.tex) (b)) and proved. 31.7.4 was false on the acquired domain (three components; numerical evidence); by user decision it now carries the phase condition |ph(1 − (3/2 − i√3/2)z)| < π/6 selecting the component containing 0 (errata report (b)); still admitted. See REVIEW.md, "Proof round 2 for Chapters 28–31 (2026-10-26)".

**Counts.** §§31.2–31.15 have 110 numbered equations (31.11.E3_1 and 31.11.E3_2 counted
separately); §31.1 is notation only and §31.13 consists of references only. In scope: all
110. Covered: all 110 by project declarations. In addition 11 prose IDs (31.2.i, 31.2.v,
31.3.i, 31.4, 31.5, 31.7.ii, 31.11.iii, 31.11.iv, 31.15.i, 31.15.ii, 31.15.iii) carry tags.
121 DLMF IDs are tagged on 139 declarations. The 168 declarations of `DLMF/Heun/` are 63
definitions (all in `Basic`), 32 proved theorems (of which 8 untagged helpers), 1 theorem
proved from admissions (`heun_lame`) and 72 direct admissions. Excluded: §31.16 and §31.17
(12 numbered equations, excluded: application), §31.18 (excluded: computation).

Module admissions (`grep -cE 'by sorry|:= sorry|^\s*(·\s*)?sorry\s*$|exact sorry'`) and
declarations:

- [Basic](DLMF/Heun/Basic.lean): 0 admissions; 63 definitions.
- [Equation](DLMF/Heun/Basic/Equation.lean): 12 admissions; 15 theorems: 3 proved, 12 admitted.
- [LocalSolutions](DLMF/Heun/LocalSolutions.lean): 11 admissions; 16 theorems: 5 proved,
  11 admitted.
- [HeunFunctions](DLMF/Heun/HeunFunctions.lean): 9 admissions; 10 theorems: 1 proved,
  9 admitted.
- [Hypergeometric](DLMF/Heun/Hypergeometric.lean): 10 admissions; 19 theorems: 9 proved,
  10 admitted.
- [DoublyPeriodic](DLMF/Heun/DoublyPeriodic.lean): 4 admissions; 6 theorems: 1 proved,
  1 proved from admissions, 4 admitted.
- [Integral](DLMF/Heun/Integral.lean): 14 admissions; 14 theorems, all admitted.
- [Confluent](DLMF/Heun/Confluent.lean): 3 admissions; 5 theorems: 2 proved, 3 admitted.
- [Fuchsian](DLMF/Heun/Fuchsian.lean): 9 admissions; 20 theorems: 11 proved, 9 admitted.

## Domains, conventions and source corrections

- Second-order equations are `IsLinearODE2On p r w s` (`w'' + p w' + r w = 0` on `s`, with
  genuine differentiability, so totalized derivatives cannot make a nonsolution satisfy the
  equation). Heun's equation 31.2.1 is `IsHeunSolutionOn a q α β γ δ ε`, with `ε` explicit;
  Fuchs's relation `α + β + 1 = γ + δ + ε` is a hypothesis of the theorems that need it, and
  `heunEpsilon` gives the determined `ε`. Singularity classification uses the general API of
  `DLMFMathlib.Analysis.ODE.Singularities` (`heunODECoeff` indexes the coefficients as `r, p`);
  Poincaré ranks of irregular singularities are `HasIrregularRankAtInfinity` and
  `HasIrregularRankAt` (untagged definitions in `Basic`).
- `Hl(a, q; α, β, γ, δ; z)` (31.3.1) is `heunLocal`, the `tsum` of `heunLocalCoeff`, whose
  recurrence 31.3.3 divides by `R_j = a(j+1)(j+γ)`; the division is totalized, so the series
  is DLMF's only for `γ ∉ {0, -1, -2, …}` and `a ≠ 0`, which the theorems assume. The
  convergence radius `min(1, |a|)` is `heunLocalRadius`. DLMF's `Hl(0, 0; …)` is not defined
  by 31.3.1 with `a = 0`; it is acquired in its two readings (`a → 0` limit and `ε = 0`), see
  31.7.1.
- Heun functions (31.4): `IsHeunFunctionOn` (31.4.3) treats the two finite singular points
  `s₁, s₂`; `s = ∞` is not covered. `IsHeunEigenvalue01` is the eigenvalue condition for the
  pair `(0, 1)`, and `heunFunction01` (31.4.1) is **defined by choice**: an analytic function
  on `|z| < |a|` agreeing with `Hl` near `0` (unique by the identity theorem), `0` if none
  exists. DLMF's index `m` is not modelled: the eigenvalue `q_m` itself is the argument, and
  the infinitude and discreteness of the eigenvalues is a separate (admitted) theorem.
  `heunContinuedFractionApprox` gives the continued fraction 31.4.2 by finite truncations.
- Heun polynomials (31.5): `heunPolyMatrix` is the tridiagonal matrix of 31.5.1 and
  `heunPoly` the polynomial 31.5.2.
- Contour integrals: `pochhammerLoop p₁ p₂ ζ` is the Pochhammer contour
  `(p₁+, p₂+, p₁-, p₂-)` made of four circles through the base point `ζ`;
  `continuedPathIntegral` (31.9.2, 31.10.1) is **defined by choice** of the TauCeti analytic
  continuation of the integrand's germ along the path (the continued values are unique); the
  integral is `0` if no continuation exists. Branches of `t^{γ-1}(t-1)^{δ-1}(t-a)^{ε-1}` are
  `localBranchCpow`, principal at the start of the contour. The double integral 31.9.5 is
  stated in factorized form (a product of two contour integrals).
- Hypergeometric expansions (31.11): `heunHypergeometricK/L/M` (31.11.6–31.11.8, with DLMF's `λ` written
  `lam`), `heunHypergeometricP5` and `heunHypergeometricP6` (the two choices 31.11.3 of `P_j`), `heunHypergeometricCoeff` (the
  recurrence 31.11.5) and `heunHypergeometricContinuedFractionApprox` (31.11.13). Type I series are stated for
  principal-branch `P_j`; for the pairs 31.11.15–31.11.17 only the general form 31.11.3 is
  acquired (with principal-branch `P_j^6` the Type II series is not a constant multiple of the
  `(0,1)` Heun function: the ratio varies with `z`; this is a remark on branches, not a claimed
  erratum).
- §31.8 and §31.10 are stated for arbitrary analytic branches of square roots and primitives
  (`S² = Ψ`, `R² = z(z-1)(z-a)`, `G' = integrand`) on an open set, or for a single-valued
  branch `ρ` of the weight given by its logarithmic derivative and a `C¹` path whose
  concomitant (31.10.5–31.10.6, 31.10.15–31.10.16) takes equal values at both ends. No
  branch is imposed. 31.8.1–31.8.3 are stated for `m_k ∈ ℕ` as in DLMF.
- Stieltjes polynomials (31.15): with `N + 1` real points `a_0 < ⋯ < a_N` (DLMF's `N`), the box
  `Q` has `N` factors and DLMF's count `(n+N-2 choose N-2)` reads `(n+N-1 choose N-1)`.
  `stieltjesPoly` (`S_𝐦`) is **defined by choice** when the polynomial with the prescribed zero
  distribution exists uniquely (`0` otherwise). Completeness of the products 31.15.8 in
  `L²_ρ(Q)` is stated as: a function orthogonal to all products vanishes a.e. on `Q`.
- Stronger than DLMF: 31.2.3 `A + B + C = 0` holds without Fuchs's relation
  (`heunNormal_A_add_B_add_C`); 31.3.12 and 31.7.1 hold for all `z` (the totalized series
  agree termwise); 31.14.4 `∑ q̃_j = -∑ q_j` with no condition on the `a_j`; 31.15.7 holds
  whenever `S(a_j) ≠ 0` (DLMF assumes 31.15.5–31.15.6).
- DLMF's own errata already applied in version 1.2.8 are followed (31.8.5 as corrected in
  1.0.7; the sign of 31.12.3 as corrected in 1.0.7).

Source corrections found in this acquisition (numerical evidence with mpmath at complex
parameters; scripts in the agent's scratch directory, not part of the project):

- **31.10.8**: the coefficient of `∂𝒦/∂φ` should be `(2δ-1)cot φ - (2ε-1)tan φ`; DLMF prints
  `(1-2δ)cot φ - (1-2ε)tan φ`. The kernel 31.10.10, which satisfies `(𝒟_z - 𝒟_t)𝒦 = 0` to
  `10⁻³²`, written in `(θ, φ)` by 31.10.7 satisfies the corrected equation to `10⁻³¹` and the
  printed one with residual `1.18` (`|𝒦| ≈ 0.056`); the separable product 31.10.9 of the two
  P-symbol solutions gives `4·10⁻²⁹` against `258`. The P-symbol 31.10.9 (exponents
  `{0, 1-ε}` at `cos²φ = 0`) is consistent only with the corrected sign. Acquired corrected
  (`heun_kernel_typeI_angles`, `heun_kernel_typeI_separable`).
- **31.10.17**: `u = (stz/a)^{1/2}`, not `(stz)^{1/2}/a`. With the printed `u` the kernels
  `u^{2-2γ}`, `u²/(2γ) - v²/(2δ)` and 31.10.19 (all solutions of 31.10.18) violate 31.10.14
  (residuals `2.7·10⁻⁴` and `10⁻²`); with the corrected `u` all three satisfy it to `10⁻³²`.
  Only with this `u` does the cubic term `stz` cancel in `u² + v² + w²`. Acquired corrected
  (`heun_kernel_typeII_uvw`).
- **31.10.22–31.10.23**: the printed P-symbol `P{0,1,∞; 0,0,a; ½(3-γ), c, b; cos²θ}` violates
  Fuchs's relation (its exponents sum to `γ/2`, not `1`) and the printed separable kernel does
  not satisfy 31.10.21 (residual `1.23`). The corrected data, derived from the indicial
  equations of 31.10.21 and checked numerically (residual `3·10⁻³⁰`): exponent `1-γ` at `0`;
  `p² + (α+β-γ)p - σ₂/4 = 0`; `a + b = α + β + 2p`; `ab = p² + (α+β)p - σ₁/4`;
  `c = γ - α - β - 2p`. The relations `m² + 2(α+β)m - σ₁ = 0`, `a' + b' = δ + ε - 1` and
  `a'b' = -σ₂/4` are correct as printed. Acquired corrected (`heun_kernel_typeII_separable`).
- **§31.10(i), Example 2**: `z^{-α}Hl(1/a, q_m; α, α-γ+1, α-β+1, δ; 1/z)` with accessory
  parameter `q_m` does not solve Heun's equation with parameter `q_m` (ODE residual
  `2.9·10⁻³` at `z = 5 + 3i`); the Fuchs–Frobenius solution at `∞` uses the transformed
  parameter of 31.3.10, `q_m/a - α(β-ε) - (α/a)(β-δ)`. The kernel equation of 31.10.11 is
  acquired (verified with the exponent-`0` branch `₂F₁(-1/2+δ+σ, -1/2+ε-σ; ε; ·)` of its
  P-symbol); the representation itself is not (along the contour the kernel's
  `₂F₁(…; a/(zt))` must be continued beyond its disk of convergence).

## Numbered formulas and prose items

## [§31.2 Differential Equations](https://dlmf.nist.gov/31.2)

- [31.2.i](https://dlmf.nist.gov/31.2.i): [`DLMF.Heun.heun_singularities`](DLMF/Heun/Basic/Equation.lean#L214) (proved); [`DLMF.Heun.heun_exponents_zero`](DLMF/Heun/Basic/Equation.lean#L345) (proved); [`DLMF.Heun.heun_exponents_one`](DLMF/Heun/Basic/Equation.lean#L377) (proved); [`DLMF.Heun.heun_exponents_a`](DLMF/Heun/Basic/Equation.lean#L406) (proved); [`DLMF.Heun.heun_exponents_infinity`](DLMF/Heun/Basic/Equation.lean#L434) (proved); [`DLMF.Heun.heun_indicial_infinity`](DLMF/Heun/Basic/Equation.lean#L470) (proved)
- [31.2.v](https://dlmf.nist.gov/31.2.v): [`DLMF.Heun.heun_fHomotopic_zero`](DLMF/Heun/Basic/Equation.lean#L601) (proved); [`DLMF.Heun.heun_fHomotopic_one`](DLMF/Heun/Basic/Equation.lean#L632) (proved); [`DLMF.Heun.heun_fHomotopic_a`](DLMF/Heun/Basic/Equation.lean#L659) (proved); [`DLMF.Heun.heun_homography_div`](DLMF/Heun/Basic/Equation.lean#L687) (proved); [`DLMF.Heun.heun_homography_mobius`](DLMF/Heun/Basic/Equation.lean#L713) (proved)
- [31.2.E1](https://dlmf.nist.gov/31.2.E1): [`DLMF.Heun.IsHeunSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L132) (definition)
- [31.2.E2](https://dlmf.nist.gov/31.2.E2): [`DLMF.Heun.heun_normalForm`](DLMF/Heun/Basic/Equation.lean#L489) (proved)
- [31.2.E3](https://dlmf.nist.gov/31.2.E3): [`DLMF.Heun.heunNormalCoeff`](DLMF/Heun/Basic/Definitions.lean#L196) (definition); [`DLMF.Heun.heunNormal_A_add_B_add_C`](DLMF/Heun/Basic/Equation.lean#L479) (proved); [`DLMF.Heun.heun_normalForm`](DLMF/Heun/Basic/Equation.lean#L489) (proved)
- [31.2.E4](https://dlmf.nist.gov/31.2.E4): [`DLMF.Heun.heunNormalA`](DLMF/Heun/Basic/Definitions.lean#L156) (definition); [`DLMF.Heun.heunNormalB`](DLMF/Heun/Basic/Definitions.lean#L165) (definition); [`DLMF.Heun.heunNormalC`](DLMF/Heun/Basic/Definitions.lean#L175) (definition); [`DLMF.Heun.heunNormalD`](DLMF/Heun/Basic/Definitions.lean#L186) (definition); [`DLMF.Heun.heunNormal_A_add_B_add_C`](DLMF/Heun/Basic/Equation.lean#L479) (proved)
- [31.2.E5](https://dlmf.nist.gov/31.2.E5): [`DLMF.Heun.heun_trigonometricForm`](DLMF/Heun/Basic/Equation.lean#L561) (proved)
- [31.2.E6](https://dlmf.nist.gov/31.2.E6): [`DLMF.Heun.heun_trigonometricForm`](DLMF/Heun/Basic/Equation.lean#L561) (proved)
- [31.2.E7](https://dlmf.nist.gov/31.2.E7): [`DLMF.Heun.heun_jacobiForm`](DLMF/Heun/DoublyPeriodic.lean#L88) (proved)
- [31.2.E8](https://dlmf.nist.gov/31.2.E8): [`DLMF.Heun.heun_jacobiForm`](DLMF/Heun/DoublyPeriodic.lean#L88) (proved)
- [31.2.E9](https://dlmf.nist.gov/31.2.E9): [`DLMF.Heun.jacobiSn_sq_eq_weierstrassP`](DLMF/Heun/DoublyPeriodic.lean#L212) (proved); [`DLMF.Heun.heun_weierstrassForm`](DLMF/Heun/DoublyPeriodic.lean#L309) (proved)
- [31.2.E10](https://dlmf.nist.gov/31.2.E10): [`DLMF.Heun.heun_weierstrassForm`](DLMF/Heun/DoublyPeriodic.lean#L309) (proved)
- [31.2.E11](https://dlmf.nist.gov/31.2.E11): [`DLMF.Heun.heun_weierstrassForm`](DLMF/Heun/DoublyPeriodic.lean#L309) (proved)
- [31.2.E12](https://dlmf.nist.gov/31.2.E12): [`DLMF.Heun.heun_weierstrassForm`](DLMF/Heun/DoublyPeriodic.lean#L309) (proved)

## [§31.3 Basic Solutions](https://dlmf.nist.gov/31.3)

- [31.3.i](https://dlmf.nist.gov/31.3.i): [`DLMF.Heun.heunLocal_zero`](DLMF/Heun/LocalSeries.lean#L72) (proved); [`DLMF.Heun.heunLocal_isHeunSolutionOn`](DLMF/Heun/LocalSeries.lean#L409) (proved); [`DLMF.Heun.eventuallyEq_heunLocal_of_analyticAt`](DLMF/Heun/LocalSolutions.lean#L239) (proved)
- [31.3.E1](https://dlmf.nist.gov/31.3.E1): [`DLMF.Heun.heunLocal`](DLMF/Heun/Basic/Definitions.lean#L263) (definition); [`DLMF.Heun.hasSum_heunLocal`](DLMF/Heun/LocalSeries.lean#L397) (proved); [`DLMF.Heun.heunLocal_isHeunSolutionOn`](DLMF/Heun/LocalSeries.lean#L409) (proved)
- [31.3.E2](https://dlmf.nist.gov/31.3.E2): [`DLMF.Heun.heunLocalCoeff_rec_zero`](DLMF/Heun/LocalSeries.lean#L52) (proved)
- [31.3.E3](https://dlmf.nist.gov/31.3.E3): [`DLMF.Heun.heunLocalCoeff_rec`](DLMF/Heun/LocalSeries.lean#L60) (proved)
- [31.3.E4](https://dlmf.nist.gov/31.3.E4): [`DLMF.Heun.heunRecurrenceP`](DLMF/Heun/Basic/Definitions.lean#L214) (definition); [`DLMF.Heun.heunRecurrenceQ`](DLMF/Heun/Basic/Definitions.lean#L223) (definition); [`DLMF.Heun.heunRecurrenceR`](DLMF/Heun/Basic/Definitions.lean#L234) (definition)
- [31.3.E5](https://dlmf.nist.gov/31.3.E5): [`DLMF.Heun.heunLocal_second_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L315) (proved)
- [31.3.E6](https://dlmf.nist.gov/31.3.E6): [`DLMF.Heun.heunLocal_at_one_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L338) (proved)
- [31.3.E7](https://dlmf.nist.gov/31.3.E7): [`DLMF.Heun.heunLocal_second_at_one_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L359) (proved)
- [31.3.E8](https://dlmf.nist.gov/31.3.E8): [`DLMF.Heun.heunLocal_at_a_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L384) (proved)
- [31.3.E9](https://dlmf.nist.gov/31.3.E9): [`DLMF.Heun.heunLocal_second_at_a_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L408) (proved)
- [31.3.E10](https://dlmf.nist.gov/31.3.E10): [`DLMF.Heun.heunLocal_at_infinity_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L439) (proved)
- [31.3.E11](https://dlmf.nist.gov/31.3.E11): [`DLMF.Heun.heunLocal_second_at_infinity_isHeunSolutionOn`](DLMF/Heun/LocalSolutions.lean#L462) (proved)
- [31.3.E12](https://dlmf.nist.gov/31.3.E12): [`DLMF.Heun.heunLocal_eq_heunLocal_inv`](DLMF/Heun/LocalSolutions.lean#L518) (proved)
- [31.3.E13](https://dlmf.nist.gov/31.3.E13): [`DLMF.Heun.heunLocal_eq_pfaff`](DLMF/Heun/LocalSolutions.lean#L574) (proved)

## [§31.4 Solutions Analytic at Two Singularities: Heun Functions](https://dlmf.nist.gov/31.4)

- [31.4](https://dlmf.nist.gov/31.4): [`DLMF.Heun.IsHeunEigenvalue01`](DLMF/Heun/Basic/Definitions.lean#L294) (definition); [`DLMF.Heun.IsHeunEigenvalue01.analyticOn_ball`](DLMF/Heun/HeunFunctions.lean#L76) (proved); [`DLMF.Heun.heunEigenvalue01_infinite_discrete`](DLMF/Heun/HeunFunctions.lean#L106) (admitted); [`DLMF.Heun.IsHeunEigenvalue01.analyticOn_ball'`](DLMF/Heun/HeunFunctions.lean#L66) (proved).
- [31.4.E1](https://dlmf.nist.gov/31.4.E1): [`DLMF.Heun.heunFunction01`](DLMF/Heun/Basic/Definitions.lean#L312) (definition); [`DLMF.Heun.IsHeunEigenvalue01.analyticOn_ball`](DLMF/Heun/HeunFunctions.lean#L76) (proved); [`DLMF.Heun.heunFunction01_eq_heunLocal`](DLMF/Heun/HeunFunctions.lean#L86) (proved); [`DLMF.Heun.IsHeunEigenvalue01.analyticOn_ball'`](DLMF/Heun/HeunFunctions.lean#L66) (proved).
- [31.4.E2](https://dlmf.nist.gov/31.4.E2): [`DLMF.Heun.heunContinuedFractionApprox`](DLMF/Heun/Basic/Definitions.lean#L342) (definition); [`DLMF.Heun.tendsto_heunContinuedFractionApprox`](DLMF/Heun/HeunFunctions.lean#L184) (proved)
- [31.4.E3](https://dlmf.nist.gov/31.4.E3): [`DLMF.Heun.IsHeunFunctionOn`](DLMF/Heun/Basic/Definitions.lean#L278) (definition)

## [§31.5 Solutions Analytic at Three Singularities: Heun Polynomials](https://dlmf.nist.gov/31.5)

- [31.5](https://dlmf.nist.gov/31.5): [`DLMF.Heun.heunPoly_isHeunSolutionOn`](DLMF/Heun/HeunFunctions.lean#L654) (proved); [`DLMF.Heun.heunPolyMatrix_charpoly_natDegree`](DLMF/Heun/HeunFunctions.lean#L672) (proved)
- [31.5.E1](https://dlmf.nist.gov/31.5.E1): [`DLMF.Heun.heunPolyMatrix`](DLMF/Heun/Basic/Definitions.lean#L356) (definition)
- [31.5.E2](https://dlmf.nist.gov/31.5.E2): [`DLMF.Heun.heunPoly`](DLMF/Heun/Basic/Definitions.lean#L378) (definition); [`DLMF.Heun.heunLocal_eq_heunPoly`](DLMF/Heun/HeunFunctions.lean#L588) (proved); [`DLMF.Heun.heunPoly_isHeunSolutionOn`](DLMF/Heun/HeunFunctions.lean#L654) (proved)

## [§31.6 Path-Multiplicative Solutions](https://dlmf.nist.gov/31.6)

- [31.6.E1](https://dlmf.nist.gov/31.6.E1): [`DLMF.Heun.IsPathMultiplicative`](DLMF/Heun/Basic/Definitions.lean#L564) (definition)

## [§31.7 Relations to Other Functions](https://dlmf.nist.gov/31.7)

- [31.7.ii](https://dlmf.nist.gov/31.7.ii): [`DLMF.Heun.heun_lame`](DLMF/Heun/DoublyPeriodic.lean#L421) (proved); [`DLMF.Heun.heunLocal_lame_even_odd`](DLMF/Heun/DoublyPeriodic.lean#L461) (proved)
- [31.7.E1](https://dlmf.nist.gov/31.7.E1): [`DLMF.Heun.heunLocal_one_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L134) (proved); [`DLMF.Heun.heunLocal_eps_zero_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L144) (proved); [`DLMF.Heun.tendsto_heunLocal_zero_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L156) (proved); [`DLMF.Heun.hypergeometric_isHeunSolutionOn_zero`](DLMF/Heun/Hypergeometric.lean#L166) (proved)
- [31.7.E2](https://dlmf.nist.gov/31.7.E2): [`DLMF.Heun.heunLocal_two_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L250) (proved)
- [31.7.E3](https://dlmf.nist.gov/31.7.E3): [`DLMF.Heun.heunLocal_four_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L349) (proved)
- [31.7.E4](https://dlmf.nist.gov/31.7.E4): [`DLMF.Heun.heunLocal_cubic_eq_hypergeometric`](DLMF/Heun/Hypergeometric.lean#L516) (proved)
- [31.7.E5](https://dlmf.nist.gov/31.7.E5): [`DLMF.Heun.heun_lame`](DLMF/Heun/DoublyPeriodic.lean#L421) (proved)

## [§31.8 Solutions via Quadratures](https://dlmf.nist.gov/31.8)

- [31.8.E1](https://dlmf.nist.gov/31.8.E1): [`DLMF.Heun.heun_hermiteDarboux`](DLMF/Heun/Integral/Quadratures.lean#L48) (admitted)
- [31.8.E2](https://dlmf.nist.gov/31.8.E2): [`DLMF.Heun.heun_hermiteDarboux`](DLMF/Heun/Integral/Quadratures.lean#L48) (admitted); [`DLMF.Heun.heun_hermiteDarboux_example₁`](DLMF/Heun/Integral/Quadratures.lean#L113) (proved); [`DLMF.Heun.heun_hermiteDarboux_example₂`](DLMF/Heun/Integral/Quadratures.lean#L199) (proved)
- [31.8.E3](https://dlmf.nist.gov/31.8.E3): [`DLMF.Heun.heun_hermiteDarboux`](DLMF/Heun/Integral/Quadratures.lean#L48) (admitted)
- [31.8.E4](https://dlmf.nist.gov/31.8.E4): [`DLMF.Heun.heun_hermiteDarboux_example₁`](DLMF/Heun/Integral/Quadratures.lean#L113) (proved)
- [31.8.E5](https://dlmf.nist.gov/31.8.E5): [`DLMF.Heun.heun_hermiteDarboux_example₂`](DLMF/Heun/Integral/Quadratures.lean#L199) (proved). As corrected in DLMF 1.0.7.

## [§31.9 Orthogonality](https://dlmf.nist.gov/31.9)

- [31.9.E1](https://dlmf.nist.gov/31.9.E1): [`DLMF.Heun.heun_orthogonality_ne`](DLMF/Heun/HeunFunctions.lean#L681) (proved)
- [31.9.E2](https://dlmf.nist.gov/31.9.E2): [`DLMF.Heun.heun_orthogonality_ne`](DLMF/Heun/HeunFunctions.lean#L681) (proved); [`DLMF.Heun.heun_orthogonality_self`](DLMF/Heun/HeunFunctions.lean#L697) (admitted). The diagonal quotient is evaluated where the reflected solution is nonzero.
- [31.9.E3](https://dlmf.nist.gov/31.9.E3): [`DLMF.Heun.heun_orthogonality_self`](DLMF/Heun/HeunFunctions.lean#L697) (admitted). The diagonal quotient is evaluated where the reflected solution is nonzero.
- [31.9.E4](https://dlmf.nist.gov/31.9.E4): [`DLMF.Heun.heun_orthogonality_self`](DLMF/Heun/HeunFunctions.lean#L697) (admitted). The diagonal quotient is evaluated where the reflected solution is nonzero.
- [31.9.E5](https://dlmf.nist.gov/31.9.E5): [`DLMF.Heun.heunPoly_double_orthogonality`](DLMF/Heun/HeunFunctions.lean#L721) (proved)
- [31.9.E6](https://dlmf.nist.gov/31.9.E6): [`DLMF.Heun.heunPoly_double_orthogonality`](DLMF/Heun/HeunFunctions.lean#L721) (proved)

## [§31.10 Integral Equations and Representations](https://dlmf.nist.gov/31.10)

- [31.10.E1](https://dlmf.nist.gov/31.10.E1): [`DLMF.Heun.heun_integral_typeI`](DLMF/Heun/Integral/Quadratures.lean#L423) (proved); [`DLMF.Heun.heun_integralEquation_example₁`](DLMF/Heun/Integral/Kernels.lean#L198) (admitted); [`DLMF.Heun.heun_integral_typeI'`](DLMF/Heun/Integral/Quadratures.lean#L311) (proved).
- [31.10.E2](https://dlmf.nist.gov/31.10.E2): [`DLMF.Heun.heunWeight`](DLMF/Heun/Basic/Definitions.lean#L598) (definition); [`DLMF.Heun.heun_integral_typeI`](DLMF/Heun/Integral/Quadratures.lean#L423) (proved); [`DLMF.Heun.heun_integral_typeI'`](DLMF/Heun/Integral/Quadratures.lean#L311) (proved).
- [31.10.E3](https://dlmf.nist.gov/31.10.E3): [`DLMF.Heun.heun_integral_typeI`](DLMF/Heun/Integral/Quadratures.lean#L423) (proved); [`DLMF.Heun.heun_kernel_example₁_pde`](DLMF/Heun/Integral/Kernels.lean#L134) (proved); [`DLMF.Heun.heun_kernel_example₂_pde`](DLMF/Heun/Integral/Kernels.lean#L295) (proved); [`DLMF.Heun.heun_integral_typeI'`](DLMF/Heun/Integral/Quadratures.lean#L311) (proved); [`DLMF.Heun.heun_kernel_example₂_pde'`](DLMF/Heun/Integral/Kernels.lean#L219) (proved).
- [31.10.E4](https://dlmf.nist.gov/31.10.E4): [`DLMF.Heun.heunOperator`](DLMF/Heun/Basic/Definitions.lean#L582) (definition); [`DLMF.Heun.isHeunSolutionOn_iff_heunOperator`](DLMF/Heun/Basic/Equation.lean#L125) (proved)
- [31.10.E5](https://dlmf.nist.gov/31.10.E5): [`DLMF.Heun.heun_integral_typeI`](DLMF/Heun/Integral/Quadratures.lean#L423) (proved); [`DLMF.Heun.heun_integral_typeI'`](DLMF/Heun/Integral/Quadratures.lean#L311) (proved).
- [31.10.E6](https://dlmf.nist.gov/31.10.E6): [`DLMF.Heun.heunConcomitantP`](DLMF/Heun/Basic/Definitions.lean#L609) (definition); [`DLMF.Heun.heun_integral_typeI`](DLMF/Heun/Integral/Quadratures.lean#L423) (proved); [`DLMF.Heun.heun_integral_typeI'`](DLMF/Heun/Integral/Quadratures.lean#L311) (proved).
- [31.10.E7](https://dlmf.nist.gov/31.10.E7): [`DLMF.Heun.heun_kernel_typeI_angles`](DLMF/Heun/Integral/Quadratures.lean#L449) (proved); [`DLMF.Heun.heun_kernel_typeI_angles'`](DLMF/Heun/KernelAngles.lean#L326) (proved).
- [31.10.E8](https://dlmf.nist.gov/31.10.E8): [`DLMF.Heun.heun_kernel_typeI_angles`](DLMF/Heun/Integral/Quadratures.lean#L449) (proved); [`DLMF.Heun.heun_kernel_typeI_separable`](DLMF/Heun/Integral/Kernels.lean#L70) (proved). Corrected sign; see source corrections; [`DLMF.Heun.heun_kernel_typeI_angles'`](DLMF/Heun/KernelAngles.lean#L326) (proved).
- [31.10.E9](https://dlmf.nist.gov/31.10.E9): [`DLMF.Heun.heun_kernel_typeI_separable`](DLMF/Heun/Integral/Kernels.lean#L70) (proved)
- [31.10.E10](https://dlmf.nist.gov/31.10.E10): [`DLMF.Heun.heun_kernel_example₁_pde`](DLMF/Heun/Integral/Kernels.lean#L134) (proved); [`DLMF.Heun.heun_integralEquation_example₁`](DLMF/Heun/Integral/Kernels.lean#L198) (admitted)
- [31.10.E11](https://dlmf.nist.gov/31.10.E11): [`DLMF.Heun.heun_kernel_example₂_pde`](DLMF/Heun/Integral/Kernels.lean#L295) (proved). Kernel equation only; the Example 2 representation is not acquired (see source corrections); [`DLMF.Heun.heun_kernel_example₂_pde'`](DLMF/Heun/Integral/Kernels.lean#L219) (proved).
- [31.10.E12](https://dlmf.nist.gov/31.10.E12): [`DLMF.Heun.heun_integral_typeII`](DLMF/Heun/Integral/Kernels.lean#L319) (proved); [`DLMF.Heun.heun_integral_typeII'`](DLMF/Heun/IntegralPath.lean#L156) (proved).
- [31.10.E13](https://dlmf.nist.gov/31.10.E13): [`DLMF.Heun.heun_integral_typeII`](DLMF/Heun/Integral/Kernels.lean#L319) (proved); [`DLMF.Heun.heun_integral_typeII'`](DLMF/Heun/IntegralPath.lean#L156) (proved).
- [31.10.E14](https://dlmf.nist.gov/31.10.E14): [`DLMF.Heun.heun_integral_typeII`](DLMF/Heun/Integral/Kernels.lean#L319) (proved); [`DLMF.Heun.heun_kernel_typeII_uvw`](DLMF/Heun/Integral/Kernels.lean#L560) (proved); [`DLMF.Heun.heun_integral_typeII'`](DLMF/Heun/IntegralPath.lean#L156) (proved); [`DLMF.Heun.heun_kernel_typeII_uvw'`](DLMF/Heun/Integral/Kernels.lean#L409) (proved).
- [31.10.E15](https://dlmf.nist.gov/31.10.E15): [`DLMF.Heun.heun_integral_typeII`](DLMF/Heun/Integral/Kernels.lean#L319) (proved); [`DLMF.Heun.heun_integral_typeII'`](DLMF/Heun/IntegralPath.lean#L156) (proved).
- [31.10.E16](https://dlmf.nist.gov/31.10.E16): [`DLMF.Heun.heun_integral_typeII`](DLMF/Heun/Integral/Kernels.lean#L319) (proved); [`DLMF.Heun.heun_integral_typeII'`](DLMF/Heun/IntegralPath.lean#L156) (proved).
- [31.10.E17](https://dlmf.nist.gov/31.10.E17): [`DLMF.Heun.heun_kernel_typeII_uvw`](DLMF/Heun/Integral/Kernels.lean#L560) (proved). Corrected `u`; see source corrections; [`DLMF.Heun.heun_kernel_typeII_uvw'`](DLMF/Heun/Integral/Kernels.lean#L409) (proved).
- [31.10.E18](https://dlmf.nist.gov/31.10.E18): [`DLMF.Heun.heun_kernel_typeII_uvw`](DLMF/Heun/Integral/Kernels.lean#L560) (proved); [`DLMF.Heun.heun_kernel_typeII_cylinder`](DLMF/Heun/Integral/Kernels.lean#L629) (proved); [`DLMF.Heun.heun_kernel_typeII_uvw'`](DLMF/Heun/Integral/Kernels.lean#L409) (proved).
- [31.10.E19](https://dlmf.nist.gov/31.10.E19): [`DLMF.Heun.heun_kernel_typeII_cylinder`](DLMF/Heun/Integral/Kernels.lean#L629) (proved)
- [31.10.E20](https://dlmf.nist.gov/31.10.E20): [`DLMF.Heun.heun_kernel_typeII_spherical`](DLMF/Heun/Integral/Kernels.lean#L775) (proved); [`DLMF.Heun.heun_kernel_typeII_spherical'`](DLMF/Heun/Integral/Kernels.lean#L686) (proved).
- [31.10.E21](https://dlmf.nist.gov/31.10.E21): [`DLMF.Heun.heun_kernel_typeII_spherical`](DLMF/Heun/Integral/Kernels.lean#L775) (proved); [`DLMF.Heun.heun_kernel_typeII_spherical'`](DLMF/Heun/Integral/Kernels.lean#L686) (proved).
- [31.10.E22](https://dlmf.nist.gov/31.10.E22): [`DLMF.Heun.heun_kernel_typeII_separable`](DLMF/Heun/Integral/Kernels.lean#L877) (proved). Corrected P-symbol; see source corrections.
- [31.10.E23](https://dlmf.nist.gov/31.10.E23): [`DLMF.Heun.heun_kernel_typeII_separable`](DLMF/Heun/Integral/Kernels.lean#L877) (proved). Corrected relations; see source corrections.

## [§31.11 Expansions in Series of Hypergeometric Functions](https://dlmf.nist.gov/31.11)

- [31.11.iv](https://dlmf.nist.gov/31.11.iv): [`DLMF.Heun.heunHypergeometricP6_typeII_polynomial`](DLMF/Heun/Hypergeometric.lean#L1012) (proved); [`DLMF.Heun.hasSum_heunHyp_typeII`](DLMF/Heun/Hypergeometric.lean#L1032) (admitted)
- [31.11.iii](https://dlmf.nist.gov/31.11.iii): [`DLMF.Heun.heunHypergeometricM_neg_one_eq_zero`](DLMF/Heun/Hypergeometric.lean#L705) (proved); [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted); [`DLMF.Heun.tendsto_heunHypergeometricContinuedFractionApprox`](DLMF/Heun/Hypergeometric.lean#L946) (admitted)
- [31.11.E1](https://dlmf.nist.gov/31.11.E1): [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted); [`DLMF.Heun.hasSum_heunHyp_typeI'`](DLMF/Heun/Hypergeometric.lean#L930) (admitted)
- [31.11.E2](https://dlmf.nist.gov/31.11.E2): [`DLMF.Heun.heunHypergeometricP5_P6_riemann`](DLMF/Heun/Hypergeometric.lean#L767) (proved)
- [31.11.E3](https://dlmf.nist.gov/31.11.E3): [`DLMF.Heun.heunHyp_typeI_add`](DLMF/Heun/Hypergeometric.lean#L689) (proved); [`DLMF.Heun.heunHyp_typeII_add`](DLMF/Heun/Hypergeometric.lean#L697) (proved)
- [31.11.E3_1](https://dlmf.nist.gov/31.11.E3_1): [`DLMF.Heun.heunHypergeometricP5`](DLMF/Heun/Basic/Definitions.lean#L455) (definition); [`DLMF.Heun.heunHypergeometricP5_P6_riemann`](DLMF/Heun/Hypergeometric.lean#L767) (proved)
- [31.11.E3_2](https://dlmf.nist.gov/31.11.E3_2): [`DLMF.Heun.heunHypergeometricP6`](DLMF/Heun/Basic/Definitions.lean#L472) (definition); [`DLMF.Heun.heunHypergeometricP5_P6_riemann`](DLMF/Heun/Hypergeometric.lean#L767) (proved)
- [31.11.E4](https://dlmf.nist.gov/31.11.E4): [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted)
- [31.11.E5](https://dlmf.nist.gov/31.11.E5): [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted)
- [31.11.E6](https://dlmf.nist.gov/31.11.E6): [`DLMF.Heun.heunHypergeometricK`](DLMF/Heun/Basic/Definitions.lean#L393) (definition)
- [31.11.E7](https://dlmf.nist.gov/31.11.E7): [`DLMF.Heun.heunHypergeometricL`](DLMF/Heun/Basic/Definitions.lean#L408) (definition)
- [31.11.E8](https://dlmf.nist.gov/31.11.E8): [`DLMF.Heun.heunHypergeometricM`](DLMF/Heun/Basic/Definitions.lean#L428) (definition)
- [31.11.E9](https://dlmf.nist.gov/31.11.E9): [`DLMF.Heun.heunHypergeometricM_neg_one_eq_zero`](DLMF/Heun/Hypergeometric.lean#L705) (proved)
- [31.11.E10](https://dlmf.nist.gov/31.11.E10): [`DLMF.Heun.heunHyp_typeI_add`](DLMF/Heun/Hypergeometric.lean#L689) (proved); [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted)
- [31.11.E11](https://dlmf.nist.gov/31.11.E11): [`DLMF.Heun.heunHyp_typeI_add`](DLMF/Heun/Hypergeometric.lean#L689) (proved); [`DLMF.Heun.hasSum_heunHyp_typeI'`](DLMF/Heun/Hypergeometric.lean#L930) (admitted)
- [31.11.E12](https://dlmf.nist.gov/31.11.E12): [`DLMF.Heun.hasSum_heunHyp_typeI`](DLMF/Heun/Hypergeometric.lean#L915) (admitted)
- [31.11.E13](https://dlmf.nist.gov/31.11.E13): [`DLMF.Heun.heunHypergeometricContinuedFractionApprox`](DLMF/Heun/Basic/Definitions.lean#L497) (definition); [`DLMF.Heun.tendsto_heunHypergeometricContinuedFractionApprox`](DLMF/Heun/Hypergeometric.lean#L946) (admitted)
- [31.11.E14](https://dlmf.nist.gov/31.11.E14): [`DLMF.Heun.heunHyp_typeII_add`](DLMF/Heun/Hypergeometric.lean#L697) (proved); [`DLMF.Heun.heunHypergeometricP6_typeII_polynomial`](DLMF/Heun/Hypergeometric.lean#L1012) (proved); [`DLMF.Heun.hasSum_heunHyp_typeII`](DLMF/Heun/Hypergeometric.lean#L1032) (admitted)
- [31.11.E15](https://dlmf.nist.gov/31.11.E15): [`DLMF.Heun.heunHyp_typeII_add`](DLMF/Heun/Hypergeometric.lean#L697) (proved). General form 31.11.3 only; see conventions.
- [31.11.E16](https://dlmf.nist.gov/31.11.E16): [`DLMF.Heun.heunHyp_typeII_add`](DLMF/Heun/Hypergeometric.lean#L697) (proved). General form 31.11.3 only; see conventions.
- [31.11.E17](https://dlmf.nist.gov/31.11.E17): [`DLMF.Heun.heunHyp_typeII_add`](DLMF/Heun/Hypergeometric.lean#L697) (proved). General form 31.11.3 only; see conventions.

### Endpoint and recurrence checks

- **Type I, equal parameters.** With `a = q = 2`, `α = 1`, `β = γ = δ = 3/2` and
  `ε = 1/2`, one has `λ = μ = 1` and every `M_j ≠ 0`. The displayed formulas for `K₁`
  and `L₀` contain uncanceled zero denominators. Lean's totalized division yields
  `c₀ = 1` and `c_j = 0` for `j ≥ 1`. After canceling `z⁻¹` and writing `t = 1/z`,
  the derivatives at `t = 0` are `1/2` for the Gauss term and `0` for the local Heun
  solution. This contradicts the asserted equality for real `z > 2`. Canceling the
  factor `α − μ = λ − μ` in `L₀` before evaluation gives `L₀ = 1/4` and `c₁ = −2`.
  The source needs an explicit value convention where those expressions are indeterminate.
  The two Lean Type I expansions now use the continued recurrence. With `d = λ − μ` and
  `λ = α`, it gives `L₀ = aαμ − q + α(β − μ)(γ − μ)/(d + 1)` and
  `K₁ = (β − μ)(γ − μ)(1 − μ)/(d + 1)`. The old `L₀` term with the factor `λ − α`
  is zero on this parameter family. The `M_j ≠ 0` hypothesis excludes negative integers `d`,
  so the change retains equal parameters. The derivative of the first two corrected Gauss
  terms after normalization is `0` in the checked example, including the version with `α`
  and `β` exchanged. The general identities remain admitted. [DLMF 31.11.6](https://dlmf.nist.gov/31.11.E6),
  [31.11.7](https://dlmf.nist.gov/31.11.E7), [Type I expansion](https://dlmf.nist.gov/31.11.iii).

- **Type II, polynomial at zero.** DLMF §31.11(iv) identifies `P_j^6` with a Jacobi polynomial for the pair 31.11.14. For `a = q = 2`,
  `α = −1`, `β = −9/4`, `γ = 1`, `δ = 1/2`, the Heun function is `1 + z`, every
  `M_j ≠ 0`, and the only nonzero coefficients are `c₀ = 1` and `c₁ = 4/5`.
  The polynomial `P_1^6(z) = 3z/4 − 1/2` gives the sum `3(1 + z)/5`. Direct
  evaluation of the old inverse-argument Gauss expression in Lean discarded the
  constant term at zero, requiring the multiplier `C = 1` there and `C = 3/5` at
  `z = 1/2`. The admitted expansion now evaluates
  `heunHypergeometricP6TypeIIPolynomial` at every argument, with a proved equality
  to the Gauss expression at nonzero arguments. This implements the source's
  existing Jacobi-polynomial convention. [DLMF §31.11(iv)](https://dlmf.nist.gov/31.11.iv).

## [§31.12 Confluent Forms of Heun’s Equation](https://dlmf.nist.gov/31.12)

- [31.12.E1](https://dlmf.nist.gov/31.12.E1): [`DLMF.Heun.IsConfluentHeunSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L620) (definition); [`DLMF.Heun.confluentHeun_singularities`](DLMF/Heun/Confluent.lean#L73) (proved)
- [31.12.E2](https://dlmf.nist.gov/31.12.E2): [`DLMF.Heun.IsDoublyConfluentHeunSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L634) (definition); [`DLMF.Heun.doublyConfluentHeun_singularities`](DLMF/Heun/Confluent.lean#L139) (proved)
- [31.12.E3](https://dlmf.nist.gov/31.12.E3): [`DLMF.Heun.IsBiconfluentHeunSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L646) (definition); [`DLMF.Heun.biconfluentHeun_singularities`](DLMF/Heun/Confluent.lean#L214) (proved). Sign as corrected in DLMF 1.0.7.
- [31.12.E4](https://dlmf.nist.gov/31.12.E4): [`DLMF.Heun.IsTriconfluentHeunSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L658) (definition); [`DLMF.Heun.triconfluentHeun_ordinary`](DLMF/Heun/Confluent.lean#L268) (proved); [`DLMF.Heun.triconfluentHeun_rank_infinity`](DLMF/Heun/Confluent.lean#L283) (proved)

## [§31.14 General Fuchsian Equation](https://dlmf.nist.gov/31.14)

- [31.14.E1](https://dlmf.nist.gov/31.14.E1): [`DLMF.Heun.IsFuchsianSolutionOn`](DLMF/Heun/Basic/Definitions.lean#L729) (definition); [`DLMF.Heun.fuchsian_exponents_finite`](DLMF/Heun/Fuchsian.lean#L72) (proved); [`DLMF.Heun.fuchsian_exponents_infinity`](DLMF/Heun/Fuchsian.lean#L125) (proved); [`DLMF.Heun.isHeunSolutionOn_iff_isFuchsianSolutionOn`](DLMF/Heun/Fuchsian.lean#L170) (proved)
- [31.14.E2](https://dlmf.nist.gov/31.14.E2): [`DLMF.Heun.fuchsian_exponents_infinity`](DLMF/Heun/Fuchsian.lean#L125) (proved); [`DLMF.Heun.fuchsian_indicial_infinity`](DLMF/Heun/Fuchsian.lean#L162) (proved); [`DLMF.Heun.isHeunSolutionOn_iff_isFuchsianSolutionOn`](DLMF/Heun/Fuchsian.lean#L170) (proved)
- [31.14.E3](https://dlmf.nist.gov/31.14.E3): [`DLMF.Heun.fuchsian_normalForm`](DLMF/Heun/Fuchsian.lean#L305) (proved)
- [31.14.E4](https://dlmf.nist.gov/31.14.E4): [`DLMF.Heun.fuchsianNormalCoeff`](DLMF/Heun/Basic/Definitions.lean#L763) (definition); [`DLMF.Heun.fuchsianNormalQ_sum`](DLMF/Heun/Fuchsian.lean#L209) (proved); [`DLMF.Heun.fuchsianNormalQ_sum_eq_zero`](DLMF/Heun/Fuchsian.lean#L231) (proved); [`DLMF.Heun.fuchsian_normalForm`](DLMF/Heun/Fuchsian.lean#L305) (proved)
- [31.14.E5](https://dlmf.nist.gov/31.14.E5): [`DLMF.Heun.fuchsianNormalQ`](DLMF/Heun/Basic/Definitions.lean#L743) (definition); [`DLMF.Heun.fuchsianNormalGamma`](DLMF/Heun/Basic/Definitions.lean#L754) (definition); [`DLMF.Heun.fuchsianNormalQ_sum`](DLMF/Heun/Fuchsian.lean#L209) (proved); [`DLMF.Heun.fuchsian_normalForm`](DLMF/Heun/Fuchsian.lean#L305) (proved)

## [§31.15 Stieltjes Polynomials](https://dlmf.nist.gov/31.15)

- [31.15.i](https://dlmf.nist.gov/31.15.i): [`DLMF.Heun.IsVanVleckStieltjes`](DLMF/Heun/Basic/Definitions.lean#L806) (definition); [`DLMF.Heun.vanVleck_card_le`](DLMF/Heun/Fuchsian/VanVleckBound.lean#L287) (proved)
- [31.15.ii](https://dlmf.nist.gov/31.15.ii): [`DLMF.Heun.stieltjes_zeros_critical`](DLMF/Heun/Fuchsian/Polynomials.lean#L235) (proved)
- [31.15.iii](https://dlmf.nist.gov/31.15.iii): [`DLMF.Heun.stieltjesPoly`](DLMF/Heun/Basic/Definitions.lean#L857) (definition); [`DLMF.Heun.existsUnique_stieltjesOfIndex`](DLMF/Heun/Fuchsian/Polynomials.lean#L586) (proved); [`DLMF.Heun.stieltjesProduct_norm_pos`](DLMF/Heun/Fuchsian/Polynomials.lean#L1059) (proved); [`DLMF.Heun.stieltjesProduct_complete`](DLMF/Heun/Fuchsian/Completeness.lean#L155) (proved)
- [31.15.E1](https://dlmf.nist.gov/31.15.E1): [`DLMF.Heun.IsStieltjesEquation`](DLMF/Heun/Basic/Definitions.lean#L792) (definition); [`DLMF.Heun.vanVleck_card_le`](DLMF/Heun/Fuchsian/VanVleckBound.lean#L287) (proved)
- [31.15.E2](https://dlmf.nist.gov/31.15.E2): [`DLMF.Heun.stieltjes_zeros_equilibrium`](DLMF/Heun/Fuchsian/Polynomials.lean#L110) (proved)
- [31.15.E3](https://dlmf.nist.gov/31.15.E3): [`DLMF.Heun.vanVleck_zeros`](DLMF/Heun/Fuchsian/Polynomials.lean#L162) (proved)
- [31.15.E4](https://dlmf.nist.gov/31.15.E4): [`DLMF.Heun.stieltjesG`](DLMF/Heun/Basic/Definitions.lean#L818) (definition); [`DLMF.Heun.stieltjes_zeros_critical`](DLMF/Heun/Fuchsian/Polynomials.lean#L235) (proved)
- [31.15.E5](https://dlmf.nist.gov/31.15.E5): [`DLMF.Heun.existsUnique_stieltjesOfIndex`](DLMF/Heun/Fuchsian/Polynomials.lean#L586) (proved); [`DLMF.Heun.stieltjes_card`](DLMF/Heun/Fuchsian/Polynomials.lean#L833) (proved). The count `stieltjes_card` assumes `1 ≤ N` (at least two singular points); the unrestricted singleton case is false.
- [31.15.E6](https://dlmf.nist.gov/31.15.E6): [`DLMF.Heun.existsUnique_stieltjesOfIndex`](DLMF/Heun/Fuchsian/Polynomials.lean#L586) (proved); [`DLMF.Heun.stieltjes_card`](DLMF/Heun/Fuchsian/Polynomials.lean#L833) (proved). The count `stieltjes_card` assumes `1 ≤ N` (at least two singular points); the unrestricted singleton case is false.
- [31.15.E7](https://dlmf.nist.gov/31.15.E7): [`DLMF.Heun.stieltjes_accessory`](DLMF/Heun/Fuchsian/Polynomials.lean#L903) (proved)
- [31.15.E8](https://dlmf.nist.gov/31.15.E8): [`DLMF.Heun.stieltjesProduct`](DLMF/Heun/Basic/Definitions.lean#L893) (definition); [`DLMF.Heun.stieltjesProduct_orthogonal`](DLMF/Heun/Fuchsian/Polynomials.lean#L972) (proved)
- [31.15.E9](https://dlmf.nist.gov/31.15.E9): [`DLMF.Heun.stieltjesProduct_orthogonal`](DLMF/Heun/Fuchsian/Polynomials.lean#L972) (proved)
- [31.15.E10](https://dlmf.nist.gov/31.15.E10): [`DLMF.Heun.stieltjesBox`](DLMF/Heun/Basic/Definitions.lean#L869) (definition); [`DLMF.Heun.stieltjesProduct_orthogonal`](DLMF/Heun/Fuchsian/Polynomials.lean#L972) (proved)
- [31.15.E11](https://dlmf.nist.gov/31.15.E11): [`DLMF.Heun.stieltjesInner`](DLMF/Heun/Basic/Definitions.lean#L903) (definition); [`DLMF.Heun.stieltjesProduct_orthogonal`](DLMF/Heun/Fuchsian/Polynomials.lean#L972) (proved)
- [31.15.E12](https://dlmf.nist.gov/31.15.E12): [`DLMF.Heun.stieltjesWeight`](DLMF/Heun/Basic/Definitions.lean#L879) (definition); [`DLMF.Heun.stieltjesProduct_orthogonal`](DLMF/Heun/Fuchsian/Polynomials.lean#L972) (proved)

## Prose, informal and excluded items

- [§31.1](https://dlmf.nist.gov/31.1) Special Notation: notation only; the conventions are
  recorded above.
- [31.2.v](https://dlmf.nist.gov/31.2.v), "Composite Transformations": the count of 192
  automorphisms generated by the eight `F`-homotopic and 24 homographic maps is a remark about
  the group; only its generators are acquired.
- [31.3.i](https://dlmf.nist.gov/31.3.i): the remark that for `γ ∈ ℤ` the second solution
  generally involves logarithms is informal; not acquired.
  [31.3.iii](https://dlmf.nist.gov/31.3.iii): the count `192/8 = 24` of equivalent expressions
  for each of the eight local solutions is not acquired; the examples 31.3.12–31.3.13 are.
- [§31.6](https://dlmf.nist.gov/31.6): the defining property of path-multiplicative
  solutions (multiplication by `e^{2νπi}` around a loop enclosing `s₁, s₂`) is the predicate
  `IsPathMultiplicative` tagged 31.6.1; the eigenvalue sets `{q_m}` themselves are not modelled.
- [§31.7(i)](https://dlmf.nist.gov/31.7.i): the pointers to further reductions (Maier 2005;
  Joyce 1994, an algebraic change of variable) are bibliographic; not acquired.
- [§31.8](https://dlmf.nist.gov/31.8): the remarks on Hermite's Lamé solutions, the
  finite-gap property, the behaviour at the gap ends and the construction by Kovacic's
  algorithm are informal; not acquired.
- [§31.11(i)](https://dlmf.nist.gov/31.11.i) Introduction and
  [§31.11(v)](https://dlmf.nist.gov/31.11.v) Doubly-Infinite Series: descriptive and
  bibliographic; not acquired. The convergence-domain remarks of 31.11(iii)–(iv) are folded into
  the hypotheses of the acquired series theorems.
- [§31.12](https://dlmf.nist.gov/31.12): the remark that Mathieu, spheroidal and Coulomb
  spheroidal functions are special cases of solutions of 31.12.1 is not attached to explicit
  transformations in DLMF; not acquired.
- [§31.13](https://dlmf.nist.gov/31.13) Asymptotic Approximations: references only; nothing to
  acquire.
- [§31.14(ii)](https://dlmf.nist.gov/31.14.ii) Kovacic's algorithm: an algorithm; not
  acquired. The parameter count `3N - 3` of §31.14(i) is a remark; not acquired.
- [§31.15(ii)](https://dlmf.nist.gov/31.15.ii): the Stieltjes electrostatic interpretation is
  the physical reading of 31.15.2 (acquired); the location-of-zeros references are not
  acquired.
- [§31.16](https://dlmf.nist.gov/31.16) Mathematical Applications: excluded: application. Its
  pure mathematics: the uniformization problem for Heun's equation (31.16(i)), and products of
  Heun polynomials (31.16(ii)): the expansion 31.16.1
  `Hp_{n,m}(x)Hp_{n,m}(y) = ∑_j A_j × (Jacobi polynomials)` with the relations 31.16.2, the
  first coefficient 31.16.3 and the three-term recurrence 31.16.4–31.16.7 for the `A_j`.
- [§31.17](https://dlmf.nist.gov/31.17) Physical Applications: excluded: application
  (addition of three quantum spins by separation of variables on the sphere, 31.17.1–31.17.5,
  and the survey of other applications in §31.17(ii)).
- [§31.18](https://dlmf.nist.gov/31.18) Methods of Computation: excluded: computation.
- Bibliographic paragraphs ("See Ronveaux (1995)", …) are not acquired.

## Validation

- All nine modules build with `lake build DLMF.Heun.<Module>` and each passes
  `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` with only `sorry` warnings
  (`Basic` with none). There are no axioms, no `native_decide`, and no `sorry` in definitions
  or helper declarations (prefix `h31_`). No line exceeds 100 characters.
- `#print axioms` for a sample of proved theorems (`isHeunSolutionOn_iff_heunOperator`,
  `heunNormal_A_add_B_add_C`, `heunLocal_eq_heunLocal_inv`, `heunLocalCoeff_rec`,
  `heunPolyMatrix_charpoly_natDegree`, `heunLocal_one_eq_hypergeometric`,
  `heunHypergeometricM_neg_one_eq_zero`, `triconfluentHeun_rank_infinity`, `triconfluentHeun_ordinary`,
  `isHeunSolutionOn_iff_isFuchsianSolutionOn`, `fuchsianNormalQ_sum`, `fuchsian_exponents_infinity`,
  `fuchsian_exponents_finite`, `stieltjes_accessory`, `vanVleck_zeros`) shows only `propext`,
  `Classical.choice` and `Quot.sound`. `heun_lame` (31.7.5) is proved from the admitted
  Jacobi form `heun_jacobiForm` and depends on `sorryAx`.
- Admitted statements were checked numerically before acquisition (mpmath, complex
  parameters): 31.2.3–31.2.4, 31.2.6, 31.2.8, 31.2.9–31.2.12, the `F`-homotopic and
  homographic maps, 31.3.1, 31.3.5–31.3.13, 31.4.2, 31.5, 31.7.1–31.7.4, 31.8.4–31.8.5,
  31.9.2–31.9.4 (normalization constants to ten digits), 31.10.10, 31.10.11 (kernel equations),
  31.10.19 in 31.10.18 and 31.10.14, 31.11 Type I and the Type II series 31.11.14, 31.14.5,
  31.15.2, 31.15.3, 31.15.7 and the orthogonality 31.15.10–31.15.12.
- DLMF.lean, the umbrella `DLMF/Heun.lean`, the lakefile and the other ledgers are unchanged.
