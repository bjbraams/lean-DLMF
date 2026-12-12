# Lean review of DLMF at 6f0bc494

The highest priority is a suspected false admitted statement about a Heun integral.
Next come corrections to the descriptions of exceptional values, three upstream proof
replacements checked in isolation, and documentation of 63 public declarations. No Lean
sources, tags, assumptions or definitions were changed.

The [review inventory](reports/CodeReview20261212.tsv) gives paths and one-based lines.
All 2,454 Lean files in `DLMF/` were scanned. The mathematical review sampled statements,
proofs, and documentation across areas. It does not certify every theorem, branch or
minimal hypothesis. Paths below are relative to `DLMF/` unless otherwise indicated.

## 1. Suspected false admission

**Heun/Integral/Kernels.lean:204–217, `heun_integralEquation_example₁`.**
The theorem requires one constant κ throughout a complex neighborhood of ζ. The initial
germ uses a principal power of `z * t - a`, while the three powers in the weight use
local branches. This distinction can force the left side to jump.

1. Choose `a = 2`, `ζ = β = γ = δ = ε = σ = 1/2` and `α = qm = 0`. The balance
   condition reads `3/2 = 3/2`, and the two strict distance conditions read
   `1 < 2` and `1/2 < 1`. The constant solution 1 witnesses the eigenvalue.
   Indeed, the first Taylor coefficient after the constant vanishes, and
   `heunRecurrenceP 0 β 1 = 0` makes every later coefficient zero by induction.
   The constant solves the ODE since both derivative terms and `αβz - qm` vanish.
   See `Heun/Basic/Definitions.lean:138,217,247,269,299`.
2. The first Gauss factor has a zero upper parameter and equals 1 near the base point.
   The second is `₂F₁(1/2,-1/2;1/2;v) = √(1-v)` by numerator symmetry and
   `Hypergeometric/Basic/GaussSeries.lean:215`, where
   `v = 2(z-1)(t-1)/(zt-2)`. At the center `v = -2/7`, inside the disk.
3. At `z = ζ`, the base `zt-2` equals `-7/4` at `t = ζ`. Its principal inverse
   square root has opposite one-sided limits across the cut. The remaining factors
   are analytic and nonzero there. No analytic germ agrees with this product on a
   neighborhood. TauCeti's `Analysis/Complex/Conformal/Continuation/Basic.lean:207`
   requires analyticity at time zero. Hence `continuedPathIntegral` returns its
   fallback 0 (`Heun/Basic/Definitions.lean:549–553`), forcing κ to be zero.
4. For nearby nonreal z the initial germ exists. Since
   `1-v = -(z-2)(t-2)/(zt-2)`, it reduces, up to a nonzero factor depending only
   on z, to `1/((zt-2)√(t(1-t)))`. This germ continues around the four circles
   at `Heun/Basic/Definitions.lean:529`. Its pole `2/z` stays outside both disks.
   Each loop changes the square-root sign. Shrinking the loops onto the interval
   therefore gives, up to sign and that nonzero factor, four times the integral
   from 0 to 1 of this expression with the positive real square root. The small
   endpoint arcs vanish as the square root of their radius. The real part of the
   integrand is strictly negative since `Re(zt-2) < 0` along the interval.
   Thus the integral is nonzero arbitrarily close to ζ, contradicting κ = 0.

As a numerical check, I used midpoint quadrature on each circle, choosing the square
root closest to its preceding value, starting at 1/2 and matching the initial product.
For `z = 1/2 + i·10⁻ᵏ` with k equal to 1, 3 and 5, the imaginary part was about
8.88580 with 500 points per circle and 8.88576624 with 5,000. The argument above is
mathematical and has not been formalized in Lean.

Before attempting a proof, decide how the kernel germ should be chosen jointly in z
and t. A candidate is `localBranchCpow` anchored at `ζ²-a` (line 517 of Definitions).
This addresses the exhibited jump only. The Gauss germs and continuation conditions
still need checking. A change to this tagged statement requires approval.

## 2. Generality and hypotheses

- **SphericalHarmonics/HarmonicDecomposition.lean:44.** The evaluated Euler identity
  uses neither real analysis nor the order on `Fin n`. The following generalization
  elaborated with Mathlib's `RingTheory.MvPolynomial.EulerIdentity`. It belongs with
  `MvPolynomial.IsHomogeneous` in `DLMFMathlib` if retained.

  ```lean
  open MvPolynomial
  example {σ R : Type*} [Fintype σ] [CommSemiring R] {k : ℕ} {P : MvPolynomial σ R}
      (hP : P.IsHomogeneous k) (x : σ → R) :
      ∑ i, x i * eval x (pderiv i P) = k * eval x P := by
    classical
    simpa [map_sum, nsmul_eq_mul] using congrArg (eval x) hP.sum_X_mul_pderiv
  ```

- **Same file:119–156.** `exists_unisolvent_sphere_points` needs only `1 ≤ n`.
  Line 132 invokes the sphere-vanishing lemma at line 90 with precisely that bound.
  The subsequent dimension identity is unconditional. At dimension zero and degree
  zero, the dimension is one and the sphere is empty, so a lower bound matters.
- **AlgebraicAnalytic/Algebra/Means.lean:60,77–105.** Nonzero inputs suffice to rule
  out a zero product in `weightedPowerMean_of_ne_zero`. For the limit at infinity,
  require nonnegative weights and a positive weight at a maximizing index. Other
  weights enter through nonnegativity. Without a supported maximum, inputs (1,2)
  and weights (1,0) give limit 1 instead of 2.
- **NumberTheory/Inversion.lean:67,114–147.** The unit criterion works over a field.
  Try `[CommSemiring R]` for multiplicativity of a Dirichlet inverse given `f * h = 1`.
  The proof constructs a multiplicative function from prime powers and uses sums,
  products and uniqueness of the inverse. Generalize the explicit type at line 122
  too. Keep the analytic L-series statement at line 56 separate.
- **MatrixArgument/Confluent.lean:195–197.** In the admitted Laplace formula,
  `hS` follows by subtracting the Hermitian matrices T and T − S, both positive
  definite. **MatrixArgument/GeneralizedConfluence.lean:353–355.** In the admitted
  Euler formula, `hb₁` follows for m ≥ 1 by adding the two real-part bounds and
  using `GammaBeta/GammaIntegrals.lean:375`. For m = 0 the Gamma product is 1.
- **Confluent/Zeros/ComplexZeros.lean:676,686.** Both admitted sign cases imply
  `hai`. A negative integer a would give `Real.Gamma a = 0` by
  `Real.Gamma_neg_nat_eq_zero`, contradicting either strict sign. This argument
  does not exclude positive integral `a-b+1`. Keep that distinction.
- **Bessel/CylinderZeroDifferences.lean:27,104.** Strict increase puts the midpoint
  of the first gap in its interior. Applying `hnext` there rules out both coefficients
  being zero. This supplies `hAB` and, for the second sequence, `hCD`.
- **NumberTheory/Basic/Functions.lean:151 and NumberTheory/Inversion.lean:73.**
  Both floor identities extend to n = 0 by totalized division and the value of
  the Dirichlet unit at zero. This is a convenience for Lean callers.

For stronger tagged results, retain the source statement and use the project's primed
form with the stronger-than comment in the tag. A model is
`IncompleteGamma/Basic/Definitions.lean:124–137`. Its unprimed hypotheses are
intentional. In `OrthogonalPolynomials/BoundsZeros/PointwiseAndZeroBounds.lean:525`
the primed Turán result explains the wider domain in prose but lacks the tag comment.
Do not delete hypotheses automatically from the 63 `underscore-hyp` candidates.

## 3. Proof replacements

The first three replacements elaborated as isolated examples with the pinned imports.
For each upstream theorem, `#print axioms` reported only `propext`, `Classical.choice`
and `Quot.sound`. These checks do not test downstream callers or import changes.

1. **Zeta/Zeros.lean:69–104.** Mathlib's
   `NumberTheory/LSeries/Nonvanishing.lean:483` gives the exact zero set in the
   closed left half-plane. The tagged corollary can keep its current type.

   ```lean
   intro h
   obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hs).mp h
   exact htriv n hn
   ```

2. **Hypergeometric/Elementary/ElementaryValueTools.lean:70** can use
   `(TauCeti.mul_cpow_of_re_pos hx hy s).symm`.
   **AsymptoticApproximations/Sums/LegendreDarbouxComplete.lean:253** has the
   forward version. Both require the same open right half-plane. Use TauCeti's
   `Analysis/SpecialFunctions/Pow/Complex.lean:148` at the call sites.
3. **SphericalHarmonics/FourierBesselAux.lean:152,268.** Use
   `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr` from
   `MeasureTheory/Integral/RpowLaplace.lean:74`. The exponent and both positivity
   assumptions agree.

Further source matches worth applying after checking callers and imports include

- **AlgebraicAnalytic/Spectral/Theory.lean:325–334.** Apply
  `MeasureTheory.integral_eq_zero_of_odd` from TauCeti's
  `MeasureTheory/Integral/OddSymmetric.lean:61` to the indicator with volume.
  Its general measure hypothesis is invariance under negation.
- **Legendre/UniformCoordinates/InverseCoordinates.lean:372–408.** Import
  `DLMF.Bessel.Basic.RealCylinder` and reuse `DLMF.Bessel.besselY_ofReal_eq_re`
  at line 73 of that file. Rewrite and take the imaginary part to recover zero.
  This removes a second limit argument for integer orders. Check callers at 425 and 535.
- **Coulomb/RhoEtaLimits.lean:1066,1149.** Use
  `(RCLike.isEquivalent_ofReal_iff (K := ℂ)).2 h` from
  `DLMFMathlib/Analysis/Asymptotics/Isometry.lean:38`, followed by multiplication
  by a constant if needed. The use at 1149 has constant 1.
- **EllipticIntegrals/Basic/Legendre.lean:413–414.** The wrapper simply reverses
  Mathlib's `Complex.ofReal_cpow`. Reverse the rewrite at 432, 444 and 509.

## 4. Documentation and naming

All 2,454 files opt into the module system, including 245 with a trailing
`-- shake: keep-all`. Only `Bailey.lean` and `BaileyLemma.lean` lack a module
docstring. Explain what each re-exports and where to find the identities or lemma.
Twenty more first module comments occupy at most two lines after trimming.
For example, `Heun/Pochhammer/Branches.lean:12` gives just a title. Describe the path
γ, the continuous logarithm L of γ − r, the lifted powers, continuation and derivative
lemmas at 61, 94 and 104. A good model is `GeneralizedHypergeometric/Basic/MeijerG.lean`,
which specifies the sheet, contour assumptions, normalization and main result.

**Missing formal docstrings.** The inventory identifies 46 public theorems, 13 public
lemmas and four public abbreviations in 12 files. The largest clusters are
`Mathieu/Hill/InceSpec.lean` (18) and `Lame/Polynomials/ProductCoordinates.lean` (16).
Start there and at `GeneralizedHypergeometric/Basic/MeijerG.lean:88,91,119,122`
where four public simp lemmas are undocumented. No missing public structure or public
field docstring surfaced. The scan also flagged 6,761 private items, including six
structures and 50 fields. For example, document the role of the two zero-gap alternatives
in `WignerSymbols/ThreeJHahn.lean:154–159` and the spectral bounds and recurrence in
`Mathieu/TraceSum/TridiagonalTrace.lean:25–30`.

**Accuracy matters even where a docstring is present.**

- `EllipticIntegrals/Basic/Legendre.lean:235` presents the quotient for D without
  restrictions. At k = 0 the integral at 406 gives π/4, while the quotient is zero
  in Lean. Give the domain of `LegendreDefinitions.lean:143` and add a zero-value lemma.
  At 416 the cast identity needs no positivity hypothesis.
- `Heun/Basic/Definitions.lean:253–266` gives a guaranteed disk. Terminating series
  can converge outside it, as in section 1. Likewise `MatrixArgument/Gaussian.lean:111`
  overstates what happens outside the unit ball. In dimension one, a = 0 and c = 1
  give a constant series even at −3, the transform of 3/4. Reserve the zero fallback
  for nonsummable series.
- `MatrixArgument/Basic.lean:79–83,435` mixes conventions for natural numbers.
  With Lean's ℕ, write `-c + (j-1)/2 ∉ ℕ` for one-based j or explicitly use positive
  integers with the printed shift. At m = 1 the current text excludes regular c = 1.
- `NumberTheory/Inversion.lean:63–69` proves only the unit criterion. Link the
  subgroup discussion to the product and inverse theorem at 144.

**Names.** Structure names generally use upper camel case and predicates often use
`Is…`. The four definition names flagged for underscores are `scaled_root`,
`airy_remainder_forcing`, `balancedMeijer_rightPoleEquiv` and `left_barnes_amplitude`.
Use `scaledRoot`, `airyRemainderForcing`, `balancedMeijerRightPoleEquiv` and
`leftBarnesAmplitude`. Adjust theorem stems together, for example
`analyticOnNhd_scaledRoot`. At `Airy/ModulusPhase/Nicholson.lean:124`, prefer
`ModulusPhase.continuous_remainder` to `ModulusPhase.remainder_continuous`.
At `Legendre/SpecialValues/HalfOrders.lean:377,459`, distinguish
`associatedP_one_half_cosh` and `associatedP_neg_one_half_cosh` by the mathematical
parameters instead of suffixes 15 and 16. The tags already supply equation numbers.
Review numeric suffixes individually since many numbers denote actual mathematical
values. Record any public renames in the existing rename map.

## 5. Placement, file length and proof structure

The import survey passed with 26 existing reciprocal area pairs, no new pairs, no
missing imports, unreachable modules, file cycles or foundational violations. One
strongly connected group spans 32 areas. This is an area-level maintenance concern.
The survey's 2,409 area modules and the filesystem count use different scopes.

- **Confluent/BarnesRightClosure.lean:32–304** declares seven public names in
  `Complex.BarnesContour`, including `poleAvoidanceDomain` and its openness theorem,
  which have no contour receiver. The file imports only general modules. Move this
  general theory beside `DLMFMathlib/Analysis/Complex/BarnesContourCycle.lean` and
  register it there. Preserve the existing namespace and check importers.
- **ExpIntegrals/AsymptoticRemainders.lean:71** puts a generic
  `HasIntegralAtTop.eq_integral_Ioi` in a specialized file. Move it to
  `DLMF/Core/ImproperIntegrals.lean`, already imported at line 15.
- **Lame/Polynomials/ProductCoordinates.lean:31–46** places real-valued elliptic
  coordinate functions directly in `DLMF.Lame`. Consider `DLMF.Lame.Real` for the
  real forms and their API. The shared Confluent and Hypergeometric namespaces
  across several directories are intentional.

**File sizes.** 95 files exceed 1,000 lines. None exceeds 1,500. Three are exactly
at the limit. Split `Coulomb/RhoEtaLimits.lean` at 518, 736 and 1167 into small
parameter and order limits, shared phase estimates, and the large-argument and
signed parameter limits. Split `AlgebraicAnalytic/Distributions/DiracDelta.lean`
at 351 and 625, with separate Legendre and Laguerre kernel modules at 785 and 957.
Split `SphericalHarmonics/HarmonicDecomposition.lean` around the zonal sections at
158, 857 and 1216. Keep the old paths as umbrellas. Seven lines exceed 100 characters.

**Proofs to refactor first.**

- `Spheroidal/FerrersSeries/RatiosAndSecondKind.lean:297,389` repeats 60 lines.
  Extract the eventual nonvanishing of adjacent coefficients, the recurrence
  `rD = -A` and the lower bound `k² ≤ D` together. The big-O error and ratio
  inequality then use separate final estimates. Keep the γ² = 0 case separate.
- `OrthogonalPolynomials/Beukers.lean:148,612` repeats 47 lines. Define the common
  summand once and prove integrability, its integral formula and summability of
  the integral norms before the two applications.
- `Heun/IntegralPath.lean:166` has about 316 proof lines. Isolate analytic partial
  derivatives (190–219), weighted path bounds (251–273), differentiation of the
  double integral (274–311), linearity and Fubini (322–394), then the two operator
  identities from 395 onward. This keeps the final argument focused on the ODE.
- `MatrixArgument/GeneralizedConfluence.lean:193–342` can separate termwise
  integration, the majorant, summability and the final interchange at 213, 255,
  297 and 319. Share the coefficient used at 74, 136 and 204.

## Scope of the checks

- The source scan counted 1,048,003 logical lines and 400 direct occurrences of
  `sorry` in Lean code. This is not a transitive axiom count. No admissions changed.
- The TSV contains review candidates. The doc scan associates formal comments across
  attributes with named declarations and checks ordinary indented structure fields.
  I matched source locations and names against Lean's declaration ranges and
  `findSimpleDocString?` after importing `DLMF`. All 63 public gaps and 6,414 private
  gaps matched. The remaining 347 explicitly private candidates say `source only`.
  Some sources were newer than their local build products. Generated declarations
  and constructors are outside the counts.
- `long-proof` estimates nonblank code lines from the start of a tactic proof,
  including its opening line. It flagged 2,681 proofs above 50 lines. `repeated`
  reports 521 within-file matches of at least eight consecutive normalized code
  lines across proofs, ignoring indentation, comments and string contents.
  These are approximate source matches. A short common tactic sequence need not
  justify a new lemma. The 301 `name-order` and 171 `number-suffix` rows are
  search results for selected patterns, not blanket rename recommendations.
- `python3 scripts/check_file_lengths.py` and
  `python3 scripts/import_survey.py --baseline scripts/import_baseline.json`
  passed. The isolated examples used `lake env lean --stdin`. No project build or
  full environment lint was performed for this documentation-only review.

## Implementation follow-up

The sections above and the inventory describe the starting revision. The following
changes apply to the working tree. The [rename map](reports/RenameMap20261101.tsv)
records declaration migrations and file splits. Its target for an upstream replacement
may require changing the orientation, arguments or proof at the call site.

### Statements and assumptions

- The initial power in `heun_integralEquation_example₁` now uses a local branch
  anchored at `ζ² - a`. The new `analyticAt_localBranchCpow_mul_sub` proves joint
  analyticity of that factor when the anchor is nonzero. The integral equation
  remains admitted. The proof of the complete continuation and contour argument
  remains open.
- The sphere unisolvence theorem allows dimension one. Euler’s homogeneous
  polynomial identity now works for finite variable types over commutative
  semirings. The nonzero-input power mean formula uses nonvanishing. New primed
  limits allow zero weights away from a supported extreme.
- The unit criterion for arithmetic functions now works over fields and the
  inverse multiplicativity argument over commutative semirings. Primed floor,
  inversion and divisor-sum identities cover zero. The complex analytic L-series
  results keep their analytic hypotheses.
- Primed matrix and Kummer results dispense with the inferred Hermitian,
  gamma-regularity and nonintegrality conditions described above. Results obtained
  from admitted formulas inherit those admissions. The untagged cylinder zero
  difference statements omit coefficient assumptions forced by the gap hypotheses.
- The Barnes limit-function formulas infer the real-part bound from the strip.
  The Kummer cube argument uses totalized division at a transformed pole. The
  logarithmic separation result for repeated Gaussian tails accepts every real
  argument. Its minimality consequence still requires the positive sign.
- The complete elliptic integral D now has a proved value at zero. The statements
  about Heun and matrix series distinguish a guaranteed convergence region from
  the behavior of a totalized sum. Matrix gamma exclusions use Lean’s convention
  for natural numbers.

### Proofs, names and organization

- Mathlib and TauCeti supply the zeta zero characterization, the half-plane
  power identity, integrability of the Gamma kernel and the odd-integral identity.
  Other proofs reuse the existing Bessel cast, asymptotic equivalence and
  complex power APIs. The Barnes right-closure argument is shared.
- The Heun proof separates partial derivatives, path estimates, differentiation
  under the integral, linearity, Fubini and the shared scalar calculation.
  The matrix Laplace proof separates the coefficient estimates and interchange.
  The spheroidal ratio estimates and Beukers integrals now share their common
  intermediate results.
- General contour, arithmetic-function, weighted power and polynomial results
  live in `DLMFMathlib`. The improper integral conversion lives in `DLMF.Core`.
  Real Lamé coordinate functions live in `DLMF.Lame.Real`.
- The Dirac delta, harmonic decomposition, Coulomb limits and Coulomb series
  imports now collect smaller modules. Two spectral topics also have separate
  files. Existing umbrella imports remain available.
- The changes address the named examples from the review. The inventory’s
  proof lengths, repeated lines, suffixes and soft file lengths remain prompts
  for individual judgment. No threshold alone mandates a rename or proof split.

### Additional findings from the build

- The Barnes left-residue convergence proofs work for nonresonant upper
  parameters without the separate pole exclusions. They share the argument
  that reversing a nonintegral difference preserves nonintegrality.
- Stronger tagged statements cover the Appell connection limit, the generalized
  hypergeometric Laplace integral, Heun double orthogonality and the spheroidal
  radial integral. The original source forms remain available. In particular,
  the extended spheroidal formula uses the real part of the squared parameter
  and Lean's totalized power.
- The untagged Liouville integral, Jacobi ratio estimates, Gauss seed and
  Papperitz solutions, Marcum formulas, spherical Helmholtz separation and
  radial heat derivative use fewer assumptions. The positive-sector and
  Lamé scaling wrappers keep their source restrictions.

### Validation of the updated tree

- The final `lake build` completed all 22,560 jobs. Direct Lean checks with
  `autoImplicit` and `relaxedAutoImplicit` disabled passed for 264 files with
  code changes. Documentation-only changes were checked by the full build,
  source scan and diff review.
- All 2,471 Lean files in `DLMF/` declare modules and have module docstrings.
  The source scan found no missing formal comments for named definitions,
  theorems, lemmas, structures or fields. Generated declarations, constructors
  and instance names are outside this count.
- The length check, import survey against the existing baseline and
  `git diff --check` passed. No source line under `DLMF/` exceeds 100 characters.
  There are 93 files above 1,000 lines and none above 1,500. The 26 existing
  two-way area pairs remain. The full import graph has no module cycles.
- Lake reports 400 direct admissions under `DLMF/`, unchanged in count.
  No other warnings remain there. Eight unused-variable warnings remain in
  four unchanged files of the supporting `DLMFMathlib/` library.
- The final `scripts/DumpDLMF.lean` axiom audit classified 10,472 reference
  entries as proved and 525 as dependent on admissions. It found no other
  nonstandard axioms. The 525 entries refer to 357 distinct declarations, 323
  of which contain a direct admission. A declaration can have multiple tags,
  and the source count of 400 also includes untagged declarations.
- Individual axiom checks confirmed the new branch analyticity lemma, both
  power mean limits, the evaluated Euler identity, multiplicativity of a
  Dirichlet inverse and the zero-inclusive Jordan totient convolution use
  only standard axioms. The Heun integral equation still uses `sorryAx`.
