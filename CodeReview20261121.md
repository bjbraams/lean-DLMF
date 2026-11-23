# Lean code review of DLMF

The review covers the current working tree under `DLMF/` at Git base `b5b0d4b`, including the
uncommitted proof work. The most urgent findings are two shared integral predicates that accept
undefined finite integrals, four more complex Carlson reductions with a branch-sign obstruction,
and a tagged Pearcey theorem missing from the public umbrella. [The audit inventory](CodeReview20261121.json)
contains source locations, the kernel checks, the ranked proofs, and the full file-length list.

## Correctness and hypotheses

1. **The convergence predicates can accept undefined integrals.** Take
   `f(t) = (t⁻¹ : ℂ)` for `t < 1` and zero otherwise. Lean proves both
   `HasIntegralAtTop f 0 0` and `HasPrincipalValueIoi f 0 1 0`. Every positive finite
   truncation from zero is non-integrable. In the principal-value case the right
   tail is genuinely zero, while each left truncation for `0 < ε < 1` is sent to zero
   by interval integration's totalization. The finite-interval
   `HasCauchyPrincipalValue` already checks truncated integrability and provides a
   model for a convergence-bearing half-line version. Review `HasIntegralAtBot` and the
   whole-line predicate for the same issue, and audit callers for where local
   integrability is already available. The Airy predicate has the same defect at
   positive poles. With `0 < c` its equivalence to the Core predicate at left endpoint
   zero is kernel-checked. [Core predicates](DLMF/Core/Basic.lean#L66)
   [Airy predicate](DLMF/Airy/Framework.lean#L67)
   [Finite-interval predicate](DLMF/AlgebraicAnalytic/Calculus/Basic.lean#L86)

2. **The Carlson rotation obstruction extends to four adjacent admitted reductions.**
   Use `aⱼ = j + 1`, `bⱼ = 1`, and rotate all coefficients by multiplication by `i`.
   Every factor stays on the positive real or positive imaginary ray. Corresponding
   principal square roots differ by `w = √i`, with `w⁴ = -1`. The determinants change
   sign and remain nonzero. The left sides change sign in each of the following cases.

   - For `integral_inv_s_Ioi`, take `y = 0`. For `integral_inv_s_Iio`, take `x = 0`
     with `bⱼ = -1` before rotation. The unrotated integrals are strictly positive
     and converge by comparison with `|t|⁻²` at infinity. The respective squared
     `U` arguments are invariant, so the right sides agree for the two inputs.
     [Half-line statements](DLMF/EllipticIntegrals/SymmetricReduction.lean#L448)
     [DLMF 19.29.6](https://dlmf.nist.gov/19.29.E6)
   - For `integral_ratio_s`, use `y = 0`, `x = 1`, and the permutation
     `(0, 1, 2, 3)`. The `R_D` term is invariant and nonzero. Its arguments are
     strictly positive before rotation, and its determinant prefactor is nonzero.
     The remaining term changes sign because its unsquared `U` changes sign.
     Adding the two alleged equalities would make the `R_D` term zero.
     [Ratio statement](DLMF/EllipticIntegrals/SymmetricReduction.lean#L474)
     [DLMF 19.29.7](https://dlmf.nist.gov/19.29.E7)
   - For `integral_ratio5_s`, keep the same interval and permutation and rotate
     the fifth factor too. The fifth factor is nonzero on the full interval.
     Before rotation, `U₀₁ = 6√2 + 2√10` and `U₀₅² = U₀₁² − 9/2 > 0`, so
     `Q₀₅² > 0`; also `S₀₅ > 0`. Rotation leaves these squared arguments and
     the determinant prefactor unchanged. The right sides agree, but the
     unrotated left side is strictly positive and the rotated one is its negative.
     [Fifth-factor statement](DLMF/EllipticIntegrals/SymmetricReduction.lean#L497)
     [DLMF 19.29.8–9](https://dlmf.nist.gov/19.29#E8)

   Lean checks the principal-root scaling, the quartic-product sign, the upper-ray
   `U` sign, and the algebraic contradiction for the two-term ratio formula.
   The full four counterexamples above are mathematical arguments. The already
   documented finite quartic and Bartky counterexamples also still apply to the
   current statements. Keep the proved positive-real quartic theorem as the usable
   interface while deciding on a branch-consistent complex formulation.
   [Existing counterexamples](REVIEW.md#L14371)
   [Positive-real theorem](DLMF/EllipticIntegrals/SymmetricReduction.lean#L529)
   [Bartky statement](DLMF/EllipticIntegrals/SymmetricQuadratic.lean#L250)
   [DLMF 19.22.7](https://dlmf.nist.gov/19.22.E7)

3. **The Heun continuation issue still reaches a theorem with a proof body.**
   The existing `a = 2`, `q = -5/18` example uses a detour around the third
   singularity to reach a branch analytic at 1. The germ from the Taylor disk
   reaches a different branch. The existential connected neighborhood in
   `IsHeunEigenvalue01` permits the detour. The admitted `analyticOn_ball` is
   therefore false under that predicate, and `heunFunction01_eq_heunLocal`
   inherits the problem through its proof. The branch in the eigenvalue
   hypothesis needs to agree with the Taylor germ near 1.
   [Predicate](DLMF/Heun/Basic/Definitions.lean#L225)
   [Theorems](DLMF/Heun/HeunFunctions.lean#L53)
   [Counterexample](REVIEW.md#L14318)
   [DLMF §31.4](https://dlmf.nist.gov/31.4)

### Generality

The kernel accepted removal of 191 individual binders from 155 admission-free theorems.
It checked simultaneous removals in all 155. An existing primed companion has the
resulting type in 120 cases, and five more have a primed companion with a different
type. The 30 entries without a primed companion include intentionally fixed signatures,
private callback arguments, and opportunities for a stronger API.

- `hasAsymptoticExpansion_associatedQ_zero_order` admits removal of degree regularity
  and both angular-margin inequalities. For the leading-term equivalent, both
  margin inequalities can go while retaining the nonvanishing assumptions that
  the proof uses. The exterior series and same-base powers are available on the
  stated filters even at the omitted degrees for the expansion.
  [Legendre normalization](DLMF/Legendre/PrincipalDegreeNormalization.lean#L52)
- `besselJ_mul_besselJ_sonine_angular` admits removal of both slit-plane hypotheses.
  In the existing proof the rescaling of the Bessel arguments is by positive reals
  in the interior, and the endpoints are handled by almost-everywhere congruence.
  The order hypotheses `-1 < μ.re` and `-1 < ν.re` supply the endpoint
  integrability. [Sonine integral](DLMF/Bessel/BookIntegralTransforms.lean#L132)
- `Volterra.integrableOn_value` retains `0 ≤ a` even though its foundational
  input `Real.integrableOn_volterraKernel` works for every real lower endpoint
  `a`. The distinct Laplace identity uses the lower-bound assumption when
  applying the Gamma integral. [Volterra kernel and wrapper](DLMF/Gamma/Volterra.lean#L95)
- `riemannNormalOperator_quadratic_iff` admits removal of the Fuchs sum condition.
  The coefficient calculation gives an operator identity with its displayed
  exponents. The Fuchs constraint remains meaningful when interpreting those
  exponents as singularity data for the source theorem. [Quadratic pullback](DLMF/Hypergeometric/RiemannQuadratic.lean#L37)
- The mixed paraboloidal double integral already illustrates an appropriate
  stronger interface. The companion accepts arbitrary indices, parameter and
  vertical-line origin because the inner integral vanishes by parity. Keep the
  tagged source formulation as its corollary. [Stronger companion](DLMF/Mathieu/Hill/ParaboloidalOrthogonality.lean#L73)

For special-function results, prefer preserving branch and normalization hypotheses
until the proof or a small-case check supports a broader result. The most useful scalar
generalizations here are for calculus and algebra shared across chapters.

## Naming, namespaces and docstrings

- The capitalization scan found 266 theorem-name candidates. A leading `Gamma`,
  `I`, or `X` often identifies an upstream constant and is consistent with
  names such as `Complex.Gamma_add_one`. Confirmed naming improvements include
  `airyLapL_hasDerivAt` → `hasDerivAt_airyLapL`, `airyLapB_dom` →
  `exists_airyLapB_exp_bound`, which spells out the domination conclusion, and `weierstrassSigmaIdx` → `weierstrassSigmaAtIndex`.
  The proof field `A_succ` in each coefficient structure could be
  `deriv_nextCoefficient_eq`, which identifies the derivative equation it stores.
  [Airy transforms](DLMF/Airy/Integrals/HalfLineLaplace.lean#L209)
  [Sigma family](DLMF/EllipticIntegrals/SymmetricRelations.lean#L1205)
  [Coefficient structures](DLMF/AsymptoticApproximations/ODE/Basic.lean#L325)
- All named declarations use an area namespace except three legitimate
  dot-notation extensions of `DifferentiableOn`, `HasFPowerSeriesOnBall` and
  `DirichletCharacter`. There are misplaced generic helpers within otherwise
  valid area namespaces. `DLMF.Mathieu.twoSidedSeq` is definitionally
  `Sum.elim a b ∘ Equiv.intEquivNatSumNat`, independently of its complex values.
  Lean checks the bridge. `Theta.deriv_zero_of_even` belongs in the general
  calculus layer if the library keeps a shared lemma for it.
  [Two-sided sequence](DLMF/Mathieu/Hill/Ince.lean#L245)
  [Even-function derivative](DLMF/Theta/Identities.lean#L945)
- Every one of the 32,436 explicit named declarations matched to compiled
  metadata has an effective formal docstring, including all 56 structures.
  All 249 directly declared fields have formal docstrings. Each of the 1,899
  Lean files starts its declarations after a titled module docstring and uses
  Lean's `module` system. The content still needs spot fixes. The Theta
  docstring reads “The derivative at  of an even differentiable function”.
  The Airy `LaplaceTransforms.negative_laplace` docstring gives only a formula
  reference. State the identity and its half-plane of convergence there.
  The HalfLineLaplace introduction says every transform is identified through
  a first-order ODE, although its Mellin evaluation uses the Mellin transform
  of Bessel K and Gamma identities. [Theta example](DLMF/Theta/Identities.lean#L945)
  [Airy declaration](DLMF/Airy/Integrals/HalfLineLaplace.lean#L455)
  [Airy module documentation](DLMF/Airy/Integrals/HalfLineLaplace.lean#L12)

## Reuse and proof factoring

- The compiled comparison found 43 local declarations with an exactly matching
  Mathlib or TauCeti theorem type among loaded dependencies. In 34 cases at least
  one matching upstream theorem is public. Some are already forwarding lemmas.
  For example, the wrappers around `Complex.norm_exp_I_mul_ofReal` and
  `Complex.norm_Gamma_le_Gamma_re` can be replaced at internal call sites.
  `arg_ne_pi_of_mem_slitPlane` can directly use `Complex.slitPlane_arg_ne_pi`.
  All three substitutions were checked. Retain independently useful public
  interfaces or DLMF coverage pointers where applicable.
  [Unit phase](DLMF/AsymptoticApproximations/Sums/LegendreDarboux.lean#L50)
  [Gamma estimate](DLMF/Gamma/Integrals/BarnesAndRamanujan.lean#L461)
  [Lambert W argument](DLMF/Elementary/Basic/LambertWConstruction.lean#L140)
- TauCeti's `deriv_neg_eq_neg_of_eventually_even` drops differentiability
  entirely for the derivative-at-zero equality, uses only evenness near zero
  and works for a normed target with torsion-free addition. This covers the
  Theta proof, the Jacobi forwarding lemma, and the separate Mathieu proof.
  Mathlib's `iteratedDeriv_mul` and `iteratedDeriv_id` replace the induction in
  Spheroidal's `iteratedDeriv_id_mul` with a two-term Leibniz calculation. The
  checked proof works over any nontrivially normed field with local
  `ContDiffAt` of the relevant order.
  [Theta](DLMF/Theta/Identities.lean#L945)
  [Jacobi wrapper](DLMF/JacobiElliptic/Derivatives/ThetaWronskians.lean#L58)
  [Mathieu proof](DLMF/Mathieu/Modified/Connection.lean#L82)
  [Spheroidal proof](DLMF/Spheroidal/Angular/FirstKind.lean#L41)
- The longest two algebra certificates in `MixedCyclicAlgebra` span 500 and
  388 proof lines. Factor the shared rational expressions for positive and
  negative shifts and prove their pairwise sum and product identities before
  clearing denominators. The certificate itself is already at the right scalar
  generality for the chapter. In `LegendreStieltjes`, split the 403-line
  kernel/Ferrers proof at the phase normalization, quadratic argument and
  Gamma factors. That would expose checks reusable by the analytic
  continuation and leave the compact-uniform asymptotic proof focused on
  the remainder. [Jacobi certificates](DLMF/JacobiElliptic/Cyclic/MixedCyclicAlgebra.lean#L34)
  [Legendre kernel proof](DLMF/OrthogonalPolynomials/LegendreStieltjes.lean#L133)
- In `Mathieu/SmallQ` and `SmallQCeSe`, several proofs use the same finite
  continuity and residual-tail estimates with a different Fourier cutoff
  or polynomial residual. Extract the tail estimate parametrized by cutoff,
  supported indices and vanishing order. For the Jacobi addition formulas,
  factor the six repetitions of theta-coordinate change and denominator
  nonvanishing in `ThetaAndQuotients`. In Wigner 6j symmetries, turn the
  repeated admissibility transport into a lemma on the relevant tetrahedral
  permutations before assembling the numerical formula.
  [Mathieu residuals](DLMF/Mathieu/SmallQ.lean#L96)
  [Mathieu Fourier coefficients](DLMF/Mathieu/SmallQCeSe.lean#L316)
  [Jacobi quotient proof](DLMF/JacobiElliptic/Addition/ThetaAndQuotients.lean#L498)
  [Wigner symmetries](DLMF/WignerSymbols/SixJ.lean#L756)

The scan found 362 theorem or lemma proofs over 100 lines and 665 groups of repeated
eight-line proof fragments after filtering overlapping windows. These are screening
counts. The examples above identify mathematical steps to extract.

## File organization and size

- **Restore the tagged negative-axis Pearcey asymptotic to the umbrella.**
  `DLMF.CoalescingSaddles.Asymptotics` advertises
  `cuspoidIntegral_two_zero_atBot` but imports its module for proofs only.
  A module-mode check can use the positive-axis analogue from `import DLMF`
  and needs the direct Pearcey import for the negative-axis theorem. Make the
  Pearcey import public here. The public-import graph has 18 modules with
  declarations available only by direct import. Many contain proof helpers
  whose current visibility is appropriate.
  [Umbrella and module docstring](DLMF/CoalescingSaddles/Asymptotics.lean#L8)
  [Tagged theorem](DLMF/CoalescingSaddles/Asymptotics/Pearcey.lean#L35)
- The foundational import checks passed. All 280 foundational modules are
  reachable through public imports from `DLMF.Basic`, and the checked
  foundational declarations had no direct admission or theorem dependence
  on `sorryAx`. All chapter modules are reachable in the full import graph.
  Airy's `airySector` is definitionally `Core.sector`, and the two definitions of
  logarithmic Bessel I agree for all orders and arguments by a checked Lean bridge.
  Use the common sector filter and canonical Bessel API when reorganizing this
  framework. Compare the exceptional integer conventions separately before
  unifying the Y or K definitions.
  [Airy framework](DLMF/Airy/Framework.lean#L87)
  [Core sector](DLMF/Core/Basic.lean#L187)
  [Canonical Bessel I](DLMF/Bessel/Basic/Definitions.lean#L95)
- **181 files exceed 1,000 lines, with a maximum of 1,399.** There are no
  hard-limit violations. Good split points are the `§19.25(i)–(iii)`
  Legendre/Bulirsch relations versus the Jacobi, Weierstrass and hypergeometric
  bridges in `SymmetricRelations` (1,399 lines), the addition and Landen
  formulas versus argument and lattice-parameter transformations in
  `Theta/Identities` (1,395 lines), and the Laplace transforms versus the
  Mellin, Stieltjes and repeated tails in `Airy/Integrals/HalfLineLaplace`
  (1,377 lines). Move the generic principal-value subtraction lemma alongside
  the shared predicate once its convergence contract is settled.
  [Elliptic split](DLMF/EllipticIntegrals/SymmetricRelations.lean#L977)
  [Theta split](DLMF/Theta/Identities.lean#L817)
  [Airy split](DLMF/Airy/Integrals/HalfLineLaplace.lean#L898)
  [Principal-value lemma](DLMF/Airy/Integrals/HalfLineLaplace.lean#L1127)
- Nine physical lines exceed 100 characters. Seven are in
  `AsymptoticApproximations/ODE/LiouvilleGreen.lean` and one is in each of
  the incomplete-Gamma and orthogonal-polynomial umbrellas. The full build
  also reports 1,619 non-admission diagnostics under `DLMF/`, including
  626 unused `simp` arguments. Those warnings give concrete locations
  for routine proof cleanup.
  [Liouville–Green](DLMF/AsymptoticApproximations/ODE/LiouvilleGreen.lean#L500)
  [Incomplete gamma](DLMF/IncompleteGamma.lean#L49)
  [Orthogonal polynomials](DLMF/OrthogonalPolynomials.lean#L124)

## Validation and scope

The ordinary build passed with 20,664 jobs, and the `DLMF.Basic` and `DLMF` entry build
passed with 20,315 jobs. Lean 4.36.0 used the Mathlib and TauCeti revisions in the
current [Lake manifest](lake-manifest.json). The import survey found no missing project
imports, file cycles or forbidden foundational imports. There are 42 two-way area
pairs, unchanged from Git HEAD. Eighteen are beyond the checked-in survey baseline,
which causes the baseline-mode check to return 1. The inventory lists all 18.
The project length check passed for all 2,473 Lean files.

The declaration, field, import and physical-length checks cover the full subtree.
Mathematical generality beyond kernel-removable binders, semantic documentation,
branch correctness and proof factoring were reviewed by sampling and targeted tests.
An exact-type upstream scan cannot find equivalent results with different syntax or
more general hypotheses. The 1,322 direct admissions and 1,349 theorems depending on
`sorryAx` are counts within `DLMF/`. This review records findings for the current code
and leaves the Lean sources as supplied.
