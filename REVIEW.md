# Mathematical review of the lean-DLMF project (formerly lean-AAR)

## Parallel DLMF proof round, 2026-11-13

This round starts from committed state `164d2dcd409e75be84cbf1fc0c75e286d1926b60`,
with 884 direct admissions and the existing dependency pins. The baseline full build passes
17,062 jobs. The requested working interval is 07:52–15:52 UTC, with three parallel proof
workers and one integrating agent under the available concurrency limit. All agents are
finished; changes are saved without an agent commit. The proof work and approved follow-up are complete: 64 original admissions are proved,
leaving 820. Of these, 62 preserve their original statements and two use the approved
transcription corrections described below.

Completed proofs are saved progressively in `DLMF/` and reusable support in `DLMFMathlib/`:

- Chapter 1: the distribution jump formula (1.16.17–18), both principal-value Fourier
  transforms (1.16.48–51), Faà di Bruno (1.4.13), Jordan separation and the interior winding
  sign (1.9(iii)), both argument-principle formulas (1.10.9–10), Poisson summation under
  the original integrable-second-derivative hypothesis (1.8.14), its bounded-variation
  cosine form (1.8.15), integration of an L¹ Fourier series including interval endpoints (1.8.12), and the Lebesgue-constant
  asymptotic (1.8.9).
- Chapter 4: the arcsine continued fraction on the full principal cut domain (4.25.3).
  The arcsinh fraction (4.39.2) is also proved after the approved natural-number-division repair.
- Chapter 16: the general square identity (16.12.3), three Appell identities
  (16.15.4, 16.16.5_5 and 16.16.7), Watson and Whipple summation (16.4.6–7), the Thomae
  transformation (16.4.11), and joint analyticity of the unit-argument 3F2 function.
  The parameter proofs include terminating upper parameters; they add no exclusions.
- Chapter 17: the bilateral 4ψ4 sum (17.8.6) and its parameter continuation, including
  the exceptional upper parameters in the cancelled expression, and the even bilateral 2ψ2
  sum and its continuation (17.8.8). `BilateralSummations.lean` has no remaining admissions.
- Chapter 19: the symmetric Legendre relation (19.21.1), RC addition with zero arguments
  (19.26.17), RJ integrals (19.28.7–8), all four elliptic Mellin integrals (19.28.1–4),
  the RC Legendre representation (19.2.22), descending incomplete F/E Landen formulas
  (19.8.13), complete E's nome series (19.5.9), RF and RG sphere integrals including
  allowed zero nodes (19.23.6 and 19.23.6_5), the general spherical Carlson integral
  (19.23.9) after the approved denominator-parentheses repair, both nome expansions (19.5.5–7),
  the full complex logarithmic K/E series (19.12.1–2), the logarithmic RG remainder
  (19.27.6), the complementary-K inequalities (19.9.5), and both third-kind logarithmic
  asymptotics (19.12.4–5), including the principal-value case.
  `EllipticIntegrals/Expansions.lean` and `Asymptotics.lean` have no remaining admissions.
- Chapter 21: uniqueness up to a constant for entire functions with the Riemann-theta
  quasiperiods (21.3(i)), including the empty coordinate type.
- Chapter 24: the central-factorial Bernoulli formula (24.6.3), both Hankel determinants
  (24.14.11–12), both Euler congruences and the Bernoulli, Kummer and Voronoi congruences
  (24.10.2–4 and 24.10.6–9), together with the Bernoulli–Stirling congruences modulo
  prime squares and cubes (24.15.9–10). `BernoulliEuler/Arithmetic.lean` and
  `RelatedNumbers.lean` have no remaining admissions.
- Chapter 26: both Stirling subtraction identities (26.8.27 and 26.8.33).

Reusable support includes compact half-line integration by parts, regular-distribution
jumps, Hilbert regularization, absolutely convergent Poisson summation, scalar Faà di Bruno,
periodic complex translation invariance, weighted argument principles, continuous phase
lifts, Fourier kernels and integrated Fourier convergence, periodic logarithmic averages,
polynomial discrete integration, mixed-moment determinants, p-adic Bernoulli estimates,
sparse power-series remainders, parameter-dependent bilateral sums and elliptic substitutions.
The old private cosine partial-sum kernel is relocated to `Real.cosinePartialSumKernel`
with its definition body preserved and its existing callers adapted.

The Fourier-series file now has no admissions. Its stronger Poisson cosine theorem drops
an unnecessary separate decay hypothesis; the original tagged statement and hypothesis
names are retained as its corollary.

The current inventory is `reports/Admissions20261113.tsv`, the manifest is
`ProofRound20261113.json`, and the compiled audit is `scripts/CheckDLMFProofs20261113.lean`.
`reports/ProofRound20261113ChapterCounts.tsv` classifies admissions by their first recorded
DLMF reference, with untagged support in a separate group. Its counts therefore add to the
project total rather than counting a multi-reference declaration more than once.
The independent `scripts/verify_proof_preservation.py` comparison checks 24,704 existing
public declarations, their tags and the public/private definition bodies against the
committed baseline. It records exactly the two approved statement corrections, with unchanged DLMF tags,
and finds no other statement changes, no definition changes, no new admissions and no
new axioms. The optional correction record matches exact old and new theorem headers;
without that option the audit reports both statement changes. The applied record is supplied
with `--approved-corrections reports/ProofRound20261113Corrections.json`. The report is `reports/ProofRound20261113Preservation.json`. It also checks the mathematical
docstrings of all 17 relocated public declarations; two obsolete admission labels are removed.
The eight affected acquisition ledgers are refreshed from the compiled cross-reference dump,
with no missing declaration links. Their current status paragraphs include untagged support
in their source areas.

The latest full build passes 18,076 jobs. The combined audit checks 437 declarations with standard axioms only, and direct checks
pass for all 122 changed Lean source files. Both repaired modules also pass targeted builds,
and both certificate scripts pass enhanced strict checks. The import survey has no cycles,
missing modules or foundational violations. It reports one new two-way area pair,
EllipticIntegrals/Theta: the nome-series proof imports foundational theta derivatives,
while existing theta relations already import elliptic integrals. The import graph is acyclic.

Two tagged-statement repairs are applied with user approval and complete proofs: the arcsinh
numerator coercion (4.39.2) and the denominator product binder in the spherical Carlson formula
(19.23.9). The patch is retained as an applied record. `StatementReview20261113.md` and two
Lean certificate scripts record the evidence and audit the corrected production theorems.
Neither repair changes a function definition or a parameter hypothesis. No further approval
is pending. Six other admissions need mathematical review: rhombic-lattice monotonicity and
five complex Landen transformations. Their counterexample evidence is numerical, explicitly
distinguished from the Lean certificates; no unproved replacement domain is proposed.
Those six statements remain unchanged.

The next nearby arithmetic obstacles are the Bernoulli and Euler separability theorems
and the Bernoulli real-zero-count asymptotic. A final review of neighboring hypergeometric
admissions found no short corollary of the new 3F2 and bilateral formulas: the remaining
7F6 transformations still need a nonterminating Dougall argument, and the remaining q-series
identities need further connection or asymptotic-limit theory. No incomplete development
for these targets is installed.


## Approved parallelogram-area and quartic-transform repairs, 2026-11-13

The user approved both prepared statement corrections. Both tagged theorems now have
complete proofs, removing two further admissions and reducing the project total from
886 to 884 (57 original admissions removed since the updated-dependency baseline).

- `DLMF.AlgebraicAnalytic.hausdorffMeasure_parallelogram` uses
  `Measure.euclideanHausdorffMeasure 2`, so the normalization agrees with ordinary area.
  The Gram determinant and the linear-image formula prove it for arbitrary sides,
  including zero and dependent sides.
- `DLMF.AlgebraicAnalytic.fourierCosTransform_quartic` requires `|a.im| < a.re`.
  Partial fractions use the positive-real-part parameters `a(1 + I)` and `a(1 - I)`.
  The DLMF tag explicitly records the restriction relative to the printed wider domain.

These are the only two changed DLMF statements. Existing definition bodies are unchanged.
The correction patch is retained as an applied record in
`reports/DLMFStatementCorrections20261112.patch`. The two certificate scripts now check
these production theorems and retain the counterexamples to the original statements.
The main inventory, manifest, preservation report and Chapter 1 ledger reflect the repairs.
No further statement approval is pending. Changes are saved without a commit.

Validation: both affected modules pass targeted builds and direct source checks; the full
build passes 17,062 jobs. The combined audit checks 368 declarations with standard axioms
only, and both counterexample scripts pass strict module-mode checks. The import survey,
file/line limits and whitespace check pass.

## Proofs with the updated dependencies, 2026-11-12

This round starts from clean commit `095580c3193c4f3639ac6e1683a24333b54579dc`, with
Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`, TauCeti
`396c3bd971e9722aa8656231760e710fe641d8cf` and Lean `v4.36.0-rc2`. The starting full
build passes all 16,794 jobs. A comment-stripped source inventory finds 941 direct
admissions. The user authorizes up to eight hours of work throughout DLMF with four
concurrent agents, including the integrating agent. Priority remains on DLMF results.

Initial proof targets are corrected Jacobi determinant identities, Motzkin lattice-path
enumeration, the Airy Bi principal-value formula and the negative-axis Pearcey asymptotic.
Checked proofs are installed progressively in the library. Unfinished experiments remain
outside the source tree. The two checked tagged-statement repairs were subsequently approved
and proved in the follow-up recorded above.

The combined audit imports exposed an upstream overlap not detected by the ordinary
build: TauCeti now provides `MeasureTheory.IntegrableOn.hasDerivAt_integral_Ioi`.
The redundant local proof is removed in favor of that stronger result, and the sole
caller in `EllipticIntegrals/SymmetricPrincipalValue.lean` is adapted to its argument order.
The endpoint continuity extension remains local. The Bessel asymptotic API now also
includes its normalized leading-error limit for use in the Pearcey proof.

Before the approved follow-up, the completed round contains 55 proofs of original admissions,
with all 941 starting admitted statements preserved. The completed work includes:

- Motzkin and Narayana lattice-path enumeration, both multiset permutation statistics,
  and the two variable-index near-diagonal Stirling asymptotics (Chapter 26).
- Both four-point Jacobi determinant identities, the epsilon/theta identity, and the
  Fourier and hyperbolic series of squared sn (Chapter 22), plus theta Gauss reciprocity
  and all four theta logarithmic lattice power series (Chapter 20).
- The Airy Bi principal value and the full complex-sector Scorer Hi and positive-axis
  Scorer Gi Stieltjes formulas (Chapter 9).
- Multivariable Taylor's theorem, both Hessian tests, the polar, cylindrical and spherical
  Laplacians, harmonicity in polar coordinates, Descartes parity, both surface
  reparametrizations, Stokes, self-adjoint spectra, all three trigonometric Hilbert bases,
  Hill determinant convergence, Van Vleck sector bounds, eleven Fourier transform entries,
  the two remaining Mellin-table formulas, the Hilbert symmetric-cutoff identity,
  distributional sequence convergence and both Stieltjes-distribution derivative identities
  (Chapter 1).
- The Euler-number hyperbolic series (Chapter 24) and negative-axis Pearcey asymptotic
  (Chapter 36).

`reports/Admissions20261112.tsv` records each starting declaration and its current source
location and status. `ProofRound20261112UpdatedPins.json` records the dependency pins,
completed declarations and statement comparison. The retained standard-axiom audit is
`scripts/CheckDLMFProofs20261112.lean`. The independent preservation comparison is retained in
`reports/ProofRound20261112Preservation.json`. These records include the final compiled proof status and source locations.

The upgraded combined imports also expose a duplicate squared-L²-norm theorem; the local
module now imports the TauCeti result and retains its existing `MemLp` orientation adapter.
A complex nonvanishing helper had the same name as a different TauCeti result, so its name
now explicitly indicates the nonzero imaginary part. Its type and proof are preserved,
and the rename is recorded in `reports/RenameMap20261101.tsv`. The generic along-curve
second derivative theorem is generalized from complex scalars and target to arbitrary
nontrivially normed scalar fields and normed targets, preserving its name and all callers.
That proof round changes no tagged statement or existing definition body; the two approved
follow-up statement corrections are recorded above.

The raw Hausdorff measure in `hausdorffMeasure_parallelogram` has a normalization defect.
`scripts/CheckDLMFHausdorffNormalization.lean` proves the negation of its exact universally
quantified original statement, using the coordinate unit square, and checks the corrected formula
with `Measure.euclideanHausdorffMeasure 2` for every pair of sides, including dependent
and zero sides. Both proofs use standard axioms only. The normalized production statement
is now proved following the user's approval.

The quartic cosine-transform formula also fails under its stated condition `0 < Re a`.
At `a = 1 + I` and `x = π/2`, the transform has `Re + Im = 0`, whereas the proposed
right side has `Re + Im < 0`. This argument respects Lean's totalized integral and does
not assume integrability at the real-axis pole. The retained
`scripts/CheckDLMFQuarticTransform.lean` proves this counterexample, the negation of the
original universal statement, and the same transform formula under `|Im a| < Re a`.
Its proof decomposes the kernel into quadratic denominators with positive-real-part
parameters `a(1 + I)` and `a(1 - I)`. The wider domain is also printed in
[DLMF Table 1.14.2](https://dlmf.nist.gov/1.14#T2). The production theorem now requires the
corrected sector, and its tag records the restriction. Both corrections in
`reports/DLMFStatementCorrections20261112.patch` are applied with the user's approval.

The final full build passes all 17,060 jobs. The retained combined audit checks
366 declarations with standard axioms only. The import survey finds no foundational
violations, missing project imports or file cycles. It reports one new two-way area pair,
Theta and Weierstrass: theta logarithmic coefficients use the foundational Weierstrass
lattice definitions, while the existing Weierstrass modular foundation uses theta
functions. The file graph remains acyclic. This reviewed pair is recorded in the
import baseline, which now has 24 pairs. Earlier Chapters 6–8/12, 13–15 and 20–36 axiom
checks also pass with the upgraded dependencies.

The completed source proofs reduce the direct-admission inventory from 941 to 886.
By chapter, the closures are 34 in Chapter 1, three in Chapter 9, five each in Chapters 20
and 22, one in Chapter 24, six in Chapter 26 and one in Chapter 36. In addition, the
existing `vanVleck_arg_limit` corollary no longer depends on an admitted sector bound.
The Chapters 20–36 inventory now has 467 direct admissions, down from 485 at this round's
start. Its 2,915 tagged local theorems comprise 2,439 standard-axiom proofs, 467 direct
admissions and nine results depending on admissions; the additional theorem is the stronger
Gauss reciprocity form. Definitions, theorem declarations and DLMF tag occurrences have
different totals, so these compiled counts are not interchangeable with the source inventory.

The initial source comparison checks 24,408 starting public declarations. Before the approved
follow-up, it finds no changed mathematical definition bodies, private definition bodies or
existing DLMF statements/tags; all 45 moved public declarations preserve their signatures.
Its only changed theorem header is the documented untagged along-curve generalization.
The refreshed preservation report additionally records the two approved DLMF statement changes. The three removed local declarations
are the two adopted TauCeti results and the renamed imaginary-part helper. No new admission
or axiom is added. All 1,699 Lean source files meet the 1,500-line limit; new source lines
meet the 100-column limit, and `git diff --check` passes.

The Wilson integral (5.13.5) was also inspected, but no safe short reuse route was found:
upstream and the local proved Barnes API provide the first Barnes lemma, while the needed
second-lemma/Wilson evaluation and local Wilson orthogonality remain unproved. Further
unfinished experiments are kept outside the production tree. The final Stieltjes proofs use the finite restricted measure
and its signed cumulative function, preserving jump atoms without clamping or a global
variation bound. All proof workers have finished.
Toolchain and dependency pins are unchanged, and the saved work is not committed.

## Chapters 20–36 status review and proof priorities, 2026-11-12

The review starts from the verified, uncommitted Chapters 13–15 proof state. The user
sets those chapters aside for this round. The acquisition ledgers and area entry points
exist for all seventeen later chapters. Source inventory and a fresh compiled tag dump
agree on 493 direct admissions in the selected chapters. Among 2,913 local tagged
theorems, 2,410 have standard axioms only, 493 have direct admissions and ten more depend
on admitted results. Mathlib and TauCeti declarations and recorded pointers cover 184 distinct chapter items;
including the other upstream dependency raises that count to 185. These are counts
of Lean declarations and recorded pointers, not a claim that every DLMF prose assertion
has an independently audited acquisition entry.

The starting direct-admission inventory by chapter is:

- Chapter 20, theta functions: 12.
- Chapter 21, multidimensional theta functions: 7.
- Chapter 22, Jacobi elliptic functions: 15.
- Chapter 23, Weierstrass elliptic and modular functions: 8.
- Chapter 24, Bernoulli and Euler polynomials: 17.
- Chapter 25, zeta and related functions: 10.
- Chapter 26, combinatorial analysis: 32.
- Chapter 27, functions of number theory: 32.
- Chapter 28, Mathieu functions and Hill equations: 118.
- Chapter 29, Lamé functions: 24.
- Chapter 30, spheroidal wave functions: 29.
- Chapter 31, Heun functions: 18.
- Chapter 32, Painlevé transcendents: 40.
- Chapter 33, Coulomb functions: 35.
- Chapter 34, Wigner symbols: 28.
- Chapter 35, functions of matrix argument: 35.
- Chapter 36, integrals with coalescing saddles: 33.

The full starting inventory, with stable qualified declaration names and DLMF references,
is in `reports/Chapters2036Admissions.tsv`. The per-chapter compiled status is in
`reports/Chapters2036Status.tsv`; it distinguishes direct admissions from dependence
on other admissions. Open conjectures in Chapter 27 are represented as propositions
and are not selected as theorem-proving targets. Results retained solely from supporting
sources without a DLMF counterpart have lower priority.

The review shows several different mathematical gaps. Chapters 20–23 have substantial
proved theta and elliptic APIs, with remaining exact identities, modular transformations,
logarithmic expansions and parameter limits. Chapters 24–27 combine exact arithmetic
and enumeration with much deeper congruences, partition asymptotics and analytic number
theory. Chapters 28–33 have extensive canonical definitions and differential-equation
APIs, but many remaining spectral, orthogonality, perturbation, global-existence and
asymptotic theorems. Chapter 34 needs coefficient orthogonality and finite recoupling
sums; Chapter 35 needs zonal-polynomial normalization, matrix-integral transformations
and hypergeometric summations. Chapter 36 needs canonical-integral evaluations, contour
and oscillatory representations, asymptotics, and global saddle-connection geometry.

The chosen priorities are exact identities and reusable analysis that can be closed from
existing proved APIs: Jacobi addition identities, Wigner/Legendre product integrals,
matrix Laplace inversion, and canonical-integral evaluations. Further assignments cover
arithmetic/combinatorics and the later differential-equation chapters. High admission
counts alone do not set the order: a uniform Mathieu expansion, Painlevé connection
formula or prime-number error term can require substantially more theory than a finite
identity. Five focused workers completed their assignments in two waves using the three available
concurrent worker slots, alongside integration and proof work by the root agent.

The completed proofs remove eight original direct admissions, preserving their statements:

- `DLMF.JacobiElliptic.jacobi_det_sum_zero` (22.8.19–20) and
  `DLMF.JacobiElliptic.jacobi_prod_sum_zero` (22.8.21). Polynomial certificates from the
  addition laws prove the identities away from auxiliary denominator zeros; entire theta
  numerators and analytic continuation remove those temporary restrictions.
- `DLMF.BernoulliEuler.bernoulliFun_two_mul_add_one_bounds` (24.9.4). The proof keeps the
  first three sine Fourier modes and controls the tail by the zeta value at four. The
  Chapter 24 inequalities file now contains no admissions.
- `DLMF.Mathieu.paraboloidalHc_Hs_double_orthogonal` (28.31.24). Finite cosine/sine
  polynomial parity makes the angular integral vanish. A tagged primed theorem also
  permits arbitrary indices, parameter and complex vertical origin.
- `DLMF.WignerSymbols.legendrePolynomialP_mul_legendrePolynomialP` (34.3.19) and
  `DLMF.WignerSymbols.integral_legendrePolynomialP_mul_mul` (34.3.21). The existing
  Gegenbauer product at parameter one half and the factorial formula for zero-projection
  Wigner symbols give the coefficients. Legendre orthogonality and the cosine substitution
  give the triple integral, including all degree configurations.
- `DLMF.MatrixArgument.matrixLaplaceTransform_inversion` (35.2.2), including dimension
  zero. General vector-valued radian Fourier inversion, the symmetric-matrix trace pairing
  and the exact volume normalization give the corrected existing matrix formula.
- `DLMF.CoalescingSaddles.cuspoidIntegral_two_zero_left` (36.2.19), for every real nonzero
  symmetry-line argument. A quadratic substitution gives a parabolic-cylinder Laplace
  integral, its Kummer expression and the quarter-order Bessel formula, with both signs
  of the argument handled explicitly.

One further original theorem, `DLMF.Mathieu.paraboloidal_isWhittakerHillSolution`
(28.31.18), is now independent of admissions. The defining homogeneous equation holds
both for the chosen Ince polynomial and for its zero fallback; the proof no longer uses
admitted existence/specification theorems. The equation and finite-polynomial parity API
are proved in foundational modules, with no theorem-layer imports.

The final compiled inventory has 2,914 local tagged theorems: 2,420 use standard axioms
only, 485 are directly admitted, and nine depend on other admissions. The additional
local tagged theorem is the stronger primed Mathieu orthogonality statement. Direct
admissions by chapter are now 12, 7, 13, 8, 16, 10, 32, 32, 117, 24, 29, 18, 40, 35, 26,
34 and 32, respectively, for Chapters 20 through 36. The target inventory records all
493 starting declarations and their current status; the chapter status file records the
final compiled counts. The six proof-affected acquisition ledgers have been refreshed; the Chapter 31 ledger
also records the approved domain correction.

A separate boundary audit proves that `DLMF.Heun.stieltjes_card` is false for `N = 0`,
`n = 1`, singular point zero and residue one: its solution set is empty, whereas its
binomial expression is one. The five standard-axiom checks are retained in
`scripts/CheckChapters2036Statements.lean`. With the user's approval, the statement now
requires `1 ≤ N`, so there are at least two singular points. Its proof remains admitted.
Comparison of all 493 starting statements finds this approved domain correction as the
only statement change. Existing definition bodies are preserved.

Validation: the ordinary full `lake build` passes all 15,902 jobs. Each changed library
module passes its authoritative targeted build and direct check with the package options.
The newly written proof modules also pass tactic-aware unused-variable checks with
warnings treated as errors. The complete existing Bernoulli file has preexisting
unused-name warnings outside the new proof under those extra flags; its package-option
check and the isolated new proof's stricter check both pass. The retained
`scripts/CheckChapters2036.lean` audits 56 declarations with standard axioms only;
the preceding Chapters 13–15 audit also passes all 255 declarations. The fresh complete
tag dump reports no nonstandard axioms. The import survey reports no foundational
violations, missing modules, file cycles or new two-way area pairs (the existing baseline
has 23). File and line limits and `git diff --check` pass. All five workers have finished;
no proof experiments remain active, and toolchain and dependency pins are unchanged.

## Further Chapters 13–15 proofs, 2026-11-11

This round continues from the verified, uncommitted interruption-cleanup state described
below, based on `e09cd1109fcda085e29fb68a835e088b860707e7`. Five additional original admissions
are proved without changing their statements:

- `DLMF.Confluent.kummerM_transition` (13.8.6), for every complex parameter `a`.
- `DLMF.Confluent.kummerU_transition` (13.8.7), for every complex parameter `a`.
- `DLMF.Legendre.ferrersP_dougall_series` (14.18.9), including `μ = 0` and `x = 1`.
- `DLMF.Legendre.associatedQ_addition` (14.18.5), on the full stated exterior domain.
- `DLMF.Legendre.associatedP_large_order_uniform` (14.15.2), uniformly for every `x > 1`.

The Kummer U proof makes an analytic quadratic-saddle substitution in its Laplace
integral. A Gaussian Watson estimate gives the first two terms for `Re a > 0`, with
an exponentially small tail. The recurrence at `z = b` extends the result downwards to
all complex `a`, and reciprocal-Gamma identities give the original normalization.
The generic quadratic-Laplace and Gaussian-Watson APIs are in `DLMFMathlib`.
The original tagged declaration moves unchanged to `Confluent/Asymptotics/Transition.lean`,
which is imported by `LargeParameter.lean`. The M transition proof reflects the same
saddle coordinate in its finite Euler integral. An exponential tail bound and a Gamma-ratio
estimate give the expansion for positive real part; the diagonal M recurrence extends it
to every complex parameter. Its original tagged declaration moves unchanged to
`Confluent/Asymptotics/EulerTransition.lean`.

Dougall's series follows by applying the Ferrers fractional integral to the proved
order-zero Legendre expansion. A summable majorant justifies termwise integration when
`μ > 0`. At `x = 1` the canonical totalized Ferrers values handle nonzero order, while
the order-zero case uses the ordered, conditionally convergent endpoint coefficient sum.
The Q addition proof continues its Fourier coefficients from the Ferrers interval through
a connected complex strip to the exterior hyperbolic arguments, keeping the lower-bank
Q–Ferrers connection and all integer-order phases explicit. Fourier reconstruction gives
the original series. The finite-interval holomorphy adapter is general complex analysis
in `DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean`. `Legendre/Sums.lean` now has
no admissions.

For the uniform P approximation, `x = coth u` transforms the equation into an integrable
perturbation of the modified-Bessel normal form of order `ν + 1/2`. The total perturbation
norm is `|ν(ν+1)|`. Exponential normalization at infinity and uniqueness identify the
Legendre solution with the constructed recessive solution. The resulting relative error
is at most `2|ν(ν+1)|/μ` for `μ > max 1 (4|ν(ν+1)|)`, uniformly for `u > 0`, and hence
for every `x > 1`. Positive-real square roots and Gamma factors match the original
principal-branch leading term, including degree `ν = -1/2`.

The cumulative original-target inventory remains in `reports/Chapters131415Admissions.tsv`.
Nine of the original 36 admissions are proved; 27 remain: five in Chapter 13, 21 in
Chapter 14 and one in Chapter 15.
Original statement types and definition bodies are preserved. No new axioms, admissions,
dependency changes or build-setting changes are introduced. The pre-existing edits to
`reports/DLMFErrata.tex` are preserved. No commits or external submissions are made.


Validation passes: the ordinary `lake build > /tmp/DLMF-build.log 2>&1` completes
15,882 jobs. Strict direct checks cover all 38 changed or new Lean sources and the two
library entry modules. The expanded retained `scripts/CheckChapters131415.lean` audit
checks 255 declarations; every dependency set is a subset of `propext`, `Classical.choice`
and `Quot.sound`, with no `sorryAx`. All 36 original target types were compared with the
baseline and remain unchanged. The inventory agrees with the direct admission scan.
The import survey reports no foundational violations, forbidden closure imports, missing
modules, cycles or new two-way area pairs (23 existing pairs). File and line limits,
whitespace checks and `git diff --check` pass. No unfinished source module remains.

## Chapters 13–15 proof round and interruption cleanup, 2026-11-11

This round starts from `e09cd1109fcda085e29fb68a835e088b860707e7`, with 36 original
admissions: eight in Chapter 13, 27 in Chapter 14 and one in Chapter 15. Four are now proved:

- `DLMF.Confluent.kummerM_large_a_b` (13.8.17).
- `DLMF.Legendre.ferrers_barnes_integral` (14.17.5).
- `DLMF.Legendre.ferrers_triple_integral` (14.17.17).
- `DLMF.Legendre.conical_stieltjes_integral` (14.20.13).

The Kummer proof bounds the Pochhammer coefficient ratio to second order, sums the
exponential-series majorant, and combines this with a Binet-integral estimate for the
scaled-Gamma ratio. The original tagged theorem moves unchanged to
`Confluent/Asymptotics/JointParameters.lean`, imported by `LargeParameter.lean`.
The Barnes proof uses a boundary Gauss fractional integral and a quadratic Ferrers
transformation. The triple-integral proof combines the skew pairing of P and Q with
polynomial orthogonality and parity; a separate primed theorem also covers zero degrees.
The original positive-degree theorem moves unchanged to `Legendre/Integrals/FerrersTriple.lean`.
The conical proof derives a Gauss self-Stieltjes identity from its moments and analytic
continuation, then transforms it to the conical kernel.

The user requested an interruption check before the remaining proofs were integrated.
No agents or builds were still running. The completed support is retained: modified-Bessel
Green-kernel bounds and a perturbation solution constructor, an integrable hyperbolic
remainder, uniqueness of normalized recessive solutions, a summable Legendre-series
majorant and the ordered endpoint coefficient sum. These are proved lemmas, not closures
of the remaining target admissions. The unfinished Kummer U transition, Dougall series,
Legendre uniform approximation and Chapter 15 Bessel approximation remain admitted.
Their exploratory files are outside the library in `/tmp`; no incomplete new module or
new admission is left in the project.

The inventory `reports/Chapters131415Admissions.tsv` records all 36 original targets,
including current locations. There are 32 left: seven in Chapter 13, 24 in Chapter 14
and one in Chapter 15. All 36 original statement types were compared with the baseline
and remain unchanged. Existing definition bodies, branches, normalizations, dependencies
and build settings are preserved. An earlier cylinder-normalization concern was withdrawn:
the counterexample had different parentheses from the original statement. Its temporary
production module and import were removed; no statement repair is required on that basis.
The separately modified `reports/DLMFErrata.tex` was preserved untouched during this cleanup.
No commits or external submissions were made.

Validation passed: the ordinary `lake build > /tmp/DLMF-build.log 2>&1` (15,860 jobs),
strict direct checks of all 24 changed or new Lean files, and the retained
`scripts/CheckChapters131415.lean` audit of 102 declarations. Every audited declaration
uses only `propext`, `Classical.choice` and `Quot.sound`, or a subset; none depends on
`sorryAx`. The import survey reports no foundational violations, forbidden closure imports,
missing modules, file cycles or new two-way area pairs (23 existing pairs). The admission
inventory, file and line limits, and whitespace checks pass.

## Airy and Bessel proof round, 2026-11-10

This round starts from `7871bc5243ace72d43b5af83cbee0e2a7b541b11` together with the
uncommitted Chapter 8 Laguerre-series work described below. Chapters 9 and 10 contained
31 admissions: 30 in Airy and one in Bessel. Eight original Airy admissions are now proved:

- `airyAi_stieltjes` (9.10.18), throughout `|arg z| < 2π/3`.
- `airyBi_complex_zeros_sector` and `airyBiDeriv_complex_zeros_sector` (§9.9(i)).
- `airyAi_fourth_integral` (9.11.18), with value `log 3/(24π²)`.
- `generalizedAiryB_asymptotic` (9.13.11), with the stated `O(1/ζ)` error.
- `generalizedAiryA_negative_even_asymptotic` (9.13.10), for every stated even order.
- `olverAiry_rotated_recessive` (9.13.18), uniformly on the full closed subsectors.
- `scorerHi_mellinBarnes` (9.12.24), throughout its original complex sector and for
  every vertical line `-1 < Re s < 0`.

The Airy Stieltjes proof transforms the self-Stieltjes formula for
`U(1/6,1/3,2ζ)` using `u = (4/3)t^(3/2)`. Its helper module keeps the principal-power
normalizations explicit. The Bi sector proof integrates Airy's equation on the segment
from zero to a nonreal zero. The real and imaginary parts of the resulting energy identity,
with the positive initial values, give `Re z > 0` and `3(Re z)² < (Im z)²` for zeros of
either Bi or Bi′. These inequalities give `π/3 < |arg z| < π/2`.

The fourth-power integral uses Mellin Parseval for Ai². Gamma reflection reduces its
vertical integral to `sinh(t/3)/(t cosh t)`; the identity
`2 sinh(t/3)/cosh t = tanh t - tanh(t/3)` and Frullani's formula give `log 3`.
The generic real integral and its absolute convergence are in
`DLMFMathlib/Analysis/Fourier/HyperbolicSecantLog.lean`.

The generalized Airy proofs use a uniform right-half-plane Kummer expansion and its
modified-Bessel I consequence. The sum of the two I terms gives the dominant generalized
B solution; cancellation of their leading terms gives the recession of A relative to B.
The quantitative I remainder supplies the required `O(1/ζ)` bound. The even-order symmetry
then gives the negative-argument A result. `Generalized.lean` remains a public umbrella;
its original declarations are split between `Generalized/Properties.lean` and
`Generalized/Asymptotics.lean` to respect the file limit.

The Scorer Mellin–Barnes proof rotates the cubic Laplace integral by `-arg(-z)/4`, placing
both Laplace parameters in the right half-plane, and applies Mellin Parseval. Cubic moments,
Mellin convergence and the vertical-line majorant are in
`DLMFMathlib/Analysis/MellinCubicLaplace.lean`. The original tagged theorem moves unchanged
from `Scorer/Representations.lean` to `Scorer/MellinBarnes.lean`, avoiding an import cycle.
Its public name and its availability through the Scorer umbrella are preserved.

There are 23 admissions left: 22 in Airy and Nicholson's integral in Bessel. The complete
starting inventory, with current statuses and locations, is in
`reports/Chapters910Admissions.tsv`. The principal remaining proof requirements are:

- Nicholson's formula needs a modified-Bessel product identity and controlled boundary
  limits for `Kν(ε ± ix)`, including the singular endpoint.
- The Ai²/J₀ transform needs an oscillatory cubic Bessel transform. The whole-line Ai³ and
  Ai²Bi integrals need conditional triple-product transforms; their negative-axis tails
  have amplitude `|x|^(-3/4)`, so absolute Fubini alone does not suffice.
- The four remaining generalized Airy expansions need continuation across the principal
  cut in ζ, or uniform oscillatory J expansions on sectors approaching that cut.
- The Hi Stieltjes formula needs a complex-parameter rational Mellin transform, Gamma
  triplication and a vertical-line change of variables. The Bi and Gi principal-value
  formulas need compatible boundary limits; the Bi substitution also needs invariance of
  the symmetric principal value under `u = t^(3/2)`.
- Repeated Ai integrals need uniform oscillatory-tail induction. The hyperasymptotic
  remainder estimates, signed phase-error bounds, complex Scorer zero simplicity,
  modulus-ordered complex Bi enumeration and common zero expansions remain open.

No statement defect was found. All 31 original target statement types were compared with
the baseline and remain unchanged; all 19 original generalized Airy definition bodies
are unchanged. Existing branches, normalizations, dependency pins and build settings are
preserved. The earlier Laguerre-series proof and its supporting sources are retained.
No commits or external submissions were made.

Validation passed: the ordinary `lake build > /tmp/DLMF-build.log 2>&1`
(15,838 jobs), strict direct checks of all changed Lean files and registered umbrellas,
and the retained `scripts/CheckChapters910.lean` audit of 54 declarations. Every audited
proof uses only `propext`, `Classical.choice` and `Quot.sound`, or a subset; none depends on
`sorryAx`. The preserved Chapter 6–8/12 audit also passes all 131 declarations. All 110
original generalized Airy declaration statements are preserved through the split.
The import survey reports no foundational violations, forbidden imports in the closure of
`DLMF.Basic`, missing modules, cycles or new two-way area pairs (23 existing pairs).
The admission scan agrees with the 23 remaining targets in the ledger. File and line limits
and `git diff --check` pass.

## Laguerre series proof for Chapter 8, 2026-11-10

The baseline for this round is `7871bc5243ace72d43b5af83cbee0e2a7b541b11`, with
51 admissions across Chapters 6–8 and 12. The repaired statement
`DLMF.Confluent.upperIncompleteGamma_laguerre_series` (8.7.6) is now proved with its
full domain `Re a < 1/2`, `x > 0`, using `laguerreExtended`. Its statement is unchanged
from the approved repair. The total falls to 50: Chapter 6 has one, Chapter 7 five,
Chapter 8 28, and Chapter 12 16. No other admission is closed in this round.

`DLMF/IncompleteGamma/LaguerreSeries.lean` proves absolute convergence by a
Bessel–Gaussian representation of the Laguerre coefficients. A finite shift ensures
integrability at zero for every complex parameter, including negative integers. The
weighted exponential-series tail cancels the Gaussian. At infinity the resulting
majorant has exponent `Re a - 3/2`, giving exactly the required condition `Re a < 1/2`.
The proof then integrates the Laguerre generating series termwise on `(0,1)` and uses
`t = u/(1+u)` to identify its integral with the upper incomplete Gamma function.

The supporting Laguerre generating-series theorem holds for every complex parameter,
using the polynomial continuation. The existing quotient-version theorem retains its
statement and is a corollary. A regularized Kummer bridge also covers exceptional
parameters when the terminal Gamma argument has positive real part. The Bessel real-axis
bounds, weighted exponential-series estimates, and fractional substitution are proved
in their corresponding general library modules. Existing definitions, branches,
normalizations, tagged statement types, dependency pins and build settings are preserved.

Validation passed: the ordinary `lake build > /tmp/DLMF-build.log 2>&1` (15,820 jobs),
strict direct checks of all nine changed Lean files, and the retained
`scripts/CheckChapters67812.lean` audit of 131 declarations, including the closed admission
and all new support. Every audited declaration depends only on standard axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset), with no `sorryAx`.
The import survey reports no forbidden foundational imports, missing modules, cycles or new
two-way area pairs; 23 two-way pairs remain. File and line limits and `git diff --check`
pass. The admission scan agrees with the 50 remaining admissions in
`reports/Chapters67812Admissions.tsv`. No commits or external submissions were made.

## Chapters 6–8 and 12 proof round, 2026-11-10

The baseline is commit `84ce46335483b5c848c591206e6766614d2a5d80`. The four chapter
areas contained 56 admissions: one in Chapter 6, five in Chapter 7, 33 in Chapter 8 and
17 in Chapter 12. Four original admissions are now proved without changing their statements:

- `pcfDescendingZero_eventually`: positive real zeros and derivative zeros eventually
  supply any prescribed finite descending-zero index. The proof combines Sturm comparison,
  Rolle's theorem and finiteness of zero tails.
- `tricomiIncompleteGamma_two_parameter_zeros_negative_x`: every interval between consecutive
  nonpositive integer parameters contains a unique zero for fixed negative real argument.
  A strictly decreasing partial-fraction series gives uniqueness; the endpoint signs give
  existence. Two adjacent intervals give the original cardinality statement.
- `regularizedIncompleteBeta_mellinBarnes` (8.17.10): Fourier transforms of the Gamma and
  Kummer kernels and Fourier Parseval give the stated vertical integral, including its
  convergence hypotheses.
- `upperIncompleteGamma_indented_integral` (8.6.9): subtracting the value at the pole gives
  the regular part of the signed Cauchy boundary limit. The principal value is holomorphic
  for positive-real-part Laplace parameter. The positive-real formula then extends to the
  original complex domain by analytic uniqueness, with both logarithmic branches retained.

Following the approved positive-order Beta repair, the current total is 51 admissions:
Chapter 6 has one, Chapter 7 five, Chapter 8 29,
and Chapter 12 16. The declaration inventory is `reports/Chapters67812Admissions.tsv`.
`ZerosIntegrals` remains a compatibility umbrella for the split `Zeros` and
`IntegralTransforms` files. The general real-axis iterated-derivative bridge moves unchanged
from its private Stieltjes-transform proof to `DLMFMathlib.Analysis.Complex.IteratedDeriv`.

Additional independent proofs give the leading inverse-erfc asymptotic
`invErfc(x)/sqrt(log(1/x)) → 1`, an explicit first Gaussian remainder bound, and the
full-disk Maclaurin expansion of the first uniform incomplete-Gamma coefficient. The latter
also identifies every `D(0,n)` with the corresponding inverse-saddle coefficient. The
all-order inverse-erfc and uniform-Gamma admissions remain: the latter need an all-order
bridge between the actual scaled-Gamma asymptotic coefficients and the inverse-saddle
Taylor coefficients.

The separate theorem `DLMF.Confluent.incompleteBeta_large_a_uniform_of_pos_order`
proves the uniform endpoint expansion for fixed `b > 0` and every `N ≥ 1` independently.
The corrected canonical theorem `DLMF.Statistical.incompleteBeta_large_a_uniform` now
requires `hN : 1 ≤ N` and follows from this proof. Its proof gives a bound for every positive `a`:
positive-order derivatives of the generating kernel are bounded uniformly on the
nonnegative axis, Taylor's theorem bounds the kernel remainder, and the endpoint moments
satisfy a uniform `F_N = O(a⁻ᴺ F₀)` comparison. The exact decreasing-exponential change of
variables connects the Beta integral to those moments. The specialized integral bridge in
the source check reuses the general proved bridge.

Three defective variants have independently proved counterexamples:

- `parabolicCylinderU_rotational_addition`: at `a = -1/2 + 2i`, `x = y = 0` and
  `t = π/4`, its nonzero even terms have norms bounded below by a positive multiple
  of `1/n`. The series cannot have a sum. The endpoint requires the strict real-part
  condition or a terminating parameter. The certificate is
  `RotationalAdditionEndpoint.not_hasSum_rotational_addition_endpoint` in
  `DLMF/ParabolicCylinder/SourceChecks.lean`.
- `upperIncompleteGamma_laguerre_series`: at `a = -1`, `x = 1`, the totalized
  hypergeometric Laguerre realization vanishes in every positive degree. Its series
  sums to `exp(-1)`, while the upper-Gamma recurrence and `Γ(0,1) > 0` show that
  `Γ(-1,1) ≠ exp(-1)`. The intended polynomial continuation is already available as
  `laguerreExtended`. The certificate is
  `LaguerreSeries.not_hasSum_laguerrePolynomialL_neg_one_one` in
  `DLMF/IncompleteGamma/SourceChecks.lean`.
- `incompleteBeta_large_a_uniform`: at `b = 1/2`, `N = 0`, the ratio of the exact
  Gamma-normalized integral to `F₀` is at least `sqrt(ξ)`, where `ξ = -log x`.
  This contradicts uniformity for all `0 < x ≤ 1`. The certificate is
  `BetaUniformEndpoint.not_incompleteBeta_large_a_uniform_zero` in the same file.
  The positive-order formulation requires `1 ≤ N`.

The owner approved the three statement repairs, and they are now applied. Canonical
definitions and declaration names are preserved. The source checks retain the independent
counterexamples to the defective variants and do not invoke the statements they refute.
The applied edits are:

- The rotational-addition statement retains the existing hypotheses and adds
  `t = π/4 → |y.im| = x.re → a.re < -1/2 ∨ ∃ n : ℕ, a = -(n : ℂ)-1/2`.
  This restricts only the boundary where the counterexample occurs, and retains terminating
  parameters.
- The Laguerre series replaces `DLMF.OrthogonalPolynomials.laguerrePolynomialL a n x` by
  `DLMF.OrthogonalPolynomials.laguerreExtended a n x` in the Laguerre series.
  This preserves the intended parameter domain and uses the canonical polynomial continuation.
- The uniform Beta theorem adds `hN : 1 ≤ N` and uses the independently proved
  `incompleteBeta_large_a_uniform_of_pos_order`. The endpoint definitions and lemmas move
  unchanged into `BetaEndpointData`, so `BetaAsymptotics` can import the completed proof
  through `BetaEndpointBounds` without a cycle. Its existing public import interface is preserved.

The rotational-addition and Laguerre statements remain admitted after their repairs. The
corrected Beta theorem closes one further baseline entry, bringing the proof-round total
to five closed admissions, of which four retain their original statements.

Validation after the repairs passed: the ordinary
`lake build > /tmp/DLMF-build.log 2>&1` (15,812 jobs), strict direct checking of the five
repaired source files and the audit script, and the retained
`scripts/CheckChapters67812.lean` audit of 107 declarations. Every audited declaration uses
only standard axioms (`propext`, `Classical.choice`, `Quot.sound`, or a subset), with no
`sorryAx`. The admission scan agrees with the 51 remaining admitted rows in the inventory. The import
survey passes with no foundational-layer violations, forbidden foundational-closure imports,
missing modules or file cycles, and no new two-way area pairs (23 remain). All source files
satisfy the 1,500-line limit, changed sources satisfy the 100-column limit, and
`git diff --check` passes. No dependency pins, build settings or existing definition bodies
were changed. No commits or external submissions were made.

## Asymptotic roadmap preparation, 2026-11-09

The comparison is against `TauCetiProject/TauCetiRoadmap` revision
`3987f939f1e4324a8b7ba1d7b24a0681863add7a`, specifically layers 1–4 and 8 of
`TauCetiRoadmap/AsymptoticExpansions/README.md`. The selected mathematical scope is now
proved locally, with the two roadmap corrections described below.
The subsection inventory is `reports/AsymptoticRoadmapCoverage.tsv`.

The existing admission `lagrange_reversion` (2.2.7–2.2.8) is replaced by a proof with
its original statement. Formal Bürmann extraction now identifies every positive-degree
McMahon coefficient with the explicit Lagrange coefficient. The additional
`lagrange_reversion_of_isEquivalent` covers inverse branches on sets in a normed field,
including complex branches, with the stated eventual inverse equation and `x(y) ∼ y`.
The first three Lagrange coefficients, affine translation and the rational example
`x+a+b/x` are checked.

New proved modules supply the principal complex power and logarithm operations on
asymptotic series (`ComplexPowerSeries`), the logarithmic Watson lemma for arbitrary
complex exponent sequences (`WatsonComplexLog`), the general-kernel version for complex
exponent sequences (`WatsonComplexKernel`), Gamma bounds uniform on pole-separated strips
and their weighted vertical integrability consequences (`Gamma/VerticalStrips`), and the
complex Cahen–Mellin inversion formula (`Gamma/Integrals/ExponentialMellin`). The logarithmic
Watson theorem derives absolute convergence with the logarithmic factor from the original
Laplace-convergence and zero-endpoint hypotheses; it does not require an extra convergence
assumption. Existing tagged statements and definition bodies are preserved.

Termwise tail integration is proved in `IntegralPowerSeries`, for a continuous complex-valued
function with `a₀ = a₁ = 0`; it uses the original positive endpoint of the continuity domain.
`Basics/Calculus` applies Ritt's theorem to each finite remainder to differentiate the full
expansion in closed subsectors. `Basics/Existence` supplies the closed-sector Borel–Ritt
statement and its positive-axis specialization, by restriction from a larger open sector.

The oscillatory Mellin continuation admission is also replaced by a proof. Its canonical
model is the explicit vertical-ray integral from one. It is entire, agrees with the real
improper integral for `Re w < 1`, obeys conjugation under frequency reversal, and has the
value `i exp(iκ)/κ` at `w = 1`. At that boundary exponent the real improper integral has
no limit. The finite continued transforms are holomorphic and independent of truncation;
the entire-tail existence proof does not assume monotonicity of the exponents. Explicit
nonoscillatory continuations are proved on finite enlarged domains, including bounded
exponent sequences; their independence, holomorphy, residues and agreement with the original
transform are checked. Unbounded exponent sequences glue them into a meromorphic function
on the appropriate half-plane. The exponential and reciprocal-linear examples agree with
Gamma and `π/sin(πz)`, respectively, away from their poles. The oscillatory single-term,
two-term and quadratic-phase examples check the Jacobian and exponent normalization.
Adding the low tail gives the full oscillatory continuation on its convergence half-plane.
`Mellin/ContourAsymptotics` combines the contour shift and little-o remainder for
Handelsman–Lew. `VerticalResidues` expresses finite shifts and infinite residue sums using
Tau Ceti residues.

The inverse Laplace admission is replaced by a proof. The stronger primed theorem
dispenses with the differentiated expansion for arithmetic positive exponents; the
original statement is retained as a corollary. The proof subtracts sufficiently many
powers to obtain an absolutely integrable remainder, shifts its inversion line, and
uses the line `Re z = 1/t` for the small-argument bound. `LaplaceInversion` supplies
the contour and remainder estimates, and the power-kernel inversion is proved for
complex exponents with positive real part. `Integrals/InverseLaplace` proves the general
complex exponent-sequence form from expansions of `Q` and `Q′`, without assuming that the
real parts tend to infinity. The underlying inverse remainder estimate works for decay
order greater than one; integration by parts handles positive orders. `LaplaceConvergence`
proves boundary continuity on the closed half-plane and the equivalent tail-convergence
formulation of the Watson hypotheses.

The small-parameter Laplace admission is replaced by a proof using the convergent
exponential-integral power series for each subtracted tail and the Taylor moment expansion
for the integrable remainder. The regular-part uniqueness theorem identifies the moment
coefficients with the prescribed continued Mellin transform. The real-order cutoff form
is also proved. This proof does not use the admitted exact residue identity.

The logarithmic ray Laplace modules prove holomorphy, overlap agreement, existence of a
common holomorphic continuation, eventual coverage of closed substrips, complex-exponent
Watson expansions, and the exact complex-power model. Gluing uses uniform power and
exponential bounds on closed angular intervals. Local bounds at the two radial endpoints
are extended through the compact middle, so the split radius one is not an extra growth
assumption. The negative-axis values `±i√(π/R)` at `log R ∓ iπ` are checked for every
`R > 0`, using the rays `±3π/4`.

`Mellin/LaplaceResidueExpansion` proves the exact identity 2.5.43 under the actual
nonoscillatory asymptotic hypotheses, with Tau Ceti residues. Finite-subtraction regular
parts give a meromorphic continuation uniformly bounded at large imaginary height. Gamma
strip decay supplies both contour shifts and absolute convergence on the inversion lines.
The final interface chooses its intermediate line from the finite pole data. The exact
identities and the general inverse Laplace theorem pass the standard-axiom audit. A further
interface derives holomorphy directly from the stated exponent and Gamma pole locations.

The older, wider `laplace_expansion_residues` statement remains admitted and unchanged:
it does not assume the asymptotic expansion or finite-subtraction regular parts used in
DLMF. The new proof of the DLMF case is independent of that admission. The Bessel example
admissions are outside the roadmap's selected general-method scope.

The Fourier convergence criterion and its converse counterexample are proved: all
derivatives of `sin(t)/t` have uniformly convergent improper Fourier integrals for
frequencies at least two, but its first derivative is not absolutely integrable. The
reciprocal-linear factorial Watson expansion, the complex Gamma and inverse-power
normalizations, the punctured finite-point uniqueness API, the rational contour example,
and the elementary scale and formal-series checks are also proved. The half-line Gamma
example gives the explicit bound with `K=0` and `C=√(2π)`.

The roadmap's Layer 3 example has a sign error: its displayed definition
`q_s = d^(2s-1)/dt^(2s-1) (1+t²)⁻¹` omits `(-1)^(s+1)`. The local definition
`cosRationalCoeff` already includes this factor and agrees with DLMF 2.11.3. At `t = 2`,
the signed second coefficient is `144/625` and the third derivative is `-144/625`.
`scripts/CheckAsymptoticRoadmap.lean` checks this discrepancy without changing the correct
local definition. No change to the external roadmap is made here.

There is a second roadmap correction for 8.5: its phrase “every `δ ∈ (0,1)`” must retain
a pole-free final line, and if the residue sum uses `Re z < l` as in DLMF, `δ` must be small
enough not to omit a pole between `l-δ` and `l`. DLMF explicitly says “an arbitrary small
positive constant.” For a high tail `h(t)=t^(-3/2)` on `t>1` and zero below, the continued
transform is `1/(3/2-z)`. Choosing `l=2`, `δ=1/2` puts its pole on the integration line.
The local proved identity requires a pole-free line and sums exactly the poles crossed.
Source: <https://dlmf.nist.gov/2.5.iii>.

Validation completed with the ordinary full build, strict individual checks of all 45
changed library files, and `scripts/CheckAsymptoticRoadmap.lean`. Its 375-declaration axiom
inventory contains only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
The import survey against `scripts/import_baseline.json` reports no new two-way area pairs,
foundational violations, forbidden Basic closure modules, missing imports or file cycles.
All 1,592 Lean files satisfy the 1,500-line limit; changed Lean lines satisfy the 100-column
limit, and `git diff --check` passes. The affected-source admission scan finds only the
older, wider residue identity described above. No toolchain, dependency pin or build
configuration is changed, and nothing is submitted to the external roadmap.

**Approved Chapter 17 statement repairs, 2026-11-05:** the
[statement correction](#approved-chapter-17-statement-repairs-2026-11-05) replaces Fine's
first-series denominator and separates the cancelled q-Dixon form from its literal quotient.
Both core summations remain admitted; the literal q-Dixon corollary has a checked algebraic proof.

**Parallel DLMF proof round, 2026-11-04:** the
[new round](#parallel-dlmf-proof-round-2026-11-04) removes 25 admissions, reducing
1,058 to 1,033, with existing public statements and definition bodies unchanged. It completes
elliptic principal values and series, elementary continued fractions, q-transformations and
classical limits, and five zeta integrals. Two false Chapter 17 statements remain unchanged
with independent Lean counterexamples pending review.

**Foundational Basic layer, 2026-10-30:** the [reorganization](#foundational-basic-layer-2026-10-30)
adds `DLMF.Basic`, with 59 Basic entry points and no dependencies on DLMF theorem files.
All public source statements and definition bodies are preserved; 1,553 admissions remain.

**L'Hôpital, hyperbolic series, Carlson principal values and Appell reductions, 2026-10-30:**
the [new round](#lhopital-hyperbolic-series-carlson-principal-values-and-appell-reductions-2026-10-30) removes nine
admissions, leaving 1,553, with public types and mathematical definitions unchanged.

**Hölder–Minkowski equality, inverse series, Horn PDEs and elliptic bounds, 2026-10-30:** the
[new round](#holder-minkowski-equality-inverse-series-horn-pdes-and-elliptic-bounds-2026-10-30)
removes 14 admissions, leaving 1,562. The Chapter 1 inequalities file and Appell
definitions-and-series file are admission-free. A missing-parentheses Stieltjes
transcription is corrected; all other existing theorem types and definitions are retained.

**Inequalities, hyperbolic integrals, Appell PDEs and Jacobi epsilon, 2026-10-30:** the
[new proof round](#inequalities-hyperbolic-integrals-appell-pdes-and-jacobi-epsilon-2026-10-30)
removes 15 admissions, leaving 1,576. It completes all four Appell PDE declarations and
retains the original hypotheses, domains and mathematical definitions.

**Power-series operations, branches and Appell nonseparability, 2026-10-30:** the
[new proof round](#power-series-operations-branches-and-appell-nonseparability-2026-10-30)
removes ten admissions, leaving 1,591, and records a Lean-confirmed branch counterexample
to the current mean-centered R-function series.

**Series, Carlson bounds and Appell transformations, 2026-10-30:** the
[continuation round](#series-carlson-bounds-and-appell-transformations-2026-10-30) removes
20 further admissions, leaving 1,601, with existing statements and definitions unchanged.

**Analytic, elementary, elliptic and q-calculus proofs, 2026-10-30:** the
[new round](#analytic-elementary-elliptic-and-q-calculus-proofs-2026-10-30) removes 24 admissions,
leaving 1,621. It preserves existing statements and definitions, and records three
Lean-confirmed shifted-theta counterexamples and an RC boundary-branch issue.

**Dougall, Lommel and Weierstrass proofs, 2026-10-29:** the
[new proof round](#dougall-lommel-and-weierstrass-proofs-2026-10-29) removes four
admissions, leaving 1,645, without changing existing statements or definitions.
[DEFINITIONS2.md](DEFINITIONS2.md) expands the earlier definitions inventory beyond
sections whose headings contain “Definitions.”

**Later-chapter identities and series, 2026-10-29:** the
[new proof round](#later-chapter-identities-and-series-2026-10-29) removes 15 admissions,
leaving 1,649. Fourteen original statements are proved unchanged; the sigma product's
incorrect quotient-at-zero formulation is corrected and proved. The accompanying
[definitions catalogue](DEFINITIONS.md) records the live DLMF-to-Lean correspondence.

**Kernel, power-sum and Laplace-ray proofs, 2026-10-29:** the
[latest proof round](#chapter-12-kernel-power-sum-and-laplace-ray-round-2026-10-29)
removes three admissions, leaving 1,664. It completes general-kernel Watson, power-sum
asymptotics and the horizontal Laplace-ray identity without changing their statements.

**Fourier, Mellin and logarithmic Watson, 2026-10-29:** the
[new proof round](#chapter-12-fourier-mellin-and-logarithmic-watson-round-2026-10-29)
removes 15 admissions, leaving 1,667, and consolidates the five previously flagged
Chapter 1–2 statement issues.

**Items 1–6, 2026-10-29:** the [new proof round](#chapter-12-items-16-2026-10-29)
removes 28 further admissions, leaving 1,682, and identifies a derivative-compatibility
issue in the higher-order Haar statement.

**Chapter 1–2 proofs, 2026-10-29:** the [follow-up proof round](#chapter-12-proof-round-2026-10-29)
removes a further 24 admissions, leaving 1,710. The dated scope review below records the
1,734-admission snapshot before this round.

**Remaining admissions, 2026-10-29:** the [nature and scope review](#nature-of-the-remaining-admissions-2026-10-29)
distinguishes exact identities, analytic foundations, asymptotics and uniform convergence
from numerical approximation. It identifies one decimal-bound statement for a scope check.

**Admission proofs, 2026-10-28:** the [proof round](#admission-proof-round-2026-10-28)
removes 37 admissions and frees four existing downstream theorems from admitted dependencies.
The [structural cleanup](#file-proof-and-documentation-cleanup-2026-10-28) below describes
the preceding committed snapshot, recorded in [CodeReviewInventory.json](CodeReviewInventory.json).
The [earlier review](#code-and-organization-review-2026-10-28) records the pre-cleanup snapshot.

<a id="lhopital-hyperbolic-series-carlson-principal-values-and-appell-reductions-2026-10-30"></a>

## L'Hôpital, hyperbolic series, Carlson principal values and Appell reductions (2026-10-30)

This round removes **9 direct admissions**, reducing **1,562 to 1,553**.
[ProofRound20261030f.json](ProofRound20261030f.json) contains the declaration inventory,
source/type comparison, axiom audits and validation.

- The punctured finite-point L'Hôpital theorem allows the denominator to tend to infinity
  in absolute value without any numerator-limit assumption. Its generic increment-bound
  proof uses Cauchy's mean value theorem and two fixed anchors.
- The arcsinh series and near-one arccosh series preserve their original domains, zero
  values and selected cut banks. A generic principal-root scaling lemma replaces repeated
  square-root calculations.
- The negative-real RC principal-value formula is proved with the original symmetric
  truncation, including the improper endpoint at zero. It also proves RC divergence at
  zero from either side. A checked shrinking-excision helper for future negative-RJ work
  is preserved in the report but is not installed or counted as an admission removal.
- F1 Pfaff-second, F1-to-Gauss, F2-to-F1 and F3-to-Gauss germ reductions reuse shared Carlson
  representations and existing Gauss fiber sums. Their unchanged declarations move to
  `Appell/GermTransformations.lean`.

The ordinary full build passed **14,764 jobs**, and all **13 strict file checks** passed.
Every completed theorem and all **24 new helper theorems** depend only on the standard
three axioms. One existing private rotation lemma is exposed for reuse. Public types and
existing mathematical definitions are unchanged; the only source-signature difference is
renaming an unused private hypothesis binder from `h` to `_h`. The longest changed proof
has **57 lines**, and every library file remains under 1500 lines. The import survey finds
no new area edges, two-way pairs or definitions-to-theorem exceptions.

The Chapter 1, 4, 16 and 19 ledgers are refreshed. A subsequent, separately audited
organization pass implements the user's Basic-layer naming and dependency policy.

<a id="holder-minkowski-equality-inverse-series-horn-pdes-and-elliptic-bounds-2026-10-30"></a>

## Hölder–Minkowski equality, inverse series, Horn PDEs and elliptic bounds (2026-10-30)

This round removes **14 direct admissions**, reducing **1,576 to 1,562**.
[ProofRound20261030e.json](ProofRound20261030e.json) records the source and compiled
declaration comparison, full build, strict checks, axiom audits and import survey.

- Chapter 1: finite and integral Hölder and Minkowski equality cases, including zero
  functions and both positive exponent ranges for Minkowski. The entire
  `DLMF/AlgebraicAnalytic/Calculus/Inequalities.lean` file is admission-free. The mixed
  continuous/discrete Stieltjes integral formula is also proved after the transcription
  correction described below.
- Chapter 4: the principal arcsine series on the closed unit disk, including both
  endpoints; the arccosine series on its shifted closed disk, including the real cut
  segment `(1,3]`; Euler's arctangent series on `Re(z²) > −1/2`; and the rotated arctanh
  series on its full stated domain. The hyperbolic inverse-identities file is now
  admission-free. Beta moments, branch control and summation are separated into helpers.
- Chapter 16: all four Horn G2/G3 equations follow from Gamma coefficient recurrences,
  normal convergence and analytic Euler-operator calculus. The original declaration is
  moved unchanged into `Appell/HornDifferentialEquations.lean`; the paired G2 and G3
  systems have separate reusable proofs. `DLMFMathlib/Analysis/Complex/BivariateCalculus.lean`
  contains general coordinate-partial analyticity and mixed-partial symmetry adapters.
- Chapter 19: both complete-third-kind divergence limits, the sharp incomplete-first-kind
  bounds after division by `sin φ`, the RF–RC arithmetic/geometric bounds with both
  equality conditions, and RG bounds with one zero argument. Negative fixed moduli,
  `x = 0`, and the `y = 0`/`y = z` endpoints remain covered.

One statement correction is necessary. In `setIntegral_withDensity_add_dirac`, the old
right-hand side was parsed as the integral of the continuous integrand **plus a constant
atomic sum**, rather than the continuous integral **followed by** that sum. With `w = 0`,
`f = 1`, interval `(0,2)` and a unit atom at `1`, its assumptions hold but its conclusion
is `1 = 2`. The round report preserves a Lean counterexample and its standard-axiom audit.
Parenthesizing the continuous integral restores the formula described by DLMF 1.4.E23_3
and the existing docstring. No source caller uses the former statement.

All other existing theorem types and all existing mathematical definitions are unchanged.
The previously flagged Chapter 1–2 and principal-branch issues remain recorded in the
earlier reviews; the false branch statements are not used by these new proofs.

Validation passed: the ordinary full build completed **14,750 jobs**, all **17 strict file
checks** passed, and the compiled axiom audit found no nonstandard axioms. Every completed
proof and all **61 new helper theorems** use only the standard three axioms. The audit
records **26,964 source-range declarations** and **56,694 project theorems** including
compiler-generated declarations; **1,667** of the latter still depend on admissions.
All new declarations have docstrings, no new declaration exactly duplicates an upstream
theorem type, and no public declaration was removed. The longest changed proof is
**60 lines**; the largest library file remains **1,454 lines**.

The Chapter 1, 4, 16 and 19 acquisition ledgers are refreshed. Their status changes include
stale entries and moved source references, so the fourteen removals above are measured
from the separate source and compiled-axiom comparison. The definitions inventory is
unchanged.

The import survey records the new one-way area dependency **Elementary → Hypergeometric**:
the closed-disk arcsine proof reuses the proved Gauss boundary-summability result from
`Hypergeometric.Basic`. There are **no new two-way area pairs** and **no new imports from
definitions files into another area's theorem layer**. The 15 existing two-way pairs and
20 existing definitions-layer imports are unchanged.

The next useful targets are remaining inverse-function continued fractions, Appell
reductions, the negative-real RC principal-value formula and its negative-RJ
bridges, and the remaining Jacobi modulus limits and Fourier expansions. The latter RC
work needs a convergent principal-value calculation, not merely a notation adapter.

## Inequalities, hyperbolic integrals, Appell PDEs and Jacobi epsilon (2026-10-30)

This round removes **15 direct admissions**, reducing **1,591 to 1,576**.
[ProofRound20261030d.json](ProofRound20261030d.json) records the completed declarations,
helpers, source and compiled type comparisons, and validation. Earlier uncommitted work
and the definitions catalogue are retained.

- **Chapter 1: five.** The finite Hölder converse uses a normalized dual vector and handles
  the zero vector. Power means lie between the extreme entries, increase with their order,
  and attain equality precisely for constant entries; both negative and positive nonzero
  orders are covered. Strict Jensen reuses lean-codes' negative-power convexity lemma.
  Schwarz's equality case follows from Mathlib's affine characterization, and the generating
  coefficient formula follows from Cauchy's formal power series on an interior circle.
- **Chapter 4: two.** The exponential-sine/sinh integral includes absolute integrability for
  every nonzero real parameter. A summable bound on the term integrals justifies the kernel
  expansion and interchange. The sinh/sinh integral covers the full interval `−π < a < π`.
  Both evaluations reuse the proved Gamma digamma formulas. `Hyperbolic/Integrals.lean`
  now has three remaining admissions, all continued fractions.
- **Chapter 16: four.** All Appell F1–F4 PDE declarations are proved, covering eight equations
  on their original bidisc, diamond or F4 domain, including the coordinate axes. A general
  mixed-series differentiation and coefficient-recurrence framework lives in
  `DLMFMathlib/Analysis/Complex/BivariateDerivatives.lean`. Cauchy estimates prove convergence
  of the derivative families. Existing F1/F3 function symmetries now reuse coefficient
  symmetries. The Horn G2/G3 PDE bundle is the only remaining admission in
  `Appell/DefinitionsAndSeries.lean`.
- **Chapter 22: four.** The amplitude Maclaurin expansion has its stated `O(x⁷)` remainder for
  every real `m < 1`. Its initial derivatives come from the proved real ODE and Mathlib's
  Taylor theorem. The ns, ds and cs epsilon integral identities share a divided-slope
  regularization and an AE fundamental-theorem-of-calculus argument. Their full original
  intervals, including negative arguments, are retained. `JacobiElliptic/Related.lean` has
  four remaining admissions.

All completed results and new helper lemmas use only standard Lean axioms. Existing public
statement types and mathematical definitions are preserved. New declarations have docstrings,
and the four PDE docstrings now describe their equations and domains. Every library file
remains within 1,500 lines. The import survey adds no cross-area edge, two-way pair or
cross-area definitions-to-theorem import relative to the round's initial snapshot.

The final upstream audit found an existing `Real.strictConvexOn_rpow_of_neg` in lean-codes'
`ToMathlib.Analysis.Convex.NegativePower`. The power-mean proof imports that module directly;
the redundant local declaration created during prototyping was removed. The final report
also compares new theorem types with imported Mathlib, TauCeti and shared lean-codes results.

The full build, strict file and entry-module checks, compiled axiom audit and diff check pass.
The earlier branch-domain and Chapter 1–2 statement issues remain recorded in the preceding
reviews. This round makes no statement corrections and identifies no new statement issue.

Next opportunities include the Horn G2/G3 PDE bundle, further Appell reductions, finite and
integral Hölder/Minkowski equality cases, the remaining Jacobi expansions and modulus limits,
and the inverse elementary-function series. The round report preserves a concrete Horn PDE
coefficient/normal-convergence plan using the new generic framework.

## Power-series operations, branches and Appell nonseparability (2026-10-30)

This round removes **ten direct admissions**, reducing **1,601 to 1,591**.
[ProofRound20261030c.json](ProofRound20261030c.json) records the completed declarations,
helper lemmas, source and compiled type comparisons, and validation. Earlier uncommitted
proof work and the definitions catalogue are retained.

- **Chapter 1: three.** The reciprocal, logarithm and general principal-power coefficient
  expansions now converge near the origin under their original hypotheses. Analytic
  inversion and the identities `f g′ = f′` and `f g′ = ν f′ g` determine the recursive
  coefficients by finite convolution. Shared scalar-series adapters shorten the existing
  coefficient uniqueness and arbitrary termwise differentiation proofs.
- **Chapter 4: three.** Both principal logarithmic Bernoulli series are proved on the full
  stated disks. The sinc quotient avoids the negative real ray on its strip, and the tangent
  quotient has positive real part on its strip; the logarithm identities therefore preserve
  the principal branch. The cosh-square integral specializes the proved general cosh-power
  Beta integral and includes the exceptional zero parameter. The logarithmic Bernoulli
  declarations move, with the same public names and statements, into
  `Elementary/Trigonometric/LogarithmicSeries.lean`. `DirectIdentities.lean` now has no direct
  admissions. Both files satisfy the 1,500-line limit.
- **Chapter 16: two.** A coefficient obstruction proves generic nonseparability for all four
  Appell functions. The new general bivariate criterion and explicit differentiation of
  locally dominated sums remain in the Mathlib-only support layer. A sharper Gamma-pair
  bound proves Horn G3 convergence at `x = y = 1/8`, outside the previously stated sufficient
  region, for all the original nonintegral parameters.
- **Chapter 19: two.** The amplitude derivatives of F and E in terms of the symmetric D
  integral include the original endpoint domain, boundary amplitudes and exceptional
  modulus cases. An endpoint-to-path lemma supplies the interior slit-plane condition.

The completed proofs use only standard Lean axioms. Existing public theorem types and
mathematical definitions are preserved. New helper lemmas have docstrings; every library
file remains within 1,500 lines. The longest added or refactored proof is 58 lines. The
full build, strict file checks and compiled axiom audit pass. The import survey adds no
two-way area pair or cross-area definitions-to-theorem import relative to the beginning of
the round.

### A further principal-branch counterexample

The admitted `symmetricEllipticR_half_hasSum_mean` (19.19.7) is false with its current complex-domain
hypotheses. For n=2 and a=1, take
`z₀ = (−3200−798i)/169` and `z₁ = (−1120+3102i)/169`.
Their mean `A = (−2160+1152i)/169` is in the slit plane, and
`zⱼ/A = 1 ± (65/72)i`, so both stated radius conditions hold. The principal square roots
of the original and normalized nodes give opposite signs in the asserted scaling identity.

Lean verifies the hypotheses and the negation of the exact series conclusion using only
standard axioms. The complete reproduction and axiom log are embedded in the round report.
The original admission is retained for a branch-domain correction. Earlier shifted-theta,
RC boundary and Chapter 1–2 statement issues remain recorded in the preceding reviews.

Further opportunities include Appell reductions and PDEs using the new differentiation
API, repeated-parameter asymptotic coefficient cancellation,
Carlson principal-value bridges and the remaining inverse elementary-function series.

## Series, Carlson bounds and Appell transformations (2026-10-30)

This continuation removes **20 direct admissions**, reducing **1,621 to 1,601**.
[ProofRound20261030b.json](ProofRound20261030b.json) records the completed declarations,
reusable helpers, source and compiled type comparisons, and validation. Earlier uncommitted
proof work and the definitions catalogue are retained.

- **Chapter 1: three.** The real and imaginary binomial expansions of complex powers,
  the Cauchy product identity under convergence of all three series, and arbitrary termwise
  differentiation of a power series are proved. The Cauchy product proof uses Abel's limit
  theorem, so it includes conditional convergence at the boundary.
- **Chapter 4: five.** The normalized logarithmic sinhc and tanhc Bernoulli series share an
  odd-series integration lemma with the shortened log-cosh proof. The tanh Frullani integral
  includes absolute integrability. The arctangent series includes conditional convergence
  on the unit circle; its exterior expansion retains the principal-branch correction.
- **Chapter 16: four.** The asymptotic coefficient recurrence is proved on the stated
  distinct augmented-parameter locus by identifying its limiting coefficients with the raw
  finite recurrence. This does not assume the still-admitted repeated-parameter limit.
  The F3-to-F1 reduction and the first F1 and F2 Pfaff transformations follow from proved
  Gauss fiber sums and variable symmetries.
- **Chapter 19: seven.** DLMF 19.24.8 and 19.24.10–14 are proved from lean-codes' Carlson
  means, capacity estimates and strict order inequalities. Negative-integer R-function
  values (19.20.24) reuse the proved polynomial specialization. A shared coefficient
  normalization lemma replaces the duplicate calculation in the generating-series proof.
- **Chapter 25: one.** The Hurwitz zeta parameter Taylor expansion follows from its
  all-order parameter derivative and holomorphy. `Zeta/Hurwitz/SeriesAndContinuation.lean`
  now has no direct admissions.

The completed results depend only on the standard Lean axioms. Existing theorem types,
hypotheses and definitions are unchanged. New helper lemmas have docstrings, all library
files remain within 1,500 lines, and the import survey adds no area edge, two-way pair or
cross-area definitions-to-theorem import relative to this round's initial snapshot.
The full build and strict file checks pass; detailed axiom and validation data are in the
round report.

The previously flagged Chapter 1–2 statement issues, shifted-theta radii, RC boundary branch
and Leibniz transcription concerns remain recorded in the preceding review. This round
makes no statement corrections. Promising follow-up work includes the remaining Appell
reductions, a termwise partial-derivative API for double series, repeated-parameter
asymptotic coefficient cancellation, and the remaining principal-log trigonometric series.

## Analytic, elementary, elliptic and q-calculus proofs (2026-10-30)

This round removes **24 direct admissions**, reducing **1,645 to 1,621**. The preceding
uncommitted proof and definitions work is retained. [ProofRound20261030.json](ProofRound20261030.json)
records each completed declaration, helper, axiom dependency and source/type comparison.

- **Chapter 1: six.** The reversed finite and integral Minkowski inequalities retain zero
  cases and derive the required measurability. Winding-number integrality reuses TauCeti's
  absolutely continuous contour API. The Möbius inverse handles the pole and infinity. Both
  harmonic maximum principles reuse TauCeti, including the boundary result for arbitrary
  bounded open sets without assuming their closure has the same interior.
- **Chapter 4: seven.** Two hyperbolic bounds, the cosine product, cosecant-square and
  hyperbolic-cosecant-square partial fractions, and the logarithmic cosine and normalized
  logarithmic cosh series are proved. Existing hyperbolic product proofs move to a general
  Mathlib-only module while their public interfaces remain wrappers. A primitive-series
  lemma provides shared machinery for the logarithmic expansions.
- **Chapters 19 and 22: six.** Symmetric-integral addition and RC duplication, RF–AGM bounds,
  the general Jacobi half-argument identity, the logarithmic dn integral and the amplitude
  limit as the modulus tends to one are proved on their original domains.
- **Chapter 17: five.** The q-Leibniz rules away from and at the origin, the all-order origin
  derivative formula and the general q→1 derivative limit include the stated exceptional
  cases. The negative q-product modular identity follows from Mathlib's eta S-transform
  with its principal square-root phase retained. Only the Jackson classical limit remains
  directly admitted in `QHypergeometric/Calculus.lean`.

All completed proofs have standard axioms only. Existing theorem assumptions and definitions
are unchanged. The import survey finds no new two-way area pair or definitions-to-theorem
import relative to the beginning of this round. All Lean files satisfy the 1,500-line limit.
Detailed final build, strict-check and axiom-audit results are in the round report.

### Statement issues found during proof work

Three admitted theta power-series statements have a common radius that is too large:
`jacobiThetaTwoTau_powerSeries`, `jacobiThetaThreeTau_powerSeries` and
`jacobiThetaFourTau_powerSeries`. At τ=i, use z=1/2, (1+i)/2 and i/2 respectively. The current
radius hypothesis holds, but the corresponding theta function is zero while its proposed
nonzero null value times an exponential cannot vanish. The hypothesis and contradiction
lemmas are checked by Lean using only standard axioms; their complete reproducible source
and axiom log are embedded in the round report. The cached DLMF §20.6 prints the same
common-radius condition. Appropriate shifted-lattice radii require review before proofs.
The original statements and radius definition remain unchanged.

`symmetricEllipticRC_sq_eq` (19.26.26) also permits a problematic boundary case: x=−i, y=1.
The defining RC(−1,1) integral has negative imaginary part; the transformed
RC(−i/2,(1−i)/2) integral has positive imaginary part. Both converge, including the integrable
square-root singularity at t=1 in the first integral. This analytical counterexample is
not yet formalized in Lean. The strict-half-plane version is already proved as
`symmetricEllipticRC_sq` (19.22.22); the admitted boundary statement is retained for review.

An additional transcription concern remains in the variable-limit and improper-integral
Leibniz statements: continuity of a totalized `deriv` expression does not explicitly assert
existence of the partial derivatives. This is recorded as a review concern, without claiming
a formal counterexample. The five previously flagged Chapter 1–2 issues also remain open.

## Dougall, Lommel and Weierstrass proofs (2026-10-29)

This round removes **four direct admissions**, reducing **1,649 to 1,645**.
[ProofRound20261029f.json](ProofRound20261029f.json) records the completed declarations,
19 new helper lemmas, three existing limit lemmas made reusable, and validation.

- The terminating Dougall `₅F₄` identity is the finite q→1 limit of the already proved
  rational terminating `₆φ₅` identity. Bailey's polynomial unit factor avoids square-root
  branch restrictions. The `₇F₆` identity follows from the proved Whipple transformation
  and Saalschütz sum; continuity of finite rational sums restores removable parameter
  cases. Both proofs preserve the original denominator exclusions and include `n = 0`.
- The capital Lommel ODE now holds at every degree and order. Joint continuity of the
  regularized `₁F₂` numerator and its divided differences upgrades the earlier parameter
  limit to locally uniform convergence on the slit plane. Mathlib's derivative-limit
  theorem then passes the ODE through two argument derivatives. Generic parameter-limit
  lemmas and hypergeometric joint continuity live in small reusable support modules.
- The Weierstrass `η₁` cosecant series follows from the proved third logarithmic theta
  derivative at zero and the existing theta formula for `η₁`. Its original `HasSum`
  statement and the complex half-period normalization are retained.

The full build passes **14,678 jobs**. Strict checks with both implicit options disabled
pass for all eight changed implementation/umbrella files and the three root entry checks
(ten distinct files).
Every new/completed helper has a docstring and uses only `propext`, `Classical.choice`
and `Quot.sound`. The global audit covers 55,990 theorems, finds no nonstandard axioms,
and leaves 1,750 theorems depending on admissions. All existing public compiled types
are unchanged. All 1,116 Lean source files satisfy the 1,500-line limit; the longest
library file remains 1,454 lines.

The import survey finds one new two-way area pair:
`GeneralizedHypergeometric ↔ QHypergeometric`, from the Dougall proof's reuse of the
q-summation theorem. The file graph remains acyclic, and there is no new import from a
definitions file into another area's theorem file. The ten pre-existing items beyond
the older checked-in survey baseline are unchanged. No numerical approximation code,
new axiom, weakened hypothesis or changed existing definition is introduced. The five
previously flagged Chapter 1–2 statement issues remain open.

[DEFINITIONS2.md](DEFINITIONS2.md) extends the earlier definitions catalogue to every
section in all 36 DLMF chapters: 872 section pages and 1,153 grouped correspondences,
including all 267 original groups and 886 additions. It follows first appearance in
the DLMF and distinguishes independent Lean constructions, aliases and representation
theorems. The review records missing counterparts, branch and normalization conditions,
finite coefficient lists and admission-dependent selections. The source, order, all
1,763 local links, all 1,631 DLMF links and 1,525 qualified local definition names
were checked; the exact coverage audit is in [ProofRound20261029f.json](ProofRound20261029f.json).

## Later-chapter identities and series (2026-10-29)

This round removes **15 direct admissions**, reducing the total from **1,664 to 1,649**
across 298 files with admissions. All earlier uncommitted proof rounds are preserved.
[ProofRound20261029e.json](ProofRound20261029e.json) records every completed statement,
81 new helper lemmas, declaration moves, axiom dependencies and validation.

- **Chapter 17: six.** The q-Gauss sum now holds on its full stated domain, including
  base zero and exceptional upper parameters. A normally convergent Newton series in
  the reciprocal upper parameter interpolates the terminating q-Chu values; Mathlib's
  identity theorem gives the result. Common zeros of the one-phi-zero continuation
  are removable. The root-of-unity shifted-factorial ratio follows from Mathlib's
  polynomial factorization. The unilateral coefficient limit, finite-series limit and
  bilateral coefficient limit retain their original parameter exclusions and integer
  phase exponents. No infinite-series classical-limit assertion is inferred from the
  coefficient limits.
- **Chapters 11 and 13: two.** The Whittaker–Buchholz expansion follows from normal
  convergence, a telescoping differential equation, Taylor-coefficient uniqueness and
  the existing Bessel branch bridge. The capital Lommel parameter limit now exists at
  every parameter, including simultaneous Gamma poles: the entire numerator vanishes
  on both polar hyperplanes, giving the required double cancellation. This is a
  pointwise parameter limit; the exceptional-parameter differential equation still
  needs control of argument derivatives.
- **Chapter 19: one.** Carlson RC duplication specializes the existing RF duplication
  formulas, including the zero boundary case.
- **Chapter 23: four.** The Weierstrass zeta Fourier series reuses the theta logarithmic
  derivative, and the elliptic-function Fourier series follows by differentiation with
  the existing compact-uniform bounds. Both sigma products follow from the theta product.
- **Chapters 24 and 26: two.** The Bernoulli polynomial Mellin–Barnes representation is
  proved for all complex polynomial arguments and every permitted vertical line. Contour
  shifting reduces it to the known hyperbolic-secant moments. The Narayana generating
  function follows from a finite Catalan transform and Vandermonde's identity; a helper
  gives the explicit neighbourhood `|x|, |y| < 1/8`.

### Statement correction and definitions review

The previous first conjunct of `weierstrassSigma_prod` asserted that the product equals
sigma divided by its sine prefactor at every point. At zero every product factor is one,
whereas the totalized quotient is zero. A Lean counterexample was checked and is preserved
in the proof-round report. The corrected theorem states `Multipliable` and retains the
exact all-point product identity. This corrects the Lean transcription, not the DLMF.
Every other existing statement and every existing definition is unchanged.

[DEFINITIONS.md](DEFINITIONS.md) surveys all 36 chapters in order: 872 section pages,
102 pages containing 111 matching headings, and 267 grouped correspondence entries.
It distinguishes actual integral, series, continuation and real-domain constructions
from aliases and bridge theorems, and records branches, missing counterparts and
admission-dependent choices. Its 391 local links and 273 referenced DLMF anchors were
validated. The catalogue also identifies two concrete follow-ups:

- The local Narayana definition gives `N(0,0)=0`, while DLMF Table 26.6.3 gives one for
  the empty path. The existing path-count theorem assumes `n ≥ 1`, and the generating
  function uses positive indices; their statements are unaffected. The convention gap
  is recorded without changing the definition.
- `periodicBernoulliB` repeats the definition of `periodicBernoulli`, and `periodicEulerE`
  repeats `antiperiodicEuler`. These are candidates for replacing duplicate definitions
  by aliases and reusing their existing APIs in a subsequent cleanup.

### Organization and validation

The Buchholz development moved from `Confluent/Series.lean` into
`Confluent/WhittakerBuchholz.lean`. Its two public definitions live below the proof layer
in `Confluent/BuchholzDefinitions.lean`; names, values and the existing public import
interface are preserved. The new general Newton-series estimates are in
`DLMFMathlib/Analysis/Complex/GeometricNewtonSeries.lean`. The library now has 1,112 files,
including 101 general supporting modules. All 1,114 Lean source files satisfy the
1,500-line limit; the longest library file remains 1,454 lines.

The full ordinary build passed with 14,674 jobs, and all 60 strict file checks passed.
All 15 completed results and all 81 helpers use only `propext`, `Classical.choice` and
`Quot.sound`. The global audit finds no nonstandard axiom; 1,754 theorems still depend
on admissions. The tag dump records 8,653 proved entries, 2,050 admission-dependent
entries and 1,028 checked upstream pointers. Six affected acquisition ledgers were
refreshed. No new exact upstream statement duplicate was found among the helpers.

The source comparison finds only the sigma statement change. Moving the definitions
changed instance elaboration in 18 Confluent raw type hashes: the audit reconstructed
their original types, reproduced all 18 baseline hashes and checked in Lean that each
old type is definitionally equal to its new type. Sigma is the only mathematical
public-interface change. The import survey adds no two-way area pair or definitions-file
import relative to the start of the round; its 10 items beyond the older checked-in
baseline already existed. New declarations are documented and `git diff --check` passes.
The one new proof over 60 lines is the 93-line private Lommel pole classification;
the analytic, simple-pole and double-pole cancellation arguments are separate helpers.

### Remaining priorities

The wider later-chapter programme remains open. The next useful targets are finite
Dixon/Watson/Dougall identities and full-domain Heine transformations; the de Branges–Wilson
integral and q-polynomial orthogonality; the all-order incomplete-Gamma coefficient
cancellation; derivative-specific Airy remainder bounds; locally uniform Lommel continuation
and exceptional-parameter ODE/termination; remaining Carlson transformations and principal
values; and the remaining theta, elliptic, Bernoulli/Hurwitz and combinatorial identities.
Primary Mathieu, Lamé and angular spheroidal existence results already have clean axiom
audits; the outstanding foundations should be named specifically, such as noninteger
Mathieu continuation, Lambert branch-family existence and the selected Stieltjes polynomial.
The [five previously flagged Chapter 1–2 statement issues](#previously-flagged-chapter-12-statement-issues)
remain unchanged. No numerical approximation result was added.

## Chapter 1–2 kernel, power-sum and Laplace-ray round (2026-10-29)

This round removes **three direct admissions**: **one** in Chapter 1 and **two** in Chapter 2.
The chapter counts fall from **230 to 229** and **106 to 104**; the project total falls from
**1,667 to 1,664**. All earlier uncommitted work is preserved.
[ProofRound20261029d.json](ProofRound20261029d.json) records the completed statements,
36 new helpers, axiom dependencies and validation.

- **General-kernel Watson lemma**, `watson_lemma_kernel`, now has a proof under its original
  measurable-kernel, stretched-exponential and local-expansion hypotheses. The substitution
  `u = t^κ` transports the proved Laplace remainder estimate to stretched exponentials.
  Domination gives the kernel error bound, and positive dilation identifies the Mellin
  moments. The reusable work is in `DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean`;
  the chapter theorem is a short specialization.
- **Power-sum asymptotics**, `powerSum_asymptotic`, now follows from the already proved
  `DLMF.Zeta.riemannZeta_eq_eulerMaclaurin`. Generalized-binomial identities identify the
  coefficients, bounded periodic Bernoulli polynomials control the exact integral tail,
  and a sufficiently long even truncation gives every requested truncation. This retains
  every real exponent `α ≠ -1` and avoids admitted Hurwitz-zeta asymptotics.
  The theorem and its still admitted companion `powerSum_remainder_bound` moved unchanged
  in name, namespace and type into `Sums/PowerSums.lean`; `Sums/EulerMaclaurin.lean`
  imports it, preserving the existing import interface. Moving the companion explains why
  the number of files containing admissions rises from 298 to 299 despite the three removals.
- **Horizontal Laplace-ray integral**, `integral_laplaceTransform_ray`, now follows from
  Fubini after proving integrability of `exp(-st) f(t)/t`. The endpoint limit controls
  zero and the original exponential-growth hypothesis controls infinity. The general
  exponential-kernel identity is in `DLMFMathlib/Analysis/Integral/LaplaceRay.lean`.

All existing mathematical statements, definitions and compiled public type hashes are
unchanged. Every new declaration has an informative docstring; the longest new or rewritten
proof is 44 lines. Four modules were added, bringing the library to 1,109 files and the
general support layer to 100 modules. All 1,111 Lean source files satisfy the 1,500-line
limit, and the longest library file remains 1,454 lines. A duplicate real-to-complex
binomial adapter found by the compiled comparison was removed in favor of Mathlib's
`Complex.ofReal_choose`.

### Remaining targets and statement qualifications

The signed first-neglected-term power-sum enclosure remains admitted: an asymptotic
big-O remainder does not supply that finite-`n` sign and sharp constant. Useful subsequent
targets are that enclosure, bounded-variation Fourier inversion, and Mellin contour shifts
with vertical Gamma estimates. No numerical approximation statement was added.
The [five previously flagged Chapter 1–2 statement issues](#previously-flagged-chapter-12-statement-issues)
remain admitted and unchanged; this round found no additional statement defect.

### Validation

The full ordinary build passed (14,660 jobs). Strict checks with both implicit-variable
options disabled passed for 49 files, including every changed Lean file and the entry
modules; the power-sum module was checked again after replacing its duplicate adapter.
All three completed theorems and all 36 helpers depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The global audit finds no nonstandard axioms;
1,769 project theorems still depend on admissions. The compiled DLMF dump records
8,640 proved entries, 2,063 admission-dependent entries and 1,028 checked upstream pointers.
Both chapter acquisition ledgers were refreshed from this dump.

The import survey introduces no new two-way area pair and no new definitions-file import
relative to the beginning of the round. Its 10 items beyond the older checked-in baseline
were already present. The remaining new helpers have no exact statement matches among
imported Mathlib or TauCeti declarations. `git diff --check` and the source-length check pass.

## Chapter 1–2 Fourier, Mellin and logarithmic Watson round (2026-10-29)

This round removes **15 direct admissions**: **11** in Chapter 1 and **four** in Chapter 2.
The chapter counts fall from **241 to 230** and **110 to 106**; the project total falls from
**1,682 to 1,667**, across 298 files with admissions. All earlier uncommitted work is
preserved. [ProofRound20261029c.json](ProofRound20261029c.json) records the completed
statements, 34 new helpers and one relocated helper, axiom dependencies and validation.

- **Fourier series: five.** The two Parseval pairings reuse Mathlib's Fourier Hilbert basis
  and `HilbertBasis.hasSum_inner_mul_inner`. Uniqueness also uses the basis representation.
  Repeated integration by parts and TauCeti's `Function.Periodic.deriv` give the smooth
  coefficient decay. The Gaussian Poisson identity converts Mathlib's
  `Complex.tsum_exp_neg_quadratic` to the cosine-series form, retaining complex shifts and
  principal powers.
- **Mellin pairings: two.** Fourier inversion almost everywhere for integrable functions with
  integrable transforms gives bilinear Parseval under the original weighted `L¹` hypotheses.
  Logarithmic coordinates and positive dilation then prove 1.14.36 and the real
  Mellin–Parseval identity 1.14.38. The existing 1.14.37 corollary consequently becomes
  independent of admissions. The forward bilinear Fourier pairing was moved unchanged
  from `L2Compatibility` into a lower `Pairing` module for reuse.
- **Laplace table: four.** A complex exponential Frullani integral proves absolute
  convergence and evaluates the logarithmic entries, including the cosine/hyperbolic
  cosine versions and `sin(at)/t`. Its proof integrates along the segment between two
  right-half-plane parameters and applies Fubini. Principal branches are retained;
  TauCeti's `div_mem_slitPlane_of_re_pos` supplies branch-cut avoidance for the ratios.
  `Transforms/LaplaceTable.lean` is now admission-free.
- **Logarithmic Watson lemma: one.** Exact logarithmic Gamma moments give the coefficients.
  One extra input term absorbs the logarithm in the residual power bound, after which
  the existing Watson remainder theorem applies. No differentiation of an asymptotic
  error estimate is used. The original nonlogarithmic integrability hypothesis turns
  out to be redundant and is retained.
- **Distributional asymptotics: three.** Positive dilation transports TauCeti's sharp beta
  integrability criterion to the fractional kernel of 2.6.36. The geometric remainder
  formula of 2.6.49–2.6.50 is proved by induction. The naive Stieltjes term integrals in
  2.6.3 diverge by the power-integrability criterion at zero. These are exact identities
  and analytic convergence statements.

All existing mathematical statements and definitions are unchanged, and all existing
compiled public type hashes are unchanged. Two unused hypothesis binder names were
prefixed by an underscore. Every new declaration has an informative docstring, and the
longest new or rewritten proof is 59 lines. The longest library file remains 1,454 lines;
all 1,107 Lean source files satisfy the 1,500-line limit. Seven general support modules
were added, bringing the library to 1,105 files and the support layer to 97 modules.

### Previously flagged Chapter 1–2 statement issues

The following interfaces remain admitted and unchanged. The first three items have clear
counterexamples or a missing domain condition; the last two need qualification or further
verification before proof work.

1. **Finite-endpoint Liouville–Green uniqueness**, `liouvilleGreen_interval_isEquivalent`,
   in [LiouvilleGreen](DLMF/AsymptoticApproximations/ODE/LiouvilleGreen.lean).
   For `f = 1`, `g = 0`, `ξ(x) = x` on `(0,1)`, both `exp x` and `exp x + sinh x` solve
   the equation and are equivalent to `exp x` at `0+`. The asserted uniqueness needs an
   additional endpoint or normalization condition.
2. **Great Picard**, `picard_great`, in
   [Complex/Functions](DLMF/AlgebraicAnalytic/Complex/Functions.lean), lacks `0 < r₂`.
   At radius zero its punctured-disc holomorphy hypothesis is vacuous. The counterexample
   and the required positive-radius qualification are detailed in the earlier review.
3. **The logarithmic product M-test**, `prod_mtest_log`, in the same file, claims global
   uniform convergence from bounds on only the tail logarithms. An unbounded early factor
   invalidates that conclusion. Use convergence uniformly on compact subsets, or add a
   global bound on the early product.
4. **Higher-order Haar**, `haar_isLittleO_pow`, in
   [Watson](DLMF/AsymptoticApproximations/Integrals/Watson.lean), assumes holomorphy only
   of `Q-F` while its derivative data use the separate totalized derivatives of `Q` and
   `F`. These need not be the derivatives of the difference. Individual holomorphy or
   explicit derivative compatibility would justify integration by parts. This is a
   missing-compatibility concern, not a complete counterexample to all its hypotheses.
5. **Negative-order Cesàro regularity**, `hasCesaroSumOfOrder_of_tendsto`, in
   [Summability/Series](DLMF/AlgebraicAnalytic/Summability/Series.lean), assumes `α > -1`.
   The negative-order range needs verification; the expected ordinary regularity range
   is `α ≥ 0`. The earlier review gives the alternating-series counterexample candidate.
   No correction has been made to the acquired DLMF assertion.

A suspected additional parenthesis issue in the power-sum statements was **disproved**:
Lean parses the zeta constant and truncated expansion outside the finite sum. Temporary
Lean checks of the `α = 0`, `m = 1`, `n = 3` case compile with remainder zero and first
neglected term zero. The temporary module was removed; no power-sum statement was changed.

The next proof targets remain general-kernel Watson, power-sum asymptotics and their signed
remainders, bounded-variation Fourier inversion, and then Mellin contour shifting with
uniform vertical Gamma estimates. The general-kernel Watson theorem still needs the
change-of-variables and domination adapters for stretched-exponential kernels.

### Validation

The full ordinary build passed (14,652 jobs). Strict checks with both implicit-variable
options disabled passed for 45 files, including all changed Lean files and the entry
modules. All 15 completed theorems and 35 added or relocated helpers use only `propext`, `Classical.choice`
and `Quot.sound`. The global audit checks 55,659 theorems, of which 1,772 depend on
admissions, and finds no nonstandard axioms. The DLMF dump records 8,635 proved entries,
2,068 admission-dependent entries and 1,028 checked upstream pointers. Both chapter
acquisition ledgers were refreshed from this compiled dump.

The import survey introduces no new two-way area pair and no new definitions-file import
relative to the beginning of this round. Its 10 items beyond the older checked-in baseline
were already present. The new helpers have no exact statement matches among the imported
Mathlib and TauCeti declarations; the duplicate right-half-plane ratio helper found during
review was removed in favor of TauCeti's existing theorem.

## Chapter 1–2 items 1–6 (2026-10-29)

This round removes **28 direct admissions**. Chapter 1 falls from **257 to 241**, Chapter 2
from **122 to 110**, and the project total from **1,710 to 1,682**, across 299 files.
`DLMFMathlib` remains admission-free. The inventory
[ProofRound20261029b.json](ProofRound20261029b.json) records every completed theorem,
its location, documentation and axiom dependencies, and 53 added or newly exposed helpers.
The earlier uncommitted proof rounds were preserved.

1. **Oscillatory and harmonic sums: six.** Two mean-value estimates control the error in a
   real-power increment. Power-sum comparison bounds handle the accumulated error in the
   oscillatory recurrence, including the special exponent `α = 1`. This proves the
   recursive formula and leading asymptotic of §2.10. The harmonic expansion and its
   signed first-neglected-term enclosure reuse the Gamma area's Binet integral. Extracting
   the partial-fraction remainder and the pointwise digamma identity also shortens the
   existing Stirling proofs; no second derivation of that expansion was introduced.
2. **Exact transform entries: six.** Mellin transforms of an interval indicator and its
   logarithmic weight, both weighted two-sided exponential Fourier transforms, and the
   complex Gaussian cosine and weighted sine transforms. The Gaussian formulas preserve
   principal powers for complex `a` with `Re a > 0`; all normalizing constants are exact.
3. **Fourier compatibility and Parseval: five.** For `L¹ ∩ L²`, the classical Fourier
   integral represents Mathlib's unitary `L²` transform almost everywhere. This gives the
   conjugate and bilinear pairings and convolution inversion. Even and odd extensions give
   the cosine and sine pairings. The existing norm-square and two half-line square
   identities consequently lose their admitted dependencies: three downstream corollaries.
4. **Mellin and Stieltjes analysis: five.** Mellin holomorphy uses convergence at two nearby
   real parts. The Stieltjes proofs establish convergence from power decay, holomorphy on
   the slit plane, every iterated derivative, and the iterated-Laplace identity. Fubini is
   applied after proving absolute integrability of the double kernel. TauCeti's local
   denominator estimate supplies the slit-plane domination.
5. **Integration by parts: four.** All admissions in `Integrals/Parts.lean` are removed.
   A shared finite boundary-sum identity gives the finite Fourier expansion and variation
   bound. For the improper integral, convergence at two frequencies forces the boundary
   phase to vanish; uniform convergence supplies the Riemann–Lebesgue limit. The Laplace
   error bound derives a common exponential rate for the lower derivatives and then reuses
   Chapter 1's iterated Laplace derivative identity.
6. **Ritt differentiation estimates: two.** Uniform discs inside a smaller sector and
   Mathlib's Cauchy estimate prove both big-O and little-o derivative bounds. The common
   estimate keeps its geometric constant independent of the size of the original bound,
   which is necessary for the little-o argument.

### Higher-order Haar hypothesis issue

`haar_isLittleO_pow` is retained as admitted. Its holomorphy hypothesis concerns `Q - F`,
but its derivative data are `iteratedDeriv j Q - iteratedDeriv j F`. These need not be the
iterated derivatives of the difference: take `Q z = conj z + z` and `F z = conj z`.
Both separate first derivatives are Lean's totalized zero, whereas `(Q - F)' = 1`.
This demonstrates the missing compatibility needed for the proposed integration-by-parts
argument; it is not asserted to be a full counterexample satisfying every Haar hypothesis.
Individual holomorphy of `Q` and `F`, or explicit compatibility of the derivative data,
would justify that step. A qualification was added to the docstring, and the theorem's
hypotheses and conclusion were preserved.

The current proofs also show two original hypotheses to be redundant: frequency positivity
in `fourierCosTransform_gaussian`, and nonvanishing at zero in `laplace_error_bound`.
They were retained to preserve the existing interfaces. No existing declaration statement
or definition was changed, and all existing compiled public type hashes are unchanged.

### Validation

The ordinary full build passed (14,636 jobs). Strict checks with both implicit-variable
options disabled passed for 35 files, including the entry modules and every changed Lean
file. The 28 completed theorems and all 53 helpers use only `propext`, `Classical.choice`
and `Quot.sound`; the global audit found no nonstandard axioms. The DLMF dump records
8,618 proved entries and 2,085 admission-dependent entries, with 1,028 upstream pointers.
Both chapter acquisition ledgers were refreshed from that compiled dump.

The import survey reports no new two-way area pair and no new definitions-file import
relative to the start of this round. Every added declaration has a meaningful docstring.
The longest added or rewritten proof is 54 lines; the longest library file remains 1,454
lines. All 1,100 Lean source files satisfy the 1,500-line limit. Source-statement,
definition and compiled-type comparisons, the remaining-admission scan and
`git diff --check` pass. No numerical approximation statements were added.

## Chapter 1–2 proof round (2026-10-29)

This round removes **24 direct admissions**, all in the two requested chapters.
Chapter 1 (`AlgebraicAnalytic`) falls from **272 to 257**, and Chapter 2
(`AsymptoticApproximations`) from **131 to 122**. The project total falls from **1,734 to
1,710**, still spread across 300 files. `DLMFMathlib` remains free of admissions.
[ProofRound20261029.json](ProofRound20261029.json) lists every completed statement, its
location and axiom dependencies, together with the 12 new helper declarations.

### Chapter 1: 15 proofs

- **Inequalities (§1.7), four.** The equality cases of finite and integral
  Cauchy–Schwarz use a shared real inner-product criterion, including zero vectors
  and the empty finite index type. The integral Minkowski inequality specializes
  Mathlib's `eLpNorm_add_le`. Strict integral arithmetic–geometric mean follows
  from Mathlib's strict Jensen theorem for the exponential.
- **Complex analysis (§1.9), three.** The Cauchy–Riemann converse specializes
  Mathlib's real-versus-complex differentiability criterion. The neighborhood basis
  at infinity uses the one-point compactification's cobounded-filter basis. Locally
  uniform series can be integrated termwise along a piecewise `C¹` curve: compactness
  of its image gives a common bound, and dominated convergence handles the curve's
  potentially discontinuous derivative.
- **Spectral theory (§1.18), four.** The mean-square convergence of orthonormal-basis
  expansions follows from `HilbertBasis.hasSum_repr`. Norm-square preservation,
  the inner-product formula for a diagonalized operator, and its resolvent formula
  follow from the stipulated unitary transform. These proofs respect the reversal
  between DLMF's and Mathlib's inner-product conventions.
- **Fourier tables (§1.14), four.** The interval-indicator Fourier and cosine
  transforms use exact elementary integrals. The two-sided exponential transform
  and the improper Dirichlet sine integral reuse proved results of pinned TauCeti,
  with the DLMF normalization restored explicitly.

### Chapter 2: nine proofs

- **Integration of asymptotic equivalents (§2.1), four.** For complex powers with
  real part below `-1`, continuity and the asymptotic bound imply integrability,
  convergence of the improper integral, and the expected tail equivalent. For
  real part above `-1`, the primitive has the expected growing-power equivalent;
  the borderline comparison with `1/x` gives `log x`. The shared Mathlib-only API
  proves a more general transfer principle: the integral of a little-o error is
  negligible when the nonnegative comparison integral diverges. Complex phases
  and the original strict convergence regions are preserved.
- **A null sectorial expansion (§2.1), one.** The expansion of `exp(-sqrt z)`
  follows from exponential decay after composition with the principal square root,
  retaining the closed-sector condition and all expansion orders.
- **Haar's method (§2.4), one.** Uniform convergence of the truncated oscillatory
  integrals transfers their Riemann–Lebesgue limits to the improper integral,
  giving `q(t) - f(t) = o(exp(c t))`.
- **Mellin coefficients (§2.5), one.** The odd-index formula for `b_n` in terms of
  digamma functions follows from a new derivative lemma for the Gamma-product
  kernel. The original exclusions of Gamma poles remain in force.
- **Liouville–Green example (§2.7), one.** Rationalizing the square root gives an
  exact remainder for the expansion of `sqrt(x + log x)`, and hence its stated
  big-O bound.
- **Oscillatory sums (§2.10), one.** Summation by parts gives
  `S(α, β, n) = O(n^α + 1)` when `exp(iβ) ≠ 1`. Monotonicity of the real power
  telescopes its total variation, for both signs of `α`.

### Statement issue and remaining priorities

`liouvilleGreen_interval_isEquivalent` has a false uniqueness assertion under its
current finite-endpoint hypotheses. Take `(a₁, a₂) = (0, 1)`, `f = 1`, `f' = f'' = g = 0`,
and `ξ(x) = x`. These satisfy `IsLiouvilleGreenData`, and the error density is identically zero.
Both `w(x) = exp x` and `v(x) = exp x + sinh x` solve `w'' = w`; both are asymptotic
to the stated approximant `exp x` as `x → 0+`, but they differ on `(0, 1)`.
Thus the asserted uniqueness cannot hold for any choice of the claimed solution.
The declaration is retained as admitted, with a qualification in its docstring;
its assumptions and conclusion have not been altered. This is a mathematical
counterexample, not a separately formalized counterexample theorem.

The remaining Chapter 1 work includes transform inversion, contour and residue
theorems, summability, and differential-operator spectral theory. Chapter 2 still
needs differentiation in sectors, general kernel and logarithmic Watson lemmas,
contour-shifting arguments, uniform vertical Gamma estimates, and much of the
Liouville–Green, turning-point and Stokes theory. In particular, the existing
pointwise vertical Gamma estimate does not supply the uniform-in-real-part
estimate required by the Mellin example. No numerical approximations were added.

### Validation

The full `lake build > /tmp/DLMF-build.log 2>&1` passes, as do strict direct checks
of all 25 selected Lean files, including the changed files and entry modules. All 24 completed
proofs and all 12 helpers use only `propext`, `Classical.choice` and `Quot.sound`;
the global compiled-theorem audit finds no nonstandard axioms. All new declarations
have meaningful docstrings; no new proof exceeds 60 lines, and no file exceeds 1,500.
`git diff --check` passes.

Existing theorem assumptions, conclusions and definition values are preserved.
Two unused hypothesis names acquire an underscore prefix. One elaborated theorem
type selects a different proof of finite dimensionality after an upstream import;
Lean verifies that the old and new types are definitionally equal. The import survey
introduces no new two-way area pairs or definitions-to-theorem imports. Its ten
warnings against the older checked-in baseline were already present before this round;
the baseline has not been rewritten.

The Chapter 1 and 2 acquisition ledgers are refreshed. The DLMF cross-reference audit
now records **8,583 proved entries and 2,120 admission-dependent entries**, with no
nonstandard axioms. These are tagged entries, not counts of source declarations.

## Nature of the remaining admissions (2026-10-29)

A fresh source scan finds **1,734 directly admitted declarations in 300 files**. These are
declarations whose own proofs contain `sorry`, rather than all theorems depending on an
admission or all DLMF tags attached to such theorems. There are no direct admissions in
`DLMFMathlib`. The review checked the inventory of statement signatures and documentation,
surveyed the remaining mathematical topics, and inspected candidates involving approximation,
computation, numerical values, uniformity and explicit error bounds. It is a scope review,
not a verification of the truth of every admitted statement.

### Mathematical content

The remaining work covers the following overlapping groups:

- **Exact identities and representations.** There is a substantial backlog of summation
  and transformation identities, integral representations, addition and connection formulas,
  recurrences, and orthogonality. Examples include 39 admissions in
  [the transform tables](DLMF/AlgebraicAnalytic/Transforms/Tables.lean), 37 in
  [modified Mathieu integrals](DLMF/Mathieu/Modified/Integrals.lean), 22 in
  [basic q-hypergeometric summations](DLMF/QHypergeometric/BasicSummations.lean), and 20 in
  [q-hypergeometric transformations](DLMF/QHypergeometric/Transformations.lean).
  A transform table here is a table of exact formulas, not numerical function values.
- **Analytic foundations and qualitative properties.** These include contour integration,
  residues, transform inversion, distributions, analytic continuation, ODE existence and
  uniqueness, eigenvalues, completeness and self-adjoint operators. The
  [spectral-theory file](DLMF/AlgebraicAnalytic/Spectral/Theory.lean) alone has 25 admissions.
  These results often need substantial shared analysis before their special-function
  consequences can be proved.
- **Asymptotics and rigorous remainders.** The Chapter 2 area has 131 admissions, including
  Laplace and saddle-point methods, stationary phase, Mellin contour shifts, Liouville–Green
  theory, turning points, difference equations and Stokes phenomena. Other areas contain
  large-argument, large-order and zero asymptotics. A syntactic search finds 284 admitted
  signatures mentioning formal asymptotic relations or expansion predicates. This is a
  search count, not an exhaustive semantic classification: some relations are hypotheses,
  and other asymptotic assertions use explicit inequalities or custom predicates.
- **Uniform convergence and uniform asymptotics.** These are distinct topics. The
  [Abel and Fejer theorems](DLMF/AlgebraicAnalytic/Summability/FourierSeries.lean) and
  [Mathieu expansions](DLMF/Mathieu/Expansions.lean) assert convergence of approximants to a
  function, uniformly or locally uniformly. The 17 admissions in
  [Legendre uniform expansions](DLMF/Legendre/Uniform.lean), together with incomplete-gamma,
  cylinder and Coulomb transition expansions, instead control asymptotic errors uniformly
  as other variables range over a specified set. Such an expansion need not be a
  convergent infinite series. Uniformity can be encoded by a joint-variable filter and
  `IsBigO`, so searching only for `TendstoUniformly` misses much of this material.
- **Inequalities, zeros, arithmetic and combinatorics.** These include exact integral
  inequalities, locations and multiplicities of zeros, polynomial positivity, congruences,
  partition and plane-partition formulas, and prime-number results. Some are major theorems:
  the remaining work includes Chen's theorem, Vinogradov's three-prime theorem and
  Siegel–Walfisz. AAR-only results such as Apery's theorem and the finite-field Selberg
  integral remain lower priority under the project instructions.

### Numerical approximation and the scope boundary

I found no remaining admission asserting an approximate decimal function value, decimal
zero or expansion coefficient, or a fixed-precision polynomial or rational fit. In particular:

- [Struve computation](DLMF/Struve/Computation.lean) explicitly records that the polynomial
  and rational approximations with errors `12 * 10^-9` and `25 * 10^-9` were removed as
  numerical accuracy claims.
- [Cylinder zero coefficients](DLMF/ParabolicCylinder/TurningPoint.lean) retain an exact
  asymptotic expansion and structural coefficient properties, while excluding the printed
  decimal coefficient values.
- [Painleve real asymptotics](DLMF/Painleve/RealAsymptotics.lean) retain qualitative threshold
  and solution behavior and explicitly exclude the decimal threshold brackets.

**One statement deserves a scope decision:**
`eight_add_sq_mul_completeEllipticK_div_log_bounds` in
[elliptic-integral inequalities](DLMF/EllipticIntegrals/Inequalities.lean), DLMF 19.9.3,
includes the upper bound
`(8 + k^2) * K(k) / log(4 / sqrt(1 - k^2)) < 9.096` for every `0 < k < 1`.
It is the only direct decimal literal found in the admitted statement signatures. Lean
treats `9.096` as an exact rational bound; the assertion is a universal analytic inequality,
not an approximate value of `K`. Retaining analytic bounds is consistent with the present
policy. If decimal numerical ceilings themselves are to be excluded, separate this
statement's symbolic lower inequality from the decimal upper bound and omit the latter.
No statement was changed or removed in this review.

Several names or file locations can otherwise be misleading:

- `parabolicCylinderU_chebyshev_infinite` in
  [cylinder computation](DLMF/ParabolicCylinder/Computation.lean) asserts existence of an
  exact summable Chebyshev expansion on a compactified half-line. It supplies no fitted
  coefficient table, chosen finite degree or decimal accuracy target. The corresponding
  compact-interval statements are already proved.
- `Real.gammaDiDonato_approximation` in
  [incomplete-gamma zeros and integrals](DLMF/IncompleteGamma/ZerosIntegrals.lean) is an
  `O(x^-7)` asymptotic theorem, although it comes from a computational section.
- [Zeta's approximate functional equation](DLMF/Zeta/Asymptotics.lean) is an analytic
  theorem with a parameter-uniform error bound, not a numerical fit.
- [Ramanujan's ellipse-perimeter bound](DLMF/EllipticIntegrals/Inequalities.lean) is a
  symbolic inequality valid for a whole family of ellipses. Exact AGM identities and
  continued-fraction convergence theorems likewise remain mathematical results even when
  they support numerical evaluation.

The appropriate distinction is therefore to retain exact convergence, approximation and
error-bound theorems, including uniform and asymptotic ones, while excluding numerical
data and fixed numerical fits. Removing the latter does not remove the main proof backlog.
The [previously recorded statement-qualification issues](#statements-requiring-qualification-before-proof)
also remain: these need corrections or further checking before proof attempts.

This review changes documentation only; it introduces no Lean changes or new proof claims.

## Admission proof round (2026-10-28)

The source admission count falls from **1,771 to 1,734**: AlgebraicAnalytic falls from 304
to 272, and AsymptoticApproximations from 136 to 131. The other areas are unchanged.
All 37 completed proofs and all 34 new helper declarations have meaningful docstrings and
use only `propext`, `Classical.choice` and `Quot.sound`. Their exact names, locations and
axiom dependencies are in [ProofRound20261028.json](ProofRound20261028.json).

The proofs concentrate on DLMF Chapters 1–2 and shared analytic foundations:

- **Integral mean-value theorems (§1.4): two admissions.** The first theorem specializes
  Mathlib. The second removes a monotone weight's constant part, applies Mathlib's
  nonnegative-weight result, then handles decreasing weights by negation.
- **Complex parameter integrals and products (§1.10): five admissions.** Finite-interval
  integrals commute with every complex derivative; locally uniform limits give holomorphy
  for both forms of improper integral. A common tail bound proves the uniform integral
  M-test. The logarithmic derivatives of finite products converge by locally uniform
  convergence of derivatives and the nonvanishing limit.
- **Changes of variables for ODEs (§1.13): four admissions.** These are the Liouville
  transformation, the square-root expression for the Schwarzian derivative, Cayley's
  composition identity, and the product identity for different potentials. Helpers expose
  the third-order chain rule, the square-root algebra and the Wronskian factorization.
- **Transforms (§1.14): twenty-one admissions.** These include Laplace analyticity, uniform
  decay, all orders of parameter differentiation, periodic and antiperiodic functions,
  transforms of derivatives, and convolution. The table entries cover polynomial moments,
  the inverse square root, sine, cosine, hyperbolic sine and cosine, and the first sine/cosine
  moments; three Fourier entries reuse them. The Mellin convolution theorem and the Mellin
  transform of `1/(1+x)` are also proved.
- **Asymptotics (§§2.1, 2.2, 2.5): five admissions.** These are the explicit criterion for
  uniform Poincaré expansions, the three successive root asymptotics for `t² - log t = y`,
  and the second Mellin convolution convention.

Four existing downstream theorems now have no admitted dependencies:

- `DLMF.AlgebraicAnalytic.laplaceTransform_pow_mul_exp_neg_div_factorial`;
- `DLMF.AlgebraicAnalytic.schwarzian_inverse`;
- `DLMF.AsymptoticApproximations.laplace_trunc_eq_mellinInv`;
- `DLMF.AsymptoticApproximations.mellin_convolution_eq_mellinInv`.

### Shared APIs and organization

[ParametricHolomorphy](DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean) now exposes
both the Fréchet derivative of a locally dominated holomorphic integral and its scalar and
iterated-derivative forms. Cauchy estimates supply integrable bounds for all derivatives;
measurability is proved rather than assumed for the derivative families. The original
holomorphy theorem reuses this stronger result.

[MellinConvolution](DLMFMathlib/Analysis/MellinConvolution.lean) expresses the Mellin
transform in logarithmic coordinates and reduces convolution to Mathlib's ordinary
convolution theorem. Both DLMF conventions use this common proof. No function definition
was copied. The elementary Laplace table is in
[LaplaceTable](DLMF/AlgebraicAnalytic/Transforms/LaplaceTable.lean), imported by the original
[Tables](DLMF/AlgebraicAnalytic/Transforms/Tables.lean) module so the Fourier entries can
reuse its theorems. Existing public import paths continue to work.

All original public declaration names and 25,811 recorded compiled type hashes are unchanged.
The source comparison checks 25,768 original named statement heads and 3,412 definition
values, with no mathematical change or removal. Four unused hypothesis binder labels were
prefixed with an underscore; their types and positions are unchanged. Complex branches,
normalizations, exceptional cases and totalized integrals are retained.

### Statements requiring qualification before proof

These statements remain admitted, with their current interfaces preserved:

- **`picard_great`**, in [Complex/Functions](DLMF/AlgebraicAnalytic/Complex/Functions.lean),
  lacks `0 < r₂`. For `r₂ = 0`, the punctured-disc holomorphy hypothesis is vacuous.
  Taking `f(z) = conj z`, `z₀ = 0` and `ε = 1` satisfies the nonmeromorphic hypothesis,
  but the image of the punctured unit disc omits every value of modulus at least one.
  A positive radius is needed to express an isolated essential singularity.
- **`prod_mtest_log`**, in the same file, claims uniform convergence on all of `D` from
  bounds on only the tail of the logarithms. Unbounded early factors invalidate that
  conclusion. For example, take `D = ℂ`, `1 + a₁(z) = z`, and
  `1 + aₙ(z) = exp(2^{-n})` for `n ≥ 2`. The logarithm bounds hold with `N = 2` and a
  summable geometric majorant, but the finite products are `z` times constants converging
  to `exp(1/2)`. Their errors are unbounded on `ℂ` at every finite stage. Locally uniform
  convergence is the appropriate conclusion, or the early factors need a global bound.
- **`hasCesaroSumOfOrder_of_tendsto`**, in
  [Summability/Series](DLMF/AlgebraicAnalytic/Summability/Series.lean), needs a range review.
  It assumes only `-1 < α`, which includes negative Cesàro orders. The ordinary convergent
  alternating series `aₙ = (-1)ⁿ/(n+1)^{1/4}` is a counterexample candidate at `α = -1/2`:
  its negative-order means have an alternating term of order `n^{1/4}`. The expected
  regularity range is `α ≥ 0`. This issue also needs checking against the source:
  [DLMF §1.15(i)–(ii)](https://dlmf.nist.gov/1.15) defines the method for `α > -1` and then
  asserts regularity of all the listed methods. No correction to the theorem or source
  acquisition has been made in this round.

The first two counterexamples are mathematical checks, not new formalized Lean results;
the negative-order Cesàro issue is flagged for further verification. The remaining
admissions include substantially deeper results: general contour residue and inversion
formulas, global ODE existence and spectral theory, and the more advanced asymptotic
methods. No proof was closed by appealing to another admitted theorem.

### Validation of this proof round

- `lake build > /tmp/DLMF-build.log 2>&1` passed, **14,612 jobs**.
- Direct checks covered all **13** changed/new Lean files plus `Main.lean` and `DLMF.lean`:
  **15** files passed with `-DautoImplicit=false -DrelaxedAutoImplicit=false` after their imports
  were rebuilt.
- Axiom checks verify all 37 new proofs, all 34 helpers and the four downstream theorems.
  The whole-environment audit, including generated theorem declarations, records 55,336
  theorems, 1,843 dependent on existing admissions and none on other nonstandard axioms.
- The cross-reference dump still has **10,703** entries and the same declaration/reference
  pairs: **8,553 proved**, **2,150 admission-dependent**, and **zero nonstandard**. There are
  47 improved entries, representing 41 distinct tagged declarations. The Chapter 1 and 2
  ledgers have refreshed proof statuses and source links.
- All **1,090** Lean source files satisfy the 1,500-line limit. The library itself has
  **1,088** files; its largest file remains `DLMF/MatrixArgument/GammaBeta.lean` at 1,454 lines.
- The import survey adds no two-way area pair and no definitions-to-theorem violation.
  It records one new area direction, AlgebraicAnalytic → Gamma, because the Mellin table
  specializes the existing Gamma/Beta Mellin theorem. Its exit status remains 1 for the
  same ten pre-existing differences from `scripts/import_baseline.json`; the baseline
  was not rewritten.
- Dependency pins, toolchain, Lake options and build directories are unchanged.

## File, proof and documentation cleanup (2026-10-28)

The library now has no Lean file above the project's hard 1,500-line limit. All 76
originally oversized files were split, together with four files that crossed the limit
when their documentation was completed. The 80 original modules now serve as small
compatibility import umbrellas over 227 mathematical topic modules. A further definitions
module, `DLMF/Elliptic/Theta/Defs.lean`, contains the four theta functions and their minimal
series helpers. The source tree has 1,086 library files; the largest is
`DLMF/MatrixArgument/GammaBeta.lean`, at 1,454 lines.

The complete old-to-new module map, original source ranges and current file sizes are
in [CodeReviewInventory.json](CodeReviewInventory.json). For example:

- [Gamma integral representations](DLMF/Gamma/IntegralRepresentations.lean) separates
  Hankel/Gaussian, Prym/oscillatory, digamma/Binet, and Frullani/moment representations.
- [Airy asymptotics](DLMF/Airy/Asymptotics.lean) separates Laplace sectors, oscillatory
  forms, rotated Bi, real remainders, sector remainders, oscillatory remainders and
  derivative remainders.
- [Orthogonal-polynomial integrals](DLMF/OrthogonalPolynomials/Integrals.lean) separates
  orthogonality/norms, angular representations, Hermite transforms, Laguerre transforms
  and double Laplace integrals.
- [Jacobi definitions](DLMF/JacobiElliptic/Basic/Definitions.lean) precedes the
  quarter-period proofs; it imports the new theta definitions layer instead of theta
  identities and AGM theory.

Old import paths, declaration names, namespaces and mathematical statements are retained.
Twenty-seven existing private helpers became shared declarations because later parts use
them. This expands the exported helper API; the split map records every such helper.
There are no copied function definitions or copied mathematical proofs introduced by the
splits. Reopened local notation and local tactic macros retain the original elaboration
context. DLMF cross-reference attributes were moved with their owning declarations.

### Proof changes

Three extractions expose mathematical steps rather than impose a proof-length cutoff:

- [ExponentialIntegral](DLMF/IncompleteGamma/ExponentialIntegral.lean): the private
  `exists_auxiliary_exponents_for_product_integral` chooses exponents below `p` and `q`
  whose sum exceeds one. The product-integral proof can then concentrate on domination,
  Fubini and the final integral calculation.
- [UniformExpansions](DLMF/ParabolicCylinder/UniformLG2/UniformExpansions.lean): the
  private `borel_sum_bounds_near_one` packages eventual bounds between one half and two
  for a Borel normalizer with leading coefficient one. The positive-parameter expansion
  uses those bounds without repeating their derivation inside its main proof.
- [LiouvilleGreenExpansion](DLMFMathlib/Analysis/ODE/LiouvilleGreenExpansion.lean):
  `LiouvilleGreen.continuousOn_approxResidual` supplies the common residual-continuity
  calculation for both the finite-endpoint and infinite-endpoint constructions. Their
  different endpoint conditions remain explicit in their original theorems.

The longer hypergeometric connection proofs and Jacobi polynomial certificates were left
intact. Their useful decomposition requires sharing the underlying connection theory or
identifying algebraic subidentities; merely moving blocks into single-use lemmas would
make those arguments harder to follow. Their current locations are in the inventory.

### Documentation

The source audit now finds an attached explanatory docstring for every explicit named
library declaration, including private helpers and named instances. Anonymous instances
and the 205 structure fields are audited separately. Documentation was added for missing
statements and fields, and 855 docstrings that only repeated a declaration name were
replaced. Definition documentation explains coefficients, normalizations, branches and
filters; theorem documentation gives the mathematical property, formula or limiting
regime. Trivial helper documentation remains short.

The compiled-documentation audit alone had missed 574 statements whose `@[dlmf]`
attribute generated only a reference link. Those declarations now have source docstrings
as well. In total, the cleanup adds 1,846 source documentation comments, including the
three new helpers. Generated constructors, recursors and equation lemmas are outside the
explicit-declaration requirement.

The README now lists the actual area modules and explains the compatibility umbrellas.
The root library headers describe DLMF and the actual supporting dependencies. The script
[scripts/check_file_lengths.py](scripts/check_file_lengths.py) enforces the hard file limit
without changing the Lake options or rebuilding third-party dependencies.

### Remaining issues, reviewed after the moves

The earlier structural review below is a pre-cleanup snapshot. Its oversized-file and
missing-documentation findings have been addressed above. These substantial findings
remain and should guide the next structural cleanup:

1. **Consolidate repeated definitions and general infrastructure.** The Airy improper-
   integral and segment-primitive predicates still duplicate `DLMF.Core.Framework`.
   The cylinder coefficients and logarithmic filters in
   [AsymptoticsZeros](DLMF/ParabolicCylinder/AsymptoticsZeros.lean) still duplicate
   [SectorAsymptotics](DLMF/ParabolicCylinder/SectorAsymptotics.lean). The Legendre
   square-root branch in
   [IntegralRepresentations/Exterior](DLMF/Legendre/IntegralRepresentations/Exterior.lean)
   still duplicates `legQAdd_sq` in [QAdditionTools](DLMF/Legendre/QAdditionTools.lean).
   Preserve the exact branch when consolidating these definitions.
2. **Reuse the newer shared proof APIs.** Gamma strip bounds in
   [Representations/UpperBarnes](DLMF/IncompleteGamma/Representations/UpperBarnes.lean)
   still repeat [BarnesContinuation](DLMF/ParabolicCylinder/BarnesContinuation.lean).
   Power-series uniqueness, derivative-sign arguments, trigonometric norm bounds,
   finite-sum bookkeeping and Bailey dominated-limit arguments retain the copies
   identified in the earlier review. The two `incompleteEllipticPi_special_k` proofs remain
   identical in [SpecialCases](DLMF/EllipticIntegrals/SpecialCases.lean).
3. **Adopt the checked upstream results.** The direct replacements by
   `_root_.riemannZeta_four`, `Complex.sin_int_mul_pi`, `sin_pi_mul_ne_zero`,
   `Real.pow_div_factorial_le_exp`, `TauCeti.ofReal_exp_cpow`,
   `TauCeti.ofReal_pow_cpow` and `TauCeti.ofReal_mul_cpow` remain valid targets.
   The exponential-power adapter now lives in
   [Representations/LowerBarnes](DLMF/IncompleteGamma/Representations/LowerBarnes.lean).
   The previous compiled probes establish the relevant interfaces; these replacements
   have not been applied in this cleanup. Keep useful adapters small, record DLMF
   upstream pointers, and add adoption credits when changing them.
4. **Complete the definitions layers.** The import survey now reports 20 cross-area
   definitions-name imports of theorem files, down from 24 in the original review.
   The Coulomb import in the cylinder foundation also remains necessary for
   `conj_pochhammer` and `conj_kummerM`; move these general conjugation lemmas down unchanged
   before removing that import. The seven pre-existing baseline-new edges remain: ErrorFunctions to Fresnel
   asymptotics; ExpIntegrals to the older exponential integral; GeneralizedHypergeometric
   to solution and argument-continuation theory; IncompleteGamma to Statistical's real
   incomplete Gamma; Lamé to Jacobi theory; and Struve to confluent relations.
   Several of these files received documentation edits here; the documentation does not
   resolve their structural obligations under AGENTS.md. Their next structural change
   should extract definitions and minimal prerequisite lemmas, with cross-function
   identities in bridge modules. The survey is based on names, so its reduced count is
   not proof that every remaining definitions layer is clean; the split Selberg
   foundation also retains mixed definitions and theorem material.
5. **Improve the public naming surface.** The work-round prefixes on roughly 4,400
   exported declarations remain, as do 54 round-named files. Predicates such as
   `genDenRegular` and `qDenominatorRegular` still need proposition-style names.
   Root-level `stRem_*` and `r27_*` families deserve coherent mathematical namespaces.
   Rename reusable helpers by content and reduce visibility for file-local ones;
   include the 27 newly shared helpers in that API review. Preserve the deliberately
   inherited `DLMF.Confluent` ownership of several newer chapter functions until an
   explicit compatibility migration is planned.
6. **Finish proof readability and style cleanup.** The logarithmic Gauss connection
   proofs should share the pole-free reciprocal-Gamma development. The 270-line
   `jacobi_cyclic_scdd_three` proof is now in
   [MixedTripleProducts](DLMF/JacobiElliptic/Cyclic/MixedTripleProducts.lean); its enormous
   polynomial certificates remain candidates for mathematical factoring. The existing
   non-admission linter warnings and long source lines remain recorded in the inventory.
   There are still 894 tactic bodies above 60 lines, including 108 above 120; the build
   reports 1,443 non-admission warnings, and 4,272 source lines exceed 100 characters.
   Remove unused simp arguments, dead tactics and obsolete syntax as those proofs are
   consolidated; do not remove hypotheses merely to silence warnings.

The import survey still has 14 two-way area pairs. The three pairs new relative to the
unchanged baseline remain `Confluent`/`Coulomb`, `Confluent`/`ErrorFunctions` and
`JacobiElliptic`/`Weierstrass`. They are allowed by the area policy and do not create a
Lean file cycle. The survey exits 1 for these three pairs and the seven existing edges;
this is reported debt, not a successful baseline check. No new cross-area pair or
baseline-new definitions-to-theorem edge was introduced by the cleanup.

### Validation

- `lake build > /tmp/DLMF-build.log 2>&1` passed, 14,604 jobs.
- Direct checks with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`
  passed for every one of the 473 changed/new Lean files and for `Main.lean`: 474 files
  in total. Imports were rebuilt before checking their dependents.
- Compiled metadata covers 25,782 explicit declarations, including 14 anonymous instances,
  and all 205 structure fields. Missing, name-only and reference-link-only documentation
  counts are all zero. A source check also confirms attached documentation on every named
  declaration; generated DLMF links were not treated as explanatory docstrings.
- All original public named declarations retain their names and compiled type hashes.
  The fourteen original anonymous instance names and type hashes are also unchanged.
  The source comparison checks all 25,765 original named statement headers and definition
  values, with no removal or change. No mathematical assumption was changed.
- Source admissions are unchanged at 1,771. No `axiom` or `admit` command was introduced.
  The three new helper lemmas depend only on `propext`, `Classical.choice` and `Quot.sound`.
- The cross-reference dumper checked 10,703 entries: 8,506 have standard axiom dependencies,
  2,197 depend on existing admissions, and none uses a nonstandard axiom. The source
  multiset of 8,741 DLMF attribute commands is unchanged.
- `python3 scripts/check_file_lengths.py` passed for all 1,088 Lean source files.
  `git diff --check`, JSON validation and the local links in the updated documentation
  passed. No scratch source remains in the project.
- `python3 scripts/import_survey.py --baseline scripts/import_baseline.json` still exits 1
  for the ten pre-existing baseline differences described above. The baseline was not
  rewritten. Dependency pins, toolchain, Lake options, build directory and the shared
  `.lake` link were preserved.

## Scope and degree of completion

**Historical status, 2026-10-25:** 890 explicit source admissions after the acquisition
of DLMF Chapters 20–23 (theta, Riemann theta, Jacobian elliptic, Weierstrass and modular
functions), which adds 418: Theta 70, RiemannTheta 10, JacobiElliptic 215 and
Weierstrass 123. Chapters 4/16/17 retain 283 and the older areas 189. The compiled
audit finds 15,623 project theorems, with 1,025 depending on `sorryAx`, and no other
nonstandard axiom. `ToMathlib` has no admissions.
See [the Chapters 20–23 acquisition](#chapters-20-23-acquisition-2026-10-25).
Earlier inventories describe their dated snapshots.

**Historical status, 2026-10-21 (evening):** 590 explicit admissions after the
[infrastructure round](#infrastructure-round-round-5-2026-10-21) (asymptotic inversion,
parabolic-cylinder sectors, improper and Legendre integrals, Liouville–Green). Before that,
621 explicit admissions after the
[reciprocal-Gamma strengthening](#reciprocal-gamma-strengthening-2026-10-21), which proved the
two Legendre limits 14.17.10–11 and added pole-free forms of eleven digamma statements.
Before that, 623 explicit admissions. Purely numerical results are now
out of scope (AGENTS.md): removing `DLMF/Airy/Numerics.lean` (47 admissions, plus 20 proved
χ-table bounds), the 20 erf/Fresnel zero tables 7.13.1–4 and the decimal Ei zero 6.13.1 took
691 to 623; the decimal coefficients of 12.11.9 were dropped from `pcfFirstZero_coefficients`,
which keeps its structural part. Before that, 691: 692 after the
[blocker round](#blocker-round-2026-10-20-late-evening), less DLMF 13.11.3
(`regularizedHGFun_besselJ_series`), now corrected and proved. Before that round, 757: 759 after the
[shared-helper round](#shared-helper-round-priority-2-2026-10-20), less the corrected and
proved DLMF 14.23.7 (`conicalQHat_boundary`) and 9.13.36 (`reidAiry_connection_36`); before that round, 1,038 after the
[project-wide triage and tier-A batch](#project-wide-admission-triage-and-statement-corrections-2026-10-20),
which proved 319 admissions and corrected 16 false or mis-transcribed statements.
The status paragraph of 2026-10-19 follows: 1,609 explicit admissions in 118 Lean files.
The [reuse review](#reuse-of-the-proved-special-function-core-2026-10-19)
prioritizes specialization and bridge proofs. The
[Chapters 11, 12 and 14 acquisition](DLMF111214Acquisition.md) adds
601 admissions after completing 25 of 626 newly acquired statements. The previous
1,008 admissions are unchanged. The compiled audit finds no completed public proof
depending on an admission. Earlier inventories and validation reports below describe
their dated snapshots, not this enlarged acquisition scope.

This project develops special functions in Lean, using Andrews, Askey and Roy's
*Special Functions* and the NIST Digital Library of Mathematical Functions as its
main mathematical sources. Its purpose is to extend Mathlib's coverage, rather
than reproduce either reference sequentially. The principal subjects are Gamma
and Beta functions, Gaussian and confluent hypergeometric functions, Bessel
functions, and orthogonal polynomials. Smaller developments concern Selberg
integrals, spherical harmonics, basic hypergeometric series, partitions, and Bailey
chains. The entry point [DLMF.lean](DLMF.lean) imports all these areas.

The project has a substantial formally proved core, especially in hypergeometric
continuation, differential and recurrence identities, and general orthogonal
polynomial theory. It also contains a substantial collection of proposed theorem
statements whose proofs are admitted with `sorry`. Some of these statements need
mathematical correction before they can be proved. Thus the project is a mixture
of established formal mathematics and a statement collection under development.

The following inventory was refreshed on 2026-10-08. It counts explicit source
declarations, including private
supporting lemmas, but excludes comments and declarations generated by Lean.

| Area | Theorems and lemmas | Definitions and abbreviations | Admitted theorems |
| --- | ---: | ---: | ---: |
| Gamma and Beta functions | 276 | 28 | 2 |
| Gaussian hypergeometric functions | 505 | 44 | 14 |
| Confluent hypergeometric and Whittaker functions | 489 | 33 | 69 |
| Bessel functions | 59 | 5 | 2 |
| Legendre functions (2026-10-16) | 38 | 3 | 0 |
| Statistical distribution functions (2026-10-16) | 47 | 8 | 0 |
| Elliptic integrals and functions (2026-10-16) | 88 | 16 | 0 |
| Separation of the wave equation (2026-10-16) | 12 | 6 | 0 |
| Polylogarithms (2026-10-16) | 57 | 5 | 0 |
| Constants and elementary series (2026-10-16) | 25 | 3 | 0 |
| Airy functions (2026-10-17) | — | — | 0 |
| Orthogonal polynomials | 685 | 87 | 69 |
| Selberg integrals and applications | 10 | 5 | 3 |
| Spherical harmonics | 10 | 6 | 6 |
| Basic hypergeometric series | 34 | 7 | 1 |
| Partitions | 4 | 1 | 3 |
| Bailey chains | 4 | 1 | 0 |
| **Total** | **2,076** | **217** | **169** |

The admission column was last updated on 2026-10-17 (169 admissions, counted from the
build's `sorry` warnings). The declaration counts and the audit statements in the next
paragraphs refer to 2026-10-08, when the total was 319.

There are 102 Lean files under `DLMF/`, including the subject import files; 53 contain
admissions. All 319 source admissions occur in theorem declarations, not in
definitions. The other 1,757 theorem and lemma declarations have proof bodies.
These numbers measure the source inventory, not the proportion of AAR or DLMF
formalized: a short specialization and a long foundational theorem each count as
one declaration.

The complete project builds with its pinned Lean and Mathlib version
`v4.35.0-rc3`. An axiom-dependency audit of the compiled project declarations finds
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`, together with
`sorryAx` for admissions. Among publicly named declarations, the declarations
depending on `sorryAx` are precisely the 319 explicitly admitted theorems; there
are no additional completed public proofs concealing a dependency on an admitted
result. No project `axiom` declarations occur. A successful build nevertheless
does not certify an admitted statement, or that a definition agrees with its
classical interpretation outside the hypotheses of the proved theorems.

## Mathematical conventions that matter

Several distinctions are essential when reading the code.

**A series and its analytic continuation are different objects.** Mathlib's
ordinary Gaussian hypergeometric function is defined by its power series. An
infinite-sum expression is not, by itself, analytic continuation beyond the
convergence region. The project supplies a separate regularized continuation
`DLMF.Hypergeometric.regularizedGaussHypergeometric` on
\(\mathbb C\setminus[1,\infty)\). Identities involving transformed arguments must
either use this continued function or impose convergence conditions on each
series argument. This corresponds to the distinction made in
[DLMF §15.2](https://dlmf.nist.gov/15.2).

**Regularization is essential at exceptional parameters.** The ordinary Kummer
function `kummerM` is a totalized series. Its quotient by \(\Gamma(b)\) agrees
with the regularized function away from nonpositive integer \(b\), but its literal
value at a pole need not be the limiting regularized value. Mathlib's
`regularizedHGFun` supplies the appropriate entire coefficient expressions.
Similarly, a product containing a vanishing factor and a Gamma pole cannot be
interpreted as a removable limit merely by multiplying the totalized values.
The normalization follows [DLMF §13.2](https://dlmf.nist.gov/13.2).

**Complex powers use a specified branch.** `Complex.slitPlane` excludes the
nonpositive real axis. Powers and logarithms on this domain represent principal
branches; identities obtained by rotations require the corresponding argument
conditions. The logarithmic-argument versions of Tricomi and Whittaker functions
retain information about continuation around the origin that would be lost by
simply replacing an argument by its complex exponential.

**Improper integrals and unordered sums require care.** A Bochner integral is not
a conditionally convergent improper integral. Likewise, an unordered `tsum` is not
automatically the limit of the usual ordered partial sums. The project uses
explicit limits for several oscillatory integrals and boundary series. These
distinctions remain important when adding further integral and asymptotic results.

**Classical polynomial parameters have a restricted interpretation.** The
Laguerre and Jacobi functions are defined by terminating hypergeometric formulas
with Pochhammer prefactors. These formulas give the standard families on the
regular parameter domains, including the usual orthogonality ranges. They do not
automatically provide polynomial continuation in all parameters. For example,
the current definition gives `laguerrePolynomialL (-1) 1 x = 0`, whereas the classically
continued polynomial is \(L_1^{(-1)}(x)=-x\). The degree-zero definitions still give
one. Any extension to exceptional parameters needs a denominator-free finite sum
or a regularized definition, together with comparison theorems.

## Gamma and Beta functions

The [Gamma cluster](DLMF/Gamma.lean) builds on Mathlib's Gamma function, Euler and
Beta integrals, reflection formula, duplication formula, and logarithmic
convexity. Its proved contributions include the Weierstrass product for reciprocal
Gamma, Gauss multiplication, digamma recurrence and reflection identities,
several rational and complex special values, polygamma recurrence and reflection,
and the entire Taylor expansion of reciprocal Gamma. The expansion has a
`HasSum` theorem for every complex argument, rather than only a formal coefficient
identity.

The analytic results include Beta integrals on transformed intervals and
half-lines, trigonometric and hyperbolic Beta integrals, Gaussian and Laplace
Gamma integrals, and the asymptotic Gamma ratio
\[
  \frac{\Gamma(t+a)}{\Gamma(t+b)t^{a-b}}\longrightarrow 1
  \qquad(t\to+\infty),
\]
for fixed complex shifts. The Stirling development proves the usual factorial
asymptotic and its extension along fixed translates \(n+t\), with
\(0<t\leq1\). This should not be confused with a complete complex-sector Stirling
theory with arbitrary-order remainder estimates.

Of the 58 admissions counted on 2026-10-08, two remain (2026-10-17): the complex
Gamma-ratio bound 5.6.8 and the de Branges–Wilson integral 5.13.5. The Binet, Barnes
\(G\), Mellin–Barnes, multidimensional, \(q\)-Gamma and series-expansion admissions
were proved in the passes recorded below.

[ContinuedFractions.lean](DLMF/Gamma/ContinuedFractions.lean) records seven
tabulated partial numerators for the continued fraction associated with Binet's
function and assigns zero to the remaining coefficients. It therefore represents
a finite truncation; it contains no proof that these convergents approach Binet's
function. A full coefficient sequence is missing mathematical data, rather than
merely a missing convergence proof.

## Gaussian hypergeometric functions

The [hypergeometric cluster](DLMF/Hypergeometric.lean) is the most nearly complete
of the large subjects. Its proved theory includes coefficient and terminating-sum
identities, differentiation, the hypergeometric differential equation, contiguous
relations, Euler's integral, Euler and Pfaff transformations, numerous quadratic
transformations and elementary evaluations, and substantial connection-formula
theory, including logarithmic cases.

The principal analytic construction is in
[ArgumentContinuation.lean](DLMF/Hypergeometric/ArgumentContinuation.lean).
The regularized function is constructed on the cut plane using Euler integrals
in a suitable parameter region and contiguous relations to shift the parameters.
The code proves analyticity in the argument, agreement with the series on the
unit disk, and uniqueness. Derivative formulas, contiguous relations, Euler's
transformation, and Pfaff's transformation are available on the continued domain.
This is an actual construction of the continued function, not a declaration that
the original series is to be interpreted differently.

Parameter continuation is also developed: the regularized disk function is
entire along entire parameter curves, with separate analyticity and parameter
limits at denominator poles. The single theorem expressing joint complex
differentiability as a map of three complex parameters remains admitted.
The Riemann-equation material includes a hypergeometric solution, gauge shifts,
and Möbius covariance. Boundary-series convergence and limiting behavior near
\(z=1\) have substantial proved treatments with explicit parameter hypotheses.

The 15 admissions consist of joint parameter differentiability, two asymptotic
results, a cubic connection formula, three continued-fraction limits, four special
values, Whipple's terminating \({}_7F_6\) transformation, and three integral
representations. Dixon's \({}_3F_2\) and Dougall's bilateral formula were proved
later via Carlson's theorem (see the section on Carlson's theorem below). The classical series formulas and
the cut-plane API also coexist: not every theorem about the series is stated in
the strongest possible continued form.

## Confluent hypergeometric and Whittaker functions

The [confluent cluster](DLMF/Confluent.lean) defines Kummer's \(M\), Tricomi's
\(U\), and Whittaker's \(M_{\kappa,\mu}\) and \(W_{\kappa,\mu}\). The proved
Kummer theory includes entire convergence in the argument at regular denominator
parameters, the confluent limit of \({}_2F_1\), Euler's integral, the differential
equation, Kummer's transformation, differentiation, and contiguous relations.
For the regularized function, parameter analyticity permits derivative and
contiguous identities without excluding denominator poles.

Tricomi's function is defined by the connection formula at noninteger second
parameters and by parameter limits at integers. Here the limits are supported by
proofs: [BasicProperties.lean](DLMF/Confluent/BasicProperties.lean) proves their
existence at every nonzero argument, including integer second parameters. It also
provides continuity in the parameters, joint continuity on the argument slit
plane, and locally uniform convergence needed for differentiation and parameter
passage. Thus the integer-parameter definition is backed by analysis, rather than
only by a formal limit operator.

Further proved material includes Tricomi transformations, differential and
recurrence identities, terminating cases, several Wronskians, continuation and
jump formulas, and Taylor-based addition formulas. The Whittaker results transfer
much of this structure through their defining transformations. Logarithmic-argument
definitions make the monodromy statements mathematically meaningful.

The full Kummer Laplace transform is proved throughout `Re z > max (0, Re k)`;
[Growth.lean](DLMF/Confluent/Growth.lean) supplies the polynomial exponential bound
and holomorphic integral dependence, including denominator poles. The normalized
Tricomi Laplace representation is also proved for `Re a > 0`, `Re z > 0`, and
every complex second parameter. A Gauss confluence limit identifies the integral
with the connection-formula definition, and continuity extends it to integer
parameters. The Whittaker W Laplace representation follows by an affine substitution.

Tricomi's Mellin transform is proved for
`max (0, Re (b - 1)) < Re λ < Re a`, together with absolute integrability.

The admissions (115 in the original inventory, 69 on 2026-10-17) are concentrated in integral representations and transforms,
asymptotics, zero distributions, products and additions, and Bessel expansions.
The proved positive-half-plane Laplace representation of \(U\) now supplies a
foundation for positivity, integral estimates, and asymptotic arguments. Many
Mellin and Laplace transforms, Stieltjes representations, and further Whittaker
integrals still require justified exchanges of integrals or continuation.
All four continued-fraction
limit statements remain admitted. The exceptional-parameter defects found in two Bessel-sum statements have been
repaired as described below.

## Bessel functions

The [Bessel cluster](DLMF/Bessel.lean) defines \(J_\nu\) and \(I_\nu\) using
regularized \({}_0F_1\) series. It proves their differential equations and
slit-plane analyticity, recurrences and derivative identities for \(J\), its
half-integer evaluations and Poisson integral, and its relation to Kummer's
function. Integer-order reflection and the bilateral generating function are
proved, with a `HasSum` theorem supplying convergence for every complex argument
and every nonzero generating parameter.

[Sonine.lean](DLMF/Bessel/Sonine.lean) proves
\[
 \int_0^\infty J_\nu(at)e^{-p^2t^2}t^{\nu+1}\,dt
 =\frac{(a/(2p^2))^\nu}{2p^2}
   e^{-a^2/(4p^2)},
 \qquad \Re\nu>-1,\quad a,p>0.
\]
Its proof supplies reusable Gamma-weighted \({}_0F_1\) integrals and justifies
termwise integration by absolute convergence of a regularized \({}_1F_1\)
majorant series.

The two admissions are Gegenbauer's addition theorem and Nicholson's integral. Strict
monotonicity of the first positive zero for nonnegative order is proved in
[Zeros.lean](DLMF/Bessel/Zeros.lean) by Sturm comparison: `W = J_ν B_μ - B_ν J_μ`, with
`B_ν = z J_ν'`, has `W' = (μ²-ν²)/z · J_ν J_μ` (Watson §15.6). The statement moved there unchanged. Simplicity of the
positive zeros in the stated range is proved, and so is the existence of infinitely many
positive zeros (see the Bessel pass below). The integer-order values of \(Y_\nu\) and
\(K_\nu\), defined by parameter limits, are now known to exist and to be jointly continuous.

The definitions of \(Y_\nu\) and \(K_\nu\) use parameter limits at integer
orders. Unlike the corresponding Tricomi construction, existence of these limits
is not yet proved. Their differential-equation theorems consequently cover
noninteger orders. This is a foundational gap particularly relevant to Nicholson's
integral, which uses \(K_0\). Mathlib itself also defines `Complex.besselJ`; the
project's definition uses the same normalization but is a separate declaration.

## Orthogonal polynomials

The [orthogonal-polynomial cluster](DLMF/OrthogonalPolynomials.lean) has both an
abstract measure-theoretic theory and a large collection of named families.
`IsOrthogonalPolynomials` requires exact degree, integrability of squares,
strictly positive squared norms, and pairwise orthogonality. These hypotheses
exclude degenerate measures and provide a polynomial basis.

The abstract results include the three-term recurrence, real and simple roots,
positive-weight Gauss quadrature exact below degree \(2n\), and the
Christoffel–Darboux identity. Additional proved results concern reproducing
kernels, positive Hankel determinants, recurrence coefficients and squared norms,
and parity for symmetric measures. Parseval and convergence of the finite
expansions are proved for compactly supported measures, as is orthogonality of
the kernel polynomials with the modified weight. Favard's converse theorem,
interlacing, and several determinant formulas remain admitted. Completeness
is not claimed for an arbitrary orthogonality measure.

For the classical families, the physicists' Hermite polynomials are genuine
polynomials over the integers and are related to Mathlib's probabilists' Hermite
polynomials. The code proves Rodrigues and generating-function identities,
orthogonality and norms, derivative and recurrence formulas, and several
addition, multiplication, linearization, and integral identities. Laguerre and
Jacobi orthogonality are proved in their classical real parameter ranges.
Laguerre generating functions and squared norms are proved, as are the weighted
Laguerre convolution, Jacobi squared norms, both Rodrigues formulas, and Gegenbauer
orthogonality, including its degree-zero norm. The differential
equations and a substantial set of raising, lowering, reflection, and derivative
formulas for the classical families are proved. There are explicit bridges to
Mathlib's Chebyshev and shifted Legendre polynomials. Normalized Gegenbauer and
Legendre Turán inequalities are also proved.

The wider family coverage includes Hahn, Krawtchouk, Meixner, Charlier, continuous
Hahn, Meixner–Pollaczek, Wilson and continuous dual Hahn polynomials, several
\(q\)-families, associated and exceptional families, disk and triangle
polynomials, and orthogonal polynomials on the unit circle. Much of the finite
algebra is available, but many orthogonality measures, norms, and generating
functions remain to be established. On the unit circle, Szegő recurrences,
the bound on Verblunsky coefficients, and norm ratios are proved; the converse
existence theorem is admitted.

There were 102 admissions in the original inventory (69 on 2026-10-17). The largest concentrations are bounds and zeros (23),
integral and transform identities (22), and series identities (11). All four
Mehler–Heine limit statements are admitted. General root theory
does not automatically discharge the separate statements locating the zeros of
each named family in its natural interval. Establishing systematic connections
between the abstract polynomial API and the function-valued classical definitions
would make this proved general theory more broadly usable.

## Other subjects

**Basic hypergeometric series.** The [\(q\)-series development](DLMF/QSeries.lean)
contains finite and infinite \(q\)-Pochhammer symbols, convergence and
nonvanishing results for the products, Jackson integration, and definitions of
basic hypergeometric series. The \(q\)-binomial theorem, Heine's transformation,
and the \(q\)-Beta integral are proved. Jacobi's triple product and its
theta-function form are proved (2026-10-16), as is the finite \(q\)-Pfaff–Saalschütz
sum. Ramanujan's \({}_1\psi_1\) summation is the one remaining admission.

**Selberg integrals.** The [Selberg files](DLMF/Selberg.lean) define the integral
and record its evaluation, Aomoto's extension, discriminant and inequality
applications, a terminating summation, and finite-field identities. The
one-variable Beta specialization is proved. Since 2026-10-17 the general Selberg
and Aomoto evaluations are proved, as are the Jacobi discriminant (8.5.3) and the
nearly poised \({}_3F_2\) (8.9.1(a)); Siegel's inequality, Hasse–Davenport, and the
finite-field Selberg integral remain admitted. The related Dirichlet-simplex,
Laguerre, Hermite (Mehta), and circular (Dyson) integrals in the Gamma cluster are
all proved.

**Spherical harmonics.** The [spherical-harmonic files](DLMF/SphericalHarmonics.lean)
define the polynomial Laplacian, homogeneous harmonic polynomials, and the
surface-measure inner product on the Euclidean sphere. The surface-area
normalization in three dimensions is proved. The function
`harmonicHomogeneousDim` is a combinatorial formula, with its value \(2k+1\)
proved in three variables; it is not yet identified with the vector-space
dimension of harmonic homogeneous polynomials. Orthogonality of different
degrees, the addition theorem, Funk–Hecke, the Gegenbauer addition formula,
Poisson reproduction, and the double covering \(SU(2)\to SO(3)\) remain admitted.

**Partitions and Bailey chains.** [Partitions.lean](DLMF/Partitions.lean) uses
Mathlib's partition type and imports its generating-function, Glaisher, and
pentagonal-number theory. It defines the partition-counting function and proves
its value at zero. The three Ramanujan congruences are admitted.
[Bailey.lean](DLMF/Bailey.lean) defines Bailey pairs; both Rogers–Ramanujan
identities, Bailey's lemma, and Watson's terminating transformation are proved
(2026-10-16).

## Statement defects repaired on 2026-10-07

The review identified the following concrete counterexamples. Their statements
have now been repaired. The first was later proved; the two Kummer–Bessel sums
remain admitted.

1. **The Gamma sine integral at zero.** In
   [Gamma/IntegralRepresentations.lean](DLMF/Gamma/IntegralRepresentations.lean),
   `DLMF.Gamma.Gamma_sin` formerly permitted \(-1<x<1\), including \(x=0\), and gave the
   limit as `Real.Gamma x * Real.sin (π * x / 2)`. At zero that expression is zero
   in Lean, whereas the improper integral is
   \(\int_0^\infty\sin(t)/t\,dt=\pi/2\).
   The classical formula [DLMF 5.9.7](https://dlmf.nist.gov/5.9.E7) requires a
   removable-singularity interpretation there; compare the sine-integral
   definitions and limit in [DLMF §6.2(ii)](https://dlmf.nist.gov/6.2.ii).
   The repaired statement uses the regular expression
   \(\pi/(2\Gamma(1-x)\cos(\pi x/2))\) throughout the original interval,
   giving \(\pi/2\) at zero.

2. **Two finite Kummer–Bessel sums at a Gamma pole.** In
   [Confluent/Relations.lean](DLMF/Confluent/Relations.lean), both
   `DLMF.Confluent.kummerM_besselI_sum` and
   `DLMF.Confluent.kummerM_besselI_sum_neg` formerly allowed \(\nu=0,n=0,z=1\).
   Their denominator-parameter hypotheses were satisfied. Each right-hand side
   is zero because it contains the totalized factor \(\Gamma(0)\), while the
   left-hand side is \(M(1/2,1,2)>0\): its convergent defining series has constant
   term one and positive remaining terms. The repaired statements exclude every
   nonpositive integer \(\nu\), or \(\nu-n\), respectively, through the added
   `hΓ` hypothesis. Their denominator and argument hypotheses are preserved.

These examples are not an exhaustive certification or rejection of the other
admissions. Further checking is particularly important for endpoint cases,
Gamma-quotient cancellations, branch-dependent transformations, asymptotic
remainder scales, and empty or singleton index sets in multivariate formulas.
DLMF equation attributes document a source association; they do not certify the
translation of its conventions into Lean.

## Completed priority groups 1–4 (2026-10-07)

Ten admissions were replaced with proofs, preserving their mathematical hypotheses:

| Group | Completed theorems | Proof ingredients |
| --- | --- | --- |
| 1 | `kummerM_negZeros_eq`, `kummerM_posZeros_nonneg` | Kummer transformation and reflection of the zero set; nonnegative series coefficients, including the totalized `b = 0` case |
| 2 | `compact_support_L2_expansion`, `kernel_polynomials_orthogonal` | TauCeti polynomial completeness and Mathlib Hilbert-basis convergence; Christoffel–Darboux and orthogonality on the measure's support |
| 3 | `hermite_product_cosine_transform`, `hermite_product_sine_transform`, `hermitePolynomialH_convolution` | Finite Hermite linearization, Laguerre coefficients and single-polynomial transforms; integration by parts and Gaussian scaling |
| 4 | `regularized_parameter_integral`, `whittakerM_parameter_integral`, `whittakerM_euler` | Dominated termwise Beta integration; positive-real scaling of principal complex powers and affine Euler substitution |

The source admission count decreased from 347 to 337. The three repaired identities
above remain among the 337. Full builds, direct checks of the six changed Lean files,
and the compiled axiom audit validate the completed proofs without `sorryAx`.

## Further proofs and a statement correction (2026-10-08)

The project-wide review closed four further admissions without changing their
statements or hypotheses:

| Completed theorem | Proof ingredients |
| --- | --- |
| `tendsto_whittakerM_div_Gamma` | Joint continuity of regularized Kummer M, its proved denominator-pole formula, and a punctured affine parameter substitution |
| `qGegenbauer_limit_ultrasphericalPolynomial` | Finite `q`-Pochhammer ratio limits and Gegenbauer generating-series coefficients |
| `laguerrePolynomialL_fractional_integral` | Gamma normalization, the regularized Kummer parameter integral, and positive-real scaling by `y = x t` |
| `laguerrePolynomialL_fractional_tail_integral` | Translation by `x`, Laguerre addition, and the proved Laguerre moments; all terms except degree zero vanish |

Two supporting lemmas were added: `whittakerW_zero_half` and
`laguerrePolynomialL_div_Gamma_eq_regularized`. The source admission count decreased from
337 to 333. The full build, direct file checks, entry-module check, and compiled
axiom audits verify the new proofs and the previous priority proofs without
`sorryAx`.

The still-admitted `whittakerW_integral_besselK` had a concrete counterexample at
`κ = 0`, `μ = 1/2`, `z = 1`. The old parameter hypothesis holds, but its prefactor
contains the totalized `Γ(0) = 0`, so the right side is zero for any totalized value
of the integral. The new proved specialization gives
`W_{0,1/2}(1) = exp (-1/2) ≠ 0`; this counterexample was also checked in Lean.
The theorem now requires both
`0 < Re (μ - κ) + 1/2` and `0 < Re (-μ - κ) + 1/2`, the ordinary convergence region
`Re κ + |Re μ| < 1/2`. Although [DLMF 13.16.8](https://dlmf.nist.gov/13.16.E8)
prints only the first inequality, the omitted bound is required for this literal
Bochner-integral statement. The argument conditions are preserved, and a proof
of the corrected identity remains open.

The Gauss-kernel integral formulas were also checked against
[DLMF 13.4.8](https://dlmf.nist.gov/13.4.E8) and
[13.16.9](https://dlmf.nist.gov/13.16.E9). Their Gamma normalization is correct:
`regularizedGaussHypergeometric` already denotes the regularized Gauss function.

## Next priority proofs (2026-10-08)

Seven more admissions were closed with their original statements and hypotheses:

| Completed theorem | Proof ingredients |
| --- | --- |
| `jacobi_fractional_integral` | Gamma normalization, the proved regularized Gauss fractional integral, and the substitution `y = 1 - (1-x)t` |
| `jacobi_rodrigues` | Induction using the Jacobi weighted derivative; Mathlib's iterated derivative and real-scalar restriction APIs |
| `laguerrePolynomialL_rodrigues` | Induction using the Laguerre weighted derivative and the same restriction APIs |
| `legendre_orthogonality` | Proved Jacobi orthogonality for unequal degrees, followed by the three-term recurrence for the diagonal norms |
| `laguerrePolynomialL_unweighted_convolution` | Interval integration by parts and the Laguerre derivative recurrence; valid for every real endpoint, including negative ones |
| `laplace_regularizedHGFun_self` | Absolute summability of the integrated Kummer terms, Gamma moments, and the binomial series |
| `laplace_whittakerM_closed` | The self-transform and an explicit principal-logarithm identity for the quotient of two right-half-plane arguments |

Five supporting lemmas were added: `iteratedDeriv_jacobi_weight`,
`iteratedDeriv_laguerrePolynomialL_weight`, `integral_cpow_mul_sub_cpow`,
`kummerU_laplace_integrable`, and `kummerU_laplace_shift_one`.
The Tricomi kernel is now proved absolutely integrable throughout `Re a > 0`,
`Re z > 0`, for every complex `b`. Its identity with `U` is proved at `b = a + 1`;
the general representation remains admitted. These specializations are supporting
results, not additional closed admissions.

The source admission count decreased from 333 to 326. The full 3,988-job build,
direct checks of all three edited modules, entry-module check, and axiom audits
validate all seven proofs and five supporting lemmas. They use only the standard
axioms and do not depend on `sorryAx`. No theorem statements were changed in this pass.

## Open priority continuation (2026-10-08)

Three further admissions were closed without changing their statements or assumptions:

| Completed theorem | Proof ingredients |
| --- | --- |
| `laguerrePolynomialL_convolution` | Finite Gamma-normalized Laguerre expansions, scaled Beta moments, and Vandermonde convolution via a polynomial additive functional |
| `jacobi_norm` | Weighted integration by parts reduces the degree while shifting both parameters; the degree-zero Beta integral starts the induction |
| `ultrasphericalPolynomial_orthogonality` | Symmetric Jacobi orthogonality and norms, positive-real factorization of the weight, and Mathlib's Gamma duplication formula |

The Jacobi proof also establishes `jacobi_norm_all`, whose Gamma denominator is
regular even when the degree is zero. Weight and polynomial-product integrability
are explicit, so endpoint singularities remain covered by the original parameter
range. `ultrasphericalPolynomial_norm` includes degree zero. Finite Laguerre normalization and
scaled Beta integrability are reusable supporting lemmas.

The general Kummer Laplace identity is now proved as
`laplace_regularizedHGFun_of_norm_lt` for arbitrary complex `a, b, c, k, z` with
`Re b > 0`, `Re z > 0`, and `‖k‖ < Re z`, including singular denominator parameters.
It sums absolute integrated terms using a regularized Gauss majorant. The existing
self-transform now specializes this lemma. Tricomi's Laplace representation is
proved as `kummerU_laplace_shift_nat` for every `b = a + N + 1`, with nonnegative
integer `N`; its former `b = a + 1` helper is the degree-zero specialization.
These two extensions are supporting results, not additional closed admissions.

The source admission count decreased from 326 to 323. Thirteen supporting lemmas
were added, including two private normalization/summation helpers. The full project
build, direct checks of all three changed modules, `Main.lean`, and compiled axiom
audits verify the new proofs and both refactored special cases. They depend only
on Lean's standard axioms, with no dependency on an admitted theorem.

The two outstanding targets after that pass were:

- `laplace_regularizedHGFun`: extend the proved series-region transform to the full
  region `Re z > Re k`, `Re z > 0`. This includes cases with `|k/z| ≥ 1`. A Kummer
  growth bound on positive rays and holomorphic integral dependence would support
  continuation; a disk-only replacement would lose intended cases.
- `kummerU_laplace`: identify the absolutely convergent integral with the
  connection-formula definition of `U` for general complex `b`, including integer
  second parameters. The finite shifted family supplies checks and useful special
  cases, but agreement at discrete shifts alone does not prove general parameter
  continuation.

## Full half-plane Kummer transform (2026-10-08)

`laplace_regularizedHGFun` is now proved with its original hypotheses
`Re b > 0`, `Re z > Re k`, and `Re z > 0`. Its region includes transformed
arguments outside the unit disk, and arbitrary denominator parameters remain
covered. No statement or assumption was changed.

The new [Growth.lean](DLMF/Confluent/Growth.lean) starts with Euler's integral and
the all-parameter reciprocal-Gamma recurrence. Denominator lowering, followed by
integration of the Kummer derivative, proves a bound
`C * (1+t)^N * exp (max (0, Re k) * t)` for every positive ray and every complex
pair of parameters. Finite Gamma majorants then prove absolute convergence and
holomorphic dependence on `z` throughout the full half-plane. Analytic uniqueness
extends the earlier series-region transform, and an explicit argument calculation
keeps `k/z` on the Gauss cut plane.

For the remaining `kummerU_laplace` priority, the normalized integral is now
proved continuous in the second parameter. A fixed polynomial majorant controls
a neighborhood of every parameter. The proved lemma
`kummerU_laplace_of_eqOn_integerComplement` therefore reduces the general
representation to its connection-formula identification at noninteger second
parameters. That identification remains open; the reduction is a conditional
supporting result, not a proof of the admitted general representation.

The source admission count decreased from 323 to 322. Thirteen new supporting
lemmas and one private growth predicate were added. The full 3,989-job build,
direct checks of the three changed modules and `Main.lean`, and axiom audits
validate the completed transform and all eight new public supporting proofs.
They use only Lean's standard axioms. The compiled inventory contains 5,550
declarations and exactly 322 declarations dependent on `sorryAx`, matching the
322 explicit admissions without additional hidden admitted dependencies.

## Tricomi and Whittaker Laplace representations (2026-10-08)

`kummerU_laplace` and `whittakerW_laplace` are now proved with their original
hypotheses. Tricomi's formula covers `Re a > 0`, `Re z > 0`, and every complex
second parameter, including integers. Whittaker's formula retains
`Re κ < Re μ + 1/2` and `Re z > 0`. No statement or assumption was changed.

The new [Confluence.lean](DLMF/Confluent/Confluence.lean) proves Gauss-to-Kummer
confluence for a large real upper parameter with a fixed complex shift, including
totalized denominator parameters. In
[IntegralRepresentations.lean](DLMF/Confluent/IntegralRepresentations.lean), the
proved Gauss connection formula and Gamma-ratio asymptotic identify the limit
with Tricomi's defining connection formula. Euler's integral has the same limit:
a real Bernoulli inequality and TauCeti's second Beta integrability theorem give
a fixed integrable majorant for dominated convergence. Holomorphic uniqueness
extends the identity from a positive real ray to the full right half-plane;
the previously proved parameter continuity supplies integer second parameters.
The substitution `t = 1 + 2u` then proves the Whittaker W formula. The shifted
Tricomi special cases now directly specialize the general theorem.

The source admission count decreased from 322 to 320. Eleven supporting lemmas
were added, including eight private helpers. The full 3,990-job build, direct
checks of both changed modules and `Main.lean`, and transitive axiom audits
validate the new proofs and their upstream foundations. They depend only on
Lean's standard axioms. The compiled inventory contains 5,564 declarations and
exactly 320 declarations dependent on `sorryAx`, matching the explicit admissions
without additional hidden admitted dependencies.
This completes the outstanding integral priorities;
Tricomi Mellin and Laplace transforms are natural next uses of the new representation.

## Tricomi Mellin transform (2026-10-08)

`mellin_kummerU` is now proved with all three original hypotheses:
`Re (b - 1) < Re λ`, `0 < Re λ`, and `Re λ < Re a`. No statement or
assumption was changed. The new public lemma `mellin_kummerU_integrable`
also establishes absolute convergence throughout this strip.

The proof in [Integrals.lean](DLMF/Confluent/Integrals.lean) inserts the proved
Tricomi Laplace representation. A private helper proves absolute integrability
of the double kernel using a real Gamma moment and TauCeti's second Beta
integrability theorem, with positive parameters `Re (a - λ)` and
`Re (λ - b + 1)`. Mathlib's Fubini theorem then justifies exchanging integrals;
the project's proved complex Gamma and Beta formulas give the stated Gamma quotient.

The source admission count decreased from 320 to 319. Two supporting lemmas
were added, one private. The full 3,990-job build, direct checks of the changed
module and `Main.lean`, and the transitive axiom audit pass. Both new completed
proofs and their Gamma, Beta, and Tricomi foundations use only Lean's standard
axioms, without dependence on admitted results. The compiled inventory contains
5,568 declarations and exactly 319 declarations dependent on `sorryAx`, matching
the explicit admissions without additional hidden admitted dependencies.

## Gamma pass from Temme's Chapter 3 (2026-10-15)

Using the derivations and hints of N. M. Temme, *Special Functions* (Wiley, 1996),
Chapter 3, together with DLMF Chapter 5, 24 Gamma admissions were proved without
changing their hypotheses. The Gamma admission count decreased from 58 to 34, and
the source admission count from 319 to 295.

| File | Completed theorems | Proof ingredients |
| --- | --- | --- |
| `IntegralRepresentations` | `log_Gamma_binet_exp`, `log_Gamma_binet_arctan`, `log_Gamma_binet_log` | Integration of Binet's digamma formula, constant from Stirling along the integers; partial fractions of `coth` from Mathlib's `cot_series_rep'`; symmetric Laplace identities by Fubini |
| `IntegralRepresentations` | `digamma_coth`, `digamma_frullani`, `eulerMascheroni_integrals` | Termwise integration of the `coth` expansion; the substitution `u = eᵗ - 1`; explicit `ε`-truncations for Euler's constant |
| `IntegralRepresentations` | `Gamma_incomplete_sum`, `Gamma_truncated_exp` | Prym's decomposition via the recursion of `Γ` (no continuation needed); Cauchy–Saalschütz from Prym |
| `IntegralRepresentations` | `Gamma_cos`, `Gamma_sin`, `Gamma_cos_pow`, `Gamma_sin_pow` | Laplace representation of `t^{x-1}`, Fubini on `(0,R) × (0,∞)`, dominated convergence, and the Beta integral `∫ u^{b-1}/(1+u) = Γ(b)Γ(1-b)` |
| `IntegralRepresentations` | `iteratedDeriv_Gamma`, `integral_Gamma` | Differentiation under the integral with `|log t|ᵏ ≤ (t^{kε} + t^{-kε})/εᵏ`; fundamental theorem of calculus |
| `Products` | `Gamma_div_Gamma_add_mul_I_sq`, `Gamma_balanced_product` | Gauss's limit; multipliability from `exp Lₙ` with `Lₙ = O(1/n²)` |
| `Inequalities` | `Gamma_stirling_bounds`, `Gamma_ratio_bounds`, `Gamma_ratio_digamma_bounds`, `norm_Gamma_add_mul_I_ge` | Strict Binet bounds `0 < Φ(x) < 1/(12x)`; strict log-convexity; telescoping with logarithmic-mean inequalities; product comparison at `x = 1/2` |
| `Asymptotics`, `Polygamma` | `log_Gamma_stirling`, `digamma_stirling`, `trigamma_asymptotic`, `polygamma_asymptotic` | Bernoulli expansion of `β(t)/t` with remainder `2 Sₙ t^{2n}` (Temme (3.26)) integrated against `e^{-zt}` |

**Statement correction.** In `Gamma_incomplete_sum` (DLMF 5.9.4) the integral binder
extended over the following `+ ∑' k, …`, so the series, a constant in `t`, was
integrated over `(1, ∞)`. The integrand was then not integrable, Lean's integral
was zero, and the statement asserted `Γ(z) = 0`. The integral is now parenthesized;
the hypotheses are unchanged.

All 24 proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The remaining Gamma admissions are the Hankel-loop formula `recip_Gamma_binet`, the
complex Stirling statements of §5.11 (`Gamma_linear_argument`,
`norm_Gamma_imag_large`, `Gamma_ratio_expansion`, `Gamma_ratio_three`), four
inequalities (5.6.2, 5.6.3, 5.6.8, 5.6.9), Mellin–Barnes and multidimensional
integrals, the Barnes `G` theory, the `q`-Gamma limits, the zeta expansions of
`SeriesExpansions`, Gauss's digamma theorem `digamma_rat`, and three Beta integrals.

## Mathematical priorities

The most useful next steps are those that connect the existing proved theories
and discharge common analytic obligations.

- **Continue reviewing exceptional parameters.**
  Regularized Gamma and hypergeometric expressions should replace literal
  pole–zero products when the intended assertion includes a removable limit.
  Classical polynomial continuation likewise needs a deliberate definition.
- **Use Tricomi's Laplace representation.** Its Mellin transform is now proved;
  further Laplace transforms, positivity, and large-argument estimates remain.
  These require integrable majorants for exchanging integrals or passing to
  limits. The corresponding Whittaker \(W\) formulas can then reuse the defining
  transformation and the proved Laplace representation.
- **Connect classical polynomial families to the abstract orthogonality API.**
  The now-proved Jacobi norms and Rodrigues formulas, polynomial-valued
  realizations, and completeness on compact intervals would make the quadrature and root
  theory easier to apply. Several finite-sum and generating-function admissions
  are also accessible through the established coefficient methods.
- **Establish Gamma remainder and Mellin–Barnes tools.** Bounds for Gamma ratios,
  vertical-line decay, and justified contour or improper-integral operations
  would serve several subjects at once. The higher asymptotic assertions need
  quantified remainders, not just leading-order heuristics.
- **Finish the Bessel zero and addition theory.** The integer-order foundations of
  \(Y\) and \(K\) and the large-argument expansions are in place. Monotonicity of the
  first zero in the order needs a comparison argument or Watson's formula, Nicholson's
  integral needs a further integral representation, and Gegenbauer's addition theorem
  needs the Gegenbauer expansion of plane waves.
- **Treat the smaller subjects as substantive developments.** Favard and
  Verblunsky existence, general Selberg evaluation, spherical-harmonic dimension
  and addition theory, and the bilateral \(q\)-identities each require a coherent
  mathematical argument. Their small numbers of admissions do not indicate small
  amounts of missing theory.

For navigation, the subject import files and linked implementation files describe
the available objects, while the statements and their hypotheses determine the
precise scope of each theorem. The strongest reusable assets are the regularized
hypergeometric continuation machinery, the coefficient and analytic-uniqueness
methods for differential equations, the Gamma-weighted integration techniques,
and the measure-theoretic theory of orthogonal polynomials.

## Confluent pass from Temme's Chapter 7 (2026-10-15)

Following N. M. Temme, *Special Functions* (Wiley, 1996), §§7.1–7.3, Tricomi's expansion
was derived from Watson's lemma and six admissions in
[Asymptotics.lean](DLMF/Confluent/Asymptotics.lean) were proved without changing their
statements. The confluent admission count decreased from 115 to 109, and the source
admission count from 295 to 289.

| Theorem | DLMF | Proof route |
| --- | --- | --- |
| `kummerU_poincare`, `kummerU_poincare_remainder` | 13.7.3, 13.7.4 | Watson's lemma (complex exponent) on the Laplace integral 13.4.4 for `re a > 0`; downward induction in `a` with the contiguous relation 13.3.10 |
| `kummerU_poincare_finite` | 13.7.4 | Remainder of the binomial series of `(1+t)^{-r}` bounded by its first omitted term, by a derivative fencing argument |
| `regularizedHGFun_poincare_real` | 13.7.1 | Watson's lemma on the Euler integral 13.4.1 for `re b > re a > 0`; the regularized contiguous relations 13.3.2 and 13.3.4 lower `a` and `b` |
| `whittakerM_poincare_real`, `whittakerW_poincare` | 13.19.1, 13.19.3 | The Kummer and Tricomi expansions with 13.14.2–13.14.3 |

The hypothesis `ha : ∀ k, a ≠ -k` of `regularizedHGFun_poincare_real` is not needed
(the expansion holds for all `a`, `b`); it is kept and renamed `_ha`. The remaining
admissions in `Asymptotics.lean` are the complex-sector expansion 13.7.2 and the
large-parameter expansions of §13.8.

New admission-free modules cover the special cases of Temme §7.3:
[IncompleteGamma.lean](DLMF/Confluent/IncompleteGamma.lean) (DLMF 8.2.1–8.2.3, 8.4.5–8.4.6,
8.5.1, 8.8.2, 8.11.2, 7.12.1), [ExpIntegral.lean](DLMF/Confluent/ExpIntegral.lean)
(DLMF 6.2.1, 6.2.3–6.2.4, 6.2.9, 6.2.12–6.2.14, 6.6.2, 6.6.4–6.6.6, 8.19.1, 8.19.3, 8.19.12–8.19.13,
8.20.2), [ParabolicCylinder.lean](DLMF/Confluent/ParabolicCylinder.lean) (DLMF 12.2.2,
12.2.5–12.2.7, 12.4.1, 12.7.1, 12.7.12–12.7.14, 12.9.1),
[ErrorFunctions.lean](DLMF/Confluent/ErrorFunctions.lean) (Fresnel and Dawson integrals,
DLMF 7.2.5, 7.2.7–7.2.9, 7.5.8) and [Coulomb.lean](DLMF/Confluent/Coulomb.lean) (DLMF 33.2.1,
33.2.4, 33.2.5). All new theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Legendre and Chebyshev pass from Temme's Chapter 6 (2026-10-15)

Following Temme, *Special Functions*, §§6.8–6.9, the admitted Laplace integral
`legendre_laplace_integral` (DLMF 18.10.5) is now proved: the integrals
`∫₀^π (cos θ + i sin θ cos φ)ⁿ dφ` satisfy the Legendre recurrence, obtained by integrating the
exact derivative of `wⁿ⁺¹ sin φ`. The orthogonal-polynomial admission count decreased from 102
to 101, and the source admission count from 289 to 288.

New admission-free modules:

* [Legendre.lean](DLMF/OrthogonalPolynomials/Legendre.lean): `|Pₙ(x)| ≤ 1` (Temme (6.52)),
  Temme's bound `|Pₙ(cos θ)| ≤ √(π/(2n))/sin θ` (6.53), the mean-square error identity for
  truncated Legendre expansions (6.60)–(6.61) with optimality of the Legendre coefficients and
  Bessel's inequality (6.62), and the Laplace–Heine formula
  `√n Pₙ(cos θ) - √(2/(π sin θ)) cos((n + 1/2)θ - π/4) → 0` (§6.8.4, leading term).
* [ChebyshevExpansion.lean](DLMF/OrthogonalPolynomials/ChebyshevExpansion.lean): Chebyshev
  coefficients (6.66) and their weighted-integral form, convergence of Chebyshev series with
  absolutely summable coefficients (via Mathlib's Fourier series on `AddCircle`), the decay
  `|cₙ| ≤ 2Mρ⁻ⁿ` for functions analytic in a Bernstein ellipse (contour shift with Cauchy's
  theorem for rectangles), the uniform truncation error, Clenshaw's algorithm, and Temme's
  Example 6.3 (the expansion of `1/(x+a)`).

All new theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Not formalized:
the Dirichlet–Mehler formula (still admitted as `legendre_dirichlet_mehler`), Stieltjes' full
asymptotic expansion, and Bauer's expansion (6.64).

## Orthogonal-polynomial integrals and complex-sector asymptotics (2026-10-15)

Two further orthogonal-polynomial admissions were proved without changing their statements,
reducing that count from 101 to 99 and the source admission count from 288 to 286.

| Theorem | DLMF | Proof route |
| --- | --- | --- |
| `ultrasphericalPolynomial_laplace_integral` | 18.10.4 | The integrals `∫₀^π (x + √(x²-1) cos φ)ⁿ sin^{2λ-1} φ dφ` satisfy the Gegenbauer recurrence, by integrating the exact derivative of `wⁿ⁺¹ sin^{2λ} φ`; the normalization is `DLMF.Gamma.beta_sin_cos` |
| `legendre_exponential_generating_function` | 18.12.12 | Laplace's integral 18.10.5, Wallis' integrals, and `J₀(u) = π⁻¹ ∫₀^π e^{iu cos t} dt`; the declaration moved from `Series.lean` to `Legendre.lean` to avoid an import cycle |

New proved results include the Rodrigues formulas `ultrasphericalPolynomial_rodrigues` (18.5.5) and
`legendre_rodrigues` in [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean).

Watson's lemma now also holds for complex `z → ∞` in a sector `δ|z| ≤ re z`
(`DLMFMathlib.Analysis.Asymptotics.WatsonSector`). A ray-rotation lemma
(`DLMFMathlib.Analysis.Complex.RotateRay`, from Mathlib's Cauchy theorem for rectangles in
logarithmic coordinates) turns Tricomi's Laplace integral into an integral along the ray
`arg t = α`. Analytic continuation then gives Tricomi's expansion in every rotated sector
`δ|z| ≤ re(z e^{iα})`, `|α| < π/2` ([TricomiRotated.lean](DLMF/Confluent/TricomiRotated.lean)).
These sectors cover `|arg z| ≤ π - ε`. The admitted statement 13.7.2 in `Asymptotics.lean` is
phrased differently and remains admitted. Applications, all admission-free:

* [FresnelAsymptotics.lean](DLMF/Confluent/FresnelAsymptotics.lean): the auxiliary Fresnel
  functions `f, g` (DLMF 7.2.10–7.2.11), `g + i f = (1+i)/2 · e^{ζ²} erfc ζ` (7.5.10), and the
  expansion `g(x) + i f(x) ~ ∑ i(-i)^m (1/2)_m (2/π)^m / (π x^{2m+1})` (7.12.2–7.12.3).
* [CoulombAsymptotics.lean](DLMF/Confluent/CoulombAsymptotics.lean): the phase `θ_ℓ`, the
  functions `H^±_ℓ` (DLMF 33.2.8–33.2.10), and their asymptotic expansions (33.11.1).

`H^±_ℓ = G_ℓ ± i F_ℓ` (33.2.11) and the Coulomb Wronskian are proved in the
connection-formula pass below.

## Connection formula 13.2.41 and Wronskians (2026-10-16)

Six confluent admissions were proved, reducing that count from 109 to 103 and the source
admission count from 286 to 280. No statement was changed. Five Wronskian statements moved
unchanged from `BasicProperties.lean` to the new
[ConnectionWronskians.lean](DLMF/Confluent/ConnectionWronskians.lean), because they use the
derivative of `U` from `Recurrence.lean`. Unused hypotheses are kept with underscore names.

| Theorem | DLMF | Proof route |
| --- | --- | --- |
| `kummerM_eq_kummerU_connection` | 13.2.41 | For noninteger `b`: 13.2.42 for both `U` functions, Kummer's transformation 13.2.39, `(-z)^{1-b} = z^{1-b} e^{±πi(1-b)}`, and the totalized reflection formula `(Γ(s)Γ(1-s))⁻¹ = sin(πs)/π`, which holds for every `a`. Continuity in `b` of `𝐌` and `U` gives the regularized form `regularizedHGFun_eq_kummerU_connection` for every `b`. |
| `wronskian_kummerU_kummerUReflected` | 13.2.38 | Off the real axis, `𝐌 = c₁U + c₂F` near `z` with `F(w) = e^w U(b-a,b,-w)`, so `c₂ W{U,F} = -W{𝐌,U}`; continuity in `a` covers the poles of `Γ(a)` |
| `wronskian_regularizedHGFun_kummerUReflected` | 13.2.35 | `W{𝐌,F} = c₁ W{U,F}` |
| `wronskian_shifted_regularized_kummerUReflected` | 13.2.37 | 13.2.41 at `(a-b+1, 2-b)` with Kummer's transformation 13.2.40 for both `U` functions |
| `wronskian_kummerU_kummer_neg`, `wronskian_kummerU_kummer_pos` | 13.2.24, 13.2.25 | Nonvanishing of 13.2.38; `z` and `-z` in the slit plane force `z ∉ ℝ` |

Applications to Coulomb functions are in the new admission-free module
[CoulombIrregular.lean](DLMF/Confluent/CoulombIrregular.lean). `conj_kummerU` shows that `U`
commutes with complex conjugation on the slit plane, by continuity in `b` at integer `b`. Hence
`H^-_ℓ = conj H^+_ℓ`. Applied at `z = 2iρ`, 13.2.41 gives `F_ℓ = (H^+_ℓ - H^-_ℓ)/(2i)`. With
`G_ℓ := Re H^+_ℓ` (DLMF 33.2.11 defines `G_ℓ` this way), this proves `H^±_ℓ = G_ℓ ± iF_ℓ`. It also
proves the Wronskians `W{G_ℓ,F_ℓ} = W{H^±_ℓ,F_ℓ} = 1` (33.2.12), by reduction to `W{𝐌,U}`, and
the limits `H^+_ℓ - e^{iθ_ℓ} → 0`, `F_ℓ - sin θ_ℓ → 0`, `G_ℓ - cos θ_ℓ → 0` (33.10.1–33.10.2).
All are for `ρ > 0`. The phase `σ_ℓ` uses the principal argument; DLMF's continuous branch
differs by a multiple of `2π` and gives the same functions.

## Asymptotic consequences, Mellin–Barnes integrals and loop integrals (2026-10-16)

Fourteen admissions were proved, reducing the source admission count from 280 to 266
(Gamma 34 → 33, Gaussian hypergeometric 17 → 16, confluent 103 → 91). Statements that had to
follow results later in the import order were moved unchanged: 13.2.6, 13.2.23, 13.7.2 and
13.14.20–21 to [AsymptoticConsequences.lean](DLMF/Confluent/AsymptoticConsequences.lean),
13.14.27, 13.14.30 and 13.14.32 to [ConnectionWronskians.lean](DLMF/Confluent/ConnectionWronskians.lean),
and AAR Theorem 4.2.1 (`kummerM_eq_barnes_integral`) from `Basic.lean` to
[IntegralRepresentations.lean](DLMF/Confluent/IntegralRepresentations.lean). Unused hypotheses are
kept with underscore names.

| Theorem | DLMF | Proof route |
| --- | --- | --- |
| `tendsto_kummerU_mul_cpow_atTop`, `tendsto_regularizedHGFun_mul_exp_neg_atTop` | 13.2.6, 13.2.23 | Leading terms of the expansions 13.7.3, 13.7.1 |
| `tendsto_whittakerM_atTop`, `tendsto_whittakerW_atTop` | 13.14.20–21 | From 13.2.23 and 13.2.6 |
| `regularizedHGFun_poincare_sector` | 13.7.2 | 13.2.41; on `δ ≤ ph z ≤ π-δ` both `z` and `-z` lie in rotated sectors with angles `∓(π/2-δ/2)` |
| `whittakerM_eq_whittakerW_connection` | 13.14.32 | 13.2.41 with `(-z)^{1/2+μ} = z^{1/2+μ} e^{±πi(1/2+μ)}` |
| `wronskian_whittakerW_pair`, `wronskian_whittakerM_W_neg` | 13.14.30, 13.14.27 | The Tricomi Wronskians 13.2.38, 13.2.35 and the prefactor `e^{-z/2} z^{1/2+μ}` |
| `barnes_integral` | 15.6.6 | Mellin–Barnes integral for `(1+ut)^{-a}` inserted in Euler's integral, Fubini, Beta; continuation in `c` |
| `mellin_barnes_beta` | 5.13.1 | Mellin inversion of the Beta integral on `(0,∞)` |
| `regularized_barnes_integral` | 13.4.16 | Cahen–Mellin integral inserted in Kummer's integral, Fubini, Beta; continuation in `b` |
| `kummerU_barnes` | 13.4.17 | Mellin–Barnes integral for `(1+t)^{-(1+a-b)}` inserted in the Laplace integral 13.4.4 |
| `whittakerW_barnes` | 13.16.11 | 13.4.17 with the shift `s ↦ s+κ` |
| `kummerM_eq_barnes_integral` | AAR Thm 4.2.1 | 13.4.16 on the negative axis; identity theorem on `re z < 0` |

New infrastructure: [VerticalBounds.lean](DLMF/Gamma/VerticalBounds.lean) proves
`|Γ(x+iy)| ≤ C(1+|y|)^K e^{-π|y|/2}` and `|1/Γ(x+iy)| ≤ C(1+|y|)^K e^{π|y|/2}` (uniform in
bounded `x`) from DLMF 5.8.3 and 5.4.3–5.4.4. [MellinBarnes.lean](DLMF/Gamma/MellinBarnes.lean)
proves the Mellin–Barnes integral for `(1+u)^{-a}` and the Cahen–Mellin integral for `e^{-u}` by
Mathlib's Mellin inversion. It also proves that `∫ A(y)/Γ(c+σ+iy) dy` is entire in `c` and
`∫ B(y) w^{σ+iy} dy` is holomorphic on `re w > 0`.

New admission-free results for Temme's Chapter 5:
* [GeneralizedEquation.lean](DLMF/Hypergeometric/Basic/GeneralizedEquation.lean): the generalized hypergeometric
  differential equation `θ ∏(θ+bⱼ-1) w = z ∏(θ+aᵢ) w` (DLMF 16.8.3, Temme (5.30)) for Mathlib's
  regularized `ₚFq`, on the disc of convergence and for all parameters.
* [LoopIntegral.lean](DLMF/Hypergeometric/LoopIntegral.lean): the loop integral 15.6.2 over an
  explicit loop of radius `ρ` about `1`, for `re b > 0`, `c - b ∉ {1,2,…}` and `|z|(1+ρ) < 1`.
  Independence of `ρ` comes from Cauchy's theorem for a rectangle in `w = log(t-1)`. The limit
  `ρ → 0` gives Euler's integral for `re(c-b) > 0`, and continuation in `c` covers the remaining
  `c`.

## Bessel functions from Temme, Chapter 9 (2026-10-16)

Three admissions were proved, reducing the source admission count from 266 to 263 (confluent
91 → 89, Bessel 4 → 3): Kummer's Bessel-K relation 13.6.10 (`kummerU_besselK`), the
Whittaker form 13.18.9 (`whittakerW_besselK`), and infinitely many positive zeros of
\(J_\nu\) (`besselJ_infinite_zeros`). The last statement moved unchanged from `Theorems.lean`
to [Asymptotics.lean](DLMF/Bessel/Asymptotics.lean); its hypothesis `-1 < ν` is unused and is
kept with an underscore name.

New admission-free modules:
* [SecondKind.lean](DLMF/Bessel/SecondKind.lean): joint continuity of `₀F̃₁` in its parameter and
  of `J_ν(z)` in `(ν, z)`. At integer `n`, `Y_μ = dslope D n μ / dslope (sin(·π)) n μ` with
  `D_μ = J_μ cos μπ - J_{-μ}`, so the parameter limits defining `Y_n` and `K_n` exist and are
  jointly continuous. The recurrences, derivatives and differential equations of `Y` and `K`
  (10.2.1, 10.6.1–2, 10.25.1, 10.29.1–2), `I_{-n} = I_n` (10.27.1), the Hankel functions
  (10.4.3), and the Wronskians 10.5.1, 10.5.2, 10.5.5, 10.28.1 and 10.28.2 hold for all orders. The
  Wronskians come from the entire series `F(ν+1)F(-ν) - wF(ν+2)F(1-ν)`, which is constant by the
  contiguous relation.
* `MathlibBridge.lean` (removed 2026-10-16, when the project switched to Mathlib's
  `Complex.besselJ`): `besselJ = Complex.besselJ`, and Mathlib's parity (10.11.1), entireness at
  integer order and value at `0`.
* [BesselIntegral.lean](DLMF/Bessel/BesselIntegral.lean): the Jacobi–Anger expansion (10.12.1)
  and Bessel's integrals 10.9.1–10.9.2, by Fourier extraction from the generating function.
* [KIntegrals.lean](DLMF/Bessel/KIntegrals.lean): `K_ν(z) = √π (z/2)^ν/Γ(ν+½) ∫₁^∞ e^{-zu}(u²-1)^{ν-½} du`
  (10.32.8), from 13.6.10 and the Laplace integral of `U`.
* [Asymptotics.lean](DLMF/Bessel/Asymptotics.lean): Hankel's expansion of `K_ν` (10.40.2) in every
  sector `|arg z| ≤ π - ε`, from 13.6.10 and Tricomi's rotated-sector expansion. The connection
  `H^{(1)}_ν(z) = (2/(πi)) e^{-iνπ/2} K_ν(-iz)` (10.27.8) for `-π/2 < arg z < π`, and
  `J_ν = (πi)⁻¹(e^{-iνπ/2}K_ν(-iz) - e^{iνπ/2}K_ν(iz))` for `re z > 0`. These give Hankel's expansion
  of `H^{(1)}_ν` on the positive axis (10.17.5) and
  `J_ν(x) = √(2/(πx)) cos(x - νπ/2 - π/4) + O(x^{-3/2})` for every complex `ν` (10.7.8). For real
  `ν`, `J_ν` is real on `(0,∞)` and changes sign on each interval `[x_k, x_k+π]` with
  `x_k = νπ/2 + π/4 + 2kπ`, so it has infinitely many positive zeros for every real order. Rolle's
  theorem with `(z^{-ν}J_ν)' = -z^{-ν}J_{ν+1}` and `(z^{ν+1}J_{ν+1})' = z^{ν+1}J_ν` puts a zero of
  each of `J_ν` and `J_{ν+1}` between two positive zeros of the other (10.21.3).
* [Lommel.lean](DLMF/Bessel/Lommel.lean): Lommel's integral
  `∫₀¹ t J_ν(αt)J_ν(βt) dt = (βJ_ν(α)J_{ν-1}(β) - αJ_{ν-1}(α)J_ν(β))/(α²-β²)` for `re ν > -1`,
  `α ≠ β` positive (10.22.5). For `-1 < re ν ≤ 0` the two products in the primitive cancel to
  leading order at `t = 0`. The corollary is the orthogonality of `J_ν(jt)` over distinct positive
  zeros (10.22.37).

## Legendre, statistical and elliptic functions from Temme, Chapters 8, 11 and 12 (2026-10-16)

Three new admission-free areas were added; the source admission count is unchanged at 263. The
declaration counts in the inventory table for these rows are from 2026-10-16.

[Legendre](DLMF/Legendre.lean) (Temme Ch. 8, DLMF 14). Mathlib has no Legendre functions.
`legendreP ν z = 𝐅(-ν, ν+1; 1; (1-z)/2)` and
`legendreQ ν z = √π Γ(ν+1) (2z)^{-ν-1} 𝐅((ν+2)/2, (ν+1)/2; ν+3/2; 1/z²)` use the
continuation `regularizedGaussHypergeometric` of `₂F₁` to the cut plane, so they are analytic off `(-∞,-1]` and
`(-∞,1]` for every complex `ν`. `ferrersP ν μ x` is the Ferrers function on `(-1,1)` (14.3.1).
Proved:
* Legendre's equation for `P_ν` and `Q_ν`, and the associated equation for `𝖯^μ_ν` (14.2.1–2).
  These come from the hypergeometric equation on the cut plane, which is the hypothesis-free
  diagonal contiguous relation times `ab`.
* `P_ν(1) = 1`, `P_{-ν-1} = P_ν` (14.9.5), `P_n = legendrePolynomialP n`, `P_ν(0)` (14.5.1, by Gauss's second
  summation theorem).
* The recurrence 14.10.3 and `(1-z²)P_ν' = ν(P_{ν-1} - zP_ν)`, as combinations of contiguous
  relations.
* `Q₀(z) = ½ log((z+1)/(z-1))`, from 15.4.2 near `z = 2` and the identity principle.
* `𝖯^m_ν = (-1)ᵐ(1-x²)^{m/2} P_ν⁽ᵐ⁾` (14.6.1), via 15.2.3_5 lifted to the cut plane.
* `P_ν(z) = z^ν 𝐅(-ν/2, (1-ν)/2; 1; 1-1/z²)` on `Re z > 0` (quadratic transformation 15.8.18 and
  Pfaff), and Laplace's first integral `P_ν(x) = π⁻¹∫₀^π (x + √(x²-1) cos φ)^ν dφ` for `x ≥ 1`,
  by termwise integration of the binomial series.
Later the same day:
* The recurrence `(ν+1)Q_{ν+1} - (2ν+1)zQ_ν + νQ_{ν-1} = 0` for `ν ≠ 0`, from a three-term identity
  for `𝐅(a,b;a+b;u)` proved from the series, and `Q₁ = zQ₀ - 1`.
* `Q_n = P_nQ₀ - R_n` with polynomials `R_n` (Temme (8.25)).
* The Wronskian `𝒲{P_n,Q_n} = 1/(1-z²)`: `(1-z²)𝒲` is constant by Legendre's equation and tends
  to `P_n(1)² = 1`.
* Neumann's integral `Q_n(z) = ½∫₋₁¹ P_n(t)/(z-t) dt` (Temme (8.33)).

Not done: `𝒲{P_ν,Q_ν}` for non-integer `ν` (it needs the connection formula at infinity, Temme
(8.15)), Heine's integral for `Q_ν`, and the Ferrers function of the second kind.

[Statistical](DLMF/Statistical.lean) (Temme Ch. 11, DLMF 8). TauCeti already has the real `erf`,
the real regularized incomplete Gamma and Beta functions and closed-form CDFs; this area adds:
* Complex `P(a,z)`, `Q(a,z)` with `P + Q = 1` (8.2.5), the recurrences 8.8.1 and 8.8.5–6, the
  Poisson sums 8.4.10–11, the series 8.7.1, the derivative 8.8.13 and bridges to TauCeti.
* `B_x(a,b)` and `I_x(a,b)` for complex parameters with positive real part: symmetry 8.17.4, the
  recurrences 8.17.20–21, `I_x(a,1) = x^a`, the binomial sum 8.17.5 and the bridge to TauCeti.
* Temme's noncentral chi-squared functions `P_μ(x,y)`, `Q_μ(x,y)` as Poisson mixtures. Proved are
  `P_μ + Q_μ = 1`, the Bessel recurrences (11.64)–(11.65), and the integral representation (11.63)
  with `I_{μ-1}(2√(xt))`.
Later the same day:
* The hypergeometric form 8.17.7.
* Tricomi's `γ*(a,z)` (8.2.6–7, 8.7.1, 8.4.12).
* The continued fraction 8.9.2 for `Γ(a,x)`, for real `a < 1` and `x > 0`. It comes from a general
  convergence theorem for continued fractions with positive elements and a positive backward solution
  (`posContFract_tendsto`, Pincherle and Seidel–Stern), with the backward solution given by tail
  integrals of `t^m (1+t)^σ e^{-xt}`.
Not done: 8.9.2 for complex `a`, and Temme's uniform asymptotic expansions. `posContFract_tendsto`
could serve the admitted continued fractions in Confluent and Hypergeometric once positive backward
solutions are supplied.

[Elliptic](DLMF/Elliptic.lean) (Temme Ch. 12, DLMF 19, 20, 22), for a real parameter `m = k² < 1`:
* `K(m)`, `E(m)`, their derivatives (19.4.1–2), Legendre's relation (19.7.1), the hypergeometric
  forms (19.5.1–2) and agreement with the existing `compEllIntKkSeries`.
* Gauss's theorem `K(m) = π/(2M(1, √(1-m)))` via the invariance of `∫₀^∞((t²+a²)(t²+b²))^{-1/2}`
  under the AGM step (Temme Thm 12.1). It uses Mathlib's `NNReal.agm`, with the descending and
  ascending Landen transformations of `K`.
* `F(φ|m)`, `E(φ|m)` with quasi-periodicity. The amplitude is the inverse of `F` (an order
  isomorphism of `ℝ`). For `sn`, `cn`, `dn`: 22.6.1, the derivatives 22.13.1–3, half-period and
  period relations, parity and the `m = 0` limit.
* `θ₁, …, θ₄` in DLMF normalization from Mathlib's `jacobiTheta₂`, with series forms 20.2.3–4,
  periodicity, parity and `θ₃(0|-1/τ) = (-iτ)^{1/2} θ₃(0|τ)`.
Later the same day:
* `Π(φ, n, m)` for `n, m < 1` (19.2.7): the derivative, oddness and quasi-periodicity, and the
  closed form at `m = 0` with `Π(n, 0) = π/(2√(1-n))`.
* The descending and ascending Landen transformations of `E` (Temme (12.13)–(12.14)), and `dK/dk`,
  `dE/dk` (19.4.1–2).
* Jacobi's `K = (π/2) θ₃(q)²` with `k' = θ₄²/θ₃²` (20.9.2). It follows from the doubling identities
  `θ₃² + θ₄² = 2θ₃(q²)²` and `θ₃θ₄ = θ₄(q²)²`, so that `M(θ₃², θ₄²) = 1`.
Not done: `∂F/∂m`, complex modulus, and `sn` through theta quotients.

## Separation of the wave equation, Temme Chapter 10, and follow-ups (2026-10-16)

No admission changed (263). New admission-free module
[WaveEquation/Helmholtz.lean](DLMF/WaveEquation/Helmholtz.lean). The separated solutions with
integer azimuthal order are written in Cartesian form, `(x+iy)ⁿ ₀F̃₁(n + d/2; -k²r²/4)`. These are
entire, so the Helmholtz equation `Δu + k²u = 0` holds at every point, with `Δ` written through
iterated one-variable derivatives (`laplacian2`, `laplacian3`).
* Cylinder waves solve it on `ℝ²`, and with the axial factor `e^{iβz}` the equation
  `Δu + (κ²+β²)u = 0` holds on `ℝ³`. In polar coordinates they are `(2/k)ⁿ J_n(kr) e^{inφ}`.
* Spherical waves solve it on `ℝ³`. In spherical coordinates they are
  `(r sin θ)ⁿ e^{inφ} (kr/2)^{-(n+1/2)} J_{n+1/2}(kr)`.
* The heat modes `J₀(jr) e^{-j²t}` of the cooled cylinder (Temme §10.3.1) solve
  `u_rr + u_r/r = u_t`, and vanish at `r = 1` when `J₀(j) = 0`.
Every computation reduces to the contiguous relation `₀F̃₁(c) = c ₀F̃₁(c+1) + w ₀F̃₁(c+2)`. The
general coordinate formulas of Temme §10.1 and the Mathieu, Weber and Lamé separations are not
formalized.

Follow-ups:
* [Lommel.lean](DLMF/Bessel/Lommel.lean) now has the Fourier–Bessel normalization
  `∫₀¹ t J_ν(jt)² dt = J_{ν+1}(j)²/2` for `re ν > -1` (10.22.37, `ℓ = m`). The proof uses a primitive
  whose `ν²` terms cancel, so that it vanishes at `0⁺`. With the existing orthogonality this gives
  the coefficient formula for finite Fourier–Bessel sums, which supplies the coefficients in Temme's
  heat-conduction series.
* [IncompleteBeta.lean](DLMF/Statistical/IncompleteBeta.lean) now has the hypergeometric form 8.17.7.

## Duverney, *An Introduction to Hypergeometric Functions* (2026-10-16)

A coverage review of Duverney (Birkhäuser 2024) against Mathlib, TauCeti and this project found
Chapters 1, 4, 6, 7 and 9 almost fully covered. The new material lay in Chapter 8
(polylogarithms, constants, BBP formulas), Chapter 10 (q-series), §§2.2–2.5, and the general
`ₚF_q` theory of Chapter 3. Tiers 1–2 of the resulting priority list were implemented without new
admissions; the admission count stays at 262.

* [Polylog](DLMF/Polylog.lean) (new):
  * `Li_n` as a power series on the closed disc: its derivative, the values at `±1`, duplication,
    and the link to Mathlib's `expZeta` on the circle.
  * The real `Li₂` and `Li₃` as integrals: Euler reflection and `Li₂(½)` (25.12.6); Landen and
    inversion for `Li₂`; the golden-ratio values; Landen's identity for `Li₃`; and
    `Li₃(½) = (7/8)ζ(3) - (π²/12)ln 2 + (ln 2)³/6`.
* [Constants](DLMF/Constants.lean) (new):
  * The original BBP formula for `π`, and BBP-type formulas for `ln 2`, `ln 3`, `ln 5`.
  * Gauss's Machin formula.
  * `Σ(-1)^{k+1}/k = ln 2`, which is absent from Mathlib.
  * Dirichlet `η` and `λ`, with `η(1) = ln 2` and `ζ(s) → 1`.
  * Catalan's constant, with `ψ'(¼) = π² + 8G` and `ψ'(¾) = π² - 8G`.
* [QSeries](DLMF/QSeries.lean):
  * Gaussian binomials and Cauchy's finite `q`-binomial theorem.
  * The `q`-Gauss and `q`-Chu–Vandermonde sums.
  * Heine's second and third transformations.
  * Euler's two `q`-exponential identities.
  * The `q`-derivative and both halves of the `q`-fundamental theorem for the Jackson integral.
* [Hypergeometric](DLMF/Hypergeometric.lean):
  * Pfaff–Saalschütz (16.4.3).
  * The `ₚF_q` derivative (16.3.1) and uniqueness of power-series solutions of its equation.
  * Clausen's formula (16.12.2), with `arcsin²` and `Σ1/(n²C(2n,n)) = π²/18`.
  * The general Euler–Pochhammer integral (16.5.2).
  * `Si = x·₁F₂`, and Duverney Ex. 4.10.
* [Gamma](DLMF/Gamma.lean) and ToMathlib:
  * Rational series `Σ P(n)/Q(n)` via `ψ`, and their alternating versions.
  * `ψ⁽ⁿ⁾(a) = (-1)^{n+1}n! ζ(n+1,a)` (25.11.12), with `ζ(n+1,½)` and the Hurwitz Laplace integral.
  * The `tan`, `csc`, `sec` partial fractions, and the Bernoulli Taylor series of `x cot x`,
    `tan x`, `x/sin x` and `z/(e^z-1)`.
  * Euler numbers: the Bernoulli relation, `β(2k+1)`, and the `sech` and `sec` generating
    functions on `|z| < 1/2`.
* [Elliptic](DLMF/Elliptic.lean):
  * The addition formulas for `sn`, `cn`, `dn`, and their first- and second-order equations.
  * Shifts by `K` and the values at `K/2`, and the pendulum.
  * `arcsn` and the algebraic integral form, with `K(½) = Γ(¼)²/(4√π)` and `E(½)`.
  * The lemniscate integral and the ellipse perimeter as a `₂F₁`.
* [Bessel](DLMF/Bessel/WeberSeries.lean):
  * `Y_{-n} = (-1)ⁿY_n`, and `Y_n` via `∂_ν J_ν`.
  * The series for `Y_n` and `Y₀` (10.8.1–2) and the product `J_μJ_ν` (10.8.3).
  * The cosine and sine Jacobi–Anger series.
  * Every solution of Bessel's equation is `A J_ν + B Y_ν`.

Not done:
* q-Pfaff–Saalschütz, the `q`-Leibniz rule, and Jackson's `₂φ₁ → ₂φ₂`.
* `∫₀^{π/4} t cot t`, which needs the Clausen function.
* General confluence for `ₚF_q` (`dixon_sum` was proved later via Carlson's theorem).
* `digamma_rat` and the asymptotics of the Bernoulli numbers.
* The limits of `sn` as `m → 0` and `m → 1`.
* The integral representations of `Y`.
* Duverney Tier 3: analytic ODE solutions, stationary phase, Airy and Struve, Lerch.

## Admission pass after the Temme and Duverney work (2026-10-16)

A review of all 262 admissions against the new material found about 40 that could now be proved.
Twenty-eight were proved, reducing the source admission count from 262 to 234.

* [Confluent](DLMF/Confluent.lean), 20:
  * The addition theorems 13.13.2 and 13.13.6 for every `x` in `slitPlane`, from the Taylor
    expansion of `(w/x)^{b-1}[e^{-w}]M(a,b,w)`, and the Whittaker additions 13.26.1, 13.26.2,
    13.26.4, 13.26.5, 13.26.7, 13.26.8, 13.26.10, 13.26.11.
  * `∫₀^∞ e^{-t} t^{a-1} ₀F̃₁(;c;wt) dt = Γ(a) 𝐌(a,c,w)`, giving 13.4.3, 13.16.3, 13.16.4.
  * The Mellin transform of `W` (13.23.5) and the Laplace transform of `M` (13.23.1).
  * `U` near `0` for `1 < re b < 2` and `0 < re b < 1` (13.2.18, 13.2.20).
  * No positive zeros of `U` for `a ≥ 0` (13.9.13), exactly one positive zero of `M` for `a > 0`,
    `-1 < b < 0` (13.9.3), and `M(a,b,z)` for large `b` (13.8.1).
* [Gamma](DLMF/Gamma.lean), 6:
  * Barnes' first lemma (5.13.3) and `Σ ψ'(k+2)/(k+1) = ζ(3)` (5.16.2).
  * The Glaisher–Kinkelin constant in terms of `ζ'(-1)`, and `Γ(az+b)` for large `z` (5.11.7).
  * The Dirichlet simplex integrals 5.14.1–2, from the multivariate Beta integral of lean-codes
    (see CREDITS).
* [QSeries](DLMF/QSeries.lean), 2: the Jacobi triple product (10.4.1), from the finite Rothe
  identity and Tannery's theorem, and `θ(τ) = ∏(1-q^{2n})(1+q^{2n-1})²`.

Statement repair: `kummerU_negZeros_none` (13.9.15) was false when `a` is a nonpositive integer
(`a = b = -1` gives `U = x + 1`, which vanishes at `x = -1`). It now assumes `a ∉ -ℕ` and stays
admitted.

## Namespace pass (2026-10-16)

Every project declaration then lived under `AAR` (renamed `DLMF` on 2026-10-21; the names below
are given in the current form). The files that were in the root namespace moved into
their area's namespace:
* `DLMF.QSeries` (`QSeries/Pochhammer`, `QSeries/Identities`), `DLMF.Bailey`, `DLMF.Partitions`.
* `DLMF.Selberg`, `DLMF.SphericalHarmonics`.
* `DLMF.OrthogonalPolynomials` (`Classical`, `Topics`, `General`, including `IsOrthogonalPolynomials`).
* `DLMF.Hypergeometric` (`Basic`, `Contiguous`, `DiffEq`, `EulerIntegral`, `Series`,
  `Transformations`, and `gauss_quadratic`, `kummer_quadratic`).
* `DLMF.Confluent` (`Basic`, and the Whittaker definitions), `DLMF.Bessel` (nine files).

Two name collisions surfaced and were resolved by renaming: `ultrasphericalPolynomial_param_one_eq` (the
`λ = 1` case in `Classical`) and `cpow_mul_cpow_of_re_pos` (in `Elementary`). The only remaining
declarations outside `AAR` deliberately extend Mathlib namespaces (`Real.*`, `Complex.*` in the
Gamma area, `HasFPowerSeriesOnBall.*`, `HasSum.*`, `MeasureTheory.*`, and
`DLMF.Hypergeometric.tendsto_ordinaryHypergeometric_nhdsWithin_one`); these are candidates for `ToMathlib`.

## Bessel `J` from Mathlib (2026-10-16)

The project's own `besselJ` was the same function as Mathlib's `Complex.besselJ` on all of `ℂ × ℂ`
(same regularized `₀F₁`, same principal branch, same values at `0` and at negative integer
orders), so it was removed and `Complex.besselJ` is used directly. `besselJ_eq_regularized`
(DLMF 10.2.2) gives the series form `(z/2)^ν ₀F̃₁(;ν+1;-z²/4)` used by the proofs that unfolded
the old definition. `MathlibBridge.lean` and the local `analyticAt_besselJ` were removed as
duplicates of Mathlib; `besselJ_neg_int` is now Mathlib's lemma, restated to keep its DLMF tag.

## Orthogonal-polynomial admissions (2026-10-16)

Six admissions were proved, reducing the source admission count from 234 to 228.
* The Mellin transforms of Jacobi, Legendre (even and odd) and Gegenbauer polynomials
  (18.17.36–39), by termwise Beta integrals and the Pfaff–Saalschütz sum; the Gegenbauer case
  reduces to Jacobi via `s = 1 - 2x²` and Legendre duplication.
* The Gegenbauer–Bessel generating function (18.12.6), from Laplace's and Poisson's integrals. The
  statement moved unchanged from `Series.lean` to `Legendre.lean`, beside the Legendre case,
  because its ingredients are downstream of `Series.lean`.
* The Morse oscillator equation for `morsePolynomialFunction` (18.34.7), from the Bessel-polynomial
  differential equation.

The six Fourier and Laplace transforms 18.17.16, 18.17.16_5, 18.17.17–19 and 18.17.33 were then
proved, reducing the count from 228 to 222. No integration by parts was needed: the Jacobi
moments follow from the Mellin transform 18.17.36, termwise integration of the exponential gives
`zⁿ M(β+n+1, α+β+2n+2, -2z)`, Kummer's transformation gives the Fourier form, and the
Gegenbauer, cosine, sine and Legendre cases follow through `besselJ_eq_kummerM`, Legendre
duplication and parity.

## q-Pfaff–Saalschütz and the Bailey chain (2026-10-16)

The new module [QSeries/Saalschutz.lean](DLMF/QSeries/Saalschutz.lean) proves the q-Pfaff–Saalschütz
sum as a finite identity valid for every `q` (`sum_qBinom_saalschutz`, by induction with an
explicit telescoping certificate), with the quotient form `sum_saalschutz_div`. From it,
[Bailey.lean](DLMF/Bailey.lean) is now admission-free, reducing the count from 222 to 218:
* Bailey's lemma, by interchanging the finite double sum.
* Watson's `₈φ₇ → ₄φ₃` transformation, from the unit Bailey pair and two Bailey steps, with the
  degenerate values `aq^j = 1` covered by continuity in `a`.
* Both Rogers–Ramanujan identities, from the limiting Bailey relation (`ρ₁, ρ₂ → ∞`), Tannery's
  theorem, and the Jacobi triple product at base `q⁵`.

The three copies of `(a;q)_{m+k} = (a;q)_m (aq^m;q)_k` were merged into
`DLMF.QSeries.qPochhammer_add` in `QSeries/Pochhammer.lean`.

## Dixon and Dougall via Carlson's theorem (2026-10-16)

Carlson's theorem was copied unchanged from lean-codes to
[ToMathlib/Analysis/Complex/Carlson.lean](../lean-codes/ToMathlib/Analysis/Complex/Carlson.lean).
With it, `dixon_sum` and `dougall_bilateral` (15.4.E25) in
[DLMF/Hypergeometric/Identities.lean](DLMF/Hypergeometric/Identities.lean) are proved
(218 → 216 admissions). Term-by-term bounds give only type π on vertical lines, so both
proofs use periodicity:

* Dougall: the sum `L(d)` satisfies `(d−a)(d−b)L(d+1) = (c+d−a−b−1)L(d)`. After
  normalization by Γ factors it is 1-periodic, of type π/2 on a strip, and correct at
  integer `d` by Gauss's sum. Carlson and the identity theorem give the result.
* Dixon: a WZ certificate gives a first-order recurrence in `c`. The normalized series
  is 1-periodic and correct at `c = −j` (the terminating case). Carlson and the
  recurrence give the result.

The helpers (`CarlsonTheorem`, `DougallSeries`, `DixonWZ`, about 1600 lines) include a periodic
form of Carlson's theorem and Γ-ratio and reciprocal-Γ bounds on strips. These are
ToMathlib candidates. `whipple_7F6` remains admitted.

## Gamma and digamma admissions (2026-10-17)

Twelve Gamma admissions were proved (216 → 204 project-wide; 27 → 15 in `DLMF/Gamma`).

* [BarnesG.lean](DLMF/Gamma/BarnesG.lean): the functional equation 5.17.1, integer values
  5.17.2, and the integral formula 5.17.4. The product converges for all `z`; the leftover
  factor of the shift identity is identified via `GammaSeq` and Stirling. 5.17.5 remains.
* [BetaFunction.lean](DLMF/Gamma/BetaFunction.lean): 5.12.5 and 5.12.6, by the binomial
  series of `(1 + r e^{2ix})^{a-1}`, termwise integration, `r → 1⁻`, and a Beta integral;
  the range `|b| ≤ a - 1` by an integration-by-parts recurrence. 5.12.8 remains.
* [SeriesExpansions.lean](DLMF/Gamma/SeriesExpansions.lean): 5.7.2 by coefficient comparison
  in `(1/Γ)' = -ψ/Γ`, and 5.7.3 by `exp R = Γ(1+·)` with `|Im R| < π`. The file is
  admission-free.
* [SpecialValues.lean](DLMF/Gamma/SpecialValues.lean): Gauss's digamma theorem 5.4.19, by a
  roots-of-unity filter on the digamma series, the Dirichlet test, and Abel's theorem.
* [QGamma.lean](DLMF/Gamma/QGamma.lean): `Γ_q(x) → Γ(x)` (5.18.10), by a concavity sandwich
  against `GammaSeq`. The monotonicity statements 5.18.8–9 remain.
* New [ComplexBinet.lean](DLMF/Gamma/ComplexBinet.lean): Binet's function in Stieltjes form,
  holomorphic on the slit plane, with `Γ = exp((z-½)log z - z + ½ log 2π + μ)` and
  `|μ(z)| ≤ 1/(6(|z| + Re z))`. This gives 5.6.9 and 5.11.9; with Watson's lemma it gives
  the shifted Stirling expansion (5.11.8 for complex shifts) and the ratio expansion 5.11.13.

Unused hypotheses (statements kept): `habs` in 5.6.9, `x`/`hx` in 5.11.13 and 5.11.19, and
`n` in 5.17.5.

Still admitted (15): the inequalities 5.6.2, 5.6.3, 5.6.8; `recip_Gamma_binet` (Hankel loop);
5.11.19; 5.12.8; Mellin–Barnes 5.13.2, 5.13.4, 5.13.5; the Selberg-type 5.14.5–7 (the
first two follow from the still-admitted Selberg integral); 5.17.5; 5.18.8–9.

## Remaining Gamma admissions, second round (2026-10-17)

Unused hypotheses were dropped from 5.6.9 (`habs`), 5.11.13 and 5.11.19 (`x`, `hx`) and
5.17.5 (`x`, `hx`, `n`; now stated in `t` directly). Twelve further admissions were proved
(204 → 192 project-wide; `DLMF/Gamma` 15 → 5; `DLMF/Selberg/Basic.lean` is admission-free).

* Inequalities 5.6.3 (then 5.6.2 by QM ≥ AM): Taylor lower bounds for `log Γ(1±t)` from
  trigamma monotonicity, `ζ(3) ≤ 4/3` and `1/2 < γ < 3/5`, closed by a polynomial
  inequality; `x ≥ 2` is trivial.
* `recip_Gamma_binet` (5.9.2_5) without contours: on the steepest-descent path an
  integration-by-parts recursion and a scaling identity give `W(a) = a W(a+1)`; the
  periodic `W·Γ` is fixed as `π` by Laplace's method and Stirling.
* 5.11.19: a Beta-integral form of the remainder with a binomial-remainder bound for
  `Re(c-a) > 0`, then an exact shift identity in `a`.
* 5.13.2: the Mellin–Barnes Beta integral, continued in `v` to `e^{i(π/2-b)}`. 5.13.4
  (Ramanujan): Fourier/Parseval with the continued 5.12.5 kernel for real parameters, then
  continuation in each parameter with locally uniform tail majorants.
* 5.17.5: `log A` from an Euler–Maclaurin continuation of `ζ` to `Re s > -2`, plus a
  Binet bound and an affine-function argument for real `t`.
* 5.18.8–9: strict concavity of `log(1-p^t) - log(1-q^t)` (sinh monotonicity) applied to
  the product truncations.
* Selberg integral and Aomoto's integral (Selberg/Basic.lean): Aomoto's recurrence,
  Carlson in `a`, a dimension recursion fixing the constant, and continuation in `c`.
  5.14.5 is its `b → ∞` limit by dominated convergence.

Remaining (5): 5.6.8 (the fractional complex case needs Ismail–Lorch–Muldoon complete
monotonicity); 5.12.8, false as stated, since `betaIntegral a b = 0` for `Re a ≤ 0`
(counterexample `a = -1/2, b = 2, w = z = 1`: left side `-0.3536`, Lean right side `0`);
5.13.5 (needs Bailey's very-well-poised Barnes integrals); 5.14.6 (done for `Re c > 0` in
scratch, the strip `-1/n < Re c ≤ 0` needs an integrability lemma); 5.14.7 (Dyson).

## 5.12.8 and the Selberg files (2026-10-17)

5.12.8 (`beta_vertical`) was false as stated: Mathlib's `betaIntegral a b` is the literal
integral, which is `0` for `Re a ≤ 0`. With the user's approval its right side now reads
`(w+z)^{1-a-b} Γ(a+b)/((a+b-1)Γ(a)Γ(b))`. It is proved by Fourier inversion and Fubini for
`Re a > 0, Re b > 1`, the identity theorem in `b`, and the symmetry `t ↦ -t`.

Five more admissions were proved (192 → 187); `DLMF/Gamma` now has 2 (5.6.8, 5.13.5).

* 5.14.6 (Mehta): the limit of Selberg with `a = b = N+1`; integrability in the strip
  `-1/n < Re c ≤ 0` by Fatou.
* 5.14.7 (Dyson): Good's proof of the constant-term identity for integer `b`, Carlson's
  theorem, and continuation with integrability from Landau's theorem.
* 8.5.3 (`jacobiPolyP_discriminant`): Schur's resultant method from the three-term
  recurrence, without the Selberg integral. `jacobi_discriminant` in
  `OrthogonalPolynomials/BoundsZeros.lean` is the same result up to the factor
  `k_n^{2n-2}`; it could be derived from the `JacobiDisc` section, which needs only
  `OrthogonalPolynomials.Differential`.
* 8.9.1(a) (`nearly_poised_3F2`): AAR's proof from Aomoto's integral with `n = 2`.

Still admitted in `DLMF/Selberg/Applications.lean`: Siegel's inequality 8.6.2 (needs the
constrained maximum of the discriminant and the Laguerre discriminant), Hasse–Davenport
8.10.4 (not in Mathlib), and the finite-field Selberg integral 8.11.2.

## Classical discriminants (2026-10-17)

The Schur resultant section for the Jacobi zeros moved from `Selberg/Applications.lean` to
the new [JacobiDiscriminant.lean](DLMF/OrthogonalPolynomials/JacobiDiscriminant.lean)
(general lemma `jacobiPolynomialP_prod_sq_sub`); AAR 8.5.3 is now a one-line corollary. In
[BoundsZeros.lean](DLMF/OrthogonalPolynomials/BoundsZeros.lean) the discriminants 18.16.19
(Jacobi), 18.16.20 (Laguerre) and 18.16.21 (Hermite) are proved, the latter two by the same
Schur method on their recurrences (187 → 184). This also removes the duplicate admission
noted in the 2026-10-16 assessment.

## Beals–Wong cheap group: ODE tools, classical instances, Bessel and parabolic cylinder (2026-10-17)

A gap review of Beals and Wong, *Special Functions and Orthogonal Polynomials* (2015), was
followed by its cheapest high-leverage items. Admissions went from 184 to 169.

* New [ToMathlib/Analysis/ODE](DLMFMathlib/Analysis/ODE): Sturm separation and comparison and the
  at-most-one-zero theorem for `(p y')' + q y = 0` (`SturmComparison.lean`), and the
  Sonine–Pólya theorem with Sonine's function `y² + (k y')²/(k φ)` (`SoninePolya.lean`).
* [ClassicalInstances.lean](DLMF/OrthogonalPolynomials/ClassicalInstances.lean): Jacobi,
  Laguerre, Hermite, Gegenbauer, Legendre and Chebyshev `T` are instances of
  `IsOrthogonalPolynomials`; zeros lie inside the support (general theorem); Gauss quadrature,
  Christoffel–Darboux, and completeness under a finite exponential moment (TauCeti). The
  admitted `jacobiPolynomialP_complete` (18.18.i) moved here from `Classical.lean` with its statement
  unchanged and is proved. `zeros_interlace` (GeneralIdentities) is proved.
* [BoundsZeros.lean](DLMF/OrthogonalPolynomials/BoundsZeros.lean): the zero theorems for Jacobi,
  Laguerre and Hermite (including `|x| < √(2n+1)`), the Jacobi endpoint bounds 18.14.1–2
  (Sonine–Pólya), the Gegenbauer bounds 18.14.5–6, and the Laguerre zero bounds 18.16.12–13
  (Laguerre's inequality) are proved; 11 admissions remain (Bernstein-type and Turán
  inequalities, positive sums, Darboux).
* [Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean): orthogonality of Charlier, Meixner,
  Krawtchouk and Hahn (summation by parts for the difference operator), the Meixner,
  Krawtchouk and Hahn recurrences, the Hahn weight sum and the explicit Meixner sum; the
  Charlier–Laguerre identity is in `Wilson.lean`. Continuous Hahn, Meixner–Pollaczek, Wilson
  and continuous dual Hahn orthogonality remain admitted.
* New [Bessel/Elementary.lean](DLMF/Bessel/Elementary.lean): half-integer `Y` and `H`,
  `H_{-ν}`, Hankel recurrences, 10.6.6, `|J_n| ≤ 1`, Neumann's addition, the `I_n` generating
  function and cosine series, positivity of `I` and `K`, Poisson's integral for `I`, the leading
  behaviour of `H¹` and `Y`. New [Bessel/SturmZeros.lean](DLMF/Bessel/SturmZeros.lean):
  `I_ν(x) ~ eˣ/√(2πx)`, reality of the zeros of `J_ν` (`ν > -1`), zero spacing relative to `π`,
  infinitely many zeros of real cylinder functions, and interlacing of the zeros of `J_ν`,
  `J_{ν+1}`.
* [ParabolicCylinder.lean](DLMF/Confluent/ParabolicCylinder.lean): `D_n = e^{-z²/4} He_n`
  (12.7.2), recurrences 12.8.1–8, the integral 12.5.1, the second solution `V` with 12.2.8–10,
  12.2.13–17, 12.2.20, and the Wronskians 12.2.11–12 (sign checked against the DLMF site).

## Airy functions (2026-10-17)

The new area [DLMF/Airy](DLMF/Airy.lean) (DLMF chapter 9, Beals–Wong §9.9) defines `airyAi` and
`airyBi` as entire functions through `₀F̃₁` (9.4.1–4) and proves the differential equation, the
values at 0, the Wronskian `1/π`, uniqueness from initial values, the rotation relations
9.2.10–13, and reality on ℝ. For real `x > 0` it proves the Bessel relations 9.6.2, 9.6.4,
9.6.6 and 9.6.8, positivity on `[0, ∞)`, and the leading behaviour of `Ai` and `Bi` as
`x → +∞` (9.7.5, 9.7.7). Not yet done: the integral 9.5.1, the full asymptotic series,
complex sectors, and the zeros. See [DLMF/Airy/DLMFCoverage.md](DLMF/Airy/DLMFCoverage.md).

## Volterra lemma and large-parameter asymptotics, first round (2026-10-17)

* New [DLMFMathlib/Analysis/ODE/Volterra.lean](DLMFMathlib/Analysis/ODE/Volterra.lean): for a given
  solution of `u'' + ω²u = g·u` (Banach-valued), the Volterra integral equation, the bound
  `‖u − u₀‖ ≤ M (exp(∫|g|/|ω|) − 1)` against the free oscillation, Gronwall's inequality in
  integral form, and on a half-line with `g` integrable the oscillation `cos(ωx)A + sin(ωx)B`
  with error `O(∫ₓ^∞ |g|)`.
* [HermiteFixedX.lean](DLMF/OrthogonalPolynomials/HermiteFixedX.lean): Hermite asymptotics at
  fixed `x` with an explicit error bound, in DLMF's normalization 18.15.27 (with `λ_n` of
  18.15.25) and in Szegő's (8.22.8), both `O(n^{-1/2})`.
* [Bessel/LargeOrder.lean](DLMF/Bessel/LargeOrder.lean): Beals–Wong (9.1.16) for `J_ν(√ν x)` and
  its `I_ν` companion, the bound `|J_ν(z)| ≤ |(z/2)^ν| e^{|z|²/4}/Γ(ν+1)` (`ν ≥ 0`), and
  `J_ν(z) ~ (ez/2ν)^ν/√(2πν)` (10.19.1).

## Kummer functions for large negative `a` (2026-10-17)

[LargeA.lean](DLMF/Confluent/LargeA.lean) proves the Erdélyi–Schmidt–Fejér asymptotics with error
`o(1)`: for fixed `x > 0` and `κ = c/2 − a → ∞`, the regularized `𝐌(a,c,x)` in Bessel form
(compare DLMF 13.8.9) and in cosine form (Beals–Wong (8.1.12)), `U(a,c,x)` for non-integer `c`
(Beals–Wong (8.2.10), compare DLMF 13.8.10), and Fejér's formula for `L_n^{(α)}(x)` (Szegő
(8.22.4), compare DLMF 18.15.14). The route is a Liouville transformation to `u'' + u = g u`,
a Tannery limit to the Bessel equation, and matching on `[s₀, 2√(κx)]` with the Volterra lemma.
These `o(1)` theorems carry no `@[dlmf]` tags. The DLMF rates were proved the same day in
[LargeASharp.lean](DLMF/Confluent/LargeASharp.lean) by applying the oscillator Volterra lemma to
the difference `u_κ − u₀` (so the `1/s²` term costs only a fixed factor) with a quantitative
Tannery estimate `O(κ⁻¹)` for the data: 13.8.9 (`𝐌` in Bessel form, all real `c`), 13.8.10
(`U`, non-integer `c`), 18.15.14 with `M = 1` (Fejér, `O(n^{-1/2})`), and the cosine form of
Beals–Wong (13.2.8). DLMF's `env J · O(|a|^{-1/2})` is written as `O(S^{-1/2}|a|^{-1/2})`,
using `env J_ν(S) ≍ S^{-1/2}`.

## Beals–Wong additions (2026-10-18)

Five new modules supply eleven main proved results, all exported by the existing
area umbrellas:

- [DiscreteAddition.lean](DLMF/OrthogonalPolynomials/DiscreteAddition.lean):
  `charlier_addition`, `charlier_addition_convolution`, `krawtchouk_addition`,
  and `meixner_addition`, corresponding to (6.3.10)–(6.3.11), (6.4.12),
  and (6.5.11). They use the existing normalizations and complex arguments;
  Krawtchouk requires `n ≤ N`, and Meixner requires `0 < Re β`.
  Formal power series avoid adding analytic generating-function assumptions.
  In `Hahn.lean`, `pochhammer_mul_meixner_eq_sum_of_ne_zero` generalizes the
  coefficient lemma to explicit finite nonvanishing assumptions; the original
  `pochhammer_mul_meixner_eq_sum` retains its statement as a wrapper.
- [DiscreteRodrigues.lean](DLMF/OrthogonalPolynomials/DiscreteRodrigues.lean):
  `charlier_rodrigues`, using Mathlib's `fwdDiff (-1)` and the zero-extended
  Charlier weight. It holds for all integer arguments and nonzero complex `a`,
  including the boundary cases with difference order greater than the argument.
- [HermiteZeroBounds.lean](DLMF/OrthogonalPolynomials/HermiteZeroBounds.lean):
  `hermite_even_positive_zero_bounds` and `hermite_odd_positive_zero_bounds`,
  the strict indexed bounds (5.3.18)–(5.3.19), together with complete sorted
  enumerations of the positive roots. Existing Hermite–Laguerre identities,
  outermost-root bounds, and Sturm comparison provide the proof ingredients.
- [JacobiZeroBounds.lean](DLMF/OrthogonalPolynomials/JacobiZeroBounds.lean):
  `jacobi_zero_angle_bounds` for `α², β² ≤ 1/4`, with a complete increasing
  angle enumeration and both non-strict bounds from Theorem 5.5.1.
  The proof supplies the Jacobi-specific angular Liouville transformation.
  The strict refinement away from the simultaneous boundary case remains open.
- [IntegralTransforms.lean](DLMF/Bessel/IntegralTransforms.lean):
  `besselJ_gaussian_integral` and `besselJ_gaussian_integral_kummerM` for
  positive real scale/frequency and `Re(μ + ν) > 0`; the regularized version
  includes exceptional orders. `besselJ_laplace_integral_kummer` holds for
  complex `s` with `Re s > 0`, positive real frequency, and the same condition
  on `μ + ν`, excluding nonpositive integral values of `ν + 1` and `2ν + 1`.
  It uses the continued Gauss function, so has no series-radius restriction.
  Those exclusions concern the representation; no integral singularity is
  asserted there. Complex Gaussian scales, removal of the Laplace exclusions,
  and the conventional quadratic-transform form remain open.

The full `lake build` passed (4271 jobs). Direct `lake env lean` checks cover
all eight changed Lean files and `Main.lean`. A thirteen-declaration axiom audit
covers the eleven main results, the generalized Meixner lemma, and its unchanged
wrapper: every dependency list contains only `propext`, `Classical.choice`, and
`Quot.sound`. The new modules contain no `sorry` or axioms; the three existing
admissions in `Hahn.lean` remain. `git diff --check` passes. No existing theorem
assumptions, dependency pins, or build settings were changed.

The [inventory](BealsWongInventory.md) records the remaining special-function
targets. This batch adds only the algebra and ODE transformations needed by
these concrete formulas and bounds.


## Beals–Wong refinements (2026-10-18)

The refinements identified after the first batch are now proved in their stated
parameter ranges. No earlier public theorem statement was changed.

- `jacobi_zero_angle_bounds_strict` in
  [JacobiZeroBounds.lean](DLMF/OrthogonalPolynomials/JacobiZeroBounds.lean)
  makes both angle inequalities strict whenever at least one of `α², β²` is
  less than `1/4`. A uniform positive improvement of the comparison
  coefficient avoids endpoint differentiability assumptions.
- `meixner_rodrigues` and `krawtchouk_rodrigues` in
  [DiscreteRodrigues.lean](DLMF/OrthogonalPolynomials/DiscreteRodrigues.lean)
  extend the Charlier development. Meixner uses `Re β > 0`, `c ≠ 0`; a
  finite nonvanishing version also permits the Krawtchouk specialization.
  Krawtchouk uses `n ≤ N`, `p ≠ 0, 1`, and its weight is identified with the
  binomial weight. The shifted weights are identified with their Pochhammer
  multipliers. All integer arguments are included, including shifts across
  support boundaries.
- `hahn_rodrigues` in the new
  [HahnRodrigues.lean](DLMF/OrthogonalPolynomials/HahnRodrigues.lean) covers
  `n ≤ N`, `Re α, Re β > -1`, and every integer argument. The proof uses
  the existing Hahn difference equation and forward difference for the
  weighted raising step, then iterates it. `hahnRodriguesWeight_eq` identifies
  the shifted weight with the original weight times the forward-coefficient
  product. Hahn's other real regime `α, β < -N` is not covered here.
- `besselJ_gaussian_integral_complex` and its ordinary Kummer wrapper in
  [IntegralTransforms.lean](DLMF/Bessel/IntegralTransforms.lean) allow complex
  Gaussian scale `s` with `Re s > 0`, positive real frequency, and
  `Re(μ + ν) > 0`. The regularized statement retains all orders. The real-scale
  theorem keeps its original statement and now wraps the complex result.
- `besselJ_laplace_integral` in the new
  [LaplaceTransform.lean](DLMF/Bessel/LaplaceTransform.lean) gives the conventional
  Gauss form with argument `-w²/s²`. It assumes only `Re s > 0`, positive real
  frequency, and `Re(μ + ν) > 0`, with no order exclusions.
  `besselJ_laplace_integrable` proves absolute convergence. The underlying
  `laplace_regularized0F1` includes every complex denominator parameter.
  Kummer's transform and the quadratic transformation establish a starting
  parameter range; continuation in the Laplace variable and regularized
  contiguous relations give the full result. The existing Kummer formula
  retains its statement. Its argument-domain lemma in `Confluent/Integrals.lean`
  was made public for reuse, without changing its proof.

Validation: `lake build` passed (4273 jobs), followed by direct `lake env lean`
checks of all eight Lean files changed in this refinement batch and `Main.lean`.
The twenty-declaration audit in `/tmp/AAR-BealsWong-Refinements-AxiomAudit.lean`
covers the new main results, weight identities, convergence results, retained
Bessel interfaces, and the exposed Kummer helper. It reports only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx`. New and extended special-function
modules contain no admissions. The pre-existing admissions in `Confluent/Integrals.lean`
remain. Whitespace and documentation links pass checks. Dependency pins and build
settings are unchanged.

## Beals–Wong Painlevé II (2026-10-18)

The new [Painlevé umbrella](DLMF/Painleve.lean), also imported by `DLMF.lean`,
contains eight proved modules following Chapter 15. The convention is
`PII(c): u'' = 2u³ + xu - c`; the common parameter `α` is `-c`.

- [Basic.lean](DLMF/Painleve/Basic.lean) defines `IsPIIOn` with actual first
  and second differentiability. It proves restriction, open-set transport,
  sign reflection, the zero and reciprocal solutions, and
  `IsPIIOn.hasDerivAt_energy` for
  `(u')² - u⁴ - xu² + 2cu`, whose derivative is `-u²`.
- [Backlund.lean](DLMF/Painleve/Backlund.lean) proves `IsPIIOn.reflect` for
  `u + (1-2c)/(x+2u²+2u')`, at parameter `1-c`. The denominator is preserved,
  and `IsPIIOn.backlundReflect_involutive` proves involutivity. The
  `shiftUp`, `shiftDown`, `backlundUp_down`, and `backlundDown_up` theorems
  establish the integer shifts and inverse identities. All transformation
  results specify nonvanishing denominators on an open solution domain.
  These local statements allow `c = 1/2` when that domain exists; the
  nonempty-domain lemma separately assumes `1-2c ≠ 0`.
- [Rational.lean](DLMF/Painleve/Rational.lean) defines the explicit polynomial
  sequence `rationalPIIPair`. `rationalPIIPair_spec` proves that its
  denominator is nonzero and its quotient solves `PII(n)` on the full
  denominator regular set. `exists_rational_solution_int` gives existence
  for every integer parameter, including negative parameters by reflection.
  The first two nonzero pairs are checked explicitly, yielding `1/x` and
  `(2x³-4)/(x(x³+4))`. This proves the existence direction of Theorem 15.3.1,
  without asserting its necessity or uniqueness directions.
- [Airy.lean](DLMF/Painleve/Airy.lean) proves the Riccati reduction and the
  logarithmic derivative of `a Ai(kz) + b Bi(kz)` at parameter `1/2`, where
  `k³ = -1/2`. `airyPIIJet` is a finite rational arithmetic recurrence in
  the Airy seed and its first derivative.
  `exists_open_isPIIOn_airyPIIHierarchy` gives a nonempty open solution
  domain for each parameter `n+1/2`, `n : ℤ`, using the `Ai` seed.
  `meromorphic_airyPIIHierarchy` proves plane-meromorphicity of the explicit
  functions. The equation is asserted on the constructed open domains,
  rather than at poles or every potentially removable denominator zero.
- [LaxPair.lean](DLMF/Painleve/LaxPair.lean) defines the book's two matrices.
  `lax_curvature` identifies their curvature with the scalar PII residual;
  `lax_compatibility_iff` gives the converse at nonzero spectral parameter.
  `IsPIIOn.hasDerivAt_laxA` is the actual matrix derivative along a solution.
  Both traces and the spectral reflection symmetries are also proved.
- [LocalTheory.lean](DLMF/Painleve/LocalTheory.lean) proves
  `exists_local_real_solution` for arbitrary real initial position, value,
  and derivative. `IsPIIOn.eventuallyEq_real` proves uniqueness of real
  solution germs. The proof applies Mathlib's ODE results to the polynomial
  autonomous vector field `(x,u,v)' = (1,v,2u³+xu-c)`.
- [Poles.lean](DLMF/Painleve/Poles.lean) proves `pole_order_eq_neg_one`,
  `pole_analytic_factor`, and `pole_residue_limit`: if a solution is
  meromorphic at a pole and satisfies PII in a punctured neighborhood,
  that pole is simple and has residue `+1` or `-1`.
- [Tau.lean](DLMF/Painleve/Tau.lean) proves `isPIIOn_quotient_of_tau`, the
  converse from (15.3.10)–(15.3.11) to PII, assuming twice differentiable
  numerator and denominator and restricting to an open set avoiding the
  denominator's zeros. Entire tau-pair existence is not assumed or proved.

The substitution printed on page 407, `φ(x) = ψ(i·2^(-1/2)x)`, does not
transform `φ'' + (x/2)φ = 0` into the book's Airy equation. Direct
differentiation requires `k³ = -1/2`. The formalization uses this corrected
condition and proves that such a complex scale exists.

Remaining Chapter 15 targets include complex analytic local existence,
the convergent Laurent family and its free coefficient, the converse and
uniqueness of the rational classification and pole counts, sectorial
fundamental matrices, Stokes and isomonodromy results, global meromorphic
continuation for arbitrary initial data, and the real asymptotics and
connection constants in §15.8. The new conditional pole theorems do not
establish that global continuation.

Validation: `lake build > /tmp/DLMF-build.log 2>&1` passed (4440 jobs).
Direct `lake env lean` checks passed for all eight new modules, their
umbrella, `DLMF.lean`, and `Main.lean`, without warnings in the new files.
The 38-declaration audit in `/tmp/AAR-Painleve-AxiomAudit.lean` reports only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The new
modules contain no admissions or axioms. Existing admissions elsewhere
remain. Dependency pins, the Lake symlink, build settings, and earlier
theorem statements are unchanged.


## Shared Lean and Mathlib upgrade (2026-10-18)

The shared installation and all seven `lean-*` projects with `.lake`,
`lakefile.toml`, and `lake-manifest.json` are synchronized: AAR, CA, DB, LCS,
PR, SCV, and codes. The snapshot is Lean `v4.36.0-rc1`, Mathlib
`911003dd6dea5df215dff57f2717be762e11a6ca`, and, in the five projects that
declare it, TauCeti `5cdecf40e99d5a5ad0833afff31f5b007d68a149`. Doc-gen4 is
`v4.36.0-rc1` (`0656b7ebd305f089c8d6bd8684a0797f19414cc2`) where declared.
PR and DB retain Mathlib-only configurations. Shared transitive dependencies
have identical revisions; Lake regenerated each manifest from its own graph.

TauCeti's own Mathlib pin is 65 commits earlier than this Mathlib snapshot.
One imported source file needs a compatibility edit:
`ContinuousMap.coe_coe` becomes `ContinuousMap.coe_ofClass` in
`TauCeti/MeasureTheory/Measure/FiniteMeasureExt.lean`. The applied edit is saved
as [TauCeti-4.36.patch](TauCeti-4.36.patch) in every TauCeti-using project;
the README explains application after a fresh checkout. This is an explicit
local patch, so the shared TauCeti checkout has that one tracked modification.

The source migration adds direct imports for APIs no longer publicly
re-exported, makes set domains and product derivatives explicit for the new
elaborator, uses the dependent-family argument of `contDiff_apply`, updates
renamed finite-sum lemmas, and supplies finite-dimensional completeness or
properness instances from the existing hypotheses. The contour wrapper now
uses TauCeti's generalized absolutely continuous winding-number theorem.
CA's duplicate `AnalyticAt.dslope` was removed in favor of Mathlib's more
general theorem; its caller supplies the base point explicitly. No theorem
was weakened and no admission or axiom was added. Existing admission counts
in all changed source files are preserved.

Validation:

- Full ordinary builds passed in AAR (9031 jobs), CA (7551), LCS (6569),
  PR (6306), SCV (7245), and codes (9749).
- DB's pins and toolchain are synchronized. Its pre-existing Lake root
  `LeanDB.lean` is absent; the project contains no Lean implementation to
  build. No placeholder implementation was introduced.
- All 57 directly imported TauCeti modules and their dependencies passed a
  joint build (7859 jobs), with the package's strict warning settings.
  Doc-gen4 and its executable also built successfully (269 jobs).
- 93 direct file/entry checks passed. Axiom audits of 66 declarations,
  including the 38 Painlevé results and the patched TauCeti theorem, report
  only `propext`, `Classical.choice`, and `Quot.sound`.
- 94 mandated shared-source comparisons passed, including CA/SCV/codes
  copies; AAR's two shared support files still match codes. Diff whitespace,
  dependency consistency, admission counts, and documentation links were
  checked. The TauCeti patch is identical in all five copies.

Every original `.lake` symlink and per-project `buildDir` is preserved.
Existing work was retained and no commits were made. The pre-upgrade source,
configuration, and working-tree snapshots, migration scripts, and validation
logs are under `/tmp/lean-upgrade-436`; baselines are in its `before` directory.


## Admission review after Beals–Wong, Temme, and the dependency upgrade (2026-10-18)

This section supersedes earlier admission counts and proof-priority lists in this
file. It reviews the current working tree, including untracked new modules. This
was a review: no project Lean source, theorem statement, dependency pin, or Lake
configuration was changed.

### Census and interpretation

There are **169 admitted theorem proofs in 39 files**, across 223 Lean source
files under `DLMF/` and `ToMathlib/`. The distribution is:

- Orthogonal polynomials: 69.
- Confluent functions: 69.
- Hypergeometric functions: 14.
- Spherical harmonics: 6.
- Selberg applications: 3.
- Partition congruences: 3.
- Gamma functions: 2.
- Bessel functions: 2.
- Basic hypergeometric series: 1.

The count excludes comments containing the word `sorry`. `ToMathlib/` has no
admissions. Neither do the Airy and Painlevé libraries, or the Legendre,
statistical-function, elliptic-integral, and wave-equation directories. In
particular, the unformalized global Painlevé results are missing coverage,
rather than existing admissions to remove.

The review uses the installed Mathlib `911003dd6dea5df215dff57f2717be762e11a6ca`
and TauCeti `5cdecf40e99d5a5ad0833afff31f5b007d68a149`, with Lean
`v4.36.0-rc1`. Searches proceeded through Mathlib, TauCeti, and then local code.
There is no wholesale upstream replacement for the remaining special-function
statements. The largest practical improvement comes from the local proved
confluent limits, transforms, polynomial identities, and parameter continuation.
TauCeti contributes two especially useful additional structural results below.

Priorities in the inventory mean:

- **F**: a statement defect was found; repair its mathematical formulation before
  attempting a proof.
- **P1**: a concrete proof route uses existing, audited ingredients; recommended
  first. These are proof plans, not claims that all adapter proofs are finished.
- **P2**: a worthwhile next batch, with identifiable ingredients but additional
  finite identities, analytic bounds, or integration arguments to develop.
  Some entries are corollaries of other still-admitted entries in the same batch.
- **P3**: substantial work remains; the recent additions do not make it an
  immediate removal candidate.
- **P4**: defer relative to the special-functions objective, because the target
  requires a substantial separate foundational or number-theoretic development.

### First repair five Whittaker transform statements

Five admissions in [Confluent/Integrals.lean](DLMF/Confluent/Integrals.lean) confuse
regularized Kummer functions with ordinary Kummer functions divided by Gamma at
an exceptional parameter. In Lean, division by `Gamma (-n) = 0` is zero. It does
not supply the analytic continuation of the regularized function. These are
counterexamples to the current statements, not just missing proof techniques:

- `mellin_whittakerM`: take `κ = 1`, `μ = -1/2`, `ν = 1/2`. Both hypotheses hold.
  The integral is zero because its denominator is `Gamma 0`; the asserted value
  is `Gamma(1/2)^2 / Gamma(-1/2) = -sqrt(pi)/2`, which is nonzero. The inequality
  between the two displayed sides was checked in Lean without `sorryAx`.
- `cosine_whittakerM`: take `κ = 1`, `μ = -1/2`, `x = 1`. The left side is zero
  for the same reason; the right side is `sqrt(pi)/(4e)`. The Whittaker factor
  is `W(5/4,1/4,1) = exp(-1/2)/2`; its nonvanishing was checked in Lean.
- `bessel_whittakerM_W`: take `κ = 1`, `μ = -1/2`, `ν = 0`, `x = 2`. Again the
  left side is zero, whereas the right side is `exp(-2)`. The relevant factor
  `W(3/2,0,2)` was checked to be nonzero in Lean.
- `bessel_whittakerW_M`: take `κ = 2`, `μ = 1/2`, `ν = 1`, `x = 2`. Here the
  *right* side is zero because its denominator is `Gamma 0`. Using
  `U(-1,2,t) = t-2`, the left side becomes
  `integral exp(-t) t^(1/2) (t-2) J_1(2 sqrt(2t)) dt`, equal to
  `-2^(3/2) exp(-2)`. This evaluation follows by splitting the polynomial and
  applying the proved Gamma-weighted Bessel integral and Kummer transformation.
- `bessel_whittakerM`: take `κ = 5/2`, `μ = 0`, `ν = -4`, `x = 1`. Its hypotheses
  allow this negative integer Bessel order. The right side contains division by
  `Gamma (-1)` and is zero. Using `J_{-4} = J_4` and
  `M(-2,1,t) = 1-2t+t^2/2`, the left side is
  `integral exp(-t) t^2 (1-2t+t^2/2) J_4(2 sqrt(t)) dt = 5/(2e)`.
  The last two evaluations were also checked numerically at 30-digit precision;
  those numerical checks are corroboration, not Lean proof certificates.

The preferred repair is to formulate these identities using regularized
Whittaker M expressions, directly through `regularizedHGFun`, retaining the
intended parameter ranges. Ordinary-M corollaries can then carry explicit
nonpole assumptions. Simply importing the admitted Kummer versions and rewriting
`M/Gamma` would conceal the defect. No repair has been made in this review.

### P1: the first eleven proof targets

1. **Three Mehler–Heine limits** in
   [Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean):
   `laguerrePolynomialL_mehler_heine`, `hermite_even_mehler_heine`, and
   `hermite_odd_mehler_heine`. The new
   `DLMF.Confluent.tendsto_regularizedConfluent_sub_div` gives
   `regularizedHGFun {-n} {α+1} (z/n) → regularizedHGFun ∅ {α+1} (-z)`.
   That exact specialization to natural-number degree was checked in Lean.
   Combine it with `DLMF.Gamma.Gamma_ratio_power` and the Laguerre definition.
   Prove the intermediate Laguerre limit for complex scaled arguments in the
   entire `0F1` formulation, so that the existing even/odd Hermite–Laguerre
   identities give both Hermite statements for every complex `z`, including zero.
   The real positive-argument Bessel statement alone would not suffice for those
   complex Hermite conclusions. This is the clearest benefit of the Beals–Wong
   large-parameter work. Expected effort: small to moderate normalization proofs.

2. **The Laguerre–Bessel integral** `laguerrePolynomialL_bessel_integral` in
   [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean). Specialize the
   already-proved `DLMF.Confluent.regularized_bessel_integral` with
   `a = n+α+1`, `b = α+1`, and `z = x`. Apply the regularized Kummer
   transformation and the Gamma/Pochhammer formula for Laguerre. All required
   positivity assumptions follow from `α > -1`, `n ≥ 0`, `x > 0`. The newer
   Gaussian–Bessel transform provides another route, but no new transform theory
   is needed. Expected effort: small.

3. **The uniform Laguerre bound** `laguerrePolynomialL_bound` in
   [BoundsZeros.lean](DLMF/OrthogonalPolynomials/BoundsZeros.lean). Set the degree
   gap `m = 0` in the proved `hermite_product_cosine_transform`. Its integrand is
   a nonnegative Gaussian times a Hermite square, so `abs cos ≤ 1` bounds the
   transform by its value at zero. This gives the desired bound for `α = 0`,
   with `x = y^2`. Extend to `α ≥ 0` using the proved
   `laguerrePolynomialL_connection`: its coefficients are nonnegative, and their sum
   is `(α+1)_n/n!`. Handle `α = 0` separately rather than invoking strict
   positivity of `(α)_k`. Expected effort: moderate, with no sharp new ODE bound.

4. **Three moment determinant formulas** in
   [GeneralIdentities.lean](DLMF/OrthogonalPolynomials/GeneralIdentities.lean):
   `monic_moment_determinant`, `monic_diagonal_moment_determinant`, and
   `monic_offdiagonal_moment_determinant`. Exact-degree polynomial bases,
   integrability of all polynomial products, recurrence coordinates, and
   `hankelDeterminant_pos` are already proved. A triangular monic change of basis
   identifies the moment determinant with the product of squared norms; this
   supplies the offdiagonal formula. Orthogonality and determinant expansion
   identify the bordered determinant polynomial; its next coefficient gives
   the diagonal formula. Include the empty determinant and `n = 0` cases.
   Expected effort: moderate finite linear algebra, confined to the OP API.

5. **The disk-polynomial polar formula** `diskPolynomial_polar` in
   [Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean). Both sides
   are finite polynomial sums. Split `m ≤ n` and `n ≤ m`, expand the Jacobi
   polynomial, and use conjugation of `r exp(iθ)`. Check `r = 0` and `m = n`
   explicitly. There is no new analytic prerequisite. Expected effort: small
   to moderate finite-sum algebra.

6. **Two upstream-backed structural admissions** in
   [SphericalHarmonics/Theorems.lean](DLMF/SphericalHarmonics/Theorems.lean):
   `poissonKernelBall_reproduces` and `su2_covers_so3`.
   TauCeti's `PoissonIntegral.Ball` supplies harmonicity and boundary attainment;
   `Laplacian.Comparison` supplies uniqueness. Identify the local kernel as sphere
   area times the normalized TauCeti kernel, using
   `sum (x_i-y_i)^2 = norm(x-y)^2`, then apply uniqueness of the Dirichlet problem.
   For the cover, combine `realSpinThreeEquivSpecialUnitary` with
   `spinToSpecialOrthogonal_surjective_of_posDef` and the compact Spin double
   cover. There remains a genuine adapter from the quadratic-form orthogonal
   group to the project's matrix group, and the kernel must be transported to
   the two matrices `±1`. These are not one-line name substitutions. Expected
   effort: moderate adapters. The cover is ancillary to special functions and
   can follow the direct special-function targets despite its upstream readiness.

### P2: the next coherent proof batches

**Finite identities and generating functions.** Start with the two finite
Kummer–Bessel I sums in [Relations.lean](DLMF/Confluent/Relations.lean), using
`kummerM_besselI`, contiguous relations, and finite induction. The Kummer product
identity in [ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean) is another
bounded target using the proved differential/contiguous API; its Whittaker
product is then an adapter. The first-parameter addition identities require a
new generating/Taylor rearrangement and summability argument, after which their
Kummer-transformed and Whittaker forms should be handled together. Do not count
the latter as independent upstream solutions while their Kummer premise is
still admitted.

The finite Gegenbauer connection, monomial expansion and linearization in
[Series.lean](DLMF/OrthogonalPolynomials/Series.lean), and the general Jacobi
connection in [Topics.lean](DLMF/OrthogonalPolynomials/Topics.lean), are good
algebraic batches. The finite expansions, recurrences, and Chu–Vandermonde/
Pfaff–Saalschütz tools exist. The Laurent formulation in
[QFamilies.lean](DLMF/OrthogonalPolynomials/QFamilies.lean) likewise makes
`askeyWilson_difference_equation` a finite coefficient/telescoping problem,
without requiring Askey–Wilson orthogonality. `whipple_7F6` is a reasonable
terminating-sum target now that the smaller terminating identities are proved;
it still needs a new finite-sum argument.

The Jacobi generating-function family, Mehler's Hermite formula, and Legendre's
addition formula are promising next analytic/algebraic developments. They need
coefficient identities plus actual convergence proofs. TauCeti's ordinary
Hermite generating function, already adapted locally, is not Mehler's bilinear
formula. Jacobi's Brafman product generating function is a later target rather
than an immediate corollary of the univariate generating function.

**Classical integral identities.** The nine remaining OP integral statements
other than the P1 Laguerre–Bessel formula form manageable, but uneven, batches.
Use finite polynomial expansions and Beta/Gamma moments for the Jacobi and
Laguerre double integrals and the Laguerre product Laplace transform. Use
finite addition formulas and trigonometric moments for Legendre/Gegenbauer
product integrals. The Dirichlet–Mehler and ultraspherical Dirichlet integrals
share a singular-endpoint substitution argument; prove integrability rather
than treating the endpoint as an ordinary continuous substitution. The
Legendre singular integral has cancellation in its numerator and can be
approached by polynomial division and recurrence. The Bessel-square identity
also needs a product-series argument and attention to negative `y`.

**Orthogonality beyond the classical families.** Continuous Hahn and
Meixner–Pollaczek orthogonality in [Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean)
are better candidates than Wilson orthogonality: the proved
`DLMF.Gamma.mellin_barnes_four` gives the needed shifted Gamma moments for Hahn;
`integral_Gamma_mul_Gamma_mul_cpow` supplies the Fourier moments for
Meixner–Pollaczek. Finish with finite polynomial expansions and terminating
summations. The continuous Hahn, Wilson and continuous dual Hahn generating
functions are separate Cauchy-product/coefficient problems and need not wait
for their orthogonality integrals.

For the q-families, prioritize finite q-Hahn orthogonality, little-q-Jacobi
orthogonality using q-Gauss summation, continuous q-Hermite orthogonality using
the proved Jacobi triple product, and Stieltjes–Wigert orthogonality using
Gaussian moments after `x = exp u`. TauCeti also has log-normal real-power
moments; matching its probability density to the project's unnormalized weight
is essential. These latter source-level leads were inspected, but their
additional TauCeti imports were not compiled or axiom-audited in this review.
The existing reciprocal-variable Laguerre identity makes finite Bessel-polynomial
orthogonality attractive. Morse orthogonality can use the proved Morse ODE,
Laguerre expressions and endpoint decay. Exceptional Laguerre/Hermite require
factorization and integration by parts, including their exceptional lowest mode;
they are feasible developments, not inherited from standard orthogonality alone.
Szegő–Askey orthogonality has an ordinary trigonometric Beta-moment route.

**Remaining limits and logarithmic expansions.** `jacobi_mehler_heine` should
follow a direct dominated terminating-series limit with *both* numerator
parameters varying. The new confluent Tannery result handles only one varying
parameter and cannot be substituted verbatim. For the six admissions comprising
`kummerU_nat_denom` and the five remaining small-argument U bounds in
[BasicProperties.lean](DLMF/Confluent/BasicProperties.lean), first derive the
integer-parameter logarithmic series from the proved parameter continuation and
Gamma/digamma derivatives. Noninteger cases reuse the already-proved connection
formula and neighboring strip estimates. Resonant integer cases require the
logarithmic terms. The final `re_nonpos` statement uses `nhds 0`, not a punctured
filter, so also establish the actual totalized value at zero.

The joint entire-parameter theorem for regularized Gauss functions is worth
finishing, but the proved analyticity along entire curves is not yet the stated
Fréchet differentiability on `Complex × Complex × Complex`. Reuse the coefficient
majorant in `Continuation.lean` with a derivative or multivariable analyticity
argument; do not replace the theorem by separate analyticity. The shifted
large-denominator Gauss expansion and Kummer large-b Poincaré expansion can
reuse the finite-tail expansion, Gamma-ratio expansion and Temme's Watson
machinery. Keep any extra asymptotic lemmas tied to these specific estimates.

**Other analytic identities.** `kummerU_integral_besselK` is a sensible next
Fubini/integrability target; its Whittaker form is an adapter. The Whittaker
Gauss, Barnes, Stieltjes, Laplace and Bessel formulas marked P2 in the inventory
are conditional follow-ups to their Kummer counterparts. This is a development
order, not evidence that those underlying admissions have been proved.
`ramanujan_1psi1` can build on q-binomial, q-Gauss and triple-product results,
but needs bilateral summability and justified limiting/reindexing of negative
indices. It is a focused q-series project rather than an upstream import.

### What should wait

- The remaining sharp Jacobi/Gegenbauer/Hermite bounds, positivity sums, and
  general Jacobi Turán inequality need their specific sharp constants or
  positivity arguments. Sonine–Pólya and Sturm comparison do not automatically
  prove them. Laguerre Turán is a more contained P2 recurrence/kernel target.
- The ten confluent zero admissions need oscillation counts, parameter-zero
  analysis, or complex zero-location arguments. Proved Laguerre/Hermite zeros
  cover special parameter slices, not the full real/complex parameters in
  these statements. The new large-a asymptotics can assist later, but existence,
  enumeration and error control for zeros remain to be supplied.
- The Kummer/Whittaker transition expansions and simultaneous large-a,b
  expansions need new rescaled saddle/endpoint analysis and the stated remainder
  orders. Having parabolic-cylinder/Airy definitions and leading Laplace bounds
  does not prove the displayed two-term formulas. The new large-a modules hold
  the second parameter fixed and do not solve these simultaneous limits.
- The seven continued-fraction limits need identification of their convergents,
  minimal-solution or contraction estimates, and convergence. Mathlib's
  `GenContFract` datatype is not that proof. Recheck the unrestricted Whittaker
  parameter ranges at zeros of their denominator functions; the two Whittaker
  statements do not impose the positive Kummer parameters used in the simpler
  Kummer convergence statements.
- The Bessel addition theorem needs a convergent Gegenbauer–Bessel expansion;
  Nicholson's integral needs an appropriate Bessel-product argument. Neither
  follows immediately from the new one-function Gaussian/Laplace transforms.
- The Barnes–Selberg Gamma integral is still the substantial missing
  normalization behind a natural Wilson-orthogonality route. The already-proved
  four-Gamma Barnes lemma is not this eight-Gamma/denominator integral. Askey–Wilson
  orthogonality likewise needs its own q-integral evaluation, not the ordinary
  Selberg integral or the q→1 limit. General Pollaczek and the remaining q-weight
  orthogonalities also retain analytic work.
- Spherical harmonic orthogonality, addition, and Funk–Hecke need a bridge from
  polynomial harmonicity to the analytic Laplacian plus spherical integration
  or representation theory. The combinatorial dimension *formula* currently
  defined locally is not a proof of the dimension of the harmonic subspace.
- Verblunsky is better supported by TauCeti's Herglotz representation of positive
  definite sequences, but still needs construction of positive moments from
  the prescribed coefficients and uniqueness. General Favard still needs a
  representing-measure construction for unrestricted recurrence coefficients;
  compact-support polynomial completeness is insufficient.
- Ramanujan's three partition congruences, Apéry irrationality, Hasse–Davenport,
  finite-field Selberg and the general Siegel inequality remain separate major
  developments. I would defer these P4 entries while focusing on special
  functions themselves. None was found as a ready replacement in the pinned
  upstream sources.

### Verification and complete inventory

The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passed again (9031 jobs).
The additional TauCeti Poisson/Spin targets built successfully together (7217
jobs), harmonic comparison separately (5671 jobs), and compact Spin
surjectivity separately (5701 jobs). No additional compatibility source patch
was needed. These checks concern the named import closures, not every module
of TauCeti.

The temporary check `/tmp/AAR-admission-probes.lean` and its log contain the
counterexample, nonvanishing factors, the natural-degree confluent limit, and
axiom audits of their mathematical prerequisites. Successful audited results
use only `propext`, `Classical.choice`, and `Quot.sound` (23 declarations audited).
The probe and direct `Main.lean` check passed; `git diff --check` passed and all
links and 169 inventory entries in this section were checked. Source searches alone
were not treated as proof certificates. The census and classification are
retained in `/tmp/AAR-admissions.json` and `/tmp/AAR-admission-priorities.json`.
No existing admission was removed, and none was added. The inventory below
accounts for every one of the 169 admitted proofs; priorities are planning
judgments with the qualifications above.

Classification totals: 5 F, 11 P1, 76 P2, 69 P3, 8 P4.

**[DLMF/Bessel/Modified.lean](DLMF/Bessel/Modified.lean) — 1.**

- P3: `nicholson_integral` (admission at line 122).

**[DLMF/Bessel/Theorems.lean](DLMF/Bessel/Theorems.lean) — 1.**

- P3: `besselJ_addition` (admission at line 137).

**[DLMF/Confluent/Asymptotics.lean](DLMF/Confluent/Asymptotics.lean) — 5.**

- P2: `kummerM_large_b_poincare` (admission at line 1129).
- P3: `kummerM_transition` (admission at line 1138).
- P3: `kummerU_transition` (admission at line 1147).
- P3: `kummerM_large_a_b` (admission at line 1158).
- P3: `kummerU_large_a_b` (admission at line 1169).

**[DLMF/Confluent/Basic.lean](DLMF/Confluent/Basic.lean) — 1.**

- P3: `kummerM_ne_zero_of_mem_parabolicRegion` (admission at line 667).

**[DLMF/Confluent/BasicProperties.lean](DLMF/Confluent/BasicProperties.lean) — 6.**

- P2: `kummerU_nat_denom` (admission at line 808).
- P2: `isBigO_kummerU_at_zero_re_ge_two` (admission at line 1001).
- P2: `isBigO_kummerU_at_zero_b_two` (admission at line 1008).
- P2: `isBigO_kummerU_at_zero_b_one` (admission at line 1052).
- P2: `isBigO_kummerU_at_zero_b_zero` (admission at line 1092).
- P2: `isBigO_kummerU_at_zero_re_nonpos` (admission at line 1100).

**[DLMF/Confluent/ContinuedFractions.lean](DLMF/Confluent/ContinuedFractions.lean) — 4.**

- P3: `kummerM_continued_fraction_limit` (admission at line 62).
- P3: `kummerU_continued_fraction_limit` (admission at line 69).
- P3: `whittakerM_continued_fraction_limit` (admission at line 104).
- P3: `whittakerW_continued_fraction_limit` (admission at line 110).

**[DLMF/Confluent/IntegralRepresentations.lean](DLMF/Confluent/IntegralRepresentations.lean) — 9.**

- P3: `kummerU_stieltjes` (admission at line 707).
- P3: `kummerU_stieltjes_regularized` (admission at line 717).
- P2: `kummerU_integral_besselK` (admission at line 729).
- P3: `kummerU_gauss` (admission at line 738).
- P3: `kummerU_barnes_exp` (admission at line 1161).
- P2: `whittakerW_stieltjes` (admission at line 1478).
- P2: `whittakerW_integral_besselK` (admission at line 1493).
- P2: `whittakerW_gauss` (admission at line 1502).
- P2: `whittakerW_barnes_exp` (admission at line 1563).

**[DLMF/Confluent/Integrals.lean](DLMF/Confluent/Integrals.lean) — 16.**

- P3: `mellin_regularizedHGFun_exp` (admission at line 271).
- P3: `gauss_regularizedHGFun` (admission at line 281).
- P2: `laplace_kummerU` (admission at line 291).
- P3: `mellin_regularizedHGFun` (admission at line 297).
- P3: `cosine_regularizedHGFun` (admission at line 433).
- P3: `bessel_regularizedHGFun` (admission at line 445).
- P3: `bessel_regularizedHGFun_U` (admission at line 457).
- P3: `bessel_kummerU` (admission at line 468).
- P3: `bessel_kummerU_M` (admission at line 478).
- F: `mellin_whittakerM` (admission at line 652).
- P2: `laplace_whittakerW` (admission at line 661).
- F: `cosine_whittakerM` (admission at line 704).
- F: `bessel_whittakerM` (admission at line 718).
- F: `bessel_whittakerM_W` (admission at line 731).
- P2: `bessel_whittakerW` (admission at line 745).
- F: `bessel_whittakerW_M` (admission at line 756).

**[DLMF/Confluent/ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean) — 10.**

- P2: `kummerM_product` (admission at line 178).
- P2: `kummerM_addition_shift_a` (admission at line 223).
- P2: `kummerM_addition_exp_shift_a` (admission at line 254).
- P2: `kummerU_addition_shift_a` (admission at line 333).
- P2: `kummerU_addition_exp_shift_a` (admission at line 363).
- P2: `whittakerM_product` (admission at line 393).
- P2: `whittakerM_addition_shift_kappa` (admission at line 451).
- P2: `whittakerM_addition_exp_shift_kappa` (admission at line 511).
- P2: `whittakerW_addition_shift_kappa` (admission at line 569).
- P2: `whittakerW_addition_exp_shift_kappa` (admission at line 627).

**[DLMF/Confluent/Relations.lean](DLMF/Confluent/Relations.lean) — 2.**

- P2: `kummerM_besselI_sum` (admission at line 352).
- P2: `kummerM_besselI_sum_neg` (admission at line 365).

**[DLMF/Confluent/Series.lean](DLMF/Confluent/Series.lean) — 6.**

- P2: `kummerM_besselI_series` (admission at line 39).
- P2: `kummerM_besselI_series_complement` (admission at line 50).
- P3: `regularizedHGFun_besselJ_series` (admission at line 69).
- P2: `whittakerM_besselI_series` (admission at line 80).
- P2: `whittakerBesselCoeff_hasSum` (admission at line 97).
- P3: `whittakerM_besselJ_series` (admission at line 107).

**[DLMF/Confluent/Zeros.lean](DLMF/Confluent/Zeros.lean) — 10.**

- P3: `kummerM_posZeros_neg_a` (admission at line 49).
- P3: `kummerM_posZeros_b_le_neg_one` (admission at line 192).
- P3: `kummerM_posZeros_ceil` (admission at line 197).
- P3: `kummerM_posZeros_ceil_swap` (admission at line 203).
- P3: `kummerM_large_zeros` (admission at line 231).
- P3: `kummerM_zeros_in_a` (admission at line 242).
- P3: `kummerU_posZeros_gamma_pos` (admission at line 248).
- P3: `kummerU_posZeros_gamma_neg` (admission at line 254).
- P3: `kummerU_negZeros_none` (admission at line 316).
- P3: `kummerU_zeros_in_a` (admission at line 326).

**[DLMF/Gamma/Inequalities.lean](DLMF/Gamma/Inequalities.lean) — 1.**

- P3: `Gamma_ratio_norm_le` (admission at line 761).

**[DLMF/Gamma/Integrals.lean](DLMF/Gamma/Integrals.lean) — 1.**

- P3: `mellin_barnes_selberg` (admission at line 1539).

**[DLMF/Hypergeometric/AnalyticProperties.lean](DLMF/Hypergeometric/AnalyticProperties.lean) — 1.**

- P2: `entire_regularized_parameters` (admission at line 94).

**[DLMF/Hypergeometric/Asymptotics.lean](DLMF/Hypergeometric/Asymptotics.lean) — 2.**

- P2: `large_denominator_shift_expansion` (admission at line 188).
- P3: `large_opposite_parameters_bessel` (admission at line 205).

**[DLMF/Hypergeometric/ConnectionFormulas.lean](DLMF/Hypergeometric/ConnectionFormulas.lean) — 1.**

- P3: `cubic_connection` (admission at line 1272).

**[DLMF/Hypergeometric/ContinuedFractions.lean](DLMF/Hypergeometric/ContinuedFractions.lean) — 3.**

- P3: `gauss_continued_fraction_limit` (admission at line 61).
- P3: `contiguous_continued_fraction_limit` (admission at line 68).
- P3: `derivative_continued_fraction_limit` (admission at line 75).

**[DLMF/Hypergeometric/Elementary.lean](DLMF/Hypergeometric/Elementary.lean) — 4.**

- P2: `value_neg_one_third` (admission at line 795).
- P2: `value_one_ninth` (admission at line 802).
- P2: `value_sixth_root` (admission at line 813).
- P2: `value_sixth_root_contiguous` (admission at line 825).

**[DLMF/Hypergeometric/Identities.lean](DLMF/Hypergeometric/Identities.lean) — 1.**

- P2: `whipple_7F6` (admission at line 1899).

**[DLMF/Hypergeometric/IntegralRepresentations.lean](DLMF/Hypergeometric/IntegralRepresentations.lean) — 2.**

- P3: `barnes_integral_one_sub` (admission at line 138).
- P3: `product_integral` (admission at line 245).

**[DLMF/OrthogonalPolynomials/Associated.lean](DLMF/OrthogonalPolynomials/Associated.lean) — 5.**

- P2: `besselPolynomial_finite_orthogonality` (admission at line 432).
- P2: `exceptionalLaguerre_orthogonality` (admission at line 691).
- P2: `exceptionalHermite_orthonormal` (admission at line 758).
- P3: `pollaczek_orthogonality` (admission at line 775).
- P2: `morsePolynomialFunction_orthogonality` (admission at line 889).

**[DLMF/OrthogonalPolynomials/BoundsZeros.lean](DLMF/OrthogonalPolynomials/BoundsZeros.lean) — 11.**

- P3: `jacobi_bernstein_bound` (admission at line 130).
- P3: `ultrasphericalPolynomial_bernstein_bound` (admission at line 342).
- P1: `laguerrePolynomialL_bound` (admission at line 347).
- P3: `hermitePolynomialH_bound` (admission at line 352).
- P3: `jacobi_turan` (admission at line 359).
- P2: `laguerrePolynomialL_turan` (admission at line 365).
- P3: `jacobi_positive_weighted_sum` (admission at line 408).
- P3: `jacobi_positive_sum` (admission at line 414).
- P3: `laguerrePolynomialL_positive_weighted_sum` (admission at line 422).
- P3: `jacobi_darboux_asymptotic` (admission at line 448).
- P3: `jacobi_weighted_bound` (admission at line 454).

**[DLMF/OrthogonalPolynomials/General.lean](DLMF/OrthogonalPolynomials/General.lean) — 1.**

- P4: `favard` (admission at line 275).

**[DLMF/OrthogonalPolynomials/GeneralIdentities.lean](DLMF/OrthogonalPolynomials/GeneralIdentities.lean) — 3.**

- P1: `monic_moment_determinant` (admission at line 531).
- P1: `monic_diagonal_moment_determinant` (admission at line 538).
- P1: `monic_offdiagonal_moment_determinant` (admission at line 545).

**[DLMF/OrthogonalPolynomials/Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean) — 3.**

- P2: `continuousHahn_orthogonal` (admission at line 152).
- P2: `meixnerPollaczek_orthogonality` (admission at line 160).
- P2: `continuousHahn_generating_function` (admission at line 1488).

**[DLMF/OrthogonalPolynomials/Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean) — 10.**

- P2: `legendre_dirichlet_mehler` (admission at line 880).
- P2: `legendre_product_integral` (admission at line 1559).
- P2: `legendre_singular_integral` (admission at line 2230).
- P2: `ultrasphericalPolynomial_product_integral` (admission at line 2693).
- P2: `legendre_bessel_square_integral` (admission at line 3085).
- P2: `laguerrePolynomialL_product_laplace_transform` (admission at line 3561).
- P2: `ultrasphericalPolynomial_dirichlet_integral` (admission at line 3587).
- P2: `jacobi_double_laplace_integral` (admission at line 3599).
- P2: `laguerrePolynomialL_double_laplace_integral` (admission at line 3608).
- P1: `laguerrePolynomialL_bessel_integral` (admission at line 3615).

**[DLMF/OrthogonalPolynomials/Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean) — 4.**

- P2: `jacobi_mehler_heine` (admission at line 516).
- P1: `laguerrePolynomialL_mehler_heine` (admission at line 522).
- P1: `hermite_even_mehler_heine` (admission at line 529).
- P1: `hermite_odd_mehler_heine` (admission at line 536).

**[DLMF/OrthogonalPolynomials/Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean) — 3.**

- P1: `diskPolynomial_polar` (admission at line 50).
- P2: `diskPolynomial_orthogonal` (admission at line 95).
- P2: `trianglePolynomial_orthogonal` (admission at line 103).

**[DLMF/OrthogonalPolynomials/QFamilies.lean](DLMF/OrthogonalPolynomials/QFamilies.lean) — 9.**

- P2: `qHahn_orthogonal` (admission at line 121).
- P2: `littleQJacobi_orthogonal` (admission at line 129).
- P3: `qLaguerre_orthogonal` (admission at line 135).
- P2: `stieltjesWigert_orthogonal` (admission at line 142).
- P3: `askeyWilson_orthogonal` (admission at line 196).
- P3: `qGegenbauer_orthogonal` (admission at line 202).
- P2: `continuousQHermite_orthogonality` (admission at line 210).
- P2: `askeyWilson_difference_equation` (admission at line 840).
- P3: `askeyWilson_asymptotic` (admission at line 855).

**[DLMF/OrthogonalPolynomials/Series.lean](DLMF/OrthogonalPolynomials/Series.lean) — 9.**

- P2: `jacobi_generating_function` (admission at line 145).
- P2: `ultrasphericalPolynomial_connection` (admission at line 656).
- P2: `monomial_ultrasphericalPolynomial_expansion` (admission at line 663).
- P2: `mehler_formula` (admission at line 812).
- P2: `legendre_addition` (admission at line 823).
- P2: `ultrasphericalPolynomial_linearization` (admission at line 833).
- P3: `jacobi_brafman_generating_function` (admission at line 1117).
- P2: `jacobi_weighted_generating_function` (admission at line 1126).
- P2: `jacobi_adjacent_generating_function` (admission at line 1133).

**[DLMF/OrthogonalPolynomials/Topics.lean](DLMF/OrthogonalPolynomials/Topics.lean) — 4.**

- P2: `jacobiPolynomialP_connection` (admission at line 42).
- P3: `vietoris_inequality` (admission at line 242).
- P3: `ultrasphericalPolynomial_cesaro_nonneg` (admission at line 248).
- P4: `irrational_riemannZeta_three` (admission at line 252).

**[DLMF/OrthogonalPolynomials/UnitCircle.lean](DLMF/OrthogonalPolynomials/UnitCircle.lean) — 3.**

- P3: `verblunsky_theorem` (admission at line 493).
- P2: `szegoAskey_orthogonal` (admission at line 499).
- P3: `szegoAskeyQ_orthogonal` (admission at line 506).

**[DLMF/OrthogonalPolynomials/Wilson.lean](DLMF/OrthogonalPolynomials/Wilson.lean) — 4.**

- P3: `wilson_orthogonal` (admission at line 171).
- P3: `continuousDualHahn_orthogonality` (admission at line 179).
- P2: `wilson_generating_function` (admission at line 379).
- P2: `continuousDualHahn_generating_function` (admission at line 386).

**[DLMF/Partitions.lean](DLMF/Partitions.lean) — 3.**

- P4: `ramanujan_mod_five` (admission at line 48).
- P4: `ramanujan_mod_seven` (admission at line 52).
- P4: `ramanujan_mod_eleven` (admission at line 56).

**[DLMF/QSeries/Identities.lean](DLMF/QSeries/Identities.lean) — 1.**

- P2: `ramanujan_1psi1` (admission at line 354).

**[DLMF/Selberg/Applications.lean](DLMF/Selberg/Applications.lean) — 3.**

- P4: `siegel_inequality` (admission at line 77).
- P4: `hasse_davenport` (admission at line 366).
- P4: `selberg_finite_field` (admission at line 393).

**[DLMF/SphericalHarmonics/Basic.lean](DLMF/SphericalHarmonics/Basic.lean) — 1.**

- P3: `harmonicHomogeneous_orthogonal` (admission at line 98).

**[DLMF/SphericalHarmonics/Theorems.lean](DLMF/SphericalHarmonics/Theorems.lean) — 5.**

- P3: `spherical_addition` (admission at line 44).
- P3: `funk_hecke` (admission at line 56).
- P3: `ultrasphericalPolynomial_addition` (admission at line 71).
- P1: `poissonKernelBall_reproduces` (admission at line 89).
- P1: `su2_covers_so3` (admission at line 103).


## Whittaker corrections and the first prioritized proof batch (2026-10-18)

This implementation supersedes the F and P1 statuses in the preceding admission
review and its historical line-number inventory. All eleven P1 proofs are now
complete. The source census is **158 admitted proofs in 38 files**, down from
169 in 39 files. No new admission or axiom was introduced, and the five repaired
Whittaker transform identities are still among those 158 admissions.

### Whittaker statement corrections

[Whittaker.lean](DLMF/Confluent/Whittaker.lean) now defines
`regularizedWhittakerM κ μ z` using `regularizedHGFun`. The proved bridge
`regularizedWhittakerM_eq_div_Gamma` identifies it with
`whittakerM κ μ z / Gamma (1 + 2 * μ)` away from Gamma poles. The definition retains
the same principal complex power and exponential prefactor.

The five false transform statements identified in the review were corrected in
[Integrals.lean](DLMF/Confluent/Integrals.lean):

- `mellin_whittakerM` and `cosine_whittakerM` use regularized input `M`.
- `bessel_whittakerM` uses regularized input and output `M`, with the corresponding
  Gamma quotient removed.
- `bessel_whittakerM_W` uses regularized input `M` instead of the ordinary quotient.
- `bessel_whittakerW_M` uses regularized output `M`; the output Gamma denominator
  is absorbed into that regularization.

Their parameter and convergence hypotheses were retained. These changes repair
the exceptional-parameter errors rather than excluding those parameters. The five
transform proofs remain future work; the regularization bridge has no `sorryAx`
dependency.

### Completed P1 proofs

- [Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean):
  `laguerrePolynomialL_mehler_heine`, `hermite_even_mehler_heine`, and
  `hermite_odd_mehler_heine`. A complex-argument regularized Laguerre limit handles
  both Hermite parity formulas, including the zero argument.
- [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean):
  `laguerrePolynomialL_bessel_integral`, from the regularized Bessel integral and Kummer
  transformation, with explicit real-square-root normalization.
- [BoundsZeros.lean](DLMF/OrthogonalPolynomials/BoundsZeros.lean):
  `laguerrePolynomialL_bound`, first at parameter zero through the positive
  Hermite-square cosine transform, then for all nonnegative parameters through
  nonnegative Laguerre connection coefficients.
- [GeneralIdentities.lean](DLMF/OrthogonalPolynomials/GeneralIdentities.lean):
  `monic_moment_determinant`, `monic_diagonal_moment_determinant`, and
  `monic_offdiagonal_moment_determinant`. Column replacement, orthogonality and a
  corner-minor expansion yield the norm and next-to-leading coefficient formulas.
  This file now has no admissions.
- [Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean):
  `diskPolynomial_polar`, through reflected finite Jacobi coefficients and degree
  exchange under conjugation. The existing nonnegative-radius hypothesis is
  retained, although the proof also works for negative radii.
- [Theorems.lean](DLMF/SphericalHarmonics/Theorems.lean):
  `poissonKernelBall_reproduces` and `su2_covers_so3`. The first uses TauCeti’s
  Poisson extension and Dirichlet uniqueness, matching the unnormalized kernel to
  surface area times the normalized kernel. The second transports TauCeti’s Spin
  cover and proves that its kernel is exactly the two specified matrices.

The completed statements retain their original hypotheses and normalizations.
The remaining admissions in these areas include the Jacobi Mehler–Heine limit,
triangle-polynomial orthogonality and norms, spherical addition, Funk–Hecke and
Gegenbauer addition. The preceding P2–P4 analysis continues to apply; the corrected
Whittaker transforms are now viable proof targets using regularized confluent
integrals and Bessel transforms.

### Validation

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,573 jobs. Direct `lake env lean` checks passed for all nine changed Lean files
and for `Main.lean`. An axiom audit of the eleven completed former admissions
and the new Whittaker regularization bridge reports only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. The source admission census
and `git diff --check` were also checked. Dependency pins, toolchain, shared
`.lake` link, and `.lake/build-DLMF` setting were unchanged by this batch.


## Finite identities priority batch (2026-10-18)

All eight targets in the next proposed P2 batch are proved. The source census is
now **150 admitted theorem proofs in 37 files**, down from 158 in 38 files at the
end of the first prioritized batch. No theorem statement was corrected or
restricted in this batch, and no admission or axiom was added.

### Completed statements

- [Relations.lean](DLMF/Confluent/Relations.lean): `kummerM_besselI_sum` and
  `kummerM_besselI_sum_neg`. This module now has no admissions.
- [ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean): `kummerM_product`
  and `whittakerM_product`.
- [Series.lean](DLMF/OrthogonalPolynomials/Series.lean):
  `monomial_ultrasphericalPolynomial_expansion`, `ultrasphericalPolynomial_connection` and
  `ultrasphericalPolynomial_linearization`.
- [Topics.lean](DLMF/OrthogonalPolynomials/Topics.lean): `jacobiPolynomialP_connection`.

### Proof structure and exceptional parameters

The two Kummer–Bessel identities are first proved in a normalized finite `₀F₁`
form. Reciprocal Gamma functions make its coefficients entire in the order
parameter. A finite contiguous-relation induction proves the formula on a
parameter half-plane, and the complex identity principle extends it to every
order. The original ordinary-Kummer statements follow under their original
nonpole assumptions. Kummer transformation gives the negative-shift formula in
the entire `₀F₁` form before conversion back to Bessel I, avoiding a branch change
at a negated complex argument.

The Kummer product is proved by showing that its left side has zero derivative
everywhere, using contiguous relations, and evaluating the constant at zero.
The Whittaker product then follows from the Kummer transformation and explicit
cancellation of its exponential and complex-power prefactors.

The new finite Pochhammer inversion and triangular sum regrouping yield the
Gegenbauer monomial expansion. Pochhammer convolution gives its connection
formula. The Jacobi inverse coefficient matrix is treated with a regular head
term rather than division by `α + β + 1`; consequently the original
`α + β = -1` cases are retained. Substitution into the finite Jacobi series gives
the displayed terminating `₃F₂` connection coefficients. The Gegenbauer
linearization proof checks the interior and two endpoint coefficient recurrences,
uses induction when one degree is smaller, and then exchanges the two degrees.
The degree-zero and equal-degree cases are included.

### Validation and remaining work

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,573 jobs. Direct Lean checks passed for the four changed Lean files and for
`Main.lean`. An axiom audit of all eight completed former admissions and the
main new inverse/regularized lemmas reports only `propext`, `Classical.choice`
and `Quot.sound`, with no `sorryAx`. The source census and `git diff --check`
were also checked. This batch leaves the dependency pins, toolchain, shared
`.lake` link and build directory unchanged.

The five corrected Whittaker transforms remain admitted. Other nearby remaining
work includes the classical polynomial integral identities, first-parameter
addition formulas with their convergence arguments, Jacobi generating functions,
Mehler’s formula and the remaining Jacobi Mehler–Heine limit. Their P2 ordering in
the earlier review still applies after removal of these eight finite identities.


## Further admission priorities (2026-10-19)

This review follows the completed eight-proof finite-identity batch. A fresh scan
of Lean sources confirms **150 admissions in 37 files**: 65 confluent, 56
orthogonal-polynomial, 14 hypergeometric, four spherical-harmonic, two Bessel,
two Gamma, one q-series, three partition and three Selberg-application admissions.
There are no admissions in `ToMathlib`, `DLMF/Airy` or `DLMF/Painleve` in this census.
This is a count of the present formalized statements, not a claim that those
subjects or their reference chapters have complete coverage.

The Mathlib and TauCeti pins are unchanged from the preceding review. The
shortlist below was compared with their checked-out sources. No direct upstream
replacement was found for these target statements. The recommended work now
consists mainly of new finite coefficient arguments, explicit changes of
variables, and justified integration or summation using proved APIs.

### Recommended next batch: six admissions

The order below starts with the most concrete small target, groups the finite
moment calculations, and keeps the Morse result after its Bessel-polynomial
prerequisite. These are estimates of feasibility, not completed target proofs.

1. **`jacobi_adjacent_generating_function`** in
   [Series.lean](DLMF/OrthogonalPolynomials/Series.lean).
   This can be separated from the general Jacobi generating function. For
   `Re β > -1`, the proved `jacobi_raise_beta` and
   `ultrasphericalPolynomial_eq_jacobiPolynomialP` give the coefficient identity

   `(2β+2)_{n+1}/(β+1)_{n+1} P_{n+1}^{(β+1,β)}(x)
   = C_{n+1}^{β+3/2}(x) + C_n^{β+3/2}(x)`.

   This exact complex-parameter identity was proved in a temporary Lean probe,
   retaining the original parameter range. Summing the two consecutive
   Gegenbauer sequences with the already-proved
   `ultrasphericalPolynomial_generating_function`, and handling degree zero separately,
   should prove the admission without a new convergence estimate. This is the
   strongest immediate candidate. Expected effort: small.

2. **`laguerrePolynomialL_product_laplace_transform`** in
   [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean).
   Expand both polynomials with `laguerrePolynomialL_eq_sum_coeff`, integrate their
   finitely many Gamma moments using
   `integrableOn_cpow_mul_cexp_neg` and
   `DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi`, and resum into the terminating
   Gauss polynomial on the right. The existing one-polynomial
   `laguerrePolyL_laplace_aux` is a checked model for the complex Laplace rate
   and its principal powers. The coefficient reduction is the main new step.
   Retain `Re z > -1` and `z ≠ 0`; the terminating Gauss argument `z⁻²` need not
   be inside the unit disk. Expected effort: moderate.

3. **`laguerrePolynomialL_double_laplace_integral`**, in the same file.
   Expand the finite power in the integrand. Odd cosine moments vanish and
   even cosine moments against `sin^(2α)` reduce to Beta integrals; the radial
   Gaussian moments are Gamma integrals after `u = r²`. Resumming should give
   the existing finite Laguerre expansion. The proved trigonometric Beta
   integrability and `integral_sin_rpow_aux` provide a starting point, but the
   cosine moments and the radial change of variables must still be written.
   Include `x = 0` and the singular, integrable angular weights when
   `-1/2 < α < 0`. Expected effort: moderate.

4. **`jacobi_double_laplace_integral`**, in the same file.
   Use the same angular moments, a finite multinomial expansion, and the
   radial Beta integral after `u = r²`. The hypotheses `α > β > -1/2` ensure
   integrability of both endpoint weights and nonvanishing of the displayed
   normalization. The remaining algebra can be compared with
   `jacobi_finite_sum` or `jacobi_binomial_sum`. This shares useful lemmas with
   the preceding target and has no infinite-series interchange. Expected
   effort: moderate, with more coefficient algebra than the Laguerre case.

5. **`besselPolynomial_finite_orthogonality`** in
   [Associated.lean](DLMF/OrthogonalPolynomials/Associated.lean).
   There is a direct finite-moment route, avoiding a new spectral theory.
   For each monomial degree `j ≤ m+n`, the substitution `u = 2/x` gives

   `∫₀∞ x^(a-2+j) exp(-2/x) dx = 2^(a-1+j) Γ(1-a-j)`.

   The existing assumption `a < 1 - 2 max(m,n)` makes every such Gamma
   moment convergent. Expand the finite Bessel polynomials, then use
   terminating summation or their Rodrigues identity to establish vanishing
   and the stated diagonal norm. The already-proved reciprocal-variable
   Laguerre expression is another algebraic route, but its degree-dependent
   parameter prevents a direct application of ordinary Laguerre orthogonality.
   Expected effort: moderate.

6. **`morsePolynomialFunction_orthogonality`**, in the same file.
   After the preceding theorem, use `u = exp(x)/λ`. The product of the two
   Morse functions times `dx` becomes the Bessel-polynomial product with
   parameter `a = 2 - 2λ`, weight `u^(-2λ) exp(-2/u)`, and factor
   `2^(2λ-1)/(m! n!)`. The original degree assumptions imply `λ > 1/2` and
   exactly the finite Bessel orthogonality range. The Gamma/Pochhammer
   normalization then gives the stated norm. This route avoids a separate
   integration-by-parts argument for the Morse ODE. Expected effort: small
   to moderate after the Bessel theorem, including the change of variables.

Completing all six would reduce the census to 144. The first four are independent
of the last two; the last two should be implemented as one dependency chain.

### Following priorities

- **Jacobi Mehler–Heine** in
  [Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean). This would finish that
  file's remaining admission. Reuse the regularized Bessel identification,
  Gamma-ratio limit and the Tannery proof pattern in `Confluent/LargeA`, but
  supply a new uniform majorant for the terminating Jacobi series: both
  numerator parameters vary with the degree. The existing confluent limit
  is not an exact specialization of this limit. Expected effort: moderate
  to substantial; high mathematical value.
- **Disk and triangle orthogonality** in
  [Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean). The proved
  disk polar formula now makes the disk problem a polar-coordinate integral,
  angular Fourier orthogonality, and a radial Jacobi integral. For the triangle
  use `y = x u`, apply inner Jacobi orthogonality if the inner degrees differ,
  and outer Jacobi orthogonality if they agree. These are good contained
  targets, with the remaining work concentrated in change of variables,
  integrability and boundary handling. They would finish this file.
- **Continuous Hahn and continuous dual Hahn generating functions**, followed
  by **Wilson's generating function**. Use `hasSum_kummerM` or the convergent
  Gauss/binomial series, their Cauchy products, and finite terminating
  coefficient transformations. They do not require the admitted
  orthogonality integrals. Continuous Hahn has entire Kummer factors and
  therefore avoids the Gauss disk restriction. A finite coefficient
  transformation remains to be proved; the new Kummer product theorem alone
  does not supply it.
- **Legendre addition and its product integral**. Prove the finite addition
  theorem in [Series.lean](DLMF/OrthogonalPolynomials/Series.lean), then integrate
  over the angular variable to prove `legendre_product_integral`. This is a
  useful two-admission chain. The newly proved Gegenbauer linearization
  expands a product at the same argument; it is not this angular addition
  theorem. The Gegenbauer product integral is a related further development.
- **The Legendre singular integral**. Polynomial divided differences on each
  side of `t = x` remove the apparent singularity. Finite integration and the
  Legendre recurrence can then identify the harmonic-number eigenvalue. This
  is more contained than the Dirichlet–Mehler integral with a genuine
  singular endpoint.
- **Mehler's Hermite formula**. The Hermite generating function, finite product
  formula and Gaussian integrals provide good prerequisites. It remains a
  bilinear series theorem, requiring an actual summability/interchange proof;
  an L² expansion alone would not establish the stated pointwise `HasSum`.
- **Whipple's terminating `7F6` transformation**. The proved Pfaff–Saalschütz
  theorem and finite triangle-sum machinery make a double-sum proof a sensible
  independent algebraic project. It has no convergence obstacle, but the
  terminating coefficient transformation is still substantial.
- **Further orthogonality**. Continuous Hahn can use the proved four-Gamma
  Barnes lemma; Meixner–Pollaczek needs exponentially tilted Gamma moments
  with absolute-integrability bounds. The existing positive-real-frequency
  Fourier moment is a starting point, not yet the exponential tilt. Among
  q-families, prioritize finite q-Hahn, Stieltjes–Wigert, little-q-Jacobi and
  continuous q-Hermite before Askey–Wilson. Stieltjes–Wigert reduces to Gaussian
  moments under `x = exp u`; TauCeti's log-normal moments offer an alternative
  once the density normalization is matched.

### Confluent priorities and dependency chains

There are still 65 confluent admissions, but several Whittaker targets are
adapters whose Kummer prerequisites are also admitted. They should be counted
as completed only once the whole chain has no `sorryAx` dependency.

The most useful first transform pair is `mellin_regularizedHGFun_exp` followed
by the corrected `mellin_whittakerM`. The first needs a boundary Gauss summation
argument with absolute integrability, including exceptional second parameters;
the second follows by substituting the regularized Whittaker definition and
combining positive-real powers. The already-proved Laplace transform has a
strict half-plane hypothesis and cannot simply be specialized to its boundary.
Next consider `laplace_kummerU` followed by `laplace_whittakerW`, with parameter
continuation where the original hypotheses do not permit a direct Euler
integral proof. The five repaired Whittaker transforms are now correctly
formulated, but their full proof batch still includes cosine/Bessel transforms
and is larger than five normalization adapters.

The four first-parameter Kummer addition series and their four Whittaker
counterparts form another useful chain. The first M identity can use a
binomial generating function with `t = y/(x+y)`; the stated real-part bound
implies `‖t‖ < 1`. Its exponential companion should follow by Kummer
transformation. The U series need their own summability and continuation
arguments. Do not infer the infinite Kummer–Bessel expansions from the recently
proved finite expansions: the infinite sums still need majorants and justified
rearrangements.

For local U behavior, start with `kummerU_nat_denom` and derive the resonant
logarithmic estimates from it. This is a six-admission development with the
five remaining small-argument estimates. The parameter-continuation formulas
are proved, but differentiation at integer parameters and convergence of the
logarithmic series still have to be formalized. The final nonpositive-real-part
bound also uses the unpunctured neighborhood of zero, so its totalized value
at zero matters.

The joint entire-parameter Gauss theorem remains useful but is not a quick
consequence of the proved analyticity along entire curves. The Mathlib
summable-holomorphic-series theorem currently used locally has a one-complex-
variable domain. The stated theorem is Fréchet differentiability on
`ℂ × ℂ × ℂ`; it needs a multivariable argument or locally uniform control of
partial derivatives. Keep that work tied to this special-function result.

### Work to defer

The earlier cautions continue to apply to the sharp polynomial inequalities,
positivity sums, zero-counting and complex zero-location theorems, transition
asymptotics and simultaneous large-parameter estimates, and continued-fraction
limits. Laguerre Turán is a more contained inequality target, but its precise
unnormalized form still needs a positivity identity. Neither the new connection
formulas nor generic Sturm comparison automatically supplies these inequalities.
The Barnes–Selberg integral, Wilson/Askey–Wilson orthogonality, general Favard,
Verblunsky and the spherical-harmonic bridge remain substantial infrastructure
projects. The partition congruences, Apéry irrationality, finite-field Selberg,
Hasse–Davenport and the general Siegel inequality remain low priorities under
the project's special-functions focus.

### Verification and scope of this review

A temporary Lean probe in `/tmp/AAR-next-review/AdjacentCoefficient.lean` proved
the exact adjacent-Jacobi coefficient identity above. Its axiom audit reports
only `propext`, `Classical.choice` and `Quot.sound`. A separate successful probe,
`/tmp/AAR-next-review/Prerequisites.lean`, audited 21 supporting declarations,
including the recent connection/linearization results, the needed finite
expansions and integral helpers, the Jacobi orthogonality and disk polar formula,
the confluent Tannery limit, Kummer summability, Barnes moments and
Pfaff–Saalschütz. All 21 likewise have no `sorryAx` dependency.

These checks validate the named prerequisites and one finite coefficient
prototype, not the proposed complete target proofs. The extra TauCeti log-normal
moment API was inspected at source level only; it was not newly imported or
compiled in this review. Only `README.md` and `REVIEW.md` were edited in the
project. No admission was removed, and no Lean source, theorem statement,
dependency pin or shared build configuration was changed. Documentation links,
the source census and `git diff --check` were checked; no project rebuild was
needed for these documentation-only changes.


## Six-proof integral and orthogonality batch (2026-10-19)

All six targets recommended in the preceding review are implemented. The source
census is now **144 admissions in 37 files**, down from 150. All six original
theorem statements, parameter restrictions, branches and normalizations are
unchanged. No admission or axiom was introduced.

### Completed statements

- [Series.lean](DLMF/OrthogonalPolynomials/Series.lean):
  `jacobi_adjacent_generating_function`.
- [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean):
  `laguerrePolynomialL_product_laplace_transform`,
  `laguerrePolynomialL_double_laplace_integral`, and
  `jacobi_double_laplace_integral`.
- [Associated.lean](DLMF/OrthogonalPolynomials/Associated.lean):
  `besselPolynomial_finite_orthogonality` and
  `morsePolynomialFunction_orthogonality`.

### Proofs and boundary cases

The adjacent Jacobi generating function uses the proved finite coefficient
identity from the review. Mathlib's shifted-series theorem then combines two
consecutive Gegenbauer series. Degree zero is included explicitly, and no
additional convergence restriction was needed.

For the Laguerre product transform, finite Gamma moments show how a polynomial
Laplace integral changes under a complex scaling. This transports Laguerre
orthogonality to a complex rate with positive real part. Expanding both factors
in the scaled Laguerre basis contracts the double sum to its diagonal; those
coefficients are precisely the terminating Gauss coefficients. This retains
`Re z > -1` and `z ≠ 0`, including transformed arguments outside the unit disk.

The two double-integral proofs share a homogeneous angular integral derived
from the proved Gegenbauer Laplace representation. The angle of
`(x + i y)²` identifies its normalized symmetric Jacobi polynomial, and the
finite binomial formula produces the homogeneous coefficients. The radial
integrals are Gaussian Gamma moments for Laguerre and square-substituted Beta
moments for Jacobi. Integrability of the radial terms is proved before finite
termwise integration. The angular endpoint weights retain the full allowed
range above `-1/2`. The Laguerre case includes `x = 0`; the Jacobi case allows
every real angle, including vanishing half-angle sine or cosine.

Finite Bessel orthogonality follows from a useful new monomial moment formula:
for `a + j + m < 1`,

`∫₀∞ y_m(x;a) x^j x^(a-2) exp(-2/x) dx
 = 2^(a+j-1) Γ(1-a-j-m) (-j)_m`.

Mathlib's reciprocal-power substitution proves the reciprocal Gamma moments and
their integrability. The finite Pochhammer Vandermonde convolution gives the
formula without dividing by a possibly singular denominator parameter. It
vanishes when `j < m`; the top coefficient gives the squared norm. The original
strict finite-family restriction guarantees convergence throughout, and the
zero-degree norm is included.

The Morse substitution is `u = exp(x)/λ`. Its product integral becomes
`2^(2λ-1)/(m! n!)` times the finite Bessel product integral at `a = 2 - 2λ`.
The original degree assumptions imply `λ > 1/2` and the required Bessel range.
Positive-real complex-power identities and Gamma recurrences give the original
Morse normalization.

### Validation and remaining work

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,573 jobs. Direct `lake env lean` checks passed for the three changed Lean
files and `Main.lean`. The integrated axiom audit of all six completed former
admissions and eight supporting declarations reports only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.

The six theorem statements were compared byte-for-byte with their versions
at the start of the batch. The source census, documentation links and
`git diff --check` passed. Dependency pins, toolchain, shared `.lake` link and
build directory are unchanged. Temporary prototypes and validation logs are
under `/tmp/AAR-six-batch`; no scratch Lean file was added to the project.

The three changed files retain five, six and three admissions respectively.
Their remaining targets are the other Jacobi generating functions, Mehler and
Legendre addition; the six Legendre/Gegenbauer integral identities; and
exceptional Laguerre, exceptional Hermite and Pollaczek orthogonality.
The five previously corrected Whittaker transforms remain admitted. The
following-priority analysis in the preceding review still applies after removal
of these six targets.


## Jacobi endpoint limit and multivariate orthogonality (2026-10-19)

The next three prioritized admissions are proved:

- `jacobi_mehler_heine` in
  [Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean), DLMF 18.11.5.
- `diskPolynomial_orthogonal` in
  [Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean), DLMF 18.37.2.
- `trianglePolynomial_orthogonal` in the same file, DLMF 18.37.8.

The source census decreases from **144 to 141 admissions in 35 Lean files**.
Both changed modules are now admission-free. All three theorem statements,
parameter ranges, normalizations and integral domains are unchanged. In
particular, the Jacobi result retains both original parameter assumptions and
the multivariate results retain the full range of integrable endpoint weights.

### Proofs

The Jacobi argument supplies the previously missing uniform majorant for two
varying numerator parameters. For positive degree `n`, the factor
`|(-n)_k/n^k|` is at most one; for `k ≤ n`,
`|(n+c)_k/n^k| ≤ (2+|c|)^k`. Terms with `k > n` vanish. A bounded scaled
argument therefore gives an entire regularized Bessel-series majorant, and
Mathlib's Tannery theorem justifies passing the limit through the sum.
The existing Gamma-ratio limit handles `n^(-α)`. Continuity of sinc gives
`n²(1-cos(z/n))/2 → z²/4`, and the positive-real Bessel normalization gives
the original conclusion. The useful auxiliary result
`jacobi_mehler_heine_regularized` permits an arbitrary complex second parameter
and a convergent complex scaled-argument sequence.

For the disk, Mathlib's polar-coordinate formula reduces the integral to a
product of radial and angular factors. Distinct integral Fourier frequencies
have zero angular integral. Equal frequencies have equal absolute differences
of degrees and distinct minimum degrees; `t = r²` gives the shifted Jacobi
orthogonality integral with weight `(1-t)^α t^|m-n|`.

For the triangle, the map `(x,u) ↦ (x,xu)` has determinant `x` and maps the open
unit square bijectively to the stated open triangle. Unequal inner degrees give
zero by Jacobi orthogonality in `u`. Equal inner degrees give distinct outer
degrees and Jacobi orthogonality in `x` with second parameter
`β+γ+2n+1`. Mathlib's change-of-variables and separated-product formulas apply
directly to the totalized integrals, so no extra integrability assumptions are
introduced. The geometric helpers are private; `jacobi_unit_orthogonal` exposes
the reusable shifted Jacobi result.

### Validation and next priorities

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,573 jobs. Direct `lake env lean` checks passed for both changed Lean files and
`Main.lean`. The integrated transitive axiom audit of the three former admissions,
`jacobi_mehler_heine_regularized` and `jacobi_unit_orthogonal` reports only
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.

All three theorem statements were compared byte-for-byte with the versions at
the start of this batch. The affected-source admission scan and
`git diff --check` passed. The source census excludes the explanatory occurrence
of the word `sorry` in the documentation header of `Hypergeometric/Elementary`.
Dependency pins, toolchain, shared `.lake` link and build directory are unchanged.
Working proofs and validation logs are under `/tmp/AAR-next-batch`; no scratch
file was added to the project.

The next candidates are the continuous Hahn, continuous dual Hahn and Wilson
generating functions, followed by the Legendre addition/product-integral chain,
as discussed in the preceding priority review. The five previously corrected
Whittaker transforms remain admitted.


## Generating functions and Legendre identities (2026-10-19)

All six targets in the latest recommended batch are proved. The source census
is **135 admissions in 35 Lean files**, down from 141. Orthogonal polynomials
now account for 41 admissions; the other subject counts are unchanged. All six
original theorem statements, parameter ranges, normalizations and integral
interpretations are unchanged. No admission or axiom was introduced.

### Completed statements

- `continuousDualHahn_generating_function` and `wilson_generating_function` in
  [Wilson.lean](DLMF/OrthogonalPolynomials/Wilson.lean), DLMF 18.26.19 and 18.26.18.
- `continuousHahn_generating_function` in
  [Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean), DLMF 18.23.6.
- `legendre_addition` in
  [Series.lean](DLMF/OrthogonalPolynomials/Series.lean), DLMF 18.18.9.
- `legendre_product_integral` and `legendre_singular_integral` in
  [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean), DLMF 18.17.6 and
  18.17.44.

### Proofs

[FiniteConvolution.lean](DLMF/Hypergeometric/FiniteConvolution.lean) derives a
terminating `3F2` transformation from Chu–Vandermonde and finite binomial
moments. Continuous dual Hahn uses it directly; continuous Hahn specializes
one upper parameter to a reflected denominator parameter. The latter
reflection is cancelled only against denominators already regular under the
original hypotheses. Neither proof divides by an upper-parameter Pochhammer
symbol.

Wilson uses a balanced terminating `4F3` coefficient transformation. Euler's
finite convolution expands two upper Pochhammer factors, Mathlib's triangular
sum reindexing reverses the order, and the proved Pfaff–Saalschütz theorem
evaluates the inner sum. Reflected factors then give the convolution of the
two Gauss coefficient sequences. This is a finite balanced `4F3` transformation;
the separate admitted Whipple `7F6` theorem is not used or discharged.

The generating functions follow from the proved convergence of their binomial,
Kummer or Gauss factors and the absolutely summable Cauchy-product theorem.
The existing OP `hasSum_scalar_convolution` interface is retained as an adapter
to the helper in the earlier hypergeometric import layer. All three generating
functions retain their original complex arguments and upper parameters.

[LegendreAddition.lean](DLMF/OrthogonalPolynomials/LegendreAddition.lean) proves
derivative ladders and the differentiated Legendre equation. Their bilinear
identities give the degree recurrence of the finite angular kernel. The first
two kernels identify it with `P_n(xy+st cos φ)` whenever `s²=1-x²` and
`t²=1-y²`. The proof handles index zero, both top indices and the vanishing tail
explicitly, without division by `s` or `t`. The derivative/Jacobi normalization
gives the original addition theorem for every real angle. Integrating its
finite cosine sum proves the product integral, since every positive integer
cosine frequency has zero integral on `[0,π]`.

[LegendreSingular.lean](DLMF/OrthogonalPolynomials/LegendreSingular.lean) proves
interval integrability of `(P_n(x)-P_n(t))/|x-t|` by matching it with the continuous
divided slope on either side of `t=x`, up to sign. The value at the diagonal
remains the original totalized zero. Splitting at `x` and applying the Legendre
derivative ladders evaluates the signed correction term in the degree
recurrence. The resulting recurrence gives `2 H_n P_n(x)`, including degrees
zero and one. No principal-value interpretation or extra integrability
hypothesis is needed.

### Remaining priorities

The four target files retain two, two, four and four admissions in `Hahn`,
`Wilson`, `Series` and `Integrals`, respectively. Useful next polynomial targets
are Mehler's Hermite formula, the remaining Jacobi generating functions, and
continuous Hahn orthogonality using the proved Barnes moments. The confluent
transform pairs and integer-parameter U expansion remain the next substantial
analytic batches. The earlier cautions about convergence, exceptional parameters,
sharp bounds and the more foundational projects continue to apply.

### Validation

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,579 jobs. Direct `lake env lean` checks passed for all nine changed Lean
modules and `Main.lean`. The three new support modules contain no admissions
and their direct checks emit no source warnings.

The transitive axiom audit of all six former admissions and nine supporting
results reports only `propext`, `Classical.choice` and `Quot.sound`. A broader
audit of 5,155 publicly named AAR theorems finds exactly 135 depending on
`sorryAx`; these match the 135 explicit source admissions, with no additional
completed public theorems depending on admissions and no unexpected axioms.

All six theorem statements were compared byte-for-byte with the working-tree
versions saved before this batch. The affected-source admission scan,
documentation references and `git diff --check` passed. Dependency pins,
toolchain, shared `.lake` link and project build directory are unchanged.
Temporary proof prototypes, statement snapshots, direct-check logs and the
axiom-audit script and log are under `/tmp/AAR-six-priority`; no scratch file
was added to the project.


## Confluent additions, boundary transforms and Mehler (2026-10-19)

This batch removes eleven admissions, reducing the source census from 135 in
35 files to **124 in 34 files**. Confluent has 55 remaining admissions and
OrthogonalPolynomials has 40. All 231 Lean sources under `DLMF/` and `ToMathlib/`
were included in the census. Every original theorem statement in this batch is
unchanged, including its complex parameters, convergence domain, principal
branch and regularization. No new admission or axiom was introduced.

### Completed statements

- `kummerM_addition_shift_a`, `kummerM_addition_exp_shift_a`,
  `kummerU_addition_shift_a` and `kummerU_addition_exp_shift_a`, DLMF 13.13.3,
  13.13.5, 13.13.9 and 13.13.11, in
  [ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean).
- Their four Whittaker counterparts `whittakerM_addition_shift_kappa`,
  `whittakerM_addition_exp_shift_kappa`, `whittakerW_addition_shift_kappa` and
  `whittakerW_addition_exp_shift_kappa`, DLMF 13.26.3, 13.26.6, 13.26.9 and
  13.26.12, in the same file. `ProductsAddition.lean` is now admission-free.
- `mellin_regularizedHGFun_exp` and `mellin_whittakerM`, DLMF 13.10.5 and
  13.23.3, in [Integrals.lean](DLMF/Confluent/Integrals.lean).
- `mehler_formula`, DLMF 18.18.28, in
  [Series.lean](DLMF/OrthogonalPolynomials/Series.lean).

[MobiusTaylor.lean](DLMF/Confluent/MobiusTaylor.lean) proves the Taylor expansions
of `(1-v)^(-s) F(x/(1-v))` on the unit disk using the contiguous differential
relations. The coefficient recurrence allows zeros and retains terminating
numerator parameters. The original addition hypotheses imply `|y/(x+y)| < 1`.
For Tricomi U, the transformed argument stays on the slit plane throughout that
disk. Explicit power-prefactor lemmas verify the principal branches in all four
Whittaker adapters. The proof uses no parameter division to exclude a terminating
series.

[Boundary.lean](DLMF/Hypergeometric/Boundary.lean) extends Gauss summation to all
regularized denominator parameters. At a negative integral denominator, its zero
initial coefficients are removed before applying ordinary Gauss summation to the
shifted tail. The reciprocal Gamma recurrence and reflected Pochhammer factors handle
removable singularities without cancelling an upper-parameter zero. The Mellin
proof bounds the absolute integral of each confluent-series term by its Gamma
moment. The proved Gamma-ratio asymptotics give a summable majorant under exactly
the original strict convergence inequality, justifying termwise integration.
Combining real-positive powers and exponential factors then gives the Whittaker
specialization, including exceptional second parameters.

[Mehler.lean](DLMF/OrthogonalPolynomials/Mehler.lean) proves holomorphy and a
first-order differential equation for the closed Gaussian kernel. Mathlib's
Taylor theorem gives a convergent coefficient sequence. The differential equation
determines that sequence from its constant coefficient, and the Hermite recurrence
verifies the same relation for the normalized polynomial products. The low-degree
cases are checked separately. The support theorem allows arbitrary complex spatial
arguments; the existing public theorem retains its real arguments. The existing
scalar-series uniqueness and monomial-shift helpers were moved unchanged into
[ScalarSeries.lean](DLMF/OrthogonalPolynomials/ScalarSeries.lean) for use by both
`Series` and `Mehler`.

### Gamma and Bessel feasibility review

A new admission-free [RatioBounds.lean](DLMF/Gamma/RatioBounds.lean) proves
`Gamma_ratio_norm_le_nat` for every natural shift and nonnegative real initial
shift. Each factor of the Pochhammer product has norm at least `|z|`, and the
Gamma recurrence gives the sharp reciprocal-power bound. This proof is independent
of the admitted general inequality.

The four original Gamma and Bessel admissions remain:

- **`Gamma_ratio_norm_le` (5.6.8):** the natural-shift case is now proved, but the
  unrestricted real difference still needs a fractional-shift argument on the
  complex half-plane. Taking norms in the ordinary real Beta integral gives a
  bound involving `Re z`, which is insufficient for the stated `|z|` bound.
  A possible next route is a rotated Beta/Laplace contour: for `d=b-a≥1`,
  rotate the integral of `exp(-(z+a)t) (1-exp(-t))^(d-1)` to the ray opposite
  `arg z`. The elementary bound `|1-exp(-t)|≤|t|` for `Re t≥0` would then give
  the desired Gamma moment. The contour deformation and its principal-power
  and decay estimates remain to be formalized; this is a proposed route, not
  an available proved theorem.
- **`mellin_barnes_selberg` (5.13.5):** this is the eight-Gamma de Branges–Wilson
  integral, with a two-Gamma denominator. The proved four-Gamma Barnes lemma
  does not evaluate it directly. A very-well-poised Barnes integral or an
  equivalent Wilson-weight evaluation remains necessary. Wilson orthogonality
  should follow this work, rather than be used to justify it circularly.
- **`besselJ_addition` (10.23.8):** the finite Legendre addition formula does
  not cover arbitrary complex Gegenbauer parameter. A plausible series route
  needs the finite Gegenbauer expansion of powers of the squared distance and
  absolute convergence of the resulting Bessel product expansion. Positive
  radii and nonzero distance must be retained in the power normalization.
- **`nicholson_integral` (AAR 4.13):** the existing Laplace integral for K does
  not by itself evaluate the product of Hankel functions represented on the
  left. A product-integral identity, its change of variables and absolute
  convergence estimates are still needed. Integer-order Y/K continuation is
  already proved in `SecondKind`; it is not the outstanding blocker. Arbitrary
  complex order must be retained.

No direct matching proved result was found in Mathlib or the pinned TauCeti
checkout for any of these four statements. Removing all four is mathematically
plausible, but none is a remaining specialization of the new eleven proofs.

### Next priorities

1. Finish the other confluent transform pair, `laplace_kummerU` followed by
   `laplace_whittakerW`. The first theorem allows unrestricted first parameter;
   its positive-real-part integral proof must be extended before the Whittaker
   adapter can count as completed.
2. Develop `kummerU_nat_denom` and the five remaining small-argument bounds.
   The integer-parameter logarithmic expansion remains a separate analytic
   development; the addition formulas above do not establish it.
3. Continue polynomial work with continuous Hahn orthogonality via the proved
   four-Gamma moments, then the three remaining Jacobi generating functions.
   Finite q-Hahn and Stieltjes–Wigert orthogonality remain separate targets.
4. For a Gamma/Bessel-focused batch, start with the fractional Gamma-ratio
   estimate and the convergent Gegenbauer/Bessel series. Keep the eight-Gamma
   integral and Nicholson product integral as dedicated projects.

### Validation

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,589 jobs. Direct `lake env lean` checks passed for all twelve changed Lean
modules and `Main.lean`. The five new support modules have no admissions or
source warnings. Existing dependency and source warnings elsewhere remain.

The transitive audit of all eleven former admissions and ten supporting results
reports only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
The broad audit covers 5,182 publicly named AAR theorems. Exactly 124 depend on
`sorryAx`; their names match the 124 explicit source admissions. No additional
completed public theorem depends on an admission, and there are no unexpected
axioms.

All eleven original theorem statements were compared byte-for-byte with their
pre-batch working-tree snapshots. Both extracted scalar-series helpers retain
identical declaration text. The affected-source admission scan, documentation
links and `git diff --check` passed. Statement snapshots, proof prototypes,
validation logs and the axiom-audit script are under `/tmp/AAR-next-tracks`.
Dependency pins, toolchain, the shared `.lake` link and the project build
directory are unchanged. No scratch source was left in the project.


## Tricomi Laplace transforms and continuous Hahn orthogonality (2026-10-19)

Three further admissions are proved. The source census is **121 admissions in
34 Lean files**, down from 124. Confluent now has 53 remaining admissions and
OrthogonalPolynomials has 39. Gamma and Bessel each retain two; the other subject
counts are unchanged. The census covers all 234 Lean files under `DLMF/` and
`ToMathlib/`. The three original theorem statements were preserved byte-for-byte.

### Completed statements and proofs

- `laplace_kummerU`, DLMF 13.10.7, and `laplace_whittakerW`, DLMF 13.23.4,
  in [Integrals.lean](DLMF/Confluent/Integrals.lean).
- `continuousHahn_orthogonal`, DLMF 18.19.4, in
  [Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean).

[EulerHalfLine.lean](DLMF/Hypergeometric/EulerHalfLine.lean) transfers Euler's
continued Gauss integral to the positive half-line by `v=1/(1+u)`. Mathlib's
Jacobian theorem supplies both the integral identity and absolute integrability,
including the decreasing substitution and its endpoints. Positive real scaling
preserves the principal powers. The first Gauss exponent is unrestricted; only
the two endpoint exponents have positive real part.

[TricomiLaplace.lean](DLMF/Confluent/TricomiLaplace.lean) proves absolute
integrability of the double Laplace kernel for `Re a > 0`. The norm integral
reduces to the half-line Euler kernel with real parameters, so Fubini applies.
The inner Gamma integral then evaluates the transform as
`Γ(b) Γ(b-c+1) 𝐅(b,b-c+1;a+b-c+1;1-z)`.

The earlier review suggested analytic continuation in the unrestricted first
parameter. A finite recurrence gives a more direct proof: the contiguous relation
expresses `U(a,c,t)` as `t U(a+1,c+1,t)+(a+1-c) U(a+1,c,t)`. Both transforms on
the right retain the original strict endpoint convergence conditions. Natural
steps reach `Re a > 0`, and the regularized Gauss contiguous relation satisfies
the same recursion even at exceptional denominator parameters. This proves the
transform and its absolute integrability for every original first parameter,
without adding a nonpole condition. Pfaff's transformation gives the original
`1-z⁻¹` formulation with its principal power. The Whittaker formula follows by
combining positive-real powers and shifting the Laplace variable by `1/2`.

[HahnMoments.lean](DLMF/OrthogonalPolynomials/HahnMoments.lean) proves absolute
integrability of four-Gamma weights using the proved two-Gamma integrability and
vertical Gamma norm bound. Pochhammer factors shift the first and fourth Gamma
parameters, so the proved Barnes first lemma evaluates all mixed moments.
Pfaff–Saalschutz then makes the moment against `(d-i x)_j` vanish for `j<n`,
through its terminating `(-j)_n` numerator. Reflection and finite Vandermonde
expand the ordinary rising-factorial basis in that reversed basis. Finite
integral exchanges give bilinear orthogonality for any four parameters with
positive real parts; the original theorem specializes to conjugate pairs with
the existing polynomial normalization. The proof neither assumes the admitted
Wilson-weight integral nor changes the integral into a Hermitian product.

### Remaining priorities

1. `kummerU_nat_denom` and the five remaining small-argument U bounds are the
   next confluent development. The existing analyticity in both regularized M
   parameters and the derivative-quotient continuation of U provide the
   starting point. The missing step is termwise differentiation along the
   parameter curve at the integer denominator, followed by splitting the finite
   singular part from the logarithmic infinite tail. The proved Gauss parameter
   derivative theorem in `Hypergeometric/ConnectionFormulas` is a useful model;
   it does not directly prove the confluent expansion.
2. The three remaining Jacobi generating functions are the next polynomial
   targets. Meixner–Pollaczek orthogonality still needs exponentially tilted
   Gamma moments; ordinary Barnes four-Gamma moments do not supply them.
   Finite q-Hahn and Stieltjes–Wigert orthogonality remain independent targets.
3. The fractional Gamma-ratio estimate and the Gegenbauer/Bessel addition
   expansion remain possible dedicated follow-ups. The two Gamma and two
   Bessel admissions have not been changed in this batch; their dependencies
   are described in the preceding feasibility review.

### Validation

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,595 jobs. Direct `lake env lean` checks passed for all eight changed Lean
modules and `Main.lean`. The three new support modules contain no admissions.

The three former admissions and nine supporting results have transitive axiom
sets contained in `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`. The broader audit covers 5,203 publicly named AAR theorems. Exactly
121 depend on `sorryAx`; their names match the 121 explicit source admissions,
with no additional completed public theorem depending on an admission and no
unexpected axioms.

The original statements were compared byte-for-byte with the pre-batch working
tree snapshots. The source admission scan, new documentation links and
`git diff --check` passed. Statement snapshots, validation logs and the audit
script are under `/tmp/AAR-tricomi-hahn`. Dependency pins, toolchain, build
directory and the shared `.lake` link are unchanged. No scratch source was left
in the project.


## Integer-parameter Tricomi expansion and logarithmic remainders (2026-10-19)

This batch removes four admissions from
[BasicProperties.lean](DLMF/Confluent/BasicProperties.lean), retaining their
original statements byte-for-byte:

- `kummerU_nat_denom` (DLMF 13.2.9).
- `isBigO_kummerU_at_zero_b_one` (DLMF 13.2.19).
- `isBigO_kummerU_at_zero_b_two` (DLMF 13.2.17).
- `isBigO_kummerU_at_zero_b_zero` (DLMF 13.2.21).

There are now **117 source admissions in 34 files**, across 236 Lean files in
`DLMF/` and `ToMathlib/`. The area counts are: confluent 49, orthogonal
polynomials 39, hypergeometric 14, Gamma 2, Bessel 2, Selberg 3, spherical
harmonics 4, q-series 1 and partitions 3. `ToMathlib/` has none.

### Proof development

[ParameterDerivatives.lean](DLMF/Confluent/ParameterDerivatives.lean) proves
termwise differentiation of the regularized Kummer series along arbitrary
entire parameter curves, for every argument. The neighborhood majorant adapts
the proved Gauss parameter-derivative argument to the entire confluent series.
Differentiating the regularized connection numerator at `b=n+1` and splitting
the second series at index `n` produces a finite singular part and a convergent
logarithmic tail. Reciprocal-Gamma derivatives at its zeros supply the finite part;
the ordinary digamma derivatives combine in the tail.

The proved difference-quotient continuation of U identifies its value at the
integer with `(-1)^(n+1)` times the numerator derivative. Reindexing the finite
sum and simplifying factorial/Gamma factors gives the original DLMF expansion.
The expansion retains its existing nonpole hypothesis on `a-n` and its
slit-plane hypothesis. A supporting logarithm-plus-analytic-functions formula
holds on the full punctured plane with the project's principal branches.

[LogSeries.lean](DLMF/Confluent/LogSeries.lean) separates the logarithm from the
ordinary power series. Absolute convergence follows from the differentiated
series; a scalar formal power series proves analyticity at zero. At `b=1`,
subtracting the explicit constant leaves `O(z log z)`. At `b=2`, the analytic
terms are bounded, giving `O(log z)` after the leading pole is removed.
Exceptional first parameters at `b=2` use the exact polynomial or pure-power
specializations, so its theorem remains unrestricted in `a`. Kummer's
transformation then proves the `b=0` bound. The complex logarithm dominates
constants uniformly on a punctured neighborhood, including the branch-cut ray
under the existing totalized principal-branch definition.

### Remaining priorities

1. Finish `isBigO_kummerU_at_zero_re_ge_two` and
   `isBigO_kummerU_at_zero_re_nonpos`, the only admissions left in
   `BasicProperties.lean`. The new analytic logarithmic decomposition supplies
   the integer-parameter input. Noninteger parameters use the connection
   formula. The nonpositive-region statement uses an unpunctured neighborhood,
   so its value at zero must also be verified from the existing definition.
2. Resume the three remaining Jacobi generating functions. Meixner–Pollaczek
   orthogonality still needs exponentially tilted Gamma moments; the finite
   q-Hahn and Stieltjes–Wigert problems remain independent alternatives.
3. The two Gamma and two Bessel admissions remain unchanged. Their fractional
   Gamma-ratio, de Branges–Wilson, Nicholson and Gegenbauer-addition proof
   dependencies are recorded in the preceding reviews.

### Validation

The ordinary full build, `lake build > /tmp/DLMF-build.log 2>&1`, passed with
9,599 jobs. Direct `lake env lean` checks passed for all four changed Lean
modules and `Main.lean`. Both new support modules contain no admissions.

The four former admissions and ten supporting results have transitive axiom
sets contained in `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`. The public AAR theorem audit covers 5,216 declarations. Exactly 117
depend on `sorryAx`; their names match the 117 explicit source admissions,
with no additional completed public theorem depending on an admission and no
unexpected axioms.

The original four theorem statements were compared byte-for-byte with the
pre-batch working tree snapshot. The source scan, new local documentation
links and `git diff --check` passed. Snapshots, validation logs and the audit
script are under `/tmp/AAR-integer-U`. The temporary development module was
removed. Dependency pins, toolchain, build directory and the shared `.lake`
link are unchanged. No assumptions were added and no theorem statement was
changed in this batch.


## Airy acquisition and first proof batch (2026-10-19)

[AiryAcquisition.md](AiryAcquisition.md) gives the complete source mapping for
DLMF §§9.2 and 9.4–9.14: all 230 numbered equations, mathematical prose,
initial decimals and numerical tables. Fifteen new modules extend the existing
`Basic` and `Bessel` modules, which are preserved byte-for-byte. Every new
source theorem was initially acquired with `sorry`. Definitions use concrete
series, finite contour pieces, asymptotic predicates or zero-selection
predicates; no axioms or admission-dependent function definitions were added.

The acquisition has 399 new theorem statements. The first proof batch removes
36 admissions, leaving 363 in Airy and 480 project-wide (48 files, 251 Lean
source files under `DLMF/` and `ToMathlib/`). The previous 117 obligations are
unchanged. The equation-by-equation inventory also lists every completed name.

The proved results include the general Airy solution, Riccati reduction, rotated
solutions, both rotated Wronskians and the negative-argument connection formulas;
the third-order product ODE and product Wronskian; nine polynomial/general
antiderivatives and four quotient/reciprocal antiderivatives; the asymptotic
coefficient recurrence and four exact remainder bookkeeping identities; the
phase initial values and printed phase coefficients; the Scorer sum identity;
entire differentiability of both generalized functions; the convergent Reid-ray
definition bridge; and negativity of real Ai/Bi zeros. Three supporting lemmas
prove the initial Ai–Ai' product and first/second derivatives of Airy products.
These proofs use existing proved project results and Mathlib's calculus,
Gamma/Pochhammer and algebra APIs. No TauCeti proof was copied or adapted.

### Source interpretation and corrections

Oscillatory formulas assert improper convergence. Principal-value formulas have
separate tail and symmetric-limit existence statements. Continued Bessel and
Whittaker arguments use inherited logarithmic coordinates; complex asymptotics
specify closed-sector filters and finite remainders. Unwrapped phase and indexed
zeros are explicit. Tables are rational bounds, still admitted. Scorer numerical
triples record their sectors and nonzero Wronskians, not a quantitative
floating-point condition-number theorem.

The initial two phase-error statements had an empty leading truncation at
`N=0`, giving a false bound near zero. Both were corrected to include the leading
term and use omitted coefficient `N+1`; they remain admitted. The initial
snapshot comparison detects exactly these two statement corrections.

DLMF 9.13.27's positive-integer-p ray integrals diverge at zero. The acquired
positive-p version explicitly uses a Hadamard finite part. With this convention,
the homogeneous ray ODE/difference formulas 9.13.31–32 need `p≤0`; a separate
positive-p ODE includes the polynomial endpoint forcing. The A contours and
closed B₀ contour retain their full parameter statements. This interpretation
still needs comparison with Reid's original regularization. The Scorer
Mellin–Barnes integral also states its convergence region and separating contour
explicitly. Full conventions and exceptional-parameter qualifications are in
the root inventory.

### Next proof work

The next targets are the four explicit Maclaurin sums, generalized-function
ODEs and initial values, then Scorer series convergence, differentiability and
its ODE. The logarithmic-plane Bessel bridges and contour infrastructure follow.
They provide the analytic foundation for phase/zeros, sharp error bounds,
hyperasymptotics and certified numerical tables. Those later topics remain
admitted; the completed acquisition is not a completed proof of the theory.

### Validation

The ordinary full build passed with 9,629 jobs. Direct checks passed for all
15 new modules, `DLMF/Airy.lean` and `Main.lean`. A transitive axiom audit covers
5,666 public AAR theorem declarations: exactly 480 depend on `sorryAx`, and
those names match the explicit source admissions. Airy has 568 compiled
theorem declarations, of which 363 are admitted. All 36 completed statements
are free of `sorryAx`; there are no unexpected axioms or completed public
theorems depending on admissions. `ToMathlib/` remains admission-free.

The coverage scan checks all 230 source equation labels. Statement comparisons,
source scans, documentation links and `git diff --check` passed. Snapshots,
source extracts and validation scripts/logs are in `/tmp/AAR-airy-acquisition`.
Toolchain, dependency pins, build directory and shared `.lake` link are unchanged
by this batch. No scratch source is left in the project.


## DLMF Chapters 6–8 acquisition and first proofs (2026-10-19)

[DLMF678Acquisition.md](DLMF678Acquisition.md) maps all 468 active numbered
equations, one retired slot, explicit mathematical prose and numerical tables.
Graphs and application notes are excluded. Computational sections contribute
explicit recurrences and the DiDonato O(x^-7) approximation. Bibliographic
pointers do not recursively acquire the papers they cite. The source policy,
including the rule against reproving Mathlib results, is now in `AGENTS.md`.

Thirty new theory/support modules and three umbrellas add 160 concrete
definitions and 547 initially admitted theorem statements. Nineteen statements
are now proved and 528 remain admitted. The project-wide count is 1,008 source
admissions in 76 files, across 284 Lean files in `DLMF/` and `ToMathlib/`. The
previous 480 obligations, including 363 in Airy, remain unchanged.

The completed batch proves inverse erf/erfc identities using TauCeti and the
existing real bridges; three complex error-function symmetry identities; the
Fresnel sum/tail identity; the printed inverse-erf, reciprocal-factorial,
incomplete-Gamma and generalized-exponential asymptotic coefficients; the
continued P/Q complement identity; four Gamma/E1/U bridge statements; and four
exact bound/value statements that disprove an unqualified DLMF continued-fraction
ordering. The root inventory lists all 19 names.

### Source qualifications

At a=1, b=1/2 and x=1/2, the normalized incomplete Beta value is
1-sqrt(2)/2. Both the two-level convergent sqrt(2)/5 and the three-level
convergent 23 sqrt(2)/112 are smaller. All four inequalities/value identities
are proved from existing admission-free theory. The universal upper-convergent
claim following 8.17.23 is therefore recorded as a source error, including both
indexing conventions. It is not acquired as a false universal admission.

Finite continued fractions use Mathlib's continuant recurrence and stop at a
zero partial numerator. This corrects the draft nested-division convention,
which could introduce artificial values at intermediate zero denominators.
The Beta endpoint x=1 is a separate limit. Downward parameter recurrences at
a+b=1 likewise have separate limiting statements. The normalized Gamma P/Q
continuations and generalized exponential integral at zero have separate names
so that old totalized definitions remain unchanged. At the coalescence of
parameter zeros, a double zero is counted with multiplicity.

The acquisition includes explicit missing convergence conditions, including
Re b>0 in 8.19.25, and distinguishes principal values, contour indentations,
logarithmic continuations and uniform finite remainders. The strict equality
qualification in 8.10.11 excludes x=0. The a=0 and x=0 boundary interpretations
in 8.10 are limits. Full conventions, the transition-variable domains and the
chosen uniform remainder envelopes are documented in the inventory. The
analytic existence, uniform asymptotic bounds and numerical tables remain proof
obligations; compilability of admitted statements does not establish their truth.

### Upstream and validation

The complete Beta/Gamma quotient 8.17.3 is covered directly by Mathlib's
`Complex.betaIntegral_eq_Gamma_mul_div`, with a comment and pointer rather than
a duplicate theorem. Mathlib's `Complex.partialGamma`, its recurrence and its
Gaussian integral are also referenced with their domains. The real inverse erf
API is credited to TauCeti even though its declarations use the `Real` namespace.
No TauCeti proof source was copied or adapted.

The ordinary full build passed with 9,695 jobs. Direct checks passed for all
34 changed Lean files and `Main.lean`; upstream pointer names were checked too.
The transitive axiom audit covers 6,270 public AAR theorems. Exactly 1,008 depend
on `sorryAx`, matching the explicit source admissions by name. All 19 completed
proofs are independent of admissions, with no unexpected axioms or additional
completed theorem depending on an admission.

The 547 theorem statements match their initial admitted snapshots. The old
exponential-integral file differs only by two DLMF attributes. Source scans,
documentation links and `git diff --check` passed. Snapshots and validation logs
are under `/tmp/AAR-dlmf678`. Toolchain, dependency pins, build directory and
shared `.lake` link are unchanged. No scratch Lean source is left in the project.


## DLMF Chapters 11, 12 and 14 acquisition (2026-10-19)

[DLMF111214Acquisition.md](DLMF111214Acquisition.md) records all 601 selected
numbered equations, the new module inventory, prose assertions, upstream pointers,
mathematical corrections and remaining domain extensions. The acquisition adds
198 definitions and 626 initially admitted statements in 44 substantive modules;
25 are proved and 601 remain admitted. The project total is 1,609 admissions.

The first proofs include the full Hermite specialization of cylinder `V`, the
`D` ODE, entireness of `U` and `V`, Anger/Weber reflection and zero values, and
Legendre normalizations. Two source claims are formally refuted: 12.13.6 at
`n=0,z=0`, and the §14.27 left-cut zero rule at degree one, order minus one half.
The false claims are not admitted. The detailed inventory gives the exact
counterexample theorems and source links.

The most significant statement qualifications concern ordered convergence of
Fourier/Dougall series, inherited complex branches, Gamma-pole limits,
convergence at contour endpoints and removable turning-point coordinates.
The domain acquisition is not finished: additional logarithmic-plane sectors,
complex generating/Whipple formulas and a precisely scoped general Mehler–Fock
inversion theorem remain, as itemized in the inventory.

Next prove the Struve series/calculus/ODE foundation, Weber initial values and
Wronskians, then associated Legendre and Ferrers calculus/connections. Finish the
remaining domain statements before the long asymptotic proofs. Polynomial-system
existence and uniqueness and turning-point limits are shared prerequisites.

Validation: the ordinary build passes 9,791 jobs; all 49 final direct file checks
pass. The audit of 6,971 public AAR theorems finds exactly the 1,609 explicit
admissions, no hidden admission dependencies and no unexpected axioms. All 25
completed new proofs and both upstream pointers pass separate axiom checks.
Dependency pins, toolchain and build topology are unchanged.


## Reuse of the proved special-function core (2026-10-19)

The review supports prioritizing specializations and definition bridges before
new large-parameter analysis. Many acquired assertions already have their general
mathematics proved in the project. The main work is exposing that proof through
the new definitions, with the same domains and normalizations. This review records the baseline before implementation: 1,609 admissions.
The [seven-track proof batch](#seven-track-admission-removal-2026-10-19) below
records the subsequent 100 removals; the four-priority follow-up below removes
a further 69, bringing the current total to 1,440.

The seven initial core-file portfolios below contain **471 admissions**. This is a
reproducible count of the files to examine first, not a claim that all 471 are short
proofs. The first executable batch is a named list of 18 targets below. Later
batches should be split around the shared bridges described here, not attempted
one DLMF equation at a time.

### Census and scope

The source census finds 1,609 explicit admitted declarations in 118 files:

- Chapter 6 acquisition: `ExpIntegrals`, 108.
- Chapter 7 acquisition: `ErrorFunctions`, 167.
- Chapter 8 acquisition: `IncompleteGamma`, 253.
- Chapter 11 acquisition: `Struve`, 165.
- Chapter 12 acquisition: `ParabolicCylinder`, 118.
- Chapter 14 acquisition: `Legendre`, 318.
- Airy acquisition: 363.
- Earlier theory: 117, comprising Confluent 49, OrthogonalPolynomials 39,
  Hypergeometric 14, SphericalHarmonics 4, Partitions 3, Selberg 3,
  Gamma 2, Bessel 2 and QSeries 1.

Thus the six new chapters contribute 1,129 admissions; Airy and the earlier theory
account for the remaining 480. `ToMathlib` contains no admissions.
Counts refer to explicit declarations, not the number of DLMF equations or raw
occurrences of the word `sorry` in comments.

### What is already proved, and what is not

Mathlib already gives the full convergence radius and argument analyticity of
`Complex.regularizedHGFun` when the number of upper parameters does not exceed
the number of lower parameters. Its coefficient definition retains reciprocal-Gamma
zeros at exceptional lower parameters. These are the appropriate starting points
for Struve, Fresnel and entire integral functions. Use the Mathlib series API
directly; TauCeti's `Complex.hasSum_regularizedHGFun` is an optional wrapper in
its specific regularized-hypergeometric module, not a theorem imported by `DLMF`.

The project's [regularized confluent API](DLMF/Confluent/Regularized.lean) proves
argument derivatives and entire dependence along arbitrary entire parameter
curves. [Continuation.lean](DLMF/Confluent/Continuation.lean) proves Kummer's
transformation without parameter exclusions. The
[Gauss continuation API](DLMF/Hypergeometric/ArgumentContinuation.lean) proves
argument analyticity, derivative formulas, contiguous relations and Euler/Pfaff
transformations on the cut plane, all in the regularized normalization.
These general proofs should be specialized rather than repeated.

The [incomplete-Gamma core](DLMF/Confluent/IncompleteGamma.lean) and
[normalized Gamma core](DLMF/Statistical/IncompleteGamma.lean) already prove
complementarity, ordinary recurrences, natural-parameter Poisson sums,
`tricomiIncompleteGamma_eq_tsum`, `analyticAt_tricomiIncompleteGamma` and `tricomiIncompleteGamma_neg_nat`.
The [old exponential-integral core](DLMF/Confluent/ExpIntegral.lean) already proves
`expIntegralE_add_one`, `hasDerivAt_expIntegralE`, real Ein/Si/Cin series and the
real E1–Ein identity. The
[old cylinder core](DLMF/Confluent/ParabolicCylinder.lean) already supplies
`U,V,D`, derivatives, recurrences, Wronskians, rotated connections, a Laplace
integral, a Tricomi representation and the Hermite specialization.

The proof-dependency check matters. The following are still admitted and cannot
be used to claim a new proof is complete:

- `kummerU_stieltjes`, `kummerU_stieltjes_regularized`,
  `kummerU_integral_besselK` and `kummerU_gauss` in
  [IntegralRepresentations.lean](DLMF/Confluent/IntegralRepresentations.lean).
- Several cosine/Bessel transforms in [Integrals.lean](DLMF/Confluent/Integrals.lean).
- `entire_regularized_parameters` in
  [AnalyticProperties.lean](DLMF/Hypergeometric/AnalyticProperties.lean).

In contrast, `kummerU_laplace`, `laplace_regularizedHGFun`, `laplace_kummerU`,
`mellin_kummerU` and `laplace_kummerU_gauss` are proved. The last includes
integrability and unrestricted first parameter, which makes it especially useful
for the new Gamma and exponential-integral transforms.

Separate parameter analyticity or analyticity along complex curves is not yet a
proof of the jointly Fréchet differentiable assertions on products. Also, the
Gauss parameter API on the disk does not by itself prove parameter analyticity
of the continued function everywhere on the cut plane. Treat these as explicit
shared prerequisites, not as direct specializations that are already available.

### 1. Incomplete Gamma and generalized exponential integrals

**First priority; 87 admissions in the four core files.** Start with the 18 named
targets below, then derivative and finite-shift families. This has the strongest
combination of immediate reuse and consequences for Chapters 6 and 7.

Use the defining and already proved identities
`upperIncompleteGamma = exp(-z) * U(1-a,1-a,z)` and
`tricomiIncompleteGamma = exp(-z) * regularizedHGFun {1} {a+1} z`.
The needed bridge is between `regularizedGamma`/`QContinued` and the older
quotients on regular parameters. Prove that bridge at its stated domain, then
reuse the old normalized-Gamma formulas. It must retain the distinct continued
values at nonpositive integral parameters; the old quotients are not a replacement
there.

[SpecialValues.lean](DLMF/IncompleteGamma/SpecialValues.lean) contains particularly
promising normalization and finite-sum adapters. The natural-parameter exponential
sums are the old `regularizedGamma_nat_succ` and `regularizedIncompleteGammaQ_nat_succ`, expressed
through `expPartialSum` and, where needed, multiplication by `n!`.
The regularized pair follows from all-parameter Kummer transformation.
`upperIncompleteGamma_one_minus_nat` follows from the definition of `expIntegralE` and
nonzero-argument power cancellation.

In [SeriesRecurrences.lean](DLMF/IncompleteGamma/SeriesRecurrences.lean), obtain
`HasSum`, not just `tsum` equalities, from the existing convergent Kummer series.
Gamma/Pochhammer coefficient rewrites then give the four elementary series.
Three-term and finite-shift recurrences use the already proved one-step recurrence;
weighted iterated derivatives use the general Kummer derivative families or an
induction on the one-step formulas. No new contour theory is needed for these.
The scaled `tricomiIncompleteGamma` ODE needs a regularized argument calculation that also
handles exceptional parameters and `z=0`.

In [ExponentialIntegral.lean](DLMF/IncompleteGamma/ExponentialIntegral.lean), the
scaled derivative is the old derivative plus the old `E_p` recurrence. The complex
Laplace integral specializes proved `kummerU_laplace` at first parameter one.
The displayed Stieltjes-type formula can use the same proved Laplace theorem at
`U(p,p,z)` under its positive-real-part hypotheses, without invoking the admitted
general Tricomi Stieltjes theorem.

Next transfer the six Gamma Laplace/Mellin formulas in
[ZerosIntegrals.lean](DLMF/IncompleteGamma/ZerosIntegrals.lean) and the generalized
exponential-integral Mellin–Laplace formula. Prefer the existing transforms with
integrability included. The zero-at-argument-zero characterization is also a
Gamma-reciprocal specialization, unlike the difficult moving-zero assertions
in that same file.

### 2. Error, Dawson and Fresnel bridges and calculus

**Second priority; 58 admissions in Basic, Relations and Series.** Establish one
small calculus interface for the straight-segment primitive, using Mathlib's
existing integral/calculus API. A general helper belongs in `ToMathlib` if it
has no special-function content; function-specific normalizations belong in `DLMF`.
This avoids separate differentiation-under-integral proofs for each primitive.

The existing `erf` is already defined by the Kummer representation that
`erf_kummerM_pair` asserts. Its second representation is Kummer transformation.
The right-half-plane `erfc_kummerU_pair` uses the proved `kummerU_erfc` relation
and Tricomi transformation, retaining the square-argument branch condition.
`hasDerivAt_gaussianPrimitive` already gives the required derivative of the
underlying Gaussian antiderivative.

Prove the complex-to-real bridges `dawsonF_ofReal`, `fresnelC_ofReal` and
`fresnelS_ofReal`. Then lift the old real Dawson/Fresnel Kummer identities
by entire-function uniqueness, or derive their complex versions directly from
the primitive calculus. After that, the Faddeeva derivative, Fresnel auxiliary
derivatives, symmetries, error/Gamma relations and ordinary power series become
shorter consequences of a shared core. The two Fresnel generalized-hypergeometric
representations are coefficient bridges to the existing regularized series API.
Do not confuse the real-axis asymptotics already proved with the acquired full
complex-sector assertions.

### 3. Entire exponential/trigonometric integrals and E1 continuation

**Third priority; 55 admissions in Basic, Continuation and Expansions.** This is
another bridge cluster, not a request to develop a new special-function theory.

Identify the entire series with regularized generalized hypergeometric functions.
For example, `Ein(z) = z * regularizedHGFun {1,1} {2,2} (-z)` follows coefficient
by coefficient, including the normalization because `Gamma(2)=1`.
Si and Cin use their corresponding regularized hypergeometric series with the
Gamma factors retained. Mathlib's radius theorem then supplies absolute convergence
and argument analyticity. Prove the real bridges from the already proved real
`HasSum` formulas, and parity from the coefficients.

The main analytic bridge is `expIntE1_eq_Ein_complex`. Start with the existing
positive-real E1–Ein identity and analytic uniqueness on the slit plane; then
check the stated nonzero-argument boundary convention separately. Once this is
proved at the full stated domain, `expIntE1OnLog_principal`, the logarithmic
monodromy/half-turn identities, ordinary E1 series and the `Si/Ci`–E1 relations
share the same argument. Algebraic auxiliary identities should be dispatched
alongside this work. The already proved E1–U and E1–upper-Gamma identities do not
need another proof.

### 4. Incomplete Beta from continued Gauss and the old real integral

**Fourth priority; 20 admissions in [Beta.lean](DLMF/IncompleteGamma/Beta.lean).**
This is a compact additional reuse batch. First prove `incompleteBeta_ofReal` and
`regularizedIncompleteBeta_ofReal` from the old
`Real.incompleteBeta_eq_ordinaryHypergeometric`, the regularized/ordinary Gauss bridge
and the Beta/Gamma normalization. Treat zero and one explicitly; the continued
functions have a separate definition at one.

The Euler and Pfaff representations then specialize the proved continued Gauss
transformations. The quadratic identity should use the existing quadratic Gauss
transformations or the old integral after the bridge. The eight contiguous
identities are a family of regularized Gauss relations, normalized by Gamma
recurrences; the old real incomplete-Beta recurrences can also supply the
positive-parameter cases. Do not restrict the stated positive `a,b` merely
because some shifted parameters are negative: the new functions were introduced
to retain those cases, including the removable `a=0` specialization.

The three whole-expression limit statements at `a+b=1` need the cancellation
proved before taking limits; separate totalized Gamma factors are not continuous
there. The old real integral supplies the endpoint limit. The negative-binomial
sum can reuse the proved real binomial-tail identity and the appropriate series
sum, with convergence justified. The Mellin–Barnes representation and continued
fraction convergence are later tasks in this file: the general Gauss continued
fraction results are themselves admitted and cannot close the latter by reuse.

### 5. Cylinder alternatives, special values and Weber W

**Fifth priority; 58 admissions in Basic, Relations, Hermite and Weber.** The
older cylinder theory is sufficiently extensive that these should precede the
new uniform asymptotic system.

- `parabolicCylinderEven_kummer_alternative` and `parabolicCylinderOdd_kummer_alternative` are Kummer
  transformation with an exponential prefactor. Their four explicit power series
  reuse the same ordinary Kummer series and Pochhammer duplication.
- The four weighted iterated-derivative identities follow by induction from the
  proved `U,V` derivative recurrences. The four rotated connections should be
  compared with the old connection theorems; parameters excluded by an older
  statement need a separate limiting or entire argument.
- The two physicists' Hermite statements adapt the proved probabilists' Hermite
  specialization and the project's existing normalization bridge.
- `parabolicCylinderU_half`, `parabolicCylinderV_neg_half`, `parabolicCylinderU_kummerU_odd` and `parabolicCylinderU_whittaker` specialize
  the existing cylinder–Tricomi, erf/Dawson and Whittaker relations.
  For the four Bessel-K special values, first prove one seed with
  `kummerU_besselK`, then use cylinder and Bessel recurrences.
- Weber `W` is a linear combination of rotated, already proved even/odd cylinder
  solutions. Obtain its initial values, ODE and Wronskian from that basis; do not
  rederive an independent Weber power-series theory. Its Gamma phase and rotated
  connection formula need more work than these first calculus results.

Repeated erfc integrals should follow immediately after this core work. Prove
one moment-integral bridge to `parabolicCylinderU` using `parabolicCylinderU_eq_integral`, including the change
of scale and integrability. Then transfer `iteratedErfc_parabolicCylinderU`, its Kummer forms,
recurrence, derivatives, ODE and Hermite relation, and `parabolicCylinderU_hh`. The analogous
statements in Chapters 7 and 12 should share this proof rather than be developed
in two directions that depend circularly on one another. The present import order
allows the Chapter 7 file to use the old cylinder core, and the new Chapter 12
relations to use that proved bridge.

### 6. Associated Legendre and Ferrers identities from continued Gauss theory

**Sixth priority; 126 admissions in the six core files.** Start with the polynomial
special cases and argument calculus, then recurrences and connection formulas.
Do not put global parameter differentiability on the critical path for all of them.

`associatedP` is a logarithmic prefactor times regularized Gauss with parameters
`nu+1,-nu,1-mu`. The continued Gauss ODE is already proved in
[Basic.lean](DLMF/Legendre/Basic.lean), and the degree-only Legendre and Ferrers
ODE proofs provide templates. Thus `associatedP_analytic`, `associatedP_ode`,
`olverQ_analytic` and `olverQ_ode` need substitutions and branch calculus,
not a new hypergeometric equation. The 24 recurrences and order-derivative
assertions in [AssociatedRecurrences.lean](DLMF/Legendre/AssociatedRecurrences.lean)
should be handled as families from the regularized contiguous/derivative API.

For Ferrers Q, first prove the bridge between its W1/W2 definition and the
nonintegral-order P connection expression. The existing quadratic Gauss connection
formulas are the natural source. Its integral-order limit needs parameter
continuity on the actual regular domain. Derive the related reflection,
connection and Wronskian formulas from that bridge. Avoid changing the definition
to a literal quotient by `sin(pi*mu)`, which would lose integral orders.

The natural-degree/order results should use the already proved `ferrersP_nat`,
`legendreP_nat`, polynomial derivatives, parity and associated-polynomial theory.
For Rodrigues, preserve the existing pointer to Mathlib's
`Polynomial.factorial_mul_shiftedLegendre_eq`; only a normalization or derivative
adapter belongs here. The zero-order special values can also use the old degree-only
P/Q functions. Spherical-harmonic normalization, parity and integer-order statements
then follow from polynomial bridges, while full orthonormality/addition still
require their integral/sum arguments.

Global parameter analyticity of the continued Gauss API is a separate high-payoff
extension. Prove it once, with local domination or a locally stable continuation
construction, rather than reproducing it for `P`, Olver `Q` and each transform.
The disk joint-parameter admission and `tricomiIncompleteGamma_joint_entire` need a genuine
multivariable argument. Neither is a one-line consequence of the existing
one-variable parameter-curve theorems.

### 7. Struve and Lommel through regularized 1F2

**Seventh priority; 67 admissions in Basic, Properties and Lommel.** Although this
is foundational work, most of its analytic machinery already exists upstream.
Prove the exact bridges

```
struveHCore nu z = regularizedHGFun {1} {3/2, nu+3/2} (-z^2/4)
struveLCore nu z = regularizedHGFun {1} {3/2, nu+3/2} ( z^2/4)
```

The upper Pochhammer `(1)_n=n!` cancels the factorial, so no extra Gamma
normalization is needed. These bridges hold even at exceptional orders because
they use reciprocal-Gamma coefficients. Ordinary unregularized 1F2 would create
unnecessary parameter restrictions. Mathlib then gives convergence and argument
entireness; parameter entireness still needs a parameter-dependent majorant.

Derive the inhomogeneous second-order equations from the coefficient recurrence
or the first integral of the general hypergeometric equation. Merely substituting
into the homogeneous third-order 1F2 equation does not identify the forcing
constant without an initial-value calculation. The existing all-order Bessel
ODEs then give the K/M equations by subtraction. Half-order values and shifted
series reduce to the proved Bessel/Gamma formulas; order recurrences and weighted
derivatives reuse the same coefficient identities. General solutions use a
particular solution plus the proved Bessel Wronskians and ODE uniqueness.

For small Lommel `s`, use the same regularized 1F2 machinery on its stated regular
parameter domain. Capital Lommel `S` additionally needs its removable-parameter
specification. Anger/Weber finite-integral calculus and integer-order Bessel
specializations are a subsequent useful batch. Their large-order and turning-point
approximations are not immediate hypergeometric specializations.

### 8. Transfer ordinary transforms and fixed-parameter asymptotics

After the bridges, prioritize integrals with exactly matching convergence regions
and fixed-parameter asymptotic expansions. The project already proves real-axis,
principal-sector and rotated-sector Tricomi expansions, as well as the real upper
Gamma, erfc and generalized-exponential-integral expansions. It also has the
Laplace/Mellin machinery noted above. This should resolve some admitted expansions
and transforms without new asymptotic analysis.

However, a theorem on a principal sector cannot simply be relabeled as one on
`logSector` extending beyond a full turn. First prove agreement of the logarithmic
continuation with the rotated solution in each required sector, including
connection terms. Sharp signed remainder bounds require estimates that a
Poincare expansion alone does not supply. Likewise a Bessel-series identity
still needs a justified rearrangement or convolution; recognizing its individual
terms is not a convergence proof.

### Airy and the earlier admissions

Airy's 59 relation admissions also have high reuse potential after the shared
complex-power and continuation bridges. The old real-axis Bessel representations
are proved, as are the all-order Bessel derivative/connection APIs and the
Whittaker–Bessel identities. Extend these systematically to the acquired
logarithmic-plane representations, then take linear combinations and inverses.
This is a useful parallel mathematical track after the cylinder/Legendre bridge
work, not a reason to start the zero tables or hyperasymptotics first.

A source comparison found a **project transcription error** in
`besselJ_third_eq_airy_complex` in [Relations.lean](DLMF/Airy/Relations.lean):
its bracket is `-eps*sqrt(3)*Ai(-z)+Bi(-z)`, copied in the shape of the modified-I
formula. [DLMF 9.6.11](https://dlmf.nist.gov/9.6.E11) instead has
`sqrt(3)*Ai(-z)-eps*Bi(-z)`. The plus-order case has the wrong overall sign in
the project. Correct this statement before attempting its proof; this review has
not changed it or claimed a new Lean counterexample. This is distinct from the
previously proved DLMF source discrepancies. It also illustrates why the number
of plausible specialization targets is not a guarantee that every acquired
statement is ready to prove unchanged.

The older Confluent/Hypergeometric admissions should be promoted when they are
shared prerequisites, especially parameter analyticity and useful transform
families. Otherwise retain them behind the new direct adapters. The remaining
Gamma inequality/integral and the Bessel product/zero and Nicholson admissions
are not made into direct parameter substitutions by these acquisitions.
Orthogonal-polynomial and spherical-harmonic leftovers benefit selectively from
the new integer-order bridges; q-series, partition and Selberg gaps need their
own proof tracks.

### Work to defer

The initial removal effort should not start with global zero trajectories and
zero counts, numerical zero enclosures, Olver coefficient-system existence,
large-degree/order turning-point uniformity, hyperasymptotics, general
Mehler–Fock inversion, or convergence of continued fractions.
These are substantive additional theories. Some real inequalities and positivity
statements will become accessible from proved integral representations; assess
those individually instead of deferring every inequality or every theorem in a
file named `Zeros`.

Do not weaken branches, exceptional parameters, ordered convergence, remainder
uniformity or integrability just to fit a proved upstream statement. Finish
normalization and local domain bridges first. If an upstream result already
matches the DLMF assertion exactly, replace the local duplicate with a precise
pointer under the project policy.

### First concrete batch: 18 targets

These are the recommended initial proof targets, not completed proofs. Their
sources are the proved Gamma/confluent core described above. In-file ordering
may require relocating declarations or importing a small bridge module to avoid
using a later admission.

- [DLMF/IncompleteGamma/Basic.lean](DLMF/IncompleteGamma/Basic.lean): [`regularizedGamma_eq`](DLMF/IncompleteGamma/ContinuedProperties.lean#L30), [`regularizedIncompleteGammaQ_eq`](DLMF/IncompleteGamma/ContinuedProperties.lean#L40).
- [DLMF/IncompleteGamma/SpecialValues.lean](DLMF/IncompleteGamma/SpecialValues.lean): [`tricomiIncompleteGamma_zero`](DLMF/IncompleteGamma/SpecialValues.lean#L49), [`tricomiIncompleteGamma_regularized_pair`](DLMF/IncompleteGamma/SpecialValues.lean#L253), [`lowerIncompleteGamma_kummerM_pair`](DLMF/IncompleteGamma/SpecialValues.lean#L240), [`upperIncompleteGamma_one_minus_nat`](DLMF/IncompleteGamma/SpecialValues.lean#L122), [`lowerIncompleteGamma_nat_succ_expPartialSum`](DLMF/IncompleteGamma/SpecialValues.lean#L84), [`upperIncompleteGamma_nat_succ_expPartialSum`](DLMF/IncompleteGamma/SpecialValues.lean#L95), [`regularizedGamma_nat_succ_expPartialSum`](DLMF/IncompleteGamma/SpecialValues.lean#L106), [`regularizedIncompleteGammaQ_nat_succ_expPartialSum`](DLMF/IncompleteGamma/SpecialValues.lean#L114).
- [DLMF/IncompleteGamma/SeriesRecurrences.lean](DLMF/IncompleteGamma/SeriesRecurrences.lean): [`tricomiIncompleteGamma_hasSum_exponential`](DLMF/IncompleteGamma/ContinuedProperties.lean#L49), [`tricomiIncompleteGamma_hasSum_alternating`](DLMF/IncompleteGamma/SeriesRecurrences.lean#L29), [`upperIncompleteGamma_hasSum_alternating`](DLMF/IncompleteGamma/SeriesRecurrences.lean#L220), [`upperIncompleteGamma_hasSum_exponential`](DLMF/IncompleteGamma/SeriesRecurrences.lean#L241), [`incompleteGamma_threeTerm`](DLMF/IncompleteGamma/SeriesRecurrences.lean#L783), [`tricomiIncompleteGamma_recurrence`](DLMF/IncompleteGamma/ContinuedProperties.lean#L63).
- [DLMF/IncompleteGamma/ExponentialIntegral.lean](DLMF/IncompleteGamma/ExponentialIntegral.lean): [`expIntegralE_scaled_derivative`](DLMF/IncompleteGamma/ExponentialIntegral.lean#L438), [`expIntegralE_laplace_complex`](DLMF/IncompleteGamma/ExponentialIntegral.lean#L49).

For `tricomiIncompleteGamma_hasSum_exponential`, construct the genuine `HasSum` from the
regularized confluent series rather than treating the old `tsum` identity as
convergence. For the alternating series use the regularized Kummer pair and
Gamma recurrence. The upper-series versions then use complementarity. Prove the
continued normalization bridge before the four finite exponential sums. The
complex Laplace formula uses `kummerU_laplace` with first parameter one; its
hypotheses do not restrict the order `p`.

After this batch, proceed through error/Fresnel calculus and the E1/Ein bridge,
then the incomplete-Beta adapters, cylinder alternatives and the repeated-erfc
bridge. Start the larger
associated-Legendre and Struve families once their shared APIs are in place.
The file-portfolio counts, in this order, are:

- Gamma and generalized exponential-integral core: 87.
- Error/Dawson/Fresnel core: 58.
- Exponential and trigonometric integral core: 55.
- Incomplete Beta continuation and recurrences: 20.
- Cylinder core: 58.
- Associated Legendre core: 126.
- Struve/Lommel core: 67.

### Validation of this review

The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes. A fresh compiled
census finds 6,971 public `AAR.*` theorem declarations and 1,609 with `sorryAx`,
matching the source count, with no unexpected axioms. Seventy local theorem
dependencies and four upstream theorem dependencies were checked explicitly;
all use only standard Lean axioms. This includes the continued Gauss, regularized
confluent, Bessel, cylinder, Gamma and Laplace/Mellin APIs cited as proved here.
Three representative adapters were also checked as separate proof probes, with
no admitted dependencies, without changing the library declarations.

No library Lean file, dependency pin, toolchain, build directory or theorem
assumption was changed. Documentation links and `git diff --check` were checked.
The complete acquisition ledgers remain the detailed statement inventories;
this review supersedes their earlier proof ordering for the admission-removal effort.


## Seven-track admission removal (2026-10-19)

The first implementation batch addresses all seven priorities above and removes
**100 original admissions**, reducing the project total from **1,609 to 1,509**.
It adds 22 proved AAR bridge/calculus helpers and four proved Mathlib-only helpers.
No admissions, axioms or definitions were added; every existing theorem statement,
assumption and definition is unchanged. All 18 named initial targets are proved.
The original seven core portfolios now contain 371 remaining admissions.

The six acquired chapters now have 1,029 admissions: exponential integrals 84,
error functions 147, incomplete Gamma/Beta 224, Struve 160, cylinders 108 and
Legendre 306. Airy remains at 363 and the earlier theory at 117. These are explicit
admitted declarations, rather than comment occurrences or equation counts.

The general straight-segment FTC adapters live in
[SegmentPrimitive.lean](DLMFMathlib/Analysis/Complex/SegmentPrimitive.lean).
[FactorialSeries.lean](DLMFMathlib/Analysis/Complex/FactorialSeries.lean) proves
absolute convergence and entireness for bounded coefficients with injective positive
exponents and factorial denominators, using Mathlib's exponential-series and
locally uniform convergence APIs. Both import Mathlib only. The DLMF primitive
adapters identify the actual integral with an antiderivative, including negative
and zero real arguments.

### 1. Gamma and generalized exponential integrals: 24 removals

The regularized Kummer transformation gives the continued normalization bridges
and the scaled-Gamma pair at all parameters. Genuine `HasSum` proofs supply the
Gamma series; the all-parameter scaled recurrence gives the continued P/Q shifts,
including exceptional orders. Ordinary lower/upper Gamma shifts retain their
original nonpolar hypotheses. Differentiating Tricomi U and using its contiguous
relation supplies the upper-Gamma derivative at every order; complementarity gives
the lower derivative on its original domain. The complex Laplace representation
specializes the proved Kummer integral at first parameter one, with no extra
restriction on the order.

- [DLMF/IncompleteGamma/Basic.lean](DLMF/IncompleteGamma/Basic.lean): `regularizedGamma_eq`, `regularizedIncompleteGammaQ_eq`.
- [DLMF/IncompleteGamma/ExponentialIntegral.lean](DLMF/IncompleteGamma/ExponentialIntegral.lean): `expIntegralE_laplace_complex`, `expIntegralE_scaled_derivative`.
- [DLMF/IncompleteGamma/SeriesRecurrences.lean](DLMF/IncompleteGamma/SeriesRecurrences.lean): `tricomiIncompleteGamma_hasSum_exponential`, `tricomiIncompleteGamma_hasSum_alternating`, `upperIncompleteGamma_hasSum_alternating`, `upperIncompleteGamma_hasSum_exponential`, `incompleteGamma_threeTerm`, `tricomiIncompleteGamma_recurrence`, `regularizedGamma_shift_up`, `regularizedIncompleteGammaQ_shift_up`, `lowerIncompleteGamma_shift_up`, `upperIncompleteGamma_shift_up`, `hasDerivAt_incompleteGamma`, `tricomiIncompleteGamma_deriv_parameter_zero`.
- [DLMF/IncompleteGamma/SpecialValues.lean](DLMF/IncompleteGamma/SpecialValues.lean): `tricomiIncompleteGamma_zero`, `lowerIncompleteGamma_nat_succ_expPartialSum`, `upperIncompleteGamma_nat_succ_expPartialSum`, `regularizedGamma_nat_succ_expPartialSum`, `regularizedIncompleteGammaQ_nat_succ_expPartialSum`, `upperIncompleteGamma_one_minus_nat`, `lowerIncompleteGamma_kummerM_pair`, `tricomiIncompleteGamma_regularized_pair`.

### 2. Error, Dawson and Fresnel: 20 removals

The shared primitive calculus gives entireness, derivatives and the real bridges.
The Faddeeva derivative, Fresnel auxiliary derivatives, Dawson/Fresnel parity and
inverse auxiliary identities follow without admitted integral representations.
The two error-function Kummer forms reuse the old definition and Kummer transformation.

- [DLMF/ErrorFunctions/Basic.lean](DLMF/ErrorFunctions/Basic.lean): `faddeevaW_entire`, `dawsonF_entire`, `fresnelC_entire`, `fresnelS_entire`, `fresnelTail_entire`, `fresnelAuxiliaryFComplex_entire`, `fresnelAuxiliaryGComplex_entire`, `dawsonF_ofReal`, `fresnelC_ofReal`, `fresnelS_ofReal`, `fresnelAuxiliaryFComplex_ofReal`, `fresnelAuxiliaryGComplex_ofReal`, `erf_complex_segment_integral`.
- [DLMF/ErrorFunctions/Relations.lean](DLMF/ErrorFunctions/Relations.lean): `dawsonF_negative`, `fresnel_negative`, `fresnelC_aux`, `fresnelS_aux`, `hasDerivAt_faddeevaW`, `hasDerivAt_fresnelAux`, `erf_kummerM_pair`.

### 3. Ein, E1, Si, Cin and Shi: 24 removals

The factorial-series helper proves the four entire assertions and genuine complex
series convergence. The real bridges use the old real `HasSum` theorems. The central
E1–Ein identity is proved for **every nonzero complex argument**, including the
project's principal value on the negative real axis. It follows by differentiating
the regularized Kummer connection numerator at its integer second parameter;
termwise parameter differentiation identifies the derivative with Ein. This
supplies the E1 series, principal logarithmic-sheet identity and scaled-Gamma
parameter derivative without weakening a branch hypothesis. The continuation
identities preserve inherited logarithms.

- [DLMF/ExpIntegrals/Basic.lean](DLMF/ExpIntegrals/Basic.lean): `expIntegralEin_entire`, `sinIntegral_entire`, `cosIntegralCin_entire`, `sinhIntegral_entire`, `expIntegralEin_ofReal`, `sinIntegral_ofReal`, `cosIntegralCin_ofReal`, `cosIntegral_ofReal`, `sinIntegral_odd`, `cosIntegralCin_even`, `expIntE1_eq_Ein_complex`, `Real.expIntegralEi_negative`, `Real.expIntegralEi_Ein`, `sinIntegral_eq_aux`, `cosIntegral_eq_aux`.
- [DLMF/ExpIntegrals/Continuation.lean](DLMF/ExpIntegrals/Continuation.lean): `expIntE1OnLog_principal`, `expIntE1OnLog_monodromy`, `expIntE1OnLog_halfTurn`, `cosIntOnLog_halfTurn`, `coshIntOnLog_halfTurn`.
- [DLMF/ExpIntegrals/Expansions.lean](DLMF/ExpIntegrals/Expansions.lean): `hasSum_Ein_complex`, `expIntE1_hasSum`, `hasSum_Si_complex`, `hasSum_Ci_complex`.

### 4. Incomplete Beta: 5 removals

The complex-to-real bridges include both endpoints zero and one. Euler and Pfaff
representations specialize the proved continued Gauss transformations, and the
weighted contiguous identity 8.17.13 follows from the old real recurrences. No
positivity assumption on a shifted parameter was introduced.

- [DLMF/IncompleteGamma/Beta.lean](DLMF/IncompleteGamma/Beta.lean): `incompleteBeta_ofReal`, `regularizedIncompleteBeta_ofReal`, `incompleteBeta_hypergeometric_euler`, `incompleteBeta_hypergeometric_pfaff`, `regularizedIncompleteBeta_contiguous_13`.

### 5. Parabolic cylinders and Weber W: 10 removals

Kummer transformation gives both alternative bases. Reciprocal-Gamma entireness
and the regularized Kummer parameter API give entire order dependence of U and V.
The four weighted iterated derivatives follow by induction from the proved first
recurrences. The half-order U/erfc formula holds at every complex argument, directly
from the Kummer bases. Weber W has its specified value and derivative at zero,
using the rotated even/odd basis.

- [DLMF/ParabolicCylinder/Basic.lean](DLMF/ParabolicCylinder/Basic.lean): `parabolicCylinderU_entire_order`, `parabolicCylinderV_entire_order`, `parabolicCylinderEven_kummer_alternative`, `parabolicCylinderOdd_kummer_alternative`, `parabolicCylinderU_iterated_deriv_9`, `parabolicCylinderU_iterated_deriv_10`, `parabolicCylinderV_iterated_deriv_11`, `parabolicCylinderV_iterated_deriv_12`.
- [DLMF/ParabolicCylinder/Relations.lean](DLMF/ParabolicCylinder/Relations.lean): `parabolicCylinderU_half`.
- [DLMF/ParabolicCylinder/Weber.lean](DLMF/ParabolicCylinder/Weber.lean): `pcfW_initial`.

### 6. Associated Legendre and Ferrers: 12 removals

Argument analyticity of P and Olver Q respects the original logarithmic sheet.
A shared logarithmic-gauge derivative and the continued Gauss equation prove the
associated-P ODE at all degrees and orders on its stated slit domain. Six
zero-order degree special values use the existing polynomial bridge; the integer
order-above-degree zeros use the exceptional-parameter regularized Gauss series.
The degree reflection of Ferrers P is Gauss symmetry.

- [DLMF/Legendre/Associated.lean](DLMF/Legendre/Associated.lean): `associatedP_analytic`, `associatedP_ode`, `olverQ_analytic`.
- [DLMF/Legendre/Connections.lean](DLMF/Legendre/Connections.lean): `ferrers_connection_5`.
- [DLMF/Legendre/IntegerTheory.lean](DLMF/Legendre/IntegerTheory.lean): `ferrersP_order_gt_degree`, `associatedP_order_gt_degree`.
- [DLMF/Legendre/SpecialValues.lean](DLMF/Legendre/SpecialValues.lean): `ferrersP_degree_0`, `ferrersP_degree_1`, `ferrersP_degree_2`, `associatedP_degree_0`, `associatedP_degree_1`, `associatedP_degree_2`.

### 7. Struve and Lommel: 5 removals

Both normalized Struve cores are identified with Mathlib's regularized 1F2 at
all orders, preserving reciprocal-Gamma zeros. The radius theorem supplies
convergence and entire argument dependence. Small Lommel s has its exact
regularized 1F2 representation on the original regular parameter domain, including
its Gamma prefactor, and genuine defining-series convergence follows. Capital
Lommel's limiting definition is not used as an unproved specification.

- [DLMF/Struve/Basic.lean](DLMF/Struve/Basic.lean): `hasSum_struveHCore`, `entire_struveHCore`, `hasSum_struveLCore`, `entire_struveLCore`.
- [DLMF/Struve/Lommel.lean](DLMF/Struve/Lommel.lean): `hasSum_lommelS`.

### Remaining priorities

This batch establishes shared interfaces across all seven tracks; it does not
complete the 471-obligation core portfolio. Continue with the repeated-erfc
moment-integral bridge and its cylinder/Kummer transfers, the remaining Beta
contiguous family and singular whole-expression limits, and Si/Ci–E1 identities
and segment/improper integrals. For Legendre, Olver Q's ODE and the Ferrers-Q
connection bridge precede the larger recurrence/Wronskian families. For Struve
and Lommel, the inhomogeneous forcing constants require a coefficient or initial
value argument; the homogeneous third-order 1F2 equation alone is insufficient.
Order entireness, capital-Lommel removable limits and the larger asymptotic
systems remain admitted. The previously flagged Airy transcription error remains
outside this proof batch.

### Validation

The ordinary root build passes with 9,797 jobs. All 31 direct file checks pass:
every changed/new Lean file, the six chapter umbrellas, `DLMF.lean`, `DLMFMathlib.lean`
and `Main.lean`. The compiled axiom audit covers 7,020 `AAR.*` theorem declarations;
its 1,509 admitted names are exactly the previous 1,609 minus these 100, with no
hidden admission dependencies or unexpected axioms. All 100 completed statements
and all 26 added helper theorems pass individual axiom checks.

A source comparison against the pre-batch snapshot confirms unchanged statements,
assumptions and existing definitions, no removed declarations and no new admissions.
The source admission scan, documentation links and `git diff --check` pass.
Toolchain, dependency pins, build directory and the shared `.lake` symlink are
unchanged. Validation artifacts and the exact name census are under
`/tmp/AAR-seven`; no scratch Lean file was added to the project and no commit was made.


## Four-priority admission removal (2026-10-20)

This follow-up implements the four recommended proof tracks and removes **69
original admissions**, reducing the project total from **1,509 to 1,440**. It adds
34 proved AAR helpers and two proved Mathlib-only helpers. Every existing theorem
statement, assumption and definition is unchanged. No declaration was deleted and
no admission or axiom was introduced.

The four tracks account for 30 exponential-integral/error/Fresnel removals,
14 repeated-erfc/cylinder removals, 12 incomplete-Beta removals, and 13
incomplete-Gamma removals. Some files serve more than one track. The exact
file-by-file inventory is recorded below.

### Exponential, error and Fresnel relations

Absolutely convergent even/odd series splitting identifies Ein at imaginary
arguments with Cin and Si. The principal quarter-turn logarithms are proved on
the original right half-plane; they give Si/Ci–E1 and auxiliary-function formulas.
Mathlib's two one-sided logarithmic limits supply the signed negative-axis E1
boundary values. The logarithmic-plane half-turn formulas retain their original
signs. Hyperbolic integrals follow from the same rotations and the real Ei bridge.

The five straight-segment integral formulas use the entire divided difference
`dslope` and equality on the positive real axis. Changing the filled-in value at
the origin does not change the integral. In particular, the totalized quotient
integrands and the existing function definitions are preserved. The general
identity and removable-singularity adapters import Mathlib only.

The signed Fresnel–erf identity follows from derivatives and the value at zero.
It supplies the Faddeeva, complementary-erfc, auxiliary-tail and Kummer forms.
Other transfers give imaginary rotation, auxiliary reflection and rotation,
Dawson–Faddeeva, the Hermite derivative of erf, and the Gamma/Tricomi descriptions
of erfc. All complex branch restrictions are retained.

### Repeated erfc and cylinder moments

Completing the square identifies the Gaussian probability moments with cylinder
U. A real change of scale retains the Jacobian and moment power. An explicit
positive-root computation proves the principal complex-power normalization, and
the integer-index bridge includes the initial index -1.

The bridge transfers the derivative, recurrence, weighted iterated derivatives,
ODE, Hermite and Kummer identities. The general-solution proof uses a conserved
weighted Wronskian and proves the needed initial values nonzero; it does not rely
on an admitted uniqueness or basis theorem. The logarithmic-plane Kummer formula
retains `2 * log z` and is proved for every nonzero z. Chapter 12 receives the
weighted-erfc derivative formula and both Hh representations.

For the import order, the already proved `parabolicCylinderU_half` is moved from cylinder
Relations to Basic, with the same name, statement and proof. Likewise the already
proved Ein and Si HasSum declarations move from Expansions to Basic. These three
relocations are not counted as removals or new helpers.

### Incomplete Beta

All seven remaining elementary contiguous identities are proved. Regularized
Gauss contiguous formulas give neighboring-parameter relations without requiring
the shifted parameters to be positive. Reciprocal Gamma recurrence handles zero
or negative shifted parameters; the original exclusions at a+b=1 remain intact.

The three complex perturbation limits are proved by identifying each whole
contiguous expression with an unshifted value in a punctured neighborhood and
then taking its continuous limit. No individual singular Gamma factor is assigned
a spurious limit. TauCeti's continuous regularized incomplete Beta, via the existing
project normalization adapter, supplies the endpoint limit. The negative-binomial
formula is a genuine HasSum statement obtained from the Euler-transformed
convergent Gauss series, including x=0.

### Incomplete Gamma

Reversing the finite upward-shift correction proves both downward shifts.
Tricomi and Kummer differentiation prove all five weighted iterated-derivative
families. The regularized derivative argument for scaled Gamma is valid at every
parameter, including Gamma zeros.

All six Laplace/Mellin transforms are proved from the existing regularized Kummer
and Tricomi integral theory. The lower-Gamma Mellin formula uses the proved
exponentially weighted Kummer Mellin transform, not the still admitted unweighted
Kummer Mellin statement. Pfaff transformation retains the stated arguments and
convergence regions of the two mixed transforms. The upper-Gamma Laplace formula
covers the original region Re a > -1, Re b > -1: Euler's elementary Gauss integral
is evaluated separately at a=0, at b=0, and otherwise. No convergence hypothesis
was strengthened to bypass those cases.

### Completed theorem inventory

- [DLMF/ErrorFunctions/Relations.lean](DLMF/ErrorFunctions/Relations.lean): `fresnel_mul_I`, `fresnelAux_mul_I`, `fresnelAux_negative`, `dawsonF_faddeeva`, `fresnel_signed_tail`, `fresnelTail_aux`, `fresnel_signed_erf`, `fresnel_signed_faddeeva`, `fresnelAux_signed_erfc`, `iteratedDeriv_erf_hermite`, `erfc_kummerU_pair`, `erfc_upperIncompleteGamma`, `erf_lowerIncompleteGamma`, `erfc_expIntegralE`, `fresnel_kummerM_pair`.
- [DLMF/ErrorFunctions/Repeated.lean](DLMF/ErrorFunctions/Repeated.lean): `iteratedErfc_initial`, `hasDerivAt_iteratedErfc`, `iteratedErfc_recurrence`, `iteratedDeriv_scaled_erfc`, `iteratedErfc_ode`, `iteratedErfc_general_solution`, `iteratedErfc_hermite`, `iteratedErfc_kummerM`, `iteratedErfc_kummerU`, `iteratedErfc_kummerUOnLog`, `iteratedErfc_parabolicCylinderU`, `iteratedErfc_probability`.
- [DLMF/ExpIntegrals/Basic.lean](DLMF/ExpIntegrals/Basic.lean): `expIntegralEin_segment_integral`, `sinIntegral_segment_integral`, `cosIntegralCin_segment_integral`, `sinhIntegral_segment_integral`, `coshIntegral_segment_integral`.
- [DLMF/ExpIntegrals/Continuation.lean](DLMF/ExpIntegrals/Continuation.lean): `expIntAuxFOnLog_halfTurn`, `expIntAuxGOnLog_halfTurn`, `expIntE1_negative_boundary`, `expIntegralEi_boundary_average`, `sinhIntegral_eq_Ei`, `coshIntegral_eq_Ei`, `sinIntegral_eq_E1`, `cosIntegral_eq_E1`, `expIntAux_eq_E1`.
- [DLMF/ExpIntegrals/Expansions.lean](DLMF/ExpIntegrals/Expansions.lean): `expIntAux_eq_kummerU`.
- [DLMF/IncompleteGamma/Beta.lean](DLMF/IncompleteGamma/Beta.lean): `regularizedIncompleteBeta_contiguous_12`, `regularizedIncompleteBeta_contiguous_14`, `regularizedIncompleteBeta_contiguous_15`, `regularizedIncompleteBeta_contiguous_16`, `regularizedIncompleteBeta_contiguous_17`, `regularizedIncompleteBeta_contiguous_18`, `regularizedIncompleteBeta_contiguous_19`, `regularizedIncompleteBeta_contiguous_limit_12`, `regularizedIncompleteBeta_contiguous_limit_16`, `regularizedIncompleteBeta_contiguous_limit_17`, `incompleteBeta_continuedFraction_endpoint_limit`, `regularizedIncompleteBeta_negative_binomial_sum`.
- [DLMF/IncompleteGamma/SeriesRecurrences.lean](DLMF/IncompleteGamma/SeriesRecurrences.lean): `lowerIncompleteGamma_shift_down`, `upperIncompleteGamma_shift_down`, `lowerIncompleteGamma_iteratedDeriv_scaled_power`, `upperIncompleteGamma_iteratedDeriv_scaled_power`, `lowerIncompleteGamma_iteratedDeriv_scaled_exp`, `upperIncompleteGamma_iteratedDeriv_scaled_exp`, `tricomiIncompleteGamma_iteratedDeriv_scaled`.
- [DLMF/IncompleteGamma/ZerosIntegrals.lean](DLMF/IncompleteGamma/ZerosIntegrals.lean): `regularizedGamma_laplace`, `upperIncompleteGamma_laplace`, `lowerIncompleteGamma_mellin`, `upperIncompleteGamma_mellin`, `lowerIncompleteGamma_mellin_laplace`, `upperIncompleteGamma_mellin_laplace`.
- [DLMF/ParabolicCylinder/Relations.lean](DLMF/ParabolicCylinder/Relations.lean): `parabolicCylinderU_nat_add_half_deriv`, `parabolicCylinderU_hh`.

### Remaining obligations

These four tracks establish the reusable transfers; they do not finish the
chapters. In Chapter 7, the repeated-tail integral, repeated-erfc Taylor HasSum,
continued fraction and sector asymptotics remain admitted, as do further
Fresnel hypergeometric and norm formulas. Chapter 6 still has improper and
oscillatory representations, bounds, continued fractions and asymptotic theory.
The incomplete-Beta quadratic transformation, Mellin–Barnes integral and continued
fraction convergence remain. Incomplete-Gamma zero geometry, additional Bessel
and Laguerre series, multiplication formulas and asymptotic systems also remain.

The project now has 69 exponential-integral, 120 error-function, 199
incomplete-Gamma/Beta, 160 Struve, 106 cylinder, 306 Legendre, 363 Airy and
117 earlier-theory admissions. The earlier Airy source-transcription issue remains
outside this batch. No new false or suspected-false statement was identified.

### Validation

The ordinary root build passes with 9,797 jobs. All 19 direct checks pass: the
12 source files changed in this follow-up, four affected chapter umbrellas,
`DLMF.lean`, `DLMFMathlib.lean` and `Main.lean`.

The compiled audit covers 7,062 AAR theorem declarations. Its 1,440 admitted names
are exactly the baseline 1,509 minus the 69 statements above, with no unexpected
axioms. Every completed theorem and each of the 36 new helpers is individually
free of `sorryAx` dependencies. The source comparison confirms unchanged existing
statements and definitions, no removed declarations, and no new admissions.

The affected-source admission scan, documentation links and `git diff --check`
pass. Toolchain, dependency pins, build directory and shared `.lake` symlink are
unchanged. Artifacts, the exact admitted-name census and direct-check logs are in
`/tmp/AAR-next4`. No project scratch file or commit was created.


## Struve and Lommel forcing (2026-10-20)

This batch removes **15 admissions**, taking the exact project census from
**1,440 to 1,425**. It preserves all existing statements, hypotheses, definitions,
principal branches and parameter exclusions. No new admissions or axioms were
introduced.

The reusable result is
`DLMF.Hypergeometric.regularized1F2_one_inhomogeneous_ode` in
[GeneralizedCalculus.lean](DLMF/Hypergeometric/Basic/GeneralizedCalculus.lean).
For F(z) equal to the regularized 1F2 with upper parameter one, it proves

`z² F'' + (b+c-1) z F' + ((b-1)(c-1)-z) F = 1/(Γ(b-1) Γ(c-1))`.

Its proof cancels only the nonzero natural coefficient n+1. Reciprocal-Gamma
recurrence retains every exceptional lower parameter. A quadratic substitution
and a branch-specified power gauge then give the exact Struve and small-Lommel
forcing. This proves the forcing constant directly; the third-order homogeneous
hypergeometric equation alone would not determine it.

Subtracting the proved homogeneous Bessel solutions gives the Struve K and M
equations. The existing all-order J/Y fundamental system gives the five ordinary
affine solution formulas, including their reverse implications for functions
specified only on the open slit plane. It also gives the small-Lommel general
solution. The two half-turn continuation formulas follow from the squared
exponential coordinate and retain inherited logarithms.

The Fresnel tail norm identity is proved on the entire real axis as a reusable
helper. Real/complex bridges and the existing auxiliary reflection formulas give
both acquired half-axis statements.

### Completed theorem inventory

- [Struve Basic](DLMF/Struve/Basic.lean): `struveHOnLog_shift`, `struveLOnLog_shift`,
  `struveH_ode`, `struveK_ode`, `struveL_ode`, `struveM_ode`, and
  `struve_general_solution_11` through `struve_general_solution_15`.
- [Lommel](DLMF/Struve/Lommel.lean): `lommelS_ode` and `lommel_general_solution`.
- [Error-function relations](DLMF/ErrorFunctions/Relations.lean):
  `fresnelTail_norm_sq_nonneg` and `fresnelTail_norm_sq_nonpos`.

The modified Struve general-solution formulas, both zero-order series,
order analyticity, Struve recurrences and capital-Lommel parameter continuation
remain admitted. This batch does not establish a capital-Lommel equation by
appealing to its still unproved parameter limit.

### Validation

The ordinary root build passes with 9,797 jobs. All 10 direct checks pass:
the four changed Lean files, the three affected chapter umbrellas, `DLMF.lean`,
`DLMFMathlib.lean` and `Main.lean`.

The compiled audit covers 7,081 AAR theorem constants. Its 1,425 admitted names
are exactly the previous 1,440 minus the 15 completed statements. Each completed
theorem and each of the 14 new theorem helpers is individually free of `sorryAx`;
there are no unexpected axioms. The source comparison also checks unchanged
existing statements and definitions, no removed declarations and no new
admissions. The other new declaration is the cleared Bessel residual operator.

The affected-source admission scan, local documentation links and
`git diff --check` pass. Dependency pins, toolchain, build settings and the shared
`.lake` symlink are unchanged. The snapshot, census, exact axiom inventories and
direct-check logs are retained in `/tmp/AAR-nextbatch`. No commit was made.

## Next proof priorities after the forcing batch

The recommendation is to continue proving shared identities first and then their
specializations. The current totals are 363 Airy, 306 Legendre, 199 incomplete
Gamma/Beta, 147 Struve, 118 error-function, 106 cylinder, 69 exponential-integral
and 117 earlier-theory admissions. The largest raw count is not necessarily the
best first target: tables, zero geometry and uniform asymptotics usually need
more new analysis than parameter shifts and transformations.

### 1. Struve calculus and elementary specializations

[Properties.lean](DLMF/Struve/Properties.lean) contains 14 admitted derivative,
order-recurrence, weighted-derivative and iterated-derivative statements. Start
with a reciprocal-Gamma coefficient shift and the existing generalized
hypergeometric derivative. Derive the two order recurrences and first
derivatives, then the weighted and iterated forms. This is the strongest
immediate reuse of the newly proved regularized-series core.

Complete `struve_general_solution_16` and `_17` in
[Basic.lean](DLMF/Struve/Basic.lean) by applying the same Abel/Wronskian argument
to the already proved I/K equations and nonzero Wronskian. The ordinary J/Y
basis theorem alone does not prove this modified pair. The two zero-order
series need Gamma half-integer coefficient simplification. The 12 half-integer
and elementary formulas in Properties can then use reciprocal-Gamma zeros,
series shifts and the existing Bessel half-integer formulas. These are 30
concrete candidate admissions across this track, not a guarantee of a fixed
batch size. Preserve the statements at zero in the four entire integer-order
derivative specializations; a slit-plane calculation alone is insufficient.

### 2. Short incomplete-Gamma and error-function transfers

[SpecialValues.lean](DLMF/IncompleteGamma/SpecialValues.lean) still admits
`lowerIncompleteGamma_half_square`, `upperIncompleteGamma_half_square`,
`tricomiIncompleteGamma_half_negative_square`, the half-integer Q finite sum, the negative-
integer upper-Gamma finite sum and the two Whittaker representations. Most can
use the now proved erf/erfc, Dawson, recurrence and Whittaker bridges. Check the
import order when sharing an error-function relation: the current chapter
imports prevent simply importing the downstream Relations module here.

Also prioritize `lowerIncompleteGamma_large_parameter_hasSum` in
[Asymptotics.lean](DLMF/IncompleteGamma/Asymptotics.lean), which is a convergent
series specialization of the proved scaled-Gamma series despite its filename.
It should precede the actual large-parameter estimates. The logarithmic-plane
square identities are a separate continuation step; principal-sheet formulas
must not be substituted without that step.

### 3. Associated Legendre and Ferrers foundations

This is the largest remaining systematic hypergeometric transfer. First prove
the associated-P and Ferrers-P recurrences in
[AssociatedRecurrences.lean](DLMF/Legendre/AssociatedRecurrences.lean), using
regularized Gauss contiguous relations and the proved gauge derivative.
They do not need the Q connection theory first.

Then complete `olverQ_ode`, `ferrersP_w1_w2`,
`ferrersQ_hypergeometric`, `ferrersQ_order_limit` and `ferrersQ_ode` in
[Associated.lean](DLMF/Legendre/Associated.lean). These supply the two Q
normalizations and their integer-order limiting argument. They support the
Q recurrences, connection formulas, Wronskians and special values as a coherent
follow-up. Keep Gamma-pole exclusions and the separate real Ferrers/principal
complex branches explicit. This track has a higher initial cost than the
short transfers above, but a substantially larger downstream return.

### 4. Error-function Taylor coefficients and generalized trigonometric integrals

In [Repeated.lean](DLMF/ErrorFunctions/Repeated.lean), prove
`iteratedErfc_hasSum` by even/odd splitting of the proved Kummer representation.
A reciprocal-Gamma/Pochhammer identity valid at Gamma poles is the shared
coefficient lemma; avoid cancelling a Gamma factor that can vanish. The tail
integral needs a proved decay limit in addition to the existing derivative.

In [Relations.lean](DLMF/ErrorFunctions/Relations.lean), the Faddeeva higher-
derivative recurrence and two Fresnel 1F2 identities are finite-calculus and
coefficient-transfer targets. In
[SineCosine.lean](DLMF/IncompleteGamma/SineCosine.lean), begin with the upper
Gamma combination identity, the lower even/odd series identity, parameter
shifts and elementary specializations. Oscillatory improper integrals need
separate convergence proofs and should follow these algebraic bridges.

### 5. Shared asymptotics and transforms, then geometry

After the identity tracks, transfer already proved Tricomi asymptotics to upper
Gamma, generalized exponential integrals and repeated erfc, checking sector
widths and inherited logarithms before claiming reuse. Promote an older
Confluent admission when it is a necessary shared input; the unweighted Kummer
Mellin transform is one example worth assessing. Bessel/Laguerre expansions,
continued-fraction convergence and capital-Lommel continuation require further
summability, convergence or parameter-uniform analysis.

The two remaining Gamma admissions are a complex Gamma-ratio norm bound and
the Mellin–Barnes Selberg integral. The two remaining Bessel admissions are
Gegenbauer addition and Nicholson's integral. These are substantive separate
projects rather than immediate specializations of the new Struve equation;
they should not displace the higher-return identity work merely to finish a
chapter.

Airy complex/logarithmic Bessel connections remain a worthwhile later reuse
track, ahead of zero tables and hyperasymptotics. First correct the previously
identified sign transcription in `besselJ_third_eq_airy_complex`, as documented
above. No new false or suspected-false theorem was identified in this batch.


## Four-track identity proofs (2026-10-20)

This batch works through all four identity tracks recommended after the forcing
batch. It removes **58 admissions**, taking the source and compiled census from
**1,425 to 1,367**. Every existing theorem statement, hypothesis and definition
is unchanged; no false statement or new missing hypothesis was found. The new
common signed quadratic Struve expression is a helper definition, not a change
to either Struve normalization. The remaining counts are 363 Airy, 299 Legendre,
182 incomplete Gamma/Beta, 119 Struve, 112 error functions, 106 cylinders,
69 exponential integrals and 117 earlier-theory obligations.

### Proved statements

The following inventory records original admissions replaced by complete proofs.
Names in the incomplete-Gamma and error-function modules belong to
`DLMF.Confluent`; the other groups use their corresponding project namespaces.

### Struve: 28

In [Basic.lean](DLMF/Struve/Basic.lean):

- `struve_general_solution_16`.
- `struve_general_solution_17`.
- `struveH_zero_order_series`.
- `struveL_zero_order_series`.

In [Properties.lean](DLMF/Struve/Properties.lean):

- `struveH_neg_nat_sub_half`.
- `struveL_neg_nat_sub_half`.
- `struve_special_6`.
- `struve_special_10`.
- `struve_special_5`.
- `struve_special_8`.
- `struve_special_12`.
- `struve_special_7`.
- `struve_special_9`.
- `struve_special_11`.
- `struveH_recurrence`.
- `struveH_derivative`.
- `struveH_weighted_deriv_27`.
- `struveH_weighted_deriv_28`.
- `struveH_iterated_weighted_deriv`.
- `struveH_zero_deriv`.
- `struveH_one_weighted_deriv`.
- `struveL_recurrence`.
- `struveL_derivative`.
- `struveL_weighted_deriv_29`.
- `struveL_weighted_deriv_30`.
- `struveL_iterated_weighted_deriv`.
- `struveL_zero_deriv`.
- `struveL_one_weighted_deriv`.

### Incomplete Gamma and generalized trigonometric integrals: 17

In [Asymptotics.lean](DLMF/IncompleteGamma/Asymptotics.lean):

- `lowerIncompleteGamma_large_parameter_hasSum`.

In [SineCosine.lean](DLMF/IncompleteGamma/SineCosine.lean):

- `genUpperTrig_gamma`.
- `genSinInt_order_zero`.
- `genSinInt_hasSum`.
- `genCosInt_hasSum`.
- `genSinIntTail_aux`.
- `genCosIntTail_aux`.

In [SpecialValues.lean](DLMF/IncompleteGamma/SpecialValues.lean):

- `lowerIncompleteGamma_half_square`.
- `tricomiIncompleteGamma_half_negative_square`.
- `upperIncompleteGamma_half_square`.
- `regularizedIncompleteGammaQ_half_nat`.
- `upperIncompleteGamma_neg_nat_finite`.
- `lowerIncompleteGamma_whittakerM`.
- `upperIncompleteGamma_whittakerW`.
- `erf_lowerIncompleteGammaOnLog_square`.
- `erfc_upperIncompleteGammaOnLog_square`.
- `erfc_kummerUOnLog_square`.

### Legendre: 7

In [Associated.lean](DLMF/Legendre/Associated.lean):

- `olverQ_ode`.

In [AssociatedRecurrences.lean](DLMF/Legendre/AssociatedRecurrences.lean):

- `ferrersP_recurrence_3`.
- `ferrersP_recurrence_5`.
- `ferrersP_recurrence_4`.
- `associatedP_recurrence_3`.
- `associatedP_recurrence_5`.
- `associatedP_recurrence_4`.

### Error functions: 6

In [Basic.lean](DLMF/ErrorFunctions/Basic.lean):

- `fresnelC_hasSum`.
- `fresnelS_hasSum`.

In [Relations.lean](DLMF/ErrorFunctions/Relations.lean):

- `iteratedDeriv_faddeevaW_recurrence`.
- `fresnelC_hypergeometric`.
- `fresnelS_hypergeometric`.

In [Repeated.lean](DLMF/ErrorFunctions/Repeated.lean):

- `iteratedErfc_hasSum`.

### Shared proof inputs and branch handling

The Struve calculus uses lower-parameter contiguous relations for regularized
`₁F₂(1;b,c;z)`. Reciprocal-Gamma recurrence is used directly, including its
zeros. The four entire integer-order derivative statements are extended across
the origin by entire-function uniqueness. The I/K solution formulas use Abel's
identity and the already proved Wronskian for every complex order. The negative
half-integer families follow from the Bessel derivative ladders, and the
modified elementary values follow by rotating the entire `₀F₁` series.
Only the two positive half-integer finite-sum families remain from the 30
concrete Struve candidates in the preceding review.

The Gamma transfers use the proved continued-P/Q shift formulas, the ordinary
Gamma recurrence, the Dawson/Kummer bridge and the Whittaker definitions. The
half-order logarithmic continuation has the explicit entire erf antiderivative;
this evaluates the defining segment integral without replacing an inherited
logarithm by a principal logarithm of a square. The exact large-parameter
`HasSum` follows from the scaled-Gamma exponential series and makes no claim
about a large-parameter remainder estimate.

The Legendre degree and derivative recurrences are linear combinations of
regularized Gauss contiguous relations, including zero balanced upper
parameters. Ferrers derivatives have real source scalar; the associated-P and
Olver-Q derivatives have complex source scalar. The Olver-Q equation follows
from its quadratic reciprocal-argument substitution and logarithmic gauge,
with no exclusions on the degree or order.

Mathlib's entire Taylor theorem and the proved weighted cylinder derivative
ladder supply the repeated-erfc coefficients, including all reciprocal-Gamma
zeros. Differentiating the proved Faddeeva equation gives the higher-derivative
recurrence. Mathlib's sine/cosine series, dominated convergence for interval
integrals and the monomial integral give the Fresnel series; positive-parameter
Gamma coefficient reductions identify their regularized `₁F₂` forms. The
sine/cosine power-series declarations were moved from the downstream Series
module into Basic without changing their names or statements. Four existing
scaled-Gamma series and shift theorems were similarly moved into Basic to
make the special-value import order explicit.

### Validation

- `lake build > /tmp/DLMF-build.log 2>&1` passes all 9,797 jobs.
- All 15 Lean files changed in this batch pass direct `lake env lean` checks,
  together with eight affected chapter umbrellas and `DLMF.lean`, `DLMFMathlib.lean`
  and `Main.lean`: 26 direct checks, all successful.
- The compiled audit covers 7,127 AAR theorem constants. Its 1,367 admitted names
  are exactly the previous admitted set minus the 58 completed statements.
  Each completed theorem and all 34 new theorem/lemma helpers are independent
  of `sorryAx`; there are no unexpected axioms. The other new declaration is
  the common signed quadratic Struve helper definition.
- Source comparison verifies unchanged existing statements and definition
  bodies, no removed declarations and no new admissions. Declaration relocations
  are matched by full name.
- The affected-source admission scan, documentation links and `git diff --check`
  pass. Toolchain, dependency pins, build directory and `.lake` symlink are
  unchanged. Artifacts and exact inventories are in `/tmp/AAR-fourtracks`.
  No commit was made.

### Unfinished follow-ups from these four tracks

The work above does not complete every candidate in the preceding review.

1. `struveK_nat_add_half` and `struveL_nat_add_half` remain admitted. Their
   elementary starting values and order recurrences are now available; the
   remaining step is the finite factorial-sum recurrence with its index bounds.
2. The P order recurrences (`ferrersP_recurrence_1`, `_2` and
   `associatedP_recurrence_6`, `_7`) remain. The completed degree recurrences
   retain every exceptional order and can support their contiguous reductions.
3. The larger Ferrers-Q foundation remains: `ferrersP_w1_w2`,
   `ferrersQ_hypergeometric`, `ferrersQ_order_limit` and `ferrersQ_ode`.
   Prioritize the normalized quadratic connection and the W1/W2 equations,
   followed by parameter continuity and the integer-order limit. The project's
   joint `entire_regularized_parameters` statement is still admitted; it is
   not a proved input available for this continuation argument. However, the
   proved `analyticOnNhd_regularizedGaussHypergeometricFun_comp` already supplies analyticity
   along entire parameter curves, including simultaneous changes to the upper
   parameters. The follow-up below uses that sufficient one-parameter result;
   the full joint-entireness statement is unnecessary for this continuation.
4. `genLowerTrig_gamma`, the generalized-trigonometric parameter shifts and
   complement formulas remain. The new absolute-convergence lemma supplies
   the direct power-series input for an even/odd scaled-Gamma decomposition.
   The repeated-erfc tail and oscillatory improper integrals still need decay
   and convergence arguments in addition to the available derivative identities.

The negative-integer upper-Gamma logarithmic `HasSum`, full logarithmic Gamma
monodromy, complex erf/Faddeeva series and the broader asymptotic estimates also
remain separate obligations. The newly completed local identities have not been
used to label any of these admitted results as proved.


## Finite Struve sums and Ferrers foundations (2026-10-20)

This follow-up removes **11 admissions**, taking the source and compiled census
from **1,367 to 1,356**. Existing statements, hypotheses and definition bodies
are unchanged. No false or suspected-false statement or missing hypothesis was
found. The two new Struve helper definitions describe finite Laurent sums; they
do not replace the existing special-function definitions.

### Completed statements

### Struve: 2

In [Properties.lean](DLMF/Struve/Properties.lean):

- `struveK_nat_add_half`.
- `struveL_nat_add_half`.

### Legendre: 6

In [Associated.lean](DLMF/Legendre/Associated.lean):

- `ferrersP_w1_w2`.
- `ferrersQ_ode`.

In [AssociatedRecurrences.lean](DLMF/Legendre/AssociatedRecurrences.lean):

- `ferrersP_recurrence_1`.
- `ferrersP_recurrence_2`.
- `associatedP_recurrence_6`.
- `associatedP_recurrence_7`.

### IncompleteGamma: 3

In [Basic.lean](DLMF/IncompleteGamma/Basic.lean):

- `lowerIncompleteGamma_parameter_analytic`.
- `lowerIncompleteGammaOnLog_monodromy`.

In [SineCosine.lean](DLMF/IncompleteGamma/SineCosine.lean):

- `genLowerTrig_gamma`.

### Proof inputs and parameter conventions

The two Struve finite-sum families follow by order induction from the existing
half-order values and derivative ladders. A common signed finite Laurent sum
has an explicit factorial shift and derivative recurrence. Equality on a
neighborhood supplies the derivative needed by the induction. Every original
finite index range, factorial and inherited power is retained. Together with
the preceding batch, this completes all 30 concrete Struve candidates identified
in the four-track review; the remaining 117 Struve/Lommel/Anger obligations are
other results.

The four P order recurrences reduce to two regularized Gauss contiguous
identities. Positive real gauge identities handle Ferrers functions, while
associated-P retains the existing logarithms of `z-1` and `z+1`. The reductions
do not divide by the upper parameters, so terminating and exceptional orders
remain covered.

The new `regularized_quadratic_connection_complementary` first normalizes the
proved ordinary quadratic connection at positive real lower parameter. Entire
parameter-curve analyticity and complex uniqueness then extend the identity to
every lower parameter. Only Gamma factors known to be nonzero are cancelled;
reciprocal Gamma factors at other arguments retain their zeros. Mathlib's
reflection formula converts these coefficients to the Ferrers W₁/W₂
normalization, and positive real logarithms identify the gauges on `(-1,1)`.

The Ferrers-Q differential equation follows directly from its defining
quadratic Gauss representations. A shared pair of complex derivative identities
for the quadratic pullback and gauge is restricted to real arguments, and the
two Gauss equations give the equation for their constant linear combination.
This proof does not use the still-admitted Ferrers-Q connection or order limit.

Lower-Gamma parameter analyticity uses the proved regularized Kummer
parameter-curve API, Mathlib's entire reciprocal Gamma and its nonvanishing at
regular parameters. The logarithmic monodromy follows from the definition and
integer periodicity of the complex exponential. The lower trigonometric/Gamma
bridge splits the proved alternating scaled-Gamma series into its even and odd
parts. The new logarithmic sine and cosine `HasSum` helpers are absolutely
convergent for every parameter, including totalized exceptional coefficients;
the original bridge retains its regular-parameter hypothesis.

### Validation

- `lake build > /tmp/DLMF-build.log 2>&1` passes all 9,797 jobs.
- Six changed Lean files, eight affected chapter umbrellas and `DLMF.lean`,
  `DLMFMathlib.lean` and `Main.lean` pass all 17 direct `lake env lean` checks.
- The compiled audit covers 7,149 AAR theorem constants. Its 1,356 admitted names
  are exactly the previous set minus these 11 completed statements. Every
  completed statement and all 16 new theorem/lemma helpers have no `sorryAx`
  dependency; no unexpected axioms occur.
- Source comparison verifies unchanged existing statements and definition
  bodies, no removed declarations and no introduced admissions. The moved
  finite-sum and lower-trigonometric declarations retain their full names.
- The source admission scan, local documentation links and `git diff --check`
  pass. Toolchain, dependency pins, build output and `.lake` symlink are
  unchanged. Artifacts and exact inventories are in `/tmp/AAR-followthrough`.
  No commit was made.

The current counts are 363 Airy, 293 Legendre, 179 incomplete Gamma/Beta,
117 Struve, 112 error functions, 106 cylinders, 69 exponential integrals and
117 earlier-theory obligations. Of the 547 acquired Chapter 6–8 statements,
187 are proved and 360 remain; of the 626 Chapter 11/12/14 statements, 110 are
proved and 516 remain.

### Remaining work in these tracks

1. Prove `ferrersQ_hypergeometric` from the regularized quadratic connection,
   Euler transformation and Gamma normalization. The existing hypothesis does
   not exclude poles at `ν-μ+1`; keep reciprocal-Gamma zeros rather than adding
   a regularity assumption there.
2. Prove parameter continuity of the W₁/W₂ expression at regular classical-Q
   parameters, then `ferrersQ_order_limit` using the connection on punctured
   neighborhoods of integer order. The proved parameter-curve analyticity API
   suffices for this argument. The admitted joint-entireness theorem remains
   a separate theorem to prove, not a missing prerequisite here.
3. Continue the Gamma/trigonometric complement and parameter-continuation work.
   The lower bridge and lower-parameter analyticity are now proved; the upper
   parameter-entire theorem, the removable half-Gamma/trigonometric values and
   the full logarithmic upper-Gamma monodromy remain. Oscillatory integrals and
   limits at infinity also require genuine convergence and decay estimates.
4. The negative-integer upper-Gamma logarithmic `HasSum`, complex erf/Faddeeva
   series, repeated-erfc tail and broader asymptotic estimates remain separate
   obligations. None is counted as completed by these local identities.


## Project-wide admission triage and statement corrections (2026-10-20)

The ordinary build passed before this review with **1,356 admissions**, matching
a comment-stripped source census. Every admission was classified by area against the
proved project core, Mathlib and TauCeti. Each cited source lemma was checked to exist
and not to be admitted. The routes were reasoned out but not compiled, so the tier
counts below are estimates, not proofs.

The tiers are:

- **A**: a short proof from proved results (specialization, bridge, finite calculation).
- **B**: needs one new shared helper, which also unlocks other admissions.
- **C**: needs substantial new theory.
- **D**: defer (zero tables and counts, numerics, uniform and turning-point asymptotics,
  hyperasymptotics, continued-fraction convergence, Mehler–Fock inversion).
- **F**: suspected false, mis-transcribed or missing a hypothesis.

Totals: A 302, B 428, C 374, D 236, F 16. By area:

- Airy, 363: A 58, B 142, C 105, D 51, F 7.
- Legendre, 293: A 68, B 101, C 90, D 33, F 1.
- Incomplete Gamma/Beta and exponential integrals, 248: A 56, B 95, C 43, D 54, F 0.
- Error functions and parabolic cylinders, 218: A 66, B 43, C 48, D 59, F 2.
- Struve, Anger–Weber, Lommel and Bessel, 119: A 43, B 26, C 30, D 16, F 4.
- Earlier theory, 115: A 1 plus 10 Whittaker corollaries of admitted Kummer
  representations, B 21, C 58, D 23, F 2.

No earlier-theory admission is used by any proof elsewhere in the project, so none of
them blocks a newer proof directly. Their value is mathematical reuse.

### Statement corrections (Priority 0)

Each correction was compared with the DLMF TeX source on 2026-10-20 and is recorded
in the declaration docstring.

- `besselJ_third_eq_airy_complex` (9.6.11): the bracket is now
  `sqrt 3 * Ai(-z) - ε * Bi(-z)`, as in DLMF. The earlier transcription had the bracket
  of 9.6.13 and was false at `z = 1`.
- 9.6.11, 9.6.13, 9.6.15, 9.6.17 and 9.6.19: the factor `(3/z)^(1/2)` is now
  `sqrt 3 * z^(-1/2)`. The left sides use the logarithmic `airyLogZeta`; on the negative
  real axis the principal `(3/z)^(1/2)` has the opposite sign, so the hypothesis `z ≠ 0`
  made each statement false at `z = -1`.
- `smirnovAiryU1_olver`, `smirnovAiryU2_olver` (9.13.23–24): `Even m` added. DLMF
  defines `W_m(±t)` only for even `m` (9.13.17); for odd `m` the order-`t^m` term does
  not cancel.
- `weberM1` (11.10.24): now `(n+1)/2`, the docstring's own `⌊(n-1)/2⌋+1`. The earlier
  `n/2` gave an empty sum at `n = 1`, contradicting `weberE_zero`.
- `struveH_relative_bound` (11.4.14–15): the bound is now
  `2/3 * (exp(|z|^2/(4d)) - 1)`. **DLMF 11.4.15 as printed,
  `2/3 * exp(|z|^2/(4d) - 1)`, is false**: at `ν = 1000`, `z = iy`, `y^2/4 = |ν+3/2|`
  the series gives `|θ| > 0.93`. The corrected bound follows from
  `(3/2)_n ≥ (3/2) n!` and `|(ν+3/2)_n| ≥ d^n`.
- `struveH_bessel_series_18` (11.4.18): hypothesis `ν + 1/2 ∉ -ℕ` added. DLMF's term
  with `2k+2ν+1 = 0` is a removable quotient, but the totalized Lean term is zero, so the
  statement claimed `H_{-1/2} = 0`.
- `struveH_integral_product` (11.7.12): hypotheses `Re μ, Re ν > -3/2` added. DLMF states
  only `Re(μ+ν) > 0`, under which the integral diverges (at `μ = 3`, `ν = -2` the
  integrand grows like `t^(1/2) cos(...)`).
- `pcfOlverPair` (12.10.11): the coefficient of the `u`-equation is now `3(s+1)`, as in
  DLMF. With `3/2(s+1)` no polynomial solution exists at `s = 0`, so `Classical.epsilon`
  returned an unspecified polynomial and `pcfOlverU_spec`, `pcfOlverUV_initial` were false.
  The `r`-recurrence coefficient `3/2(s+1)` (12.10.12) was already correct.
- `conicalEta_mapping` (14.20(viii)): hypothesis now `0 < α`. At `α = 0` the relation is
  `sqrt η = arccos x`, so `η → π^2`, not `∞`, as `x → -1`.
- 13.9.11–15, zeros of `U(a,b,·)`: DLMF's `T(a,b)` counts zeros in the sector `|ph z| < π`
  under `b ≤ 1` and nonintegral `a`, `b`, `a-b+1`. Its `P(a,b)` counts **positive** zeros.
  - The old `kummerU_posZeros_gamma_pos/neg` used the `T` formulas for positive zeros,
    without hypotheses, and were false (for example `(a,b) = (-1.3,-2.2)` has no positive
    zeros). They are replaced by `kummerU_sectorZeros_gamma_pos/neg` over the new
    `kummerUSectorZeros`, with DLMF's hypotheses.
  - 13.9.14 is acquired as `kummerU_posZeros_ceil` (admitted).
  - 13.9.15 is **proved** as `kummerU_posZeros_none_of_le`, stronger than DLMF. Kummer's
    transformation reduces it to the proved 13.9.13 form at first parameter `a-b+1 ≥ 0`.
  - The earlier `kummerU_negZeros_none` concerns the negative axis, so its `dlmf 13.9.E15`
    tag was removed. The statement is unchanged. The earlier removal of a negative-axis
    "13.9.14" rested on the same misreading of `P`.

Also noted, but not changed: `sinIntegralAuxiliaryF_laplace_integral` at `z = 0` relies on Lean's
`log 0 = 0`. `legendreQPoly_convolution` uses `legendreP` at all complex `z`, where the
polynomial bridge is so far proved only for `1+z` in the slit plane.

### Priority 1: tier-A proofs, by area

1. Parabolic cylinders, about 47: all of `Basic` (rotated connections, real forms, phases,
   series), eleven `Relations` (Kummer/Whittaker forms, addition theorems, the Bessel-K
   values from the seed `parabolicCylinderU_bessel_10`), both Hermite statements, twelve Weber-`W`
   results, and a few `Integrals`/`AsymptoticsZeros` items.
2. Legendre, about 68: `SpecialValues` (22), integer-order and Rodrigues results,
   reflections, singular behaviour, conical ODE and series, Christoffel sums, generating
   function, spherical-harmonic specializations, and boundary values from one-sided
   logarithm limits.
3. Incomplete Gamma and exponential integrals, about 56: Euler and Tricomi–Laplace
   integrals, the `E_p` series family, ODEs, entire dependence on the parameter, Ein and
   Ei real integrals, and Si/Cin auxiliary derivatives.
4. Struve, Anger and Weber, about 43: finite-interval calculus for Anger and Weber
   (entireness, derivatives, recurrences, ODEs, Anger–Weber relations), the `angerS1/S2`
   regularized series, parameter entireness of the Struve cores, and `lommelCapital_neg_order`.
5. Airy, about 58: twenty `airyChi` table rows from one closed form, the modulus/phase
   identities, negative-order Hankel unfoldings, double integrals, `airyU_product`,
   `scorer_zero`, and real zeros of the derivatives.
6. Error functions, about 19: complex erf and Faddeeva series, Fresnel tail integrals,
   three Voigt identities, Mills ratio, simple zeros.
7. Earlier theory: `mellin_regularizedHGFun` (Kummer transformation plus the proved
   `mellin_regularizedHGFun_exp`).

### Priority 2: shared helpers, ranked by admissions unlocked

- Airy logarithmic-plane exponent lemma for `airyBesselIOnLog`/`airyBesselJOnLog`:
  about 49 of the `Relations` admissions, after the corrections above.
- Ferrers W-basis lemma, writing P and Q through the even and odd ₂F₁ solutions in the
  all-parameter π/Γ form: about 35 Legendre admissions.
- Airy modulus–phase polar form `Bi + i Ai = M e^{iθ}`: about 33.
- Integration along horizontal and vertical rays with Tricomi decay: about 21 in
  Chapters 6 and 8.
- Scorer series core: about 20. Generalized Airy ₀F₁ derivative system: about 10.
- `upperIncompleteGammaOnLog` package (Gamma difference, `a = 0` value through Ein, recurrence):
  about 14, then about 9 from its logarithmic-sector expansion.
- Struve termwise Beta/Poisson integration: about 11. Anger sine-power moments: about 7.
- The erfc bound for `Re z^2 > 0`, the shifted E₁ Laplace representation and the Voigt
  Fubini representation: about 9 each.
- `kummerU_gauss`, then `kummerU_stieltjes`, `kummerU_integral_besselK` (stated on the
  slit plane) and `kummerU_barnes_exp`: these close their Whittaker corollaries and
  8.6.4, 6.2.2, 8.6.6 and 8.6.11.
- Parameter holomorphy of integrals and series is needed in Legendre, incomplete Gamma,
  Struve and `entire_regularized_parameters`, and should be proved once in `ToMathlib`.

Defer the D tier. A continued-fraction convergence helper would eventually reach 16
admissions, all of tier C.

DLMF111214Acquisition.md still lists some proved §11.4 items as admitted, and its line
anchors are out of date.

### Tier-A proof batch: results

Six parallel proof passes, one per area, and one direct proof removed **319 original
admissions**: from 1,356 to 1,038, counting the new 13.9.14 admission. No theorem
statement, hypothesis or definition was changed beyond the corrections listed above.
Some declarations were moved earlier within their files, unchanged, to respect the
dependency order. All helpers are proved, and no new Lean files were created.

- Airy, 98 (363 → 265):
  - `Relations`: 45 of 59, which includes all of 9.6.2–9.6.20 and therefore the five
    corrected relations. The proofs use logarithmic-plane Bessel lemmas built through
    `airyBesselIOnLog_airyLogZeta` and `airyBesselJOnLog_airyLogZeta`.
  - The twenty `airyChi` table rows, from closed forms for `χ(2m)` and `χ(2m+1)`.
  - Modulus and phase identities, ODEs and monotonicity.
  - Generalized Airy and Olver normalizations, Reid contour identities, incomplete-Airy
    derivatives, double integrals, Scorer values, and the real zeros of the derivatives.
  - The 14 Whittaker/Kummer forms (9.6.21 onward) remain admitted.
- Legendre, 66 (293 → 227): integer-order and Rodrigues results (`IntegerTheory` is
  now complete), 30 special values, `Singularities`, conical ODE and series, spherical
  harmonics including the addition theorem, a Christoffel sum, the generating function,
  boundary values, and Neumann integrals.
- Parabolic cylinders, 48 (106 → 58): all of `Basic` and `Hermite`, eleven `Relations`
  and twelve Weber-`W` results, three zero results, Temme polynomials, parameter
  scalings, and `pcfOlverUV_initial`. The last confirms the corrected `pcfOlverPair`
  against DLMF 12.10.9–10. The general `pcfOlverU_spec` remains admitted.
- Incomplete Gamma/Beta, 45 (179 → 134):
  - Euler and Laplace integrals, ODEs, entire parameter dependence and the residue.
  - The `E_p` series, Stieltjes and Mellin–Laplace forms.
  - The incomplete-Beta quadratic formula, Beta auxiliary recurrences, Padé and θ
    identities, and the large-parameter lower-Gamma expansion.
  - `genExpIntEExtended_zero` remains, because it depends on the admitted
    `isBigO_kummerU_at_zero_re_nonpos`.
- Struve, Anger and Weber, 32 (117 → 85): the Anger–Weber finite-integral calculus
  (entireness, derivatives, recurrences, ODEs, order continuation, Bessel limits),
  `angerS1/S2` series, Struve-core order entireness, `lommelCapital_neg_order`, and
  coefficient initial values.
- Error functions, 19 (112 → 93): complex erf and Faddeeva series, horizontal erfc and
  Fresnel integrals, the Goodwin–Staton integrability, Voigt identities, Mills ratio,
  and zero orders.
- Exponential integrals, 10 (69 → 59): auxiliary derivatives, the Ei principal value
  and series, the E₁ remainder sign, real Ein integrals, and the Acton recurrence.
- Confluent, 1: `mellin_regularizedHGFun` (13.10.10) by Kummer's transformation.
  Separately, 13.9.15 is newly proved as `kummerU_posZeros_none_of_le`. The two restated
  13.9.11–12 admissions replace the old pair one for one, and 13.9.14 adds one admission,
  so the Confluent total is unchanged at 49.

Current counts: Airy 265, Legendre 227, incomplete Gamma/Beta 134, error functions 93,
Struve 85, exponential integrals 59, cylinders 58, Confluent 49, orthogonal polynomials
39, Hypergeometric 14, spherical harmonics 4, Partitions 3, Selberg 3, Gamma 2,
Bessel 2, q-series 1.

The remaining tier-A items are mostly those that a pass judged heavier than expected.
They include `sphericalHarmonic_rodrigues` (negative order), `legendre_christoffel_7`
and the Ferrers-Q–dependent statements; these move to the B-tier helper work.

### Validation

- The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes (9,797 jobs) with
  1,038 `sorry` warnings and no errors.
- A compiled audit of all 7,541 `AAR`/`ToMathlib` theorems finds exactly 1,038 that
  depend on `sorryAx`. These are precisely the explicit admissions in the source census,
  so no completed proof hides an admitted dependency. No axiom other than `propext`,
  `Classical.choice` and `Quot.sound` occurs.
- Every changed file was checked with `lake env lean` by its pass, and `git diff --check`
  is clean. Toolchain, dependency pins, build directory and the `.lake` symlink are
  unchanged. No commit was made.


## Shared-helper round (Priority 2, 2026-10-20)

Seven parallel passes built the shared helpers ranked in the triage above, and a small
follow-up harvested their downstream consequences. They removed **279 admissions**, from
1,038 to 759, and introduced no new admission. No theorem statement, hypothesis or
definition was changed. Some declarations were moved unchanged to files where their
prerequisites are available: `ferrers_wronskian_5` and `associated_wronskian_11` moved to
`AssociatedRecurrences`, and Tricomi's Gauss/Stieltjes pair moved to `Confluent/Integrals`.

### New shared infrastructure

- [ParametricHolomorphy.lean](DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean)
  (Mathlib only):
  - holomorphy of locally dominated series and of interval, `Ioi` and general integrals in
    a finite-dimensional complex parameter;
  - a continuous Osgood lemma (separately holomorphic and continuous implies jointly
    holomorphic), proved from the one-variable Cauchy formula.
- [ParameterHolomorphy.lean](DLMF/Hypergeometric/ParameterHolomorphy.lean): **joint
  holomorphy of the continued regularized Gauss function in `(a,b,c,z)` on the cut plane**.
  The shift counts of the Euler-integral recursion are fixed on open parameter sets and
  then identified with `regularizedGaussHypergeometric`. This closes `entire_regularized_parameters`
  and supplies entire degree and order dependence for Legendre P and Olver Q.
- [Poisson.lean](DLMF/Struve/Poisson.lean): Poisson integrals for H, L and M.
- In-file helper families:
  - the Ferrers even/odd hypergeometric basis with its Wronskian;
  - Ferrers functions continued into the unit disk, with side boundary values;
  - the logarithmic-plane upper-Gamma package (difference from Γ, `a = 0` value, recurrence);
  - integration along rays using Tricomi decay;
  - the erfc bound for `Re z^2 > 0`;
  - the Voigt Fubini representation;
  - Reid contour calculus with the finite part;
  - the generalized-Airy derivative system and the Scorer `Gi` series;
  - Anger sine-power moments.

### Removals by area

- Airy, 105 (265 → 160):
  - `Relations` and `Incomplete` are complete.
  - The Reid contour identities (9.13.28–37, except 9.13.36), the generalized-Airy and
    Olver ODEs, the Wronskian and general solution, and Smirnov 9.13.19 and 9.13.23–24.
    The last confirms the `Even m` correction.
  - Contour integrals 9.5.4–5, Maclaurin series 9.4.1–4, Scorer series and integrals
    (9.12.15–16, 9.12.20–21), integrals 9.10.1–3, and the 9.8 modulus/phase and 9.9 zero
    results.
- Legendre, 66 (227 → 161):
  - `ferrersQ_hypergeometric` and Ferrers connections 14.9.1–2 and 14.9.6–10.
  - Olver-Q connection 14.9.15 for all μ (`olverQ_connection`), with 14.9.12, 14.9.14
    and 14.20.6.
  - Ferrers and associated Wronskians 14.2.3–11, the Ferrers-Q and associated-Q
    recurrences, and the integer-order derivatives.
  - The boundary values 14.23.2–3 and 14.23.5–6.
  - Entire dependence on degree and order, conjugation symmetry, Gegenbauer and Jacobi
    forms, and parameter limits.
  - `ferrersQ_nat_logarithm`, the product primitives, and `legendre_christoffel_7`.
- Error functions, 28 (93 → 65):
  - `Voigt` is complete.
  - Integrals 7.7.1, 7.7.5 and 7.7.15–16, Laplace transforms 7.14.3 and 7.14.5–8, and the
    Gaussian half-line integrals.
  - 7.6.5 and 7.6.7, 7.18.2, `erf_sector_limit`, `erfc_remainder_sign`, and the generalized
    Dawson Gamma formula.
- Struve and Anger–Weber, 24 (85 → 61):
  - Poisson and trigonometric integrals, `struveH_sonine`, `struveH_nonneg`, Laplace
    transforms 11.5.13–16, and the primitive recurrence.
  - The Anger–Weber series, Lommel forms, `weberE_nat` and `weberE_neg_nat` (confirming the
    `weberM1` correction), order-zero and order-one values, `lommelCapital_regular`, and two
    large-integer-order Weber estimates.
- Incomplete Gamma, 25 (134 → 109):
  - `Basic` is complete: log-plane monodromy, half-turn and jump; horizontal integral;
    `tricomiIncompleteGamma_joint_entire`.
  - The E_p log-plane monodromy and parameter entireness, generalized sine/cosine tails,
    and uniform-expansion identities.
  - The Stieltjes form 8.6.4, the Mellin–Barnes form 8.6.11, and 8.19.6.
- Exponential integrals, 19 (59 → 40): horizontal integrals, `cosIntegral_tendsto_atTop`, the
  rational E₁ transforms, auxiliary oscillatory, Laplace and remainder integrals,
  `expIntE1_scaled_integrals`, the Acton initial value, and the Stieltjes form 6.2.2.
- Confluent, 10 (49 → 39):
  - Tricomi Gauss and Stieltjes representations 13.4.5 and 13.4.8 (proved on the full slit
    plane), the Barnes form 13.4.18, and 13.10.16.
  - The four Whittaker corollaries.
  - The behaviour of U at zero, 13.2.16 and 13.2.22, with the new value `kummerU_zero_arg`.
- Parabolic cylinders 1 (`pcfGammaPhase_spec`), Hypergeometric 1
  (`entire_regularized_parameters`).

### Newly found statement defects (left admitted, decision needed)

- `reidAiry_connection_36` (DLMF 9.13.36) is **false at `p = 1`** with the project's
  finite-part definition of `reidAiryB`. The failure is proved in Lean as
  `reidAiry_connection_36_ne_one`. The logarithmic term `θ i c_{p-1}` uses `θ = 0` for B₀,
  while the contour of A₁ starts at angle 2π, so B₂ − B₀ = 2πi·A₁ + 2πi·B₀(z,1) with
  B₀(z,1) = 1. Either the finite-part convention or the statement must be adjusted.
- `conicalQHat_boundary` (DLMF 14.23.7): the earlier note here was wrong about the cause.
  The project's `legendreBoundary` and `associatedQ` already agree with DLMF 14.23.1–14.23.6
  (DLMF prints P(x ± i0) = e^{∓μπi/2} 𝖯, the same as the project); this was rechecked with
  mpmath, independently of the project code. The defect is in DLMF 14.23.7 itself: with
  DLMF's definitions 14.20.2 and 14.23.2, the second factor must be e^{μπi/2}, not
  e^{-3μπi/2}. With the correction the two terms are complex conjugates and the sum is
  real, as Q̂ is; the printed form is not real. The statement is corrected (2026-10-20, at
  the user's direction to follow DLMF conventions) and now proved, without the unused
  assumptions τ ≥ 0, μ ≥ 0 (stronger than DLMF).
- Further analysis of `reidAiry_connection_36`: the defect is in DLMF, not in a project
  convention. For integer p, 9.13.34 gives A₁ + A₂ + A₃ = −B₀(z,p), so adding 9.13.35–9.13.37
  gives 0 = −2πi·B₀(z,p) whatever the definition of B_k. Since B₀(z,p) is the residue
  c_{p−1}(z) of t^{−p}e^{zt−t³/3} at t = 0 (B₀(z,1) = 1), the three relations are mutually
  inconsistent for every p ≥ 1 with c_{p−1}(z) ≠ 0. They hold for p ≤ 0, the only range in
  which the ray integrals 9.13.27 converge. The regularization of B_k only decides which
  of the three relations fails; with the project's choice, 9.13.35 and 9.13.37 hold for all
  p and 9.13.36 becomes B₃ − B₁ = 2πi(A₂ + B₀(z,p)) (DLMF numbering).
  Resolved at the user's direction: `reidAiry_connection_36` (dlmf tag) now states and
  proves the corrected form for all integer p, and `reidAiry_connection_36_of_nonpos` proves
  DLMF's printed form for p ≤ 0, using the new lemma `reidAiryB0_of_nonpos`
  (B₀(z,p) = 0 for p ≤ 0).

### Remaining blockers worth noting

- DLMF 10.32.9 or 10.32.10, an integral representation of K_ν, would close 13.4.7 and its
  Whittaker form, 8.6.6, and parts of Struve.
- An integral representation of Y_ν would serve `struveK_laplace` and others.
- Schläfli's integral for J_ν would serve the Anger `A_ν` integrals.
- A Neumann-series rearrangement framework would serve the Struve/Lommel Bessel series.
- A power-series uniqueness tool for linear ODEs would serve the Weber W series.
- Sector asymptotics beyond the principal sector remain the main C-tier gap in every area.

### Validation

- The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes (9,803 jobs) with 759
  `sorry` warnings and no errors.
- A compiled audit of 8,272 `AAR`/`ToMathlib` theorems finds exactly 759 with `sorryAx`.
  This set is identical to the source admission set, and no other non-standard axiom
  occurs. The 279 removed names are all absent from the admitted set, and no new admission
  appears.
- Umbrellas `DLMFMathlib.lean`, `DLMF/Hypergeometric.lean` and `DLMF/Struve.lean` now import
  the three new files. `git diff --check` is clean, and no commit was made.

## Blocker round (2026-10-20, late evening)

This round attacked the six blockers listed above, one parallel agent per blocker, with
file-level ownership. It took the project from 757 to **692** admissions (65 proved), with
no new admission and no statement change. One more statement was found to be false and is
left admitted for a decision.

### New infrastructure

- `DLMF/Bessel/KIntegralRep.lean`: DLMF 10.32.9 (`besselK_eq_integral_cosh`, all ν,
  ℜ z > 0) and 10.32.10 (`besselK_eq_integral_schlafli_of_abs_arg_lt`, |ph z| < π/4),
  order-uniform bounds `norm_besselK_le`, `norm_besselK_le_exp`, and holomorphy of K_ν
  and I_ν on the slit plane.
- `DLMF/Bessel/YIntegralRep.lean`: the Struve K Laplace integral 11.5.2 for all ν
  (`struveK_eq_integral`), DLMF 10.9.5 (`besselY_eq_integral`), Poisson's integral for
  complex z, `hankelH1_eq_integral_Ioi_one`, and the K recurrence. It imports
  `DLMF.Struve.Properties`.
- `DLMF/Bessel/YSchlafli.lean`: DLMF 10.9.7 (`besselY_eq_schlafli`), all ν, ℜ z > 0.
- `DLMF/Bessel/Schlafli.lean`: DLMF 10.9.6 (`besselJ_eq_schlafli`), complex ν, ℜ z > 0, via
  Hankel's 1/Γ formula in exponential coordinates (`schlafli_gamma`), plus a boundary form
  for ℜ z = 0.
- `DLMF/Bessel/ProductIntegral.lean`: DLMF 10.9.26 (`besselJ_mul_besselJ_eq_integral`) and
  DLMF 5.12.5 for complex parameters (`integral_cos_cpow_mul_cos`).
- `DLMF/Bessel/NeumannSeries.lean`: interchange of Neumann series with power series for
  exponents 2k and k (J and I), holomorphy, Neumann's expansion of (z/2)^l, a fibre
  regrouping lemma, regularized 13.6.9 for all c, and two terminating identities proved by
  WZ certificates.
- `DLMFMathlib/Analysis/ODE/PowerSeriesUniqueness.lean` (Mathlib only): Taylor recurrence
  and its converse for second-order linear ODEs, analytic uniqueness (local and on
  preconnected open sets), Gronwall uniqueness on intervals and the line, and existence
  and uniqueness for 2×2 linear systems on compact intervals.
- `DLMFMathlib/Analysis/Asymptotics/WatsonRotated.lean` (Mathlib only): rotation of Laplace
  rays, Watson's lemma along rotated rays, and gluing of expansions on overlapping
  sectors.

All eight files are in the umbrellas (`DLMF/Bessel.lean`, `DLMFMathlib.lean`).

### Removals by blocker

- K_ν (5): 13.4.7 `kummerU_integral_besselK` (with `kummerU_eq_integral_besselK` on the
  whole slit plane, stronger than DLMF), 13.16.8, 8.6.6, 6.7.15, 6.7.16.
- Y_ν (11): `struveK_laplace`, `struveK_zero_laplace`, `struveH_integral_zero_div`,
  `struveH_integral_one_div_sq`, 11.6.1 `struveK_asymptotic`, 11.6.2 `struveM_asymptotic`,
  `struveK_remainder_sign`, 11.6.5 for H and L, and the large-order expansions of H and L.
- Schläfli (6): `angerA_integral`, `angerA_boundary_integral`, 11.10.19, 11.10.20, 11.10.30,
  11.10.31; `DLMF/Struve/AngerWeber.lean` is now free of admissions.
- Neumann series (13): 11.4.18–22 (`struveH_bessel_series_18/19/20`, `struveH_zero_odd`,
  `struveH_zero_products`, `struveH_one_even`, `struveH_one_products`), 11.9.7, 11.9.8,
  13.24.3, 13.11.1, 13.11.2, 13.24.1.
- ODE uniqueness (12): Weber W series and both connection formulas (12.14),
  `legendreTransport_exists`, `legendreTransport_unique`, 14.20.3, 14.20.5, Whipple 14.9.16
  and 14.9.17 (`DLMF/Legendre/Connections.lean` is now free of admissions), 14.3.16 on the
  whole cut plane, 14.3.18.
- Sector asymptotics (18): 7.12.1–3, 7.12.6–7 and the erfc/Fresnel remainder bound and
  sign; 6.12.1, 6.12.2, the f/g sector expansions and two remainder bounds; 8.20.2, 8.20.3;
  8.21.26, 8.21.27.

### Statement defect found in this round (resolved 2026-10-21)

- `regularizedHGFun_besselJ_series` (DLMF 13.11.3) was false as stated with principal
  branches. Its hypotheses allowed ph z + ph(b − 2a) > π, and then the factors
  (b−2a)^{(1−b−s)/2}, (z/2)^{(1−b+s)/2} and J_{b−1+s}(√(2z(b−2a))) use mismatched branches.
  At a = 0.2 − 0.5i, b = 1.4 + 0.4i, z = −1.2 + 0.3i the stated right side is
  2.8336 − 3.3899i, while M̃(a,b,z) = 1.18529 + 0.46781i (rechecked with mpmath).
- Resolution, at the user's request: the branch-free form
  `regularizedHGFun_eq_besselExpansion` (dlmf tag, stronger than DLMF) states
  M̃(a,b,z) = e^{z/2} Σ A_s (z/2)^s ₀F̃₁(; b+s; −(b−2a)z/2) for all complex a, b, z, with no
  hypotheses. The printed Bessel form `regularizedHGFun_besselJ_series` now assumes
  z ≠ 0, b − 2a ≠ 0 and ph z + ph(b − 2a) ∈ (−π, π], and follows term by term.
- Proof (original): the recurrence 13.11.4 for A_s is the formal equation
  (1−t²)A′ = (bt + (2a−b)t²)A, so Σ A_s t^s = e^{(b−2a)t}(1−t)^{−a}(1+t)^{a−b}. The coefficients
  B_N = Σ_{m+r=N} (a)_m 2^m (−1)^r (b+m)_r/(m! r!) of the last two factors satisfy a three-term
  recurrence, proved by telescoping with the certificate G(j+1) = −2(a+j)·term(j, N+1−j).
  Regrouping the double series by total degree, and using (b+m)_r/Γ(b+m+r) = 1/Γ(b+m) (valid at
  the poles), gives the Cauchy product of the M̃ series with e^{−z/2}.

### Remaining gaps noted by the agents

- J_ν Hankel-transform integrals (13.10.14/15, 13.23.10/11 in `Confluent/Integrals`) need
  oscillatory J_ν integral machinery.
- Continuation of U(a, z) past |ph z| = π/2 (connection formulas or a log-plane Tricomi U)
  blocks the parabolic-cylinder sector expansions 12.9 and `pcfWS_asymptotic`.
- The cubic transformation behind 15.8.32 `cubic_connection` (true numerically).
- A K_μK_ν product formula for Nicholson's integral; Gegenbauer's addition theorem.
- Conditionally convergent Struve integrals (11.5.7, 11.7.9–12) and Barnes integrals
  (11.5.8–9); the Struve-primitive and Anger–Weber large-parameter clusters.
- `fresnelAux_laplace_open` gives 7.7.10–11 on the open sector; the closed-sector
  statements in `ErrorFunctions/Integrals.lean` need only a boundary continuity step.

### Validation

- The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes (9,819 jobs) with 692
  `sorry` warnings and no errors.
- A compiled audit of 8,778 `AAR`/`ToMathlib` theorems finds exactly 692 with `sorryAx`,
  the same set as the source census; no other non-standard axiom occurs. The 65 removed
  names are absent from the admitted set, and no new admission appears.
- `git diff --check` is clean. No commit was made. The per-area DLMF acquisition ledgers
  were not updated in that round; they were refreshed from the source on 2026-10-21.

## Reciprocal-Gamma strengthening (2026-10-21)

Mathlib's `Complex.digamma` is `logDeriv Gamma`, which is `0` at the poles `0, −1, −2, …`. A
product ψ(x)·(1/Γ(x)) therefore evaluates to `0` there, although its continuous extension is
`(−1)^{n+1} n!` at `x = −n`. A census found eleven declarations whose pole-avoiding hypotheses
existed only for this reason. The new module `DLMF/Gamma/RecipGammaDeriv.lean` provides the
entire functions `recipGammaDeriv n = (1/Γ)^{(n)}` with `(1/Γ)' = −ψ/Γ`, `(1/Γ)'(−p) = (−1)^p p!`,
`(1/Γ)'' = (ψ² − ψ')/Γ`, and the pole-free `pochhammer_mul_recip_Gamma_add_nat`.

New theorems, each valid for all parameters and tagged as the original ("Stronger than DLMF"):

- Legendre (`ParameterLimits.lean`): closed forms `legendreSinDigamma_eq` and
  `legendreSinSqTrigamma_eq`; the admissions `legendreSinDigamma_limit` and
  `legendreSinSqTrigamma_limit` are now proved. `Singularities.lean`: the new admitted
  `olverQ_log_singular_recipGamma` (14.8.9, all ν), from which the old `olverQ_log_singular` is
  now proved (net zero).
- Confluent: `tricomi_numerator_nat_series_recipGamma`, `deriv_tricomi_numerator_nat_recipGamma`
  (`ParameterDerivatives.lean`); the series `tricomiLogSeriesRecipGamma` and
  `tricomi_log_series_split_recipGamma` (`LogSeries.lean`); `kummerU_nat_log_recipGamma`,
  `kummerU_nat_denom_recipGamma` (13.2.9, all a) and `isBigO_kummerU_at_zero_b_one_recipGamma`
  (13.2.19) in `BasicProperties.lean`.
- Hypergeometric (new file `LogConnectionsRecipGamma.lean`): 15.8.10
  `logarithmic_connection_one_sub_recipGamma`, 15.8.9
  `logarithmic_connection_one_div_one_sub_recipGamma` and 15.8.11
  `logarithmic_connection_one_sub_recip_recipGamma`, with all integrality and pole hypotheses
  on a, b, c − a dropped; helpers `recip_Gamma_mul_deriv_pochhammer`, `recip_Gamma_mul_pochhammer_one_sub`,
  `recip_Gamma_mul_deriv_pochhammer_one_sub`.

The old statements are kept unchanged. All new statements were checked with mpmath at
parameter values the old hypotheses excluded (agreement to 1e-19 or better).

## Infrastructure round (round 5, 2026-10-21)

Six parallel agents with file-level ownership; 621 → 590 (31 admissions proved, none added,
no statement changed, no false statement found).

New general infrastructure (ToMathlib, Mathlib imports only, all fully proved):

- `Asymptotics/AsymptoticInversion.lean`: asymptotic power series `HasAsymptoticPowerSeries`
  with its algebra and composition (`comp`, `analytic_comp`), Lagrange inversion
  `HasAsymptoticPowerSeries.inversion` via Mathlib's compositional inverse
  `PowerSeries.substInvOfIsUnit`, and the McMahon form `HasAsymptoticPowerSeries.mcMahon` for
  solutions of ξ + G(ξ) = T along any filter (so for zero sequences k ↦ x_k).
- `Integral/Improper.lean`: Abel's theorem for improper integrals
  (`tendsto_abel_of_tendsto_intervalIntegral`), dominated convergence with Fubini for improper
  parametric integrals, and ∫₀^X u^{μ−1} sin u → Γ(μ) sin(πμ/2).
- `ODE/LiouvilleGreenVolterra.lean`, `LiouvilleGreen.lean`, `LiouvilleGreenReal.lean`,
  `LiouvilleGreenExpansion.lean`, `LiouvilleGreenComparison.lean` (namespace `LiouvilleGreen`):
  Volterra existence with the exp(∫ρ) − 1 bound (Olver Ch. 6, Thm 10.1); Olver's error bounds
  for w'' = (±u²f + g)w (Ch. 6, Thms 2.1–2.2, and the O(1/u) form of Ch. 10); asymptotic
  expansions with explicit error bounds (Ch. 10, Thm 3.1); a general comparison theorem and
  constant Wronskians as the base for turning-point theory (Ch. 11). All solutions are
  controlled from +∞; finite-endpoint control and dominant solutions are not yet covered.

Proved targets:

- Airy: `exists_airy_zero_parametrizations` (9.9.6–9.9.17).
- Parabolic cylinder (`SectorAsymptotics.lean`, new): rotated Laplace representation of U for
  |θ| < π/4, the expansion 12.9.1 on |ph z| ≤ 3π/4 − δ for every complex a, its log-plane form,
  and from the connection formulas 12.2.19–20 the targets `parabolicCylinderU_sector_asymptotic`,
  `parabolicCylinderV_sector_asymptotic`, `parabolicCylinderU/V_adjacent_asymptotic_pos/neg` (12.9.1–12.9.4) and
  `pcfWS_asymptotic` (12.14.20–23).
- Parabolic cylinder uniform (`Uniform.lean`, `UniformLG.lean` new): `pcfOlverU_spec` (12.10.11),
  `pcfGammaCoeff_expansion` and `pcfGammaCoeff_initial` (12.10.16–17); and the new
  `pcf_negative_parameter_uniform_U` (U part of 12.10.3 with an existential normalizer, by
  Liouville–Green with u = μ², f = t² − 1, identified with U by a recessive-solution Wronskian
  argument and the large-z limit from 12.9.1).
- Struve: `struveL_fourier` (11.5.7, by Abel regularization and Laplace kernels),
  `struveH_integral_plain`, `struveH_integral_mellin_zero`, `struveH_integral_mellin`
  (11.7.9–11.7.11).
- Legendre (`IntegralTools.lean` new): `ferrers_orthogonality_6`–`_9` (14.17.6–9),
  `ferrersP_fractional_integral`, `associatedP_fractional_integral` (14.12.2, 14.12.5),
  the five negative-order integrals 14.6.6–8, `associatedP_fourier_integral` (14.12.7, all ν),
  `associatedP_nat_integral`, `olverQ_nat_finite_integral`, `olverQ_nat_interval_integral`,
  `olverQ_nat_heine` (14.12.8, 14.12.9, 14.12.11, 14.12.14).

Remaining blockers identified by the agents:

- Zero existence and localization (Rouché or argument-principle counts in sectors) for the
  erf/Fresnel, trigonometric-integral, Airy complex and Kummer zero expansions; the 7.13
  expansions also need inversion with log-polynomial coefficients.
- The modulus–phase expansions 9.8.20–23, after which the real Airy zero expansions follow
  from `mcMahon`.
- A decay bound 𝐌(a, b, −t) = O(t^{−Re a}) as t → +∞, which blocks all of
  `Confluent/Integrals.lean` and 13.4.6; 13.10.13–15 and 13.23.9–11 also need
  Σ (a)_n/n! 𝐌(b+n, c, −x) = x^{−a} e^{−x} 𝐌(c−b, c−a, x).
- Mellin–Barnes residue machinery (11.5.8–9); a Parseval argument (11.7.12).
- Legendre: general complex (μ, ν) integral identities, and boundary asymptotics of P, Q at
  ±1 (with digamma terms) and at ∞ for 14.17.10–20.
- Liouville–Green control from a finite endpoint (V parts of 12.10.3–6, the oscillatory range
  12.10(vi)), on the whole line (12.10.25/29), the normalizer identity 12.10.14, and Airy and
  Bessel envelope bounds for turning-point theory.

### Tooling

`scripts/DumpDLMF.lean` writes every `@[dlmf]` cross-reference of Mathlib, the imported TauCeti
modules and this project to JSON, with location and the compiled axiom status (2,882 entries:
2,376 proved, 506 admitted). `scripts/dlmf_ledgers.py` regenerates the declaration links,
statuses and module counts of the root acquisition ledgers from that dump.

### Validation

- The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes (9,841 jobs) with 590
  `sorry` warnings and no errors; the source census finds the same 590.
- A compiled audit of 9,145 `AAR`/`ToMathlib` theorems finds 591 depending on `sorryAx`: the
  590 admissions and `olverQ_log_singular`, which is proved from the admitted
  `olverQ_log_singular_recipGamma`. No other non-standard axiom occurs.
- `git diff --check` is clean. No commit was made.

## Upstream pointers (2026-10-21)

The free-text notes recording DLMF results already in Mathlib or TauCeti are now 178 checked
`dlmf_upstream` pointers (`DLMF/Core/Upstream.lean`) in the `MathlibCoverage.lean` files of the
DLMF, Gamma, Confluent, Hypergeometric, Bessel, Legendre, ParabolicCylinder, Elliptic and
OrthogonalPolynomials areas and in `DLMF/Core/UpstreamElementary.lean` (Chapters 4, 5, 24, 25).
Each was compared with the live DLMF page (version 1.2.8) and the upstream statement, and
carries a relation keyword. The comparison found three printed statements that fail at an edge
case; the pointers record the upstream form as a special case:

- 4.8.2, ln(z₁z₂) = ln z₁ + ln z₂ for −π ≤ ph z₁ + ph z₂ ≤ π, fails at ph z₁ + ph z₂ = −π
  (z₁ = z₂ = −i gives iπ on the left and −iπ on the right).
- 4.8.9, ln(exp z) = z for −π ≤ Im z ≤ π, fails at Im z = −π (z = −iπ gives iπ).
- 24.4.7 at n = 0: with the sum printed from k = 1 the left side is m and the right side m + 1;
  Mathlib's form sums from k = 0 with 0⁰ = 1 and holds for n = 0.

The old note for `Polynomial.Chebyshev.abs_eval_T_real_eq_one_iff` under Table 18.6.1 was not
converted, because that table does not contain the result. No upstream declaration named in
the old notes had been renamed or removed.

Validation: the full build passes (9,891 jobs) with 590 `sorry` warnings, as before.

## Round 6 (2026-10-21)

Six parallel agents with file-level ownership, plus integration; 590 → 509 (81 admissions
proved, none added). No statement was changed by the agents. The Struve agent found four statements
that are false as formalized (below); all four were then corrected with the user's agreement
(11.11.3 is proved; 11.11.6, 11.11.18 and 11.11.19 remain admitted in corrected form).

New modules:

- `DLMFMathlib/Analysis/ODE/LiouvilleGreenFinite.lean`: Liouville–Green solutions controlled from
  a finite endpoint with error bounds, dominant (`lg2_exists_solution_expansion_exp_dom`) and
  oscillatory (`lg2_exists_solution_expansion_osc`), with their Wronskian and the
  linear-combination lemma.
- `DLMFMathlib/Analysis/Complex/StarPrimitive.lean`: a primitive of a holomorphic function on a
  star-convex open set (`Complex.starPrim`, `starPrim_hasDerivAt`).
- `DLMF/Confluent/KummerDecay.lean`: 13.7.2 for 𝐌(a, b, −t), 13.2.23, and the decay bound
  ‖𝐌(a, b, −t)‖ ≤ C(1 + t)^{−Re a + ε}, locally uniform in (a, b), which unblocked the integral
  representations.
- `DLMF/IncompleteGamma/RealIntegrals.lean`: real-integral helpers for §8.10.
- `DLMF/Legendre/BoundaryAsymptotics.lean`: 15.8.10 for m = 0 with all parameters (via the
  derivative of 1/Γ), and the logarithmic boundary behaviour 14.8.3 and 14.8.9 for all ν.
- `DLMF/ParabolicCylinder/UniformLG2.lean`: a general recessive Liouville–Green core for U and
  U′, the whole-line core for positive parameter, and the normalizer identity.
- `DLMF/Struve/AsymptoticTools.lean`: the Laplace form of the Anger function A_ν and its
  expansion along rotated rays.

Proved targets by area:

- Confluent (−7): 13.4.6 (`kummerU_stieltjes_regularized`, moved to `KummerDecay.lean`),
  13.10.12, 13.10.14, 13.10.15, 13.23.8, 13.23.10, 13.23.11.
- Incomplete Gamma (−35): 8.10.1, 8.10.2, 8.10.4, 8.10.8; 8.19.9, 8.19.15, 8.19.19–22, 8.19.24;
  8.12.1, 8.12.2, 8.12.9 and the inverse-function specifications; 8.18.15 and
  `Real.betaGenerating_hasSum` (proved for all real b, stronger than the target); 8.21.3,
  8.21.8–9, 8.21.12–13, 8.21.24–25 and the parameter analyticity and residues of the
  generalized sine and cosine integrals; 8.11.3 and the real remainder bound of §8.11(i).
- Exponential integrals (−1): 6.6.3 (`expIntE1_digamma_series`), from the incomplete-Gamma
  helper `incG_expIntE1_digamma_series`.
- Airy (−16): 9.7.5–9.7.14 (the large-argument and oscillatory expansions of Ai, Ai′, Bi, Bi′
  and the rotated expansions of Bi, Bi′), the real-axis error bounds of §9.7(iii) and 9.7.15 for
  Ai and Ai′, and the reality of all zeros of Ai and Ai′ (`airyAi_complex_zeros_real`,
  `airyAiDeriv_complex_zeros_real`, via conj(Ai z₀)·Ai′(z₀) = 0).
- Legendre (−17): `legendre_singular_4`–`_6`, `_11`–`_14`, 14.8.3 (`ferrersQ_log_singular`),
  14.8.9 (`olverQ_log_singular_recipGamma`, so `olverQ_log_singular` is now proved too), 14.8.10;
  `ferrersP_reflected_dependence`, `associatedPQ_independent`; `ferrers_product_integral_10`,
  `_12`, `_14`, 14.17.16 (`ferrersPQ_nat_integral`); `ferrersPP_integral_all_degrees`.
- Parabolic cylinder (−2): 12.10.31 (`parabolicCylinderU_temme_uniform`) and 12.10.25, 12.10.28–29
  (`pcf_positive_parameter_uniform`), proved in `UniformLG2.lean`; both statements were moved
  there unchanged from `Uniform.lean`, which `UniformLG2.lean` imports. The U part of 12.10.3
  with a normalizer satisfying 12.10.14 is the new `pcf_negative_parameter_uniform_U_normalizer`.
- Struve (−3): 11.11.2 (`angerJ_large_argument`), 11.11.4 (`angerA_large_argument`), 11.11.5
  (`angerJ_large_order`), and 11.11.3 (`weberE_large_argument`, after correction; see below).

### Statements false as formalized (corrected 2026-10-21)

- `weberE_large_argument` (11.11.3): the finite sum bound only the F_k term; the `k` in the
  G_k term was an auto-bound implicit variable, so the statement quantified over it.
  Corrected (with the user's agreement) by bracketing the whole summand; the corrected
  statement is proved (by the agent's `weberE_large_argument_sum`, now under the original
  name). Net admissions after the correction: 508.
- `weberE_large_order` (11.11.6): DLMF's error term O(ν⁻²) is wrong for complex ν, because
  the remainder inherits the size e^{π|Im ν|} of sin²(πν/2) and cos²(πν/2). At z = 1,
  |error|·|ν|² is about 0.58 at ν = 10.5 but 1.05·10¹³ at ν = 1/2 + 10i and 9.4·10⁵³ at
  ν = 1/2 + 40i; divided by e^{π|Im ν|} it stays between 0.24 and 0.58. Corrected (with the
  user's agreement) to the error bound e^{π|Im ν|}ν⁻² on the same filter, which is DLMF's form on
  the real axis. Still admitted.
- `angerJ_turning_equiv` (11.11.18) and `weberE_turning_equiv` (11.11.19): DLMF 1.1.2 extended
  the condition ν → +∞ to ν → ∞ in |ph ν| ≤ π − δ ("Clarification", suggested 2021-04-05); the
  extension fails. By 11.10.15, 𝐉_ν(ν) = J_ν(ν) + sin(πν)𝐀_ν(ν) with 𝐀_ν(ν) ~ 1/(2πν), and the
  second term grows like e^{π|Im ν|}/|ν|. Numerically (Gauss–Legendre on the defining
  integrals), the ratio of 𝐉_ν(ν) to the claimed leading term is 0.9997, 0.9999, 1.0000 at
  ν = 20, 40, 80, but about 2.8·10⁶, 2.0·10¹⁴, 1.7·10³⁰ in modulus at the same |ν| with
  ph ν = 0.3, matching sin(πν)𝐀_ν(ν) to three digits; 𝐄_ν(ν) behaves the same way through
  cos(πν)𝐀_ν(ν) (11.10.16). Corrected (with the user's agreement) to real ν → +∞, the original
  DLMF condition. Still admitted; the proof needs the Bessel transition asymptotics 10.19.8.
- `angerA_turning_equiv` (11.11.16): verified numerically after the round (ratio 0.992, 0.995,
  0.997 at |ν| = 20, 40, 80, on the real axis and at ph ν = ±0.3). It is not false.

These three DLMF errata (11.11.6 error term, 11.11.18 and 11.11.19 sector) are candidates for a
report to the DLMF editors.

### Remaining blockers identified by the agents

- Confluent: a Bessel-integral representation of 𝐌 and the Laplace transform of t^ν J_ν(at)
  for 13.10.6; a J_ν kernel bound locally uniform in ν for 13.10.13 and 13.23.9; the large-b,
  transition and large-(a, b) expansions 13.8.2, 13.8.6–7, 13.8.17–18.
- Incomplete Gamma: convergence of continued fractions (8.9, 8.17.22, 8.19.17); Temme's uniform
  expansions with error bounds (8.11.5–18, 8.12, 8.18); Mellin–Barnes and principal-value
  representations (8.6, 8.17.10); zero counting (8.13).
- Airy: Olver-type error bounds for Bi; complex binomial remainders on rotated rays (9.7.17);
  hyperasymptotics (9.7.23); zero counting in sectors for Bi, Bi′. For 9.8.20–21 a route is
  worked out: two convolution identities for the u_k and v_k coefficients, with
  creative-telescoping certificates found but not formalized. Monotonicity in §9.8(iii) needs
  Nicholson's integral.
- Liouville–Green: the V parts of 12.10.3–6 need a connection across the turning point; the
  oscillatory range 12.10(vi) and `pcfW_elementary_uniform` need matching through t = ±1.
- Legendre: degree-uniform boundary bounds for the diagonal cases of 14.17.11, 14.17.13, 14.17.15
  and 14.17.20; Green's identity on (1, ∞) for 14.17.18–19 (judged feasible); the Gaunt
  expansion for 14.17.17; a 3F2 summation for 14.17.5; Sturm zero counting.
- Struve: the 2γ/π constant (11.6.3–4); Laplace's method with the parameter in the exponent
  (11.6.6, 11.6.7, 11.6.9); complex saddle points for the scaled and turning-point Anger results;
  Mellin–Barnes residues (11.5.8–9); Parseval (11.7.12).

### Validation

- The ordinary build `lake build > /tmp/DLMF-build.log 2>&1` passes (9,905 jobs) with no errors;
  the source census finds 509 admissions.
- A compiled audit of 9,887 `AAR`/`ToMathlib` theorems finds exactly 509 depending on `sorryAx`
  and no other non-standard axiom.
- The DLMF dump has 3,065 records (2,631 proved, 434 admitted, including 178 pointers); the
  three acquisition ledgers were regenerated from it.
- No commit was made.

### autoImplicit switched off (2026-10-21)

Lean's defaults `autoImplicit = true` and `relaxedAutoImplicit = true` let an undeclared name
in a statement become an extra implicit variable. An audit compiled each of the 349 files that
did not already set `autoImplicit false` with both options off, subtracting baseline errors:
the only declaration that depended on an auto-bound name was `weberE_large_argument`
(11.11.3), corrected above. Both options are now `false` under `[leanOptions]` in
`lakefile.toml`, as in Mathlib. Note that `lake env lean FILE` does not apply package options;
to reproduce the build setting by hand use `lake env lean -DautoImplicit=false
-DrelaxedAutoImplicit=false FILE`.

## Round 7 statement corrections (2026-10-21, user-approved)

DLMF errata found by the round-7 agents and corrected in the formal statements:

- DLMF 9.10.7 (`airyBi_negative_integral_asymptotic`, `DLMF/Airy/Integrals.lean`): the leading
  term has the wrong sign. The correct form is ∫_{−∞}^x Bi(t) dt =
  −π^{−1/2}(−x)^{−3/4} sin(⅔(−x)^{3/2} + π/4) + O(|x|^{−9/4}) as x → −∞. At x = −10 the
  integral is −0.01504 while the printed formula gives +0.01240; at x = −40 the values are
  +0.007365 and −0.007249. Independently, by 9.7.11 the derivative of the printed leading term is
  −Bi(x), while the same check for 9.10.6 gives +Ai(x). The statement now has the minus sign and
  is proved.
- DLMF 13.9.6 (`kummerM_posZeros_ceil_swap`, `DLMF/Confluent/Zeros.lean`): DLMF states the count
  of positive zeros for all real a, b with ⌈−b⌉ > ⌈−a⌉ > 0, but it fails when a is a nonpositive
  integer, where M(a, b, ·) is a polynomial: at a = −1, b = −3/2, M = 1 + 2x/3 has no positive
  zero while the formula gives one (proved as `kummerM_posZeros_ceil_swap_ne`; mpmath shows the
  same at (−2, −4.5)). The statement now assumes a ∉ −ℕ and is proved.

Transcription correction (not a DLMF erratum):

- DLMF 13.17.1 and 13.17.3 (`whittakerM_continued_fraction_limit`,
  `whittakerW_continued_fraction_limit`, `DLMF/Confluent/ContinuedFractions.lean`): DLMF's
  equations are identities of meromorphic functions. At a zero of the denominator the convergents
  diverge, while Lean's division by zero gives 0 (μ = 0.5, κ = 12.3, x ≈ 0.5615 for 13.17.1;
  μ = 0.7, κ = 6.3, x ≈ 0.4755 for 13.17.3). Both statements now assume the denominator is
  nonzero.

Together with 11.11.6, 11.11.18 and 11.11.19 (round 6), the DLMF errata 9.10.7, 13.9.6 and (below)
14.14.1 are candidates for a report to the DLMF editors.

## Round 7 (2026-10-21)

Six parallel agents with file-level ownership, several sent back for further files; 508 → 391
(117 admissions proved, none added). Statement changes were limited to the user-approved
corrections listed in the previous section (9.10.7, 13.9.6, 13.17.1, 13.17.3).

Removals by area: Airy −36, Legendre −28, Struve −9, error functions −9, Confluent −9,
incomplete Gamma −9, parabolic cylinder −8, exponential integrals −6, hypergeometric −3.

New modules:

- `DLMFMathlib/Analysis/Complex/ZeroLocalization.lean`: exactly one zero of an analytic function
  in a disc around an approximate zero (contraction form of Newton–Kantorovich), with a
  sequence/filter version.
- `DLMFMathlib/Topology/Order/ZeroEnumeration.lean`: unique zeros of strictly monotone functions
  and the enumeration of zeros separated by a sequence of points.
- `DLMFMathlib/Analysis/ContinuedFraction/Convergence.lean`: generalized continued fractions
  through three-term recurrences: determinant and exact error formulas, Pincherle's theorem, a
  ratio criterion (complex and real), bracketing for positive elements, a positive S-fraction
  criterion, and tails (a fraction converges when a far tail is controlled).
- `DLMFMathlib/Analysis/Asymptotics/StationaryPhase.lean`: oscillatory integrals with a cubic
  stationary point at an endpoint.
- `DLMFMathlib/Analysis/Complex/BarnesResidue.lean`: shifting vertical-line integrals across simple
  poles and across pole-free strips, with sine and Gamma bounds for Barnes integrands.
- DLMF: `ErrorFunctions/ZeroTools.lean` (Rouché against an exponential model, using TauCeti's
  Rouché theorem), `ErrorFunctions/IntegralTools.lean`, `IncompleteGamma/FractionTools.lean`,
  `Struve/TurningTools.lean`, `Legendre/SeriesTools.lean`, `ParabolicCylinder/IntegralTools.lean`,
  `Airy/ModulusTools.lean`, `Airy/IntegralTools.lean`.

Main results proved:

- Airy: 9.8.20–23 and the error bounds for M and N, all monotonicity results of §9.8(iii) (via
  Nicholson's integral), 9.10.2–7, 9.10.11–16, 9.11.4, 9.12.25–31, and infinitely many complex
  zeros of Bi and Bi′.
- Legendre: 14.7.3, 14.7.4, 14.7.19–22, 14.11.1–5, 14.12.12, 14.17.11–15 and 14.17.18–20 (the
  diagonal cases through parameter-uniform boundary bounds and dominated convergence),
  `ferrersP_sq_integral_all_degrees`, 14.19.2, 14.19.3, 14.19.7, 14.19.8, 14.20.7, 14.20.8, and the
  exterior-zero results for 𝑸.
- Struve: 11.6.3, 11.6.4, 11.11.6, 11.11.14–19 (11.11.18–19 by cubic stationary phase).
- Continued fractions: 6.9.1, 7.9.1–3, 7.18.13, 8.9.1, 8.10.5, 13.5.1, 13.5.3, 13.17.1, 13.17.3,
  15.7.1, 15.7.3, 15.7.5, with stronger-than-DLMF forms of 13.5.1 and 13.5.3.
- Zeros: 13.9.1, 13.9.4, 13.9.5, 13.9.6 (corrected), 13.9.9; Ei, Ci and si zeros (6.13); the real
  zeros of γ*(a, x) and 8.13.1.
- Integral representations: 7.7.2, 7.7.10, 7.7.11, 7.14.4 and companion, 8.6.10, 8.6.12, 8.19.26,
  12.5.2, 12.5.3, 12.5.8, 12.5.9 and their continuation across poles, 12.12.1, 12.12.2.
- Parabolic cylinder uniform expansions: the U and U′ parts of 12.10.3–4 with one normalizer
  (`pcf_negative_parameter_uniform_U_UDeriv`).

### Statement found false (14.14.1 corrected 2026-10-21)

- DLMF 14.14.1 (`associatedP_continued_fraction`, `DLMF/Legendre/Series.lean`): the statement
  matches DLMF, but the continued fraction does not converge to ½(x²−1)^{1/2} P^μ_ν(x)/P^{μ−1}_ν(x).
  P^μ_ν is a dominant solution of the order recurrence 14.10.6, and the fraction converges to the
  ratio of the minimal solution w(μ) = Γ(ν+μ+1)P^{−μ}_ν(x)/Γ(ν−μ+1), that is, to
  ½(x²−1)^{1/2}(ν+μ)(ν−μ+1)P^{−μ}_ν(x)/P^{1−μ}_ν(x). At (ν, μ, x) = (0.3, 0.4, 1.5) the fraction
  is 0.345161187628545…, the printed right side 0.812720708269563…, and the minimal-solution ratio
  agrees with the fraction to 30 digits; likewise at (1.7, 0.2, 3) and (2.2, 1.3, 1.2), and to 15
  digits at four further points with complex ν, μ. DLMF erratum. Corrected with the user's
  agreement: the statement now has the value ½(x²−1)^{1/2}(ν+μ)(ν−μ+1)P^{−μ}_ν(x)/P^{1−μ}_ν(x)
  and the hypothesis P^{1−μ}_ν(x) ≠ 0 in place of P^{μ−1}_ν(x) ≠ 0. Still admitted.
- `struveH_barnes` (11.5.8): a first quadrature check disagreed (−5.7947+0.2007i against
  −5.8814+0.1482i), probably because of slow algebraic decay; unverified, not judged false.

### Remaining blockers identified by the agents

- Global zero counts on large contours (argument principle) for the erf/Fresnel, Airy Bi, Kummer U
  sector zeros; all-order inversion of zero expansions; Sturm oscillation counts for Ferrers
  functions and the Scorer functions.
- Continued fractions with complex parameters (8.9.2, 8.19.17: parabola theorem or
  Stieltjes–Vitali); large-parameter ₂F₁ bounds up to x < 1 (8.17.22); 14.14.3 (the sum
  criterion).
- Full-order Laplace and Watson expansions with parameter-dependent phases and coefficient
  identification (11.6.6–7, 11.11.8–13); Debye asymptotics of I_ν(λν) for complex ν (11.6.9).
- Hankel loop contours (12.5.5), Fourier inversion on vertical lines (12.5.6–7), principal-value
  integrals (8.6.9, 9.10.19, 9.12.23), Stieltjes transforms (9.10.18, 9.12.22), Mellin–Barnes for
  1/(1+t²) with complex scale (7.7.13–14).
- Legendre: Mehler–Dirichlet and Laplace-type integrals (14.12, 14.25), Mehler–Fock (14.20.13–14),
  addition theorems (14.18), Abel boundary convergence (14.13), Gaunt (14.17.17).
- Turning-point theory for the V parts of 12.10.3–6 and for 14.15.

### Validation

- The ordinary build passes (9,959 jobs) with no errors; the source census finds 391 admissions.
- A compiled audit of 10,967 `AAR`/`ToMathlib` theorems finds exactly 391 depending on `sorryAx`
  and no other non-standard axiom.
- The DLMF dump has 3,070 records (2,732 proved, 338 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- No commit was made.

## Rename to lean-DLMF (2026-10-21)

The project is renamed from lean-AAR to lean-DLMF: the DLMF chapters are now the organizing
principle, with AAR, Temme, Beals–Wong and Duverney as supporting sources.

- Files: `AAR/` → `DLMF/`, `AAR.lean` → `DLMF.lean`; the former `AAR/DLMF/` (Framework,
  MathlibCoverage, Upstream, UpstreamElementary) → `DLMF/Core/`.
- Modules and namespaces `AAR.X` → `DLMF.X`; the former namespace `AAR.DLMF` is merged into the
  root namespace `DLMF`. No declaration names clashed.
- `lakefile.toml`: build directory `.lake/build-DLMF`, library roots `DLMF` and `ToMathlib`.
- Scripts (`DumpDLMF.lean`, `dlmf_ledgers.py`, `dlmf_index_page.py`, the page template) use the
  project key `lean-DLMF`.
- In the documentation "AAR" now denotes the Andrews–Askey–Roy book. Dated records above keep
  the names, paths and scratch directories in use at the time.

### Validation

- The ordinary build passes (9,959 jobs) with no errors; the source census finds 391 admissions.
- The compiled audit covers 10,967 `DLMF`/`ToMathlib` theorems; the 391 depending on `sorryAx`
  are exactly the pre-rename list under the new names, and there is no other non-standard axiom.
- The DLMF dump is unchanged (3,070 records: 2,732 proved, 338 admitted, 178 pointers); the
  acquisition ledgers were regenerated from it.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` still match `../lean-codes`.
- No commit was made.

## Round 8 (2026-10-21)

Before the round, at the user's request, the two numerical accuracy claims of DLMF 11.15(ii) were
removed as excluded: numerical: `struveK_rational_approximation` (admitted) and
`struveH_polynomial_approximation` (proved, by the Weierstrass theorem). AGENTS.md now records
that DLMF statements have priority over AAR-only results, which are kept at lower priority.
`struveH_barnes` (11.5.8) keeps its uncertain status, now also noted in its docstring.

Six parallel agents with file-level ownership, four of them sent back for a second pass;
390 → 332 (58 admissions proved, none added). No statement was changed except the user-approved
9.7.17 correction below.

Removals by area: Legendre −20 (89 → 69), error functions −11, Airy −9, incomplete Gamma −6,
parabolic cylinder −6, spherical harmonics −2, exponential integrals −3, orthogonal
polynomials −1.

New modules:

- `DLMFMathlib/Analysis/Calculus/DoubleZeroSqrt.lean`: the Airy-type turning-point coordinate ζ
  ((2/3)ζ^{3/2} = ∫√p on each side of a simple zero of p): closed forms, analyticity,
  continuity, ζ'(x₀) = p'(x₀)^{1/3}, analytic inverse; signed square roots at a double zero.
- `DLMFMathlib/Analysis/Complex/MellinBarnesSeries.lean`: closing a vertical contour across
  infinitely many simple poles (`mbSeries_tendsto`, partial-sum limit; `mbSeries_hasSum`), with the
  Gamma residue factorization.
- `DLMFMathlib/Analysis/Integral/PrincipalValue.lean`: symmetric-excision principal values,
  existence for f/(t−c) with f differentiable at c, and the log-term formula.
- `DLMFMathlib/Analysis/ODE/SturmCount.lean`: maximum principles (also for inhomogeneous equations),
  oscillation at ±∞, Rolle for infinitely many zeros, interlacing from a signed Wronskian, zero
  counts over a partition.
- `DLMFMathlib/Analysis/ODE/SturmDeformation.lean`: with simple zeros and nonvanishing endpoints the
  zero count is locally constant, hence constant on preconnected parameter sets; half-line version
  with a uniform zero-free region.
- DLMF: `Airy/ErrorBoundTools.lean` (uniform bounds for Ai, Ai′ on the closed plane, well
  conditioning), `Bessel/SphericalSeriesTools.lean` (telescoping principle for spherical-Bessel
  series, with Euler-operator variant and coefficient bounds), `SphericalHarmonics/AdditionTools.lean`.
- Import change: `Airy/Asymptotics.lean` no longer imports `Airy/Equation.lean` (9.2.14–15 are
  re-proved privately); `Equation.lean` imports `ErrorBoundTools.lean`.

Main results proved:

- Uniform-asymptotics coordinates: `pcfInverseZeta_spec`, `pcfZeta_analytic_at_one`,
  `pcfAiryChi_formula` (12.10), `conicalRho_mapping`, `conicalEta_spec`, `conicalEta_mapping`
  (14.20), `legendreOrderEta_spec`, `legendreOrderEta_bijective`, `legendreCylinderZeta_spec` (14.15).
- Airy: the four well-conditioned pairs of Table 9.2.1 (`Airy/Equation.lean` now admission-free).
- Zeros: Scorer 9.12(xi) (Gi has no zeros on [0, ∞), Gi′ exactly one; infinitely many negative
  zeros of Gi and Gi′), 12.11(i) `parabolicCylinderU_positive_zero_count` by parameter deformation from the
  Hermite case, `parabolicCylinderU_hermite_zero_count`, `parabolicCylinderV_no_positive_zero`, `ferrersPQ_interlace`,
  `ferrersQ_nat_zero_count`.
- Principal values and integrals: 6.2.8, 8.6.2, 8.6.9 (convergence), 9.10.19 (convergence).
- Series: 6.10.4, 6.10.8, 7.6.8, 7.6.10, 7.6.11, 8.7.4, 8.7.5 (all a, by continuity at a ∈ −ℕ),
  8.21.16, 8.21.17, and the absolute/non-absolute convergence statements of 14.13.
- Error-function bounds 7.8.2–7.8.8 and the monotonicity of the normalized Dawson integral
  (`ErrorFunctions/BoundsAsymptotics.lean` now admission-free).
- Spherical harmonics and addition: the Gegenbauer addition theorem `ultrasphericalPolynomial_addition`
  (18.18.8; induction on n with varying λ), the product integral 18.17.5,
  `harmonicHomogeneous_orthogonal` (Gaussian weight and integration by parts), the spherical
  harmonic Rodrigues formula, orthonormality, Herglotz generating function, `scaledOblate_real`,
  and 14.5.22–24, 14.5.26 (`Legendre/SpecialValues.lean` and `Legendre/Harmonics.lean` now
  admission-free).

### Statement correction (9.7.17, user-approved 2026-10-21)

`airyErrorMultiplier` (`DLMF/Airy/Asymptotics.lean`) wrote DLMF's min(|csc(ph ζ)|, χ(n+σ)+1)
as `min |(sin (3 arg z/2))⁻¹| (χ+1)`. On the ray |arg z| = 2π/3, sin(ph ζ) = 0 and Lean's
`0⁻¹ = 0` made the multiplier 0, so `airyAi_complex_error` and `airyAiDeriv_complex_error`
asserted ‖R_N(z)‖ ≤ 0 (refuted in Lean at z = e^{2πi/3}, and numerically). Transcription defect,
not a DLMF erratum. The case sin = 0 now gives χ(n+σ)+1. The endpoint |arg z| = π, where
cos(ph ζ) = 0, is excluded by the existing hypothesis `z ∈ slitPlane`, as in DLMF (|ph z| < π).
The two counterexample theorems were removed; both statements remain admitted.

### Statements found false (corrected 2026-10-22, user-approved; still admitted)

- `legendreDegreeY_spec` (14.15.21–22, `DLMF/Legendre/UniformCoordinates.lean`): for
  x ≥ √(1−α²) the relation `LegendreYRelation` asks only y ≤ α², but the equation has a root in
  (0, α²) and one in (−∞, 0) whenever its right side is negative (α = 0.6: x = 0.9 gives
  y = 0.177237 and y = −0.116411; x = 0.81 gives 0.341463 and −0.157066; checked with mpmath).
  DLMF's y decreases through 0 at x = 1, so the intended root has y > 0 for x < 1 and y < 0 for
  x > 1. Corrected: the relation now has (x < 1 → 0 < y) ∧ (1 < x → y < 0) in that case.
  Transcription defect, not a DLMF erratum. `legendreDegreeY_monotone` depends on it.
- `incompleteGamma_increment_series` (8.7.2, `DLMF/IncompleteGamma/SeriesRecurrences.lean`): the
  hypotheses x, x+y ∈ slitPlane and |y| < |x| allow the segment [x, x+y] to cross the cut of the
  principal (x+y)^a. At a = 0.3, x = −1+0.1i, y = −0.2i the left side is −6.7644i and the
  series −0.43925+0.31913i; the identity holds to 30 digits when the segment stays in the cut
  plane (x = −1+0.1i, y = 0.05i; x = 1+0.5i, y = 0.3+0.2i). Corrected: the hypothesis
  x + y ∈ slitPlane is replaced by x + t y ∈ slitPlane for all t ∈ [0, 1] (the series is the
  continuation of γ(a, ·) from x along the segment). A branch-convention defect of the
  formalization: DLMF states 8.7.2 for multivalued functions with |y| < |x|.

### Remaining blockers identified by the agents

- Legendre 14.16 zero counts: the deformation tool applies; missing joint continuity of the
  Ferrers functions in (ν, x), control near ±1, and base counts. Kummer U counts: continuity in
  a. Scorer interlacing: a certified bound on the first negative hump of Gi.
- Airy 9.7.16 needs the corrected 9.7.17 (Laplace remainder on ph ζ = ±π); 9.7.23 needs
  exponentially improved bounds; modulus–phase error bounds need signed bounds for 1/M², x/N²;
  generalized Airy needs K_ν asymptotics in sectors wider than π/2.
- Mellin–Barnes: Stirling-type ratio bounds uniform along shifted lines; the Mellin transform of
  K_ν (10.43.19); Plemelj boundary limits for the Stieltjes targets.
- Uniform-expansion coefficients: explicit Taylor coefficients of inverse coordinates, removable
  singularities of Olver's coefficients at ζ = 0, a global inverse for the incomplete-Gamma η.
- Legendre/Ferrers addition theorems for complex degree need continuation in ν; spherical-harmonic
  addition and Funk–Hecke need the dimension and spanning theory; 14.13 values need ₂F₁ on
  |ζ| = 1; Jacobi generating functions need growth bounds for complex α, β.

### Validation

- The ordinary build passes (9,979 jobs) with no errors; the source census finds 332 admissions.
- A compiled audit of 11,322 `DLMF`/`ToMathlib` theorems finds exactly 332 depending on `sorryAx`
  and no other non-standard axiom.
- The DLMF dump has 3,070 records (2,767 proved, 303 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` still match `../lean-codes`; `git diff --check` is clean.
- No commit was made.

## Round 9 statement correction (2026-10-22, user-approved)

- `cylinderEnvelopeCross_spec` (14.15.23, `DLMF/Legendre/UniformCoordinates.lean`): DLMF defines
  X_c as the largest positive root of U(−c, x) = Ū(−c, x) for c ≥ 0. At c = 0 the only root is
  x = 0 (U(0,0) = Ū(0,0); mpmath gives U − Ū = −0.0233, −0.349, −1.177 at x = 0.02, 0.3, 1 and no
  sign change on (0, 6]), so the asserted `0 < cylinderEnvelopeCross 0` was false; the project's
  definition (supremum of the positive roots) gives X₀ = 0, for which the envelope formula still
  makes sense. For c > 0 a positive root exists (≈ 0.034 at c = 0.01, ≈ 0.288 at c = 0.1).
  Corrected: the first conjunct is now `0 < c → 0 < cylinderEnvelopeCross c`; the root equation and
  the absence of roots beyond X_c are kept for all c ≥ 0. A degenerate case of DLMF's definition.
  Still admitted.

## Round 9 DLMF errata in §14.16 (2026-10-22, user-approved)

Notation 14.16.1: μ = m + δμ, ν = n + δν. All three statements matched DLMF as printed; checked
with mpmath (`legenp`/`legenq`, sign changes on a fine grid) by the round-9 agent and independently.
All three remain admitted.

- 14.16(ii), zeros of 𝖯^μ_ν (`ferrersPExtraZero`, used by `ferrersP_zero_count`): DLMF lists
  max(⌈ν−|μ|⌉, 0) zeros for μ > 0, n ≥ m, δν > δμ and one extra zero for μ > 0, n > m, δν ≤ δμ,
  so the case n = m, δν ≤ δμ is not covered. It has the extra zero: (ν, μ) = (1/4, 3/4),
  (0.452, 0.939), (1.2, 1.7), (2.1, 2.9), (0.3, 0.3), (1.6, 1.6) each give one zero against a
  base count 0; the neighbouring cases (2.6, 1.3), (2.3, 1.6), (0.4, 2.7), (0.4, 1.7) agree with
  DLMF. Corrected: the first extra-zero case reads n ≥ m (`⌊μ⌋ ≤ ⌊ν⌋`).
- 14.16(ii), zeros of 𝖰^μ_ν (`ferrersQ_zero_count_range`): the parity rule (even when cos νπ and
  cos μπ have opposite signs, odd when the same) fails for μ < 0: at ν = −0.369, μ = −0.206 both
  cosines are positive, but 𝖰^μ_ν > 0 on (−1, 1) (values 2.63 to 7.99); also (0.443, −1.707) and
  (0.156, −2.609). No failure in 40 samples with μ > 0. Corrected: the parity clauses are asserted
  for 0 ≤ μ; the count range max(⌈ν−|μ|⌉, 0) + k, k ∈ {−1, 0, 1, 2}, is kept for all μ.
- 14.16(iii), zeros of P^μ_ν on (1, ∞) (`associatedPOneZero`, used by `associatedP_zero_count`):
  case (b) (μ ≤ ν, μ non-integer, ⌊μ⌋ odd) fails for μ < 0. Near x = 1, P^μ_ν behaves like
  ((x+1)/(x−1))^{μ/2}/Γ(1−μ), and the leading term at ∞ has the factor 1/Γ(ν−μ+1); both are
  positive for μ < 0 ≤ ν + 1/2, and P^μ_ν > 0 on (1, ∞) at ν = 0.184, μ = −0.088 (0.676 just
  above 1, 150.6 at x = 1 + 10¹²); 12 failures in 50 samples, all with μ < 0. Corrected: case (b)
  requires μ > 0.

## Round 9 (2026-10-22)

Six parallel agents with file-level ownership, four of them sent back for a second pass;
332 → 306 (26 admissions proved, none added). Statement changes were limited to the
user-approved corrections recorded above (14.15.23 and the three §14.16 errata) and in round 8
(14.15.21–22, 8.7.2).

Removals by area: Legendre −8, Airy −4, error functions −3, exponential integrals −3, orthogonal
polynomials −3, spherical harmonics −2, incomplete Gamma −1, parabolic cylinder −1, Struve −1.

New modules:

- `DLMFMathlib/Analysis/Asymptotics/StieltjesRemainder.lean`: Stieltjes transforms
  ∫φ(τ)/(1+τ/S) dτ with nonnegative density: exact remainder, bounds by the first neglected term
  with factor 1 (Re S ≥ 0) and |csc arg S|, signed enclosures on the imaginary axis, and the
  χ-type bounds needed beyond |ph S| = π/2.
- `DLMFMathlib/Analysis/Calculus/InverseSeries.lean`: checking a candidate inverse expansion by
  substitution (left inverses with a strict derivative), roots of algebraic relations in big-O form.
- DLMF: `Airy/StieltjesForm.lean` (ray-Laplace model of the Airy remainder, the χ integral
  Γ(m+1)∫(W²+ρ²)^{−(m+1)/2} = Γ(m)χ(m)W^{−m}), `Bessel/KMellin.lean` (10.43.19, new tag),
  `Bessel/SphericalProductTools.lean` (Σ(2n+1)jₙ² = 1, Σ(−1)ⁿ(2n+1)jₙ(x)jₙ(y) = j₀(x+y)),
  `Gamma/ShiftedLineBounds.lean` (Gamma bounds uniform along shifted vertical lines),
  `Legendre/ZeroTools.lean` (Sturm comparison on (−1, 1) with endpoint control; zero count of
  𝖯^{−m}_ν), `SphericalHarmonics/ZonalTools.lean` (harmonic polynomials as `HarmonicOnNhd`, the
  Poisson-kernel expansion, the reproducing property of zonal polynomials).

Main results proved:

- Airy: 9.7.17 for Ai in all four sectors (`airyAi_complex_error`, with a sharp Gamma inequality
  (N/(2e))^N ≤ √(2π(N+1/6))·u_N), and 9.7.16 for Bi (`airyBi_real_error`, `airyBi_bound`);
  9.10.17 (`airyAi_mellin`).
- Legendre: the 14.16 zero counts `ferrersP_nonpositive_order_zero_count`,
  `ferrersP_nat_degree_zero_count`, `ferrersP_positive_integer_order_zero_count`; 14.15.21–22
  (`legendreDegreeY_spec`, `legendreDegreeY_monotone`); `besselEnvelopeCross_spec`; the Heine series
  14.28.2 (`legendre_heine_series`, `legendre_heine_uniform`).
- Spherical harmonics: the addition theorem and Funk–Hecke (`spherical_addition`, `funk_hecke`);
  `SphericalHarmonics/Theorems.lean` is admission-free.
- Orthogonal polynomials: 18.10.1, 18.10.2, 18.17.21 (`OrthogonalPolynomials/Integrals.lean`
  admission-free).
- Series: 8.7.2 (corrected), 7.6.9 (stronger than DLMF: all complex b), 6.10.1, 6.10.5, 6.10.6
  (`ExpIntegrals/Expansions.lean` and `ErrorFunctions/Series.lean` admission-free).
- Mellin–Barnes: 7.7.13, 7.7.14 (`ErrorFunctions/Integrals.lean` admission-free), 11.5.9.
- Parabolic cylinder: 12.10.41 (`pcfInverseZeta_taylor`).

### Remaining blockers identified by the agents

- Airy: a Stieltjes form for Ai′ with σ = 0 (9.7.17 for Ai′, 9.7.16 for Bi′); the negative-axis
  bound 9.7.13–14 has a worked-out route (about 250 lines) for the Ai half; 9.7.23 and the
  modulus–phase bounds not attempted.
- Legendre: addition theorems and Legendre series for non-integer degree; 14.13 closed form in
  e^{iθ}; 14.14 continued fractions (large-order behaviour); `ferrersP_zero_count`,
  `ferrersQ_zero_count_range`, `associatedP_zero_count` (corrected) need the non-integer-order
  counts.
- Kummer U zero counts: the Legendre comparison tools on (0, ∞) with weight x^b e^{−x}, bounds on U.
- Bessel addition 10.23.8: the Gegenbauer plane-wave expansion for complex ν and a product formula.
- Jacobi generating functions 18.12.1–3: Lagrange–Bürmann inversion at the coefficient level and a
  growth bound for complex parameters; 8.7.6: Fejér's Laguerre bound for complex a.
- Uniform coefficients: Olver's vanishing orders at the turning point (`pcfAiry*_limit`), a global
  inverse for the incomplete-Gamma η on |η| < 2√π.
- Mellin–Barnes: the Mellin transform of K_ν² (9.11.15), two pole families with coincidences
  (15.6.7).

### Validation

- The ordinary build passes (9,995 jobs) with no errors; the source census finds 306 admissions.
- A compiled audit of 11,709 `DLMF`/`ToMathlib` theorems finds exactly 306 depending on `sorryAx`
  and no other non-standard axiom.
- The DLMF dump has 3,072 records (2,788 proved, 284 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- `Analysis/Integral/Laplace.lean` still matches `../lean-codes`. `Analysis/Complex/Carlson.lean`
  no longer does: the `../lean-codes` copy was changed on 2026-10-22 outside these sessions (it adds
  a complex-valued form of Carlson's theorem). Resynchronized at the user's request on 2026-10-22;
  the full build still passes with 306 admissions.
- `git diff --check` is clean. No commit was made.

## Round 10 (2026-10-22)

Before the round, `ToMathlib/Analysis/Complex/Carlson.lean` was resynchronized from `../lean-codes`
at the user's request (it adds a complex-valued Carlson theorem, used below). Six parallel agents
with file-level ownership, three of them sent back for a second pass; 306 → 293 (13 admissions
proved, none added). No statement was changed. One declaration was moved verbatim (rule agreed for
this round): `besselJ_addition` from `DLMF/Bessel/Theorems.lean` to the new
`DLMF/SphericalHarmonics/BesselAddition.lean`, because the Gegenbauer theory it needs lies
downstream of `Bessel/Theorems.lean`; no file used it.

Removals by area: Legendre −5, Confluent −3, orthogonal polynomials −3, Bessel −1, Airy −1.

New modules:

- `DLMFMathlib/Analysis/Complex/LagrangeBurmann.lean`: the Lagrange–Bürmann formula at the
  coefficient level, Σ zⁿ (FΦⁿ)⁽ⁿ⁾(0)/n! = F(w)/g(w) when t − zΦ(t) = (t − w)g(t) on a circle
  (Cauchy formula, no argument principle), and extension of a power-series identity from a small
  disc to the disc of holomorphy.
- DLMF: `Confluent/ZeroTools.lean` (Sturm comparison on (0, ∞) with a general weight; U real and
  in self-adjoint form; the exact count of positive zeros of U(a, b, ·); U on the negative axis:
  connection formula, Wronskian, no common zeros with 𝐌), `Legendre/ZeroCounts.lean` (count bounds
  and parity by Sturm separation; reflection Wronskians W{𝖯^{−μ}_ν(−x), 𝖯^μ_ν} and
  W{𝖯^{−μ}_ν(−x), 𝖰^μ_ν}), `Legendre/AdditionTools.lean` (cosine series of even C² periodic
  functions, a Carlson wrapper on ℂ, Laplace-type growth bounds in ν, the sharp bound
  |𝖯_ν(cos θ)| ≤ e^{θ|Im ν|}/cos(θ/2) for all complex ν), `Hypergeometric/AppellF4.lean` (Appell F4,
  tagged 16.13.4, and Bailey's product formula ₂F₁(a,b;c;X)₂F₁(a,b;c′;Y) = F4(a,b;c,c′;X(1−Y),Y(1−X))
  for c + c′ = a + b + 1, near 0), `SphericalHarmonics/BesselAddition.lean`.

Main results proved:

- Bessel: Gegenbauer's addition theorem 10.23.8 for complex ν, Re ν > 0, by a direct power-series
  argument (Taylor shift of ₀F̃₁, the monomial expansion 18.18.17, a ₀F₁ product formula).
- Kummer: 13.9.13 (no zeros of U on the negative axis, all cases), 13.9.14 (positive zeros), and
  the parabolic zero-free regions of M (AAR Cor. 4.16.4, Saff–Varga; `Confluent/Basic.lean`
  admission-free).
- Legendre: the corrected 14.16 counts `ferrersP_zero_count`, `ferrersQ_zero_count_range`,
  `associatedP_zero_count` (`Legendre/Zeros.lean` admission-free; mpmath re-check of the round-9
  errata: 87 samples, no failure); the addition theorems 14.18.1 and 14.18.4 for complex degree
  (Fourier coefficients in φ, Carlson's theorem from integer degree, identity theorem).
- Jacobi: the generating functions 18.12.1, 18.12.3 and Brafman's formula
  (`OrthogonalPolynomials/Series.lean` admission-free).
- Airy: the signed negative-axis bounds of §9.7(iii) (`airy_oscillatory_real_error`, all four
  cases), via rotated Laplace forms of Ai (b = 1/6) and Ai′ (b = 7/6).

### Remaining blockers identified by the agents

- Airy 9.7.16–17 for Ai′/Bi′: the b = 7/6 form gives χ(N + 7/6) + 1, not χ(N) + 1; a positive
  exponential-mixture form of t^{1/2}K_{2/3}(t) or Nemes's 2017 resurgence form is needed (the
  statements hold numerically). Modulus–phase bounds 9.8(iv): no Laplace form for the phases.
- Kummer: zeros in a (13.9.10, 13.9.16) need large-a asymptotics with error bounds and Rouché; the
  sector counts 13.9.11–12 need the argument principle on |ph z| < π.
- Legendre: 14.18.3 and 14.18.5 need the integer-degree Q addition theorem and growth bounds for
  Q in ν; 14.28.1 needs the combined argument to avoid (−∞, −1] for all φ; 14.18.8–9 need
  Legendre-series convergence for non-integer degree.
- 8.7.6: Fejér's Laguerre bound for complex a.

### Validation

- The ordinary build passes (10,007 jobs) with no errors; the source census finds 293 admissions.
- A compiled audit of 11,988 `DLMF`/`ToMathlib` theorems finds exactly 293 depending on `sorryAx`
  and no other non-standard axiom.
- The DLMF dump has 3,073 records (2,796 proved, 277 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it. `DLMF/Bessel/DLMFCoverage.md` and
  `BealsWongInventory.md` were updated for the move of `besselJ_addition`.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` match `../lean-codes`; `git diff --check` is clean.
- No commit was made.

## `struveH_barnes` (11.5.8) numerical check (2026-10-22)

The round-7 discrepancy was quadrature truncation. A 30-digit mpmath check of the statement as
written (whole-line integral in y of the integrand at s = c + iy against −2π(x/2)^{−ν−1}H_ν(x)),
integrating over [−Y, Y] with unit subintervals, gives:

- ν = 3, x = 1.5, c = −0.3 (decay |y|^{−4.4}): Y = 800 agrees to 4·10⁻¹⁴.
- ν = 2.5 + 0.7i, x = 2, c = −0.4 (decay |y|^{−3.7}): Y = 800 agrees to 4·10⁻¹².
- ν = 1 − i, x = 0.8, c = −0.2 (decay |y|^{−2.6}): error 5·10⁻⁷ at Y = 200, 1.3·10⁻⁸ at Y = 800.
- ν = 0.5, x = 3, c = −0.5 (decay |y|^{−1.5}): error 4.6·10⁻⁵ at Y = 200, 4.4·10⁻⁶ at Y = 800.

The errors shrink with Y as the algebraic tails predict. The sign and normalization also follow
from the residues (−1)^k of π/sin(πs) at s = k ≥ 0 and the clockwise closing of the contour to the
right. The statement is judged correct and is released for proof in round 11.

## Round 11 (2026-10-22)

Six parallel agents with file-level ownership, two of them sent back for a second pass. The source
census went from 293 to 261 admissions; the compiled audit from 293 to 267 theorems depending on
`sorryAx`. The difference of six: in `ErrorFunctions/Zeros.lean` six statements (ordering and
zero classifications of erf, erfc, w and the Fresnel integrals) are now proved from the two
remaining admissions `errorFunctionZero_spec` and `fresnelFunctionZero_spec`. No statement was
changed. `struveH_barnes` (11.5.8), released after the numerical check above, was moved within
`Struve/Representations.lean` (unchanged) to follow `struveL_barnes_loop`, which its proof uses.

Removals by area (audit): exponential integrals −11, Legendre −10, incomplete Gamma −4,
Struve −1.

New modules:

- `DLMFMathlib/Analysis/SpecificLimits/Pincherle.lean`: partial sums with term ratio tending to ρ,
  |ρ| > 1, diverge; a continued fraction converges to h + a₀w₁/w₀ when a backward solution w has
  −w_k/(a_{k+1}w_{k+2}) → ρ with |ρ| > 1.
- DLMF: `Core/ZeroCounting.lean` (finitely many zeros in bounded sets, well-definedness of ordered
  zero enumerations, exactly one zero per disc via TauCeti's Rouché theorem),
  `ErrorFunctions/ZeroClassification.lean` (erfc zeros in π/2 < |ph z| < 3π/4, DLMF §7.13(ii);
  erfc ≠ 0 for Re z ≥ 0; C(x), S(x) ≠ 0 for real x ≠ 0; octant reduction),
  `ExpIntegrals/TransformTools.lean`, `IncompleteGamma/BoundTools.lean`,
  `Legendre/QAdditionTools.lean` (the combined argument of 14.28.1 stays in the slit plane),
  `Legendre/FourierTools.lean` (𝑸^μ_ν as a ₂F₁ in ζ = z − (z²−1)^{1/2} on ℂ∖(−∞,1]; Tannery limit
  Γ(c+k)𝐅(a, b+k; c+k; z) → (1−z)^{−a}; terminating continued fractions),
  `Struve/BarnesTools.lean` (1/Γ growth on vertical lines, integrability from O(|y|^p) tails).

Main results proved:

- Struve: the Barnes integral 11.5.8 (`hν` is implied by the other hypotheses).
- Exponential integrals: 6.14.1–6.14.7 (Laplace transforms and integrals of squares and products
  of E₁, Ci, Si) and the sums 6.15.1–6.15.4 (via Binet's formulas 5.9.10, 5.9.15).
- Incomplete Gamma: 8.10.10 (upper bound strict), 8.10.11 (Alzer's bounds, both forms), 8.10.13.
- Legendre: 14.13.1–14.13.4 and the unnumbered hypergeometric form of 14.13; the continued
  fractions 14.14.1 (erratum form, now confirmed) and 14.14.3; 14.18.3 (via 14.9.10 and continuity
  in ν); 14.28.1 for all φ; 14.19.6. Several proofs need fewer hypotheses than stated (14.18.3:
  `hhalf`, `h2`; 14.28.1: `harg`; 14.14.1/14.14.3: `hr`, `hterm`); the statements are unchanged and
  the docstrings say "stronger than DLMF" where the agent noted it. `Legendre/Series.lean` is
  admission-free.

### Remaining blockers identified by the agents

- 8.9.2 (complex a) and 8.19.17: the backward solution is w_{2m} = z^m U(m, a, z),
  w_{2m+1} = z^{m+1}U(m+1, a+1, z) (checked to 30 digits), but the ratio tends to −1, so the
  Pincherle criterion does not apply under any normalization. Needed: a divergence criterion for
  ratios −1 + c/√k with large-m asymptotics of U, or the parabola theorem with uniform
  convergence, or Padé error formulas with Perron/Fejér asymptotics for complex a.
- 8.7.6: Fejér's bound for complex a (the series converges only barely absolutely).
- 7.13 zero specs: distinct moduli of the erf/erfc/Fresnel zeros need zero-free bounds near the
  imaginary axis and annulus localization; the expansions 7.13.1/3/5 also need all-order inversion.
- 13.9.11–12: argument principle on a keyhole contour with uniform U asymptotics (numerical
  keyhole counts agree with DLMF at five (a, b)); 13.9.10/16: large complex a asymptotics.
- 14.18.5: integer-degree hyperbolic Q addition, or the Laplace–Beltrami argument on the
  hyperboloid (statement checked to 1e-22); 14.18.8–9: pointwise convergence of Legendre series with
  logarithmic endpoint singularities; 14.19.4: a quadratic ₂F₁ transformation; 14.19.5 depends on
  `olverQ_real_integral` (14.12.6).
- 11.7.12: two-variable Dirichlet-kernel limit, and continuation to −3/2 < Re μ, Re ν.
- 6.13.2: enveloping property of the inverted zero expansion of Ci and si (coefficients and signed
  bounds confirmed numerically for k ≤ 5, N ≤ 11).

### Validation

- The ordinary build passes (10,023 jobs) with no errors; the source census finds 261 admissions.
- A compiled audit of 12,335 `DLMF`/`ToMathlib` theorems finds 267 depending on `sorryAx` and no
  other non-standard axiom.
- The DLMF dump has 3,073 records (2,821 proved, 252 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` match `../lean-codes`; `git diff --check` is clean.
- No commit was made.

## Round 12 (2026-10-22)

Six parallel agents with file-level ownership, four of them sent back for a second pass. Starting
from commit 4ac32e6: source census 261 → 229, compiled audit 267 → 235 (32 admissions proved, none
added). No statement was changed. Moves, all verbatim (name, statement, attributes, docstring):
`scorerGi_sin_integral` (9.12.19) from `Airy/Scorer.lean` to `Airy/IntegralRepresentations.lean`
(coordinator-authorized; its proof uses 9.5.3, downstream of `Scorer`; a pointer comment marks the
old place); `legFS_G`, `legFS_G_analyticAt`, `legFS_one_sub_sq_mem`, `legFS_olverQ_eq_G` from
`Legendre/FourierTools.lean` to `Legendre/Continuation.lean` (round-11 helpers, needed by 14.24.2).
Within-file reorderings: 9.5.1–3 after 9.5.5; 13.10.6 to the end of `Confluent/Integrals.lean`.
The round-11 ζ helpers `legFS_root` … `legFS_zeta_mem_slitPlane` were deduplicated against their
`legInt_` copies (three `legFS_` aliases remain for `Legendre/Series.lean`).

Removals by area (audit): Legendre −8, Airy −7, Hypergeometric −6, incomplete Gamma −6,
Confluent −3, orthogonal polynomials −2.

New modules: `DLMFMathlib/Analysis/Asymptotics/LaplaceSaddle.lean` (all-orders Laplace expansion at
an interior quadratic saddle through an analytic substitution; coefficient identification from
O-bounds), `DLMF/Hypergeometric/SpecialValueTools.lean` (two cubic transformations of ₂F₁, Abel's
theorem along a ray), `DLMF/OrthogonalPolynomials/InequalityTools.lean` (Sonine function for
Gegenbauer polynomials, Kershaw-type Gamma-ratio bounds).

Main results proved:

- Airy: 9.5.1–9.5.3, 9.5.6–9.5.8 (`Airy/IntegralRepresentations.lean` admission-free), 9.12.19.
- Incomplete Gamma: 8.11.5, 8.11.6, 8.11.13, 8.11.16, 8.11.17, 8.11.18.
- Orthogonal polynomials: Lorch's bound 18.14.7; the Laguerre Turán inequality 18.14.12 (stronger
  than DLMF: `hx` unused, all real x).
- Hypergeometric: 15.4.31–15.4.34, 15.6.7 (Barnes's first lemma termwise), 15.6.9 (Erdélyi;
  Chu–Vandermonde and Pfaff–Saalschütz regroupings) (`Elementary.lean`, `IntegralRepresentations.lean`
  admission-free).
- Confluent: 13.10.6, 13.10.13, 13.23.9 (`Confluent/Integrals.lean` admission-free).
- Legendre: 14.12.1, 14.12.4 (`hν` implied by `hconv`), 14.12.6, 14.25.1, 14.25.2, 14.19.4, 14.19.5
  (`Toroidal.lean` admission-free), 14.24.2 (explicit transport along the ellipse path).

### Remaining blockers identified by the agents

- 14.12.3: blocked only by import order; its proof (boundary values of 14.25.2 at cos θ ± i0 and
  dominated convergence) needs `Continuation`/`FourierTools` results. A verbatim move of the
  statement downstream would unblock it. 14.24.3: smoothness of `legendreOneLoop` at the junctions
  and a continuous logarithm; 14.24.1, 14.24.4: continuity of `legendreTransport` in parameters.
- 9.11.3, 9.11.15–18: the Ai² representation Ai(x)² = (2^{2/3}/π)∫₀^∞ Ai(2^{2/3}(x + t²)) dt
  (checked to 15 digits) via the product equation 9.11.1, or the K_ν² Mellin transform via 10.32.17.
- 8.11.12: sector and endpoint forms of the saddle expansion; 8.11.10–11: uniform central
  expansion (pieces exist); 8.11.7: rotated-contour representations on the log plane.
- 13.24.2: Hankel-loop representation of M_{κ,μ}; 13.8.2 for all a; 13.8.6–7, 13.8.17–18:
  coalescing saddles.
- 15.8.32: the cubic transformation of F(a+⅓, 3a; 2a+⅔; ·) with branch control (statement checked
  to 1e-26); 15.12.3, 15.12.5 not attempted.
- 18.14.3, 18.14.3_5, 18.14.9, 18.14.11, 18.14.25–27, 18.15.4: research-level sharp bounds
  (Chow–Gatteschi–Wong, Carnicer et al., Indritz, Gasper, Askey–Gasper) and Darboux's method.

### Validation

- The ordinary build passes (10,029 jobs) with no errors; the source census finds 229 admissions.
- A compiled audit of 12,629 `DLMF`/`ToMathlib` theorems finds 235 depending on `sorryAx` and no
  other non-standard axiom.
- The DLMF dump has 3,073 records (2,853 proved, 220 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` match `../lean-codes`; `git diff --check` is clean.
- No commit was made.

## Round 13 (2026-10-22)

Six parallel agents with file-level ownership, two of them sent back for a second pass. Starting
from round 12 (uncommitted): source census 229 → 213, compiled audit 235 → 219 (16 admissions
proved, none added). No statement was changed. Moves, all verbatim (name, statement, attributes):
`ferrersQ_complex_integral` (14.12.3) from `Legendre/IntegralRepresentations.lean` to
`Legendre/FourierTools.lean` (coordinator-authorized; its proof needs boundary values from
`Continuation`, downstream of `IntegralRepresentations`; a pointer comment marks the old place).
Within-file reorderings: `associatedP_ellipse_continuation` (14.24.1) after 14.24.2–3 in
`Continuation.lean`; `gammaCentralFilter`, 8.11.10 and 8.11.11 to the end of
`IncompleteGamma/Asymptotics.lean` (the 8.11.10 docstring gained a sentence on the method).

Removals by area (audit): Legendre −4, parabolic cylinder −4, Struve −3, Hypergeometric −2,
Airy −1, Confluent −1, incomplete Gamma −1.

New modules: `DLMF/Airy/SquareTools.lean` (the representation
Ai(x)² = (2^{2/3}/π)∫₀^∞ Ai(2^{2/3}(x + t²)) dt for real x, `airyAi_sq_eq_integral`, untagged: via
the product equation 9.11.1, a Wronskian decomposition, decay and the value at 0),
`DLMF/Hypergeometric/CubicTools.lean` (Goursat's cubic transformation of F(a+⅓, 3a; 2a+⅔; ·) and its
continuation), `DLMF/ParabolicCylinder/ContourTools.lean` (vertical-line, horizontal-line and
Hankel-loop integrals for U, a Barnes-shift kernel identity), `DLMF/Struve/LargeOrderTools.lean`
(circle-integral form of the Anger–Weber coefficients, binomial remainder bounds).

Main results proved:

- Airy: 9.11.15 (Mellin transform of Ai²).
- Legendre: 14.12.3, 14.24.1, 14.24.3, 14.24.4 (`Continuation.lean`, `FourierTools.lean`,
  `IntegralRepresentations.lean` admission-free). New: continuity of the Legendre transport in
  degree, order and initial data (`legTr_transport_tendsto`, Gronwall), and C¹ gluing of
  `legendreOneLoop`.
- Parabolic cylinder: 12.5.5, 12.5.6, 12.5.7, 12.12.3 (all a in the stated ranges, by the identity
  theorem in a).
- Struve: 11.6.6, 11.6.7, and the removable-singularity statement of §11.11(iii).
- Hypergeometric: 15.8.32 (cubic connection), 15.12.3 for all parameters.
- Confluent: 13.8.2 for all complex a (Watson base case, a product expansion valid for all a, and
  the identity theorem for the coefficients).
- Incomplete Gamma: 8.11.10 (uniform second-order central expansion; `igCen_core` raises
  `maxHeartbeats`).

### Remaining blockers identified by the agents

- 9.11.3, 9.11.16–18: Fubini for conditionally convergent oscillatory integrals (damping and a
  limit), a Fourier-convolution identity for Airy products, or a Barnes evaluation via 9.11.15.
- 12.12.4: an identity for U² + Ū² (product formula, or the third-order product equation as for
  Ai² in `SquareTools`).
- 8.11.11: a real representation of γ*(1−a, −x) valid across integer a (derived, not formalized);
  8.11.12: endpoint saddle expansion and the log-sector continuation; 8.11.7: rotated contours.
- 11.6.9: Debye lower bound for I_ν(λν) on a complex sector; 11.11.8, 11.11.10: rotated-contour
  Watson; 11.11.11, 11.11.13: complex-sector saddle expansions.
- 13.24.2: a Lagrange–Bürmann identity for transcendental series (route sketched); 15.12.5 and
  13.8.6–7, 13.8.17–18: uniform large-parameter (Bessel- or parabolic-type) asymptotics.

### Validation

- The ordinary build passes (10,037 jobs) with no errors; the source census finds 213 admissions.
- A compiled audit of 12,932 `DLMF`/`ToMathlib` theorems finds 219 depending on `sorryAx` and no
  other non-standard axiom.
- The DLMF dump has 3,073 records (2,868 proved, 205 admitted, including 178 pointers); the
  acquisition ledgers were regenerated from it.
- The mirrored `ToMathlib` files `Analysis/Integral/Laplace.lean` and
  `Analysis/Complex/Carlson.lean` match `../lean-codes`; `git diff --check` is clean.
- No commit was made.

## Duplication and reuse review (2026-10-22)

### Checked starting status

The checkout has advanced beyond the round-13 totals above. The initial ordinary build passes
with 10,039 jobs. There are 419 Lean source modules under `DLMF/` and `ToMathlib/`, about
280,600 lines, and 207 explicit source admissions after excluding comments. A compiled
`Lean.collectAxioms` audit finds 12,948 project theorems, of which 213 depend on `sorryAx`;
there are no other nonstandard axioms. The six additional dependences are why the source
and compiled counts differ. This is a proof-maintenance pass, not a new admission-proof round.

The largest source-admission groups are incomplete Gamma (42), Airy (37), Legendre (34),
orthogonal polynomials (30), parabolic cylinder (22), Struve (12), and Confluent (9).
Earlier numerical totals in this document and the README are historical snapshots.

### Consolidation performed

- **Scalar power series:** move the shared uniqueness and Cauchy-product proofs to
  `DLMFMathlib/Analysis/Complex/ScalarSeries.lean`, in namespace `Complex`. Saalschütz now uses
  them directly. The old public orthogonal-polynomial and hypergeometric interfaces are small
  adapters. The new module imports Mathlib only.
- **Pochhammer algebra:** share reflection and binomial convolution in
  `Hypergeometric/EulerIntegral.lean`, already imported by both Appell F4 and the classical
  polynomial library. Both families retain their public names as adapters. The weighted Jacobi
  generating-function proof reuses Appell's Pochhammer norm bound, the existing duplication
  identity, and the earlier antidiagonal summation lemma. Continuation reuses the nonnegativity
  and monotonicity results in `Hypergeometric/Basic/RealPochhammer.lean`; Saalschütz reuses its binomial series.
- **Legendre from general Gauss theory:** add
  `DLMF.Hypergeometric.tendsto_regularizedGaussHypergeometric_left_one` in `Hypergeometric/Boundary.lean`.
  It applies Mathlib's Abel limit theorem to the existing regularized Gauss summation theorem.
  Both Legendre boundary-limit helpers become adapters, eliminating a second exceptional-
  parameter calculation. All denominator parameters are retained. The separately proved
  Euler-transformed associated-P formula now invokes `associatedP_neg_euler`; two repeated
  branch-power/asymptotic helpers reuse `BoundaryAsymptotics`.
- **Integral holomorphy:** replace the two 57-line proofs in Gamma's `BetaFunction.lean` and
  `Selberg/Basic.lean` by applications of the more general existing
  `Complex.differentiableOn_integral_of_locally_dominated`. Closed-ball domination supplies
  the neighborhood required by that theorem. No extra measurability or integrability
  assumptions are added.
- **Bessel:** move `besselK_neg`, including its DLMF 10.27.3 tag, verbatim from `Elementary`
  to `SecondKind`. The integral representation can now call it directly, so its private copy
  disappears. Importing `Elementary` still provides the original theorem.
- **Jacobi:** move `jacobiPolynomialP_one_ne_zero` from `Differential` to `Explicit`, replacing the
  private earlier copy and updating its callers. The public name and hypotheses are retained.
- **Airy:** reuse the rotation connection formulas, sector-rotation limit, real-axis
  derivative facts, and derivative sign at zero instead of reproving them in later modules.
- **Spherical harmonics:** both homogeneous-scaling helpers now invoke TauCeti's existing
  `MvPolynomial.IsHomogeneous.eval₂_const_mul`; the public Poisson reproduction theorem
  invokes `zonal_poisson` instead of repeating its continuous-extension and uniqueness proof.

No existing public theorem statement, branch convention, normalization, exceptional-parameter
case, or convergence hypothesis was changed. Small public adapters deliberately remain where
they preserve useful names and DLMF-facing interfaces.

### What the scan does and does not establish

The review combines a whole-source scan for repeated theorem signatures with manual inspection
of proof bodies and the import graph. Many matching signatures are already a helper followed
by a one-line DLMF-tagged theorem; those are not duplicate proofs. This is not an exhaustive
semantic-equivalence check of all 280,600 lines.

The named-function interfaces already reuse substantial general theory: `Legendre/Basic`
derives its differential equation from the regularized Gauss equation; `Legendre/Recurrences`
uses contiguous relations; `Legendre/RelatedFunctions` applies Euler transformations for
Gegenbauer and Jacobi representations. The remaining asymptotic, zero-distribution and
transform admissions generally need analytic estimates beyond identifying a hypergeometric
special case. No admission was counted as resolved merely by invoking an admitted result.

Further concrete consolidation candidates remain:

- The logarithmic and Euler-constant integrals in `Airy/ScorerAsymptotics.lean`
  (`scorerPrim_integral_log`, `scorerPrim_integral_euler`) are copied in
  `Struve/Asymptotics.lean` (`struvePrim_integral_log`, `struvePrim_integral_euler`). A shared
  integral module would avoid importing one special-function chapter into the other.
- Uniform vertical Gamma bounds and the Gamma-ratio norm comparison in
  `ParabolicCylinder/BarnesContinuation.lean` (`pcfBC_Gamma_bound`,
  `pcfBC_Gamma_bound_pt`, `pcfBC_norm_Gamma_le_ratio`) repeat the corresponding `incRep_`
  proofs in `IncompleteGamma/Representations.lean`. These belong in a shared Gamma/Barnes
  layer, with the existing Barnes-residue dependencies checked before moving them.
- Gamma third-argument reflection constants and complex trigonometric growth estimates recur
  in Airy, hypergeometric, Legendre, Struve and parabolic-cylinder proofs. Consolidate them
  below those chapters rather than adding cross-chapter dependencies solely for a helper.

Two important non-duplicates must remain distinguished: totalized ordinary `₂F₁` series versus
`regularizedGaussHypergeometric` on the cut plane, and principal-sheet special functions versus their
explicit logarithmic-plane continuations. Similarly, the hypergeometric definitions of Jacobi
and Gegenbauer polynomials have exceptional-parameter behavior which cannot be erased by
cancelling a possibly zero Pochhammer or Gamma factor. The Airy and core principal-value
predicates also have different arguments and convergence conditions; similar names do not
justify replacing one by the other.

### Validation and final status

- The final ordinary command `lake build > /tmp/DLMF-build.log 2>&1` passes (10,043 jobs).
- All 29 changed Lean files pass
  `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false path/to/File.lean`
  after their imports are built. The `DLMF.lean` entry module passes the same check.
- The compiled audit now covers 12,955 project theorems. Exactly the same 213 declarations
  as before depend on `sorryAx`; no nonstandard axiom was added. All 207 explicit source
  admissions remain. No false or suspected-false statement was identified in this review.
- The DLMF cross-reference dump has 3,073 records: 2,874 proved and 199 admitted, including
  178 upstream pointers, with no nonstandard axioms. The three root acquisition ledgers were
  regenerated. Six stale admitted labels in `DLMF678Acquisition.md` become proved because
  their proofs were already present in the starting checkout, not because of this cleanup.
- The tracked Lean edits plus the new shared module remove **336 lines net**. Existing public
  theorem signatures are preserved; two private Airy connection helpers are now public so
  the equation module can reuse them.
- The import graph is acyclic. The mirrored `ToMathlib/Analysis/Integral/Laplace.lean` and
  `ToMathlib/Analysis/Complex/Carlson.lean` still match `../lean-codes` byte for byte. The Lake
  topology, dependency pins and toolchain are unchanged. `git diff --check` passes.
- No commit was made.

## Parallel admission-removal and reuse round (2026-10-24)

### Scope and coordination

The five requested proof tracks were pursued with three parallel workers and a
coordinating worker. An ownership registry assigns disjoint source files; advisory
file-owner locks and one exclusive integration/build lock prevent conflicting edits
and simultaneous builds against the shared Lake output. Staged proof experiments
and per-build logs are kept under `/tmp/DLMF-proof-round-20261024/`. Earlier
uncommitted work is preserved. No commit was requested or made.

### Targeted identities

- `associatedP_degree_deriv` (14.11.1) now reuses the existing regularized Gauss
  parameter-derivative machinery. The shared series lemma is generalized to a complex
  argument, and the older real-argument lemma becomes an adapter.
- `lowerIncompleteGamma_multiplication_hasSum` (8.15.1) follows from Mathlib's entire Taylor
  theorem and the existing regularized confluent derivatives. The proof retains the
  logarithmic-plane arguments and proves convergence for every stated `u, v`.
- `goodwinStatonG_dawson` (7.5.13) follows from the proved Faddeeva Cauchy integral and
  exponential-integral representation, with an explicit logarithmic jump calculation
  and dominated convergence to the positive real axis. Its name, statement and tag
  are unchanged, but it now lives in `ErrorFunctions/Integrals.lean`, where the
  required integral theorems are available without a cyclic import. Importers of
  `ErrorFunctions.Relations` alone must additionally import `ErrorFunctions.Integrals`
  to use this theorem; no in-project callers required changes.

### Lommel foundations

Six independently proved lemmas establish the degree-two product recurrence,
small-Lommel recurrence, capital recurrence on regular parameters, and analyticity
and the ODE on that regular domain. The ODE proof reuses the existing Bessel
fundamental-system theorem. They do not invoke the admitted exceptional-parameter
limit. The four original all-parameter limit, ODE, termination and asymptotic
admissions remain: the missing step is cancellation of the Gamma poles, including
simultaneous poles, followed by continuation and the polynomial base identities.

### Orthogonality

- `qHahn_orthogonal` (18.27.4) uses the existing finite self-adjointness theorem after
  proving the terminating coefficient telescoping, finite-weight Pearson balance,
  and separation of the eigenvalues. The finite support and all parameter
  assumptions are retained.
- `stieltjesWigert_orthogonal` (18.27.20) combines TauCeti's lognormal moments with the
  existing finite q-binomial theorem. Integrability is proved before finite sum and
  integral exchanges.
- The extra `littleQJacobi_orthogonal` (18.27.14) was already supported by the project's
  unused `QOrthogonalityTools` moment-cancellation results; it now applies those
  results through the finite monomial expansion.

- `meixnerPollaczek_orthogonality` (18.19.9), including the diagonal norm, uses
  a two-Gamma Mellin–Barnes evaluation continued to the full tilt range. Rescaling
  lets the proof reuse the existing half-plane holomorphy estimate. The finite part
  reuses Chu–Vandermonde and the reverse Pochhammer basis from `HahnMoments`.

### Transform infrastructure

The Whittaker Buchholz series now has independently proved coefficient bounds,
absolute convergence, termwise cancellation of its principal-power factors, and a
representation as a regularized 0F1 sum. The equality identifying that convergent
sum with Whittaker M (13.24.2) still needs the Buchholz coefficient transformation.
The three Airy product integrals 9.11.16–18 remain: the whole-line cubic products
need oscillatory convolution/tail control, and the quartic integral is not a
consequence of the existing Mellin transform of Ai² alone.

The parabolic-cylinder product integral `pcf_integral_4` (12.12.4) is proved by
absolute convergence, dominated moment differentiation, integration by parts for
the symmetric-square ODE, and matching three initial data. The zeroth moment is a
beta integral; an integration-by-parts recurrence gives the second derivative,
and reciprocal Gamma reflection handles exceptional reflected Gamma parameters
without cancellation of a potentially zero factor. The original `Re a < 1/2`
condition and every complex argument are retained.

`DLMFMathlib/Analysis/ODE/SymmetricSquare.lean` extracts the product ODE and the
third-order Wronskian/Cramer uniqueness argument from the Airy-specific proofs.
Both Airy and parabolic-cylinder modules now reuse these Mathlib-only helpers.
The original Airy interfaces remain as short adapters.

The reciprocal-Gamma adapter `recip_Gamma_one_sub_eq` moves from `Confluent/LargeA`
to `Confluent/BasicProperties`, with its proof shortened to the existing reciprocal
reflection identity. Its public name and assumptions are unchanged, and importing
`LargeA` still provides it. This avoids introducing a large-parameter-asymptotics
dependency solely for the cylinder initial values.

### Uniform incomplete-Gamma inverse

Strip analyticity, nonvanishing derivative, and existence of a normalized local
analytic inverse are now independently proved. `gammaUniformAlpha_hasSum` and
`gammaUniformAlpha_printed` no longer have separate admissions: Taylor's theorem
and the inverse-coordinate ODE give convergence and the six printed coefficients.
Both still depend on `gammaUniformInverseLog_spec`, so this is consolidation of
assumptions, not two fully verified DLMF results.

The global inverse on the full disk of radius `2 sqrt π` remains the main gap.
The local inverse does not establish that radius. A continuation argument must
use the strip-boundary estimate and properness, or equivalent global inverse
control. The C-coefficient Maclaurin series and recurrences additionally require
removability at the origin and matching the Stirling coefficients; the uniform
remainder estimates remain separate analytic work.

Two generic helpers still live in `Bessel/ProductIntegral`: accumulation of real
points for analytic continuation and multiplication of a complex power by a
positive real factor. `PollaczekMoments` reuses them directly rather than copying
their proofs. Moving their primary APIs to a general analysis layer remains a
small follow-up opportunity; the present dependency graph is acyclic.

### Validation and final status

The final ordinary `lake build` passed (10,091 jobs). Strict direct checks with
`-DautoImplicit=false -DrelaxedAutoImplicit=false` passed for all 19 Lean files
changed in this round and for the `DLMF.lean` entry point. The compiled project
axiom audit covers 13,062 theorems: 205 still depend on `sorryAx`, down from 213.
Exactly the eight results named above leave that set; no theorem enters it, and
no nonstandard axiom is found. The two Alpha-series deductions still depend on
`sorryAx`, as recorded above.

Explicit source admissions decrease from 207 to 197. The remaining counts are
incomplete Gamma 39, Airy 37, Legendre 33, orthogonal polynomials 26, parabolic
cylinder 21, Struve 12, confluent hypergeometric 9, error functions 6, partitions
3, Selberg 3, Gamma 2, hypergeometric 2, exponential integrals 2, Bessel 1, and
q-series 1. Thus the Gamma chapter's two admissions are unchanged by this round.

The regenerated acquisition ledgers use 3,073 tag records: 2,882 proved and 191
admitted, with 178 upstream pointers. They distinguish the two Alpha-series
results as “proved from admissions”. No theorem hypotheses were weakened and
no new admissions were introduced.

The 423 modules under `DLMF/` and `ToMathlib/` have an acyclic import graph.
`ToMathlib` imports only Mathlib and its own modules; the mirrored Laplace and
Carlson files remain byte-identical to lean-codes. The shared Lake symlink,
project build directory, toolchain and dependency pins are unchanged.
`git diff --check` passes. Earlier uncommitted changes are preserved; this round
has not been committed.

## Reciprocal terminology (2026-10-24)

Project-defined names for reciprocals now use `recip` or `reciprocal`. This includes
`recipGammaDeriv`, `recipGammaCoeff`, the reciprocal-Gamma module names, the Bessel
operator `zRecipDeriv`, Airy reciprocal-integrand theorems, reciprocal-argument
hypergeometric transformations, reciprocal-factorial expansions, and local
reciprocal algebra, integrability, and asymptotic-series helpers. Callers and
acquisition-ledger references use the new names. The Barnes-residue comment now
identifies a reciprocal kernel. README records the naming convention.

Genuine functional and operator inverses retain their names, as do imported
Lean, Mathlib and TauCeti APIs. Invariant abbreviations are also retained. The
reciprocal-power asymptotic helper group for repeated erfc is `erfRecip_…`;
`invErf` and `invErfc` still denote actual inverse functions. The two mirrored
ToMathlib files are unchanged.

This is a terminology-only change. Comparing the Lean sources with the saved
pre-rename versions, after reversing identifier changes and excluding comments,
finds no mathematical-code differences. No theorem hypotheses, proofs, or
admission counts change. Old local identifiers and the two old module paths
are replaced rather than retained as aliases.

Validation passed: the full build completed 10,091 jobs, and strict direct Lean
checks passed for all 134 changed Lean files plus both library entry points.
The compiled audit finds no old renamed local declarations or module imports.
All 13,062 project theorems are retained; the 205 `sorryAx` dependencies are
exactly the renamed baseline set, with no nonstandard axioms. The source count
remains 197 admissions. Regenerated ledgers retain 3,073 tag records (2,882
proved, 191 admitted, 178 upstream pointers). `git diff --check` passes;
toolchain, dependency pins and build topology are unchanged. No commit was made.

## Proof priorities after the 24 October round (2026-10-24)

### Census and basis for the ranking

A fresh scan of declaration bodies, excluding comments, finds **197 admitted
declarations**, all theorems. The ordinary build succeeds (10,091 jobs). A fresh
compiled audit finds **13,062 project theorems, 205 depending on `sorryAx`**, and
no other nonstandard axioms. No Lean source was changed for this review.

The area counts are incomplete Gamma 39, Airy 37, Legendre 33, orthogonal
polynomials 26, parabolic cylinder 21, Struve 12, confluent hypergeometric 9,
error functions 6, partitions 3, Selberg 3, Gamma 2, hypergeometric 2,
exponential integrals 2, Bessel 1, and q-series 1. The five largest areas account
for 156 of 197 admissions, but their size alone should not determine proof order.

Rank work by DLMF relevance, reusable prerequisites, feasibility under the
existing statements, and removal of transitive admitted dependencies. A
successful build is compatible with admissions. A shorter source inventory
obtained by deriving one admitted result from another is useful consolidation,
but is not an independently verified DLMF theorem. Effort assessments below are
mathematical review estimates, not newly Lean-checked proof implementations.

### First: contained proof targets

1. **The two compact cylinder Chebyshev expansions**:
   `parabolicCylinderU_chebyshev_compact` and `parabolicCylinderV_chebyshev_compact` in
   [Computation.lean](DLMF/ParabolicCylinder/Computation.lean).
   `parabolicCylinderU_entire` and `parabolicCylinderV_entire` are proved, and
   [ChebyshevExpansion.lean](DLMF/OrthogonalPolynomials/ChebyshevExpansion.lean)
   already has coefficient decay on Bernstein ellipses and pointwise reconstruction
   from absolutely summable coefficients. Supply a shared complex-valued version,
   rescale the interval, and absorb the zeroth coefficient's half-weight.
   This should be moderate work with two direct applications. TauCeti's Chebyshev
   Hilbert-basis reconstruction alone gives an L² result, not the required
   pointwise `HasSum` at every point including the endpoints. Keep the half-line
   theorem separate: compactification requires regularity at the new endpoint.
   These are mathematical existence claims in the prose of [DLMF §12.20](https://dlmf.nist.gov/12.20),
   not excluded numerical tables.

2. **The finite Askey–Wilson difference equation**:
   `askeyWilson_difference_equation` in
   [QFamilies.lean](DLMF/OrthogonalPolynomials/QFamilies.lean),
   [DLMF 18.28.6_1](https://dlmf.nist.gov/18.28.E6_1).
   Expand the terminating Laurent series and telescope its shifted coefficients.
   The q-Pochhammer and terminating-sum APIs are already present. This is a finite
   algebra problem; Askey–Wilson orthogonality is not a prerequisite. Retain the
   stated denominator exclusions and check `n = 0` and `a = 0`. Moderate effort,
   with a useful difference-operator identity as the outcome.

3. **Fixed-x incomplete-Beta asymptotics**:
   `incompleteBeta_large_a_fixed_x` in
   [BetaAsymptotics.lean](DLMF/IncompleteGamma/BetaAsymptotics.lean),
   [DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1).
   Repeated integration by parts in the real Beta integral gives the finite
   expansion and a remainder bounded by a Beta moment. With x fixed strictly
   between zero and one, the residual power of `1-t` stays bounded even when
   `b-N` is negative. Use reciprocal Gamma factors at terminating integer b.
   The proved `incompleteBeta_large_a_integer_b_exact` is a useful consistency check,
   but does not settle arbitrary positive real b. This is a more contained
   incomplete-Gamma-area target than the uniform transition expansions.

### Next: finish specific identities with substantial groundwork already present

- **Whittaker's Buchholz series**, `whittakerM_besselJ_series` in
  [Series.lean](DLMF/Confluent/Series.lean),
  [DLMF 13.24.2](https://dlmf.nist.gov/13.24.E2).
  Absolute convergence, principal-power cancellation, and the normalized 0F1
  representation are proved. The next deliverable is the Buchholz coefficient
  transformation, using a generating-function or Lagrange–Bürmann argument.
  Another convergence estimate would not close this admission. Moderate to large
  effort for a well-isolated missing identity.
- **Inverse-erf's convergent series**, `hasSum_invErf` in
  [InverseGeneralized.lean](DLMF/ErrorFunctions/InverseGeneralized.lean),
  [DLMF 7.17.2](https://dlmf.nist.gov/7.17.E2).
  The inverse and coefficient recurrence exist. Identify the local analytic
  inverse's Taylor coefficients, then establish convergence over the full stated
  interval `|x| < 1`. A local inverse theorem alone does not prove that domain.
  Moderate to large effort; keep the logarithmic inverse-erfc asymptotic as a
  separate project.
- **Whipple's terminating transformation**, `whipple_7F6` in
  [Identities.lean](DLMF/Hypergeometric/Identities.lean).
  The terminating case of [DLMF 16.4.15](https://dlmf.nist.gov/16.4.E15)
  is a DLMF target despite its current AAR-only docstring and missing tag.
  Use finite rearrangement and the proved terminating summations, or a finite
  telescoping certificate. This needs new algebra, not a direct application of
  the existing Dougall summation. Retain all denominator restrictions.
- The two remaining [Legendre hypergeometric representations](DLMF/Legendre/Hypergeometric.lean)
  and `parabolicCylinderU_rotational_addition` in
  [Relations.lean](DLMF/ParabolicCylinder/Relations.lean) are secondary identity
  targets. The former need a combined cut-boundary limit and removable
  parameter singularities; the latter needs convergence at `t = π/4` under its
  endpoint hypothesis. Treat these analytic steps as explicit milestones.

### Highest-value analytic prerequisites

**Airy derivative remainder bounds.** Prioritize a derivative counterpart to the
proved Ai Stieltjes remainder machinery in
  [Asymptotics.lean](DLMF/Airy/Asymptotics.lean). Its immediate targets are
`airyAiDeriv_complex_error`, `airyBiDeriv_real_error`, and
`airyBiDeriv_bound` (three admissions). Prove the Ai′ remainder estimate with
the required zero shift in the error multiplier, transfer it to Bi′ by the
proved rotations, then specialize the truncation to obtain the real bound.
Sharp constants and the sector boundary prevent obtaining these merely by
differentiating an existing Big-O assertion. Phase-error signs and
hyperasymptotic remainders should follow in later work.

**Lommel exceptional parameters.** In
[Lommel.lean](DLMF/Struve/Lommel.lean), prove locally uniform removal of the
parameter poles, including simultaneous poles, for
`lommelCapital_parameter_limit`. The regular-domain ODE, analyticity and
degree-two recurrence are already proved. Continuation of the derivatives and
the terminating base identities should then address `lommelCapital_ode` and
`lommelCapital_terminates`. This is a coherent three-admission target, with
`lommelCapital_asymptotic` requiring further sector estimates. Pointwise
convergence alone does not justify passing derivatives to the limit. The
limiting prescription is part of [DLMF §11.9(i)](https://dlmf.nist.gov/11.9.i).

**Incomplete-Gamma inverse and removable coefficients.** In
[UniformAsymptotics.lean](DLMF/IncompleteGamma/UniformAsymptotics.lean),
`gammaUniformInverseLog_spec` is the main structural target. Strip analyticity,
nonvanishing derivative and a normalized local inverse are proved. Global
continuation to the disk `|η| < 2 sqrt π` still needs boundary/properness and
single-valued inverse control. This radius is explicitly part of
[DLMF 8.12.11–13](https://dlmf.nist.gov/8.12), so shrinking it would leave the
original task open. Closing the specification would also independently verify
the two currently dependent theorems `gammaUniformAlpha_hasSum` and
`gammaUniformAlpha_printed`. Removability of `gammaUniformC` and its printed
zero values can be developed locally without waiting for this global inverse:
their definition uses the forward η coordinate. The full-disk
`gammaUniformC_maclaurin` and `gammaUniformD_recurrence` additionally involve
the selected inverse. Uniform S/T remainders remain further analytic work.

**Error/Fresnel zero enumeration.** `errorFunctionZero_spec` and
`fresnelFunctionZero_spec` in [Zeros.lean](DLMF/ErrorFunctions/Zeros.lean) are
the other concentrated source of transitive dependencies. Proving them would
remove two direct admissions and independently verify six existing ordering
and classification theorems. `errorFunctionZero_spec_iff` already identifies
the exact missing content: infinitely many sector zeros and distinct moduli.
Entire-function zero discreteness supplies neither. A contour zero-counting
argument with quantitative remainder estimates is a plausible route, but the
ordering must cover every index, not only sufficiently large indices. This is
high-value work, with a larger analytic investment than the first batch; see
the prose of [DLMF §7.13](https://dlmf.nist.gov/7.13).

### Orthogonality and convergence projects after the contained batch

- For q-families, target `continuousQHermite_orthogonality` and
  `qGegenbauer_orthogonal` through Fourier coefficients of the q-product weights
  and finite Laurent sums. The former includes its diagonal norm; the latter
  currently asks only for offdiagonal vanishing. `qLaguerre_orthogonal` needs
  monomial moments of its own continuous weight: the new little-q-Jacobi and
  Stieltjes–Wigert proofs provide patterns, not that moment evaluation.
- Prove `mellin_barnes_selberg`, the
  [de Branges–Wilson integral 5.13.5](https://dlmf.nist.gov/5.13.E5), before
  Wilson orthogonality. It has eight Gamma factors and is not the already proved
  four-Gamma Barnes lemma. Shifted weight moments and terminating summations
  can then address `wilson_orthogonal`; continuous dual Hahn additionally needs
  its own weight evaluation or a justified dominated limit. Avoid circularly
  using admitted Wilson orthogonality to evaluate the weight integral.
- The two complex continued fractions for upper incomplete Gamma and generalized
  exponential integrals should share convergence work. The existing
  `incGF_LF_tendsto` handles real parameters below one on the slit plane; the
  admitted public statements allow arbitrary complex parameters. Prove that
  extension with control of exceptional terminating cases, then transport
  between the two normalizations. The incomplete-Beta fraction is a separate
  convergence problem.
- `Gamma_ratio_norm_le` is useful general analysis but still needs the
  fractional-shift complex estimate. The natural-shift result already exists;
  taking absolute values in the real Beta integral gives `Re z`, not the required
  `‖z‖`. A rotated Beta/Laplace integral is a promising specific next milestone.

### Defer broad asymptotic campaigns until their common estimates exist

The 17 admissions in `Legendre/Uniform.lean`, the conical uniform expansions,
the cylinder turning-point and zero expansions, and the coalescing-parameter
Kummer expansions should be organized around a proved comparison equation,
normalization of the actual special-function solution, and a uniform remainder
bound. Existing coordinate and coefficient formulas do not by themselves supply
these estimates. Prefer one complete parameter regime before extending to the
other regimes and related functions.

Likewise, `angerScaledB_initial`, `angerScaledB_debye`, `gammaParis_printed`,
and the first/transition Beta coefficient formulas are not cheap evaluations:
their coefficients are defined using `asymptoticCoeff` of the exact functions.
They need genuine asymptotic estimates and uniqueness before the printed
algebra can be verified. The fixed-coefficient asymptotic inversion API explicitly
does not cover the polynomial logarithmic coefficients of error/Fresnel zero
asymptotics. Airy cubic product integrals also need conditional-convergence
control, and the quartic product integral needs a further product evaluation;
the newly proved cylinder product integral does not settle these automatically.

Retain the lower priority assigned by `AGENTS.md` to Apéry, partition congruences,
finite-field Selberg, Hasse–Davenport, Siegel, Vietoris, Favard and other named
supporting-source targets. Conversely, missing tags are not evidence of being
outside DLMF: besides Whipple above, `nicholson_integral` specializes
[DLMF 10.9.30](https://dlmf.nist.gov/10.9.E30) and `ramanujan_1psi1` corresponds
to [DLMF 17.8.2](https://dlmf.nist.gov/17.8.E2). Both remain legitimate later
DLMF targets. Do not prioritize an otherwise difficult isolated theorem just
to make its chapter admission-free.

For the next bounded proof round, start with the compact Chebyshev pair,
Askey–Wilson difference equation and fixed-x Beta expansion. Follow with the
Buchholz identity and inverse-erf series. For sustained infrastructure work,
prefer Airy derivative remainders, then Lommel continuation and the global
incomplete-Gamma inverse. Keep the zero-enumeration work as an explicit larger
project. Count a target as completed only when its compiled axiom dependencies
exclude `sorryAx` and preserve its full domain and exceptional parameters.

### Review validation and limits

The source inventory and fresh compiled audit agree on the 197 direct admissions;
the eight extra audit entries are exactly the six zero-enumeration consequences
and two Alpha-series consequences discussed above. Focused searches of the pinned
Mathlib and TauCeti sources did not identify direct replacements for the proposed
first targets; this is not an exhaustive search of upstream mathematics. DLMF
pages were checked for the cited scope and formulas. No new false statement was
established by this review; the admitted statements have not all received a full
correctness audit. No theorem was proved, no hypothesis or definition changed,
and no admission was removed in this documentation-only review.

## Priority proof implementation with parallel ownership (2026-10-24)

The requested parallel implementation proves **eight previously admitted
theorems**, reducing the pre-Chapter-4 source inventory from **197 to 189**.
The compiled audit has **13,111 project theorems**, of which **195 depend on
`sorryAx`**, down from 205. Closing the global incomplete-Gamma inverse also
independently verifies its two existing inverse-series consequences. No new
nonstandard axiom occurs, and the completed statements retain their hypotheses.

- `parabolicCylinderU_chebyshev_compact` and `parabolicCylinderV_chebyshev_compact` follow from a shared
  complex Chebyshev-series theorem for entire functions, including pointwise
  convergence at the interval endpoints. The real orthogonal-polynomial API
  now adapts this common result.
- `askeyWilson_difference_equation` follows by triangular action on the finite
  Laurent basis and telescoping, with the original denominator restrictions
  and the cases `n = 0` and `a = 0` retained.
- `incompleteBeta_large_a_fixed_x` uses an exact finite diagonal-shift remainder and
  a uniform hypergeometric majorant. It covers arbitrary positive real `b`,
  including terminating reciprocal-Gamma factors, without restricting `b-N`.
- `whipple_7F6` is a finite exponential-base `q → 1` limit of the project's
  proved Watson transformation. It now carries the DLMF 16.4.15 tag.
- `hasSum_invErf` identifies the analytic inverse's coefficients with the
  existing recurrence and establishes convergence on the full interval
  `|x| < 1` using positivity of derivative polynomials and Taylor bounds.
- `airyBiDeriv_bound` is proved independently of the still-admitted derivative
  remainder estimates, using the Airy energy, the initial value, and an explicit
  polynomial envelope.
- `gammaUniformInverseLog_spec` now covers the full disk `|η| < 2 sqrt π`.
  Compact preimages in the logarithmic strip make the saddle coordinate a
  covering map; lifting the disk and the analytic inverse-function theorem
  produce the normalized global inverse. Consequently
  `gammaUniformAlpha_hasSum` and `gammaUniformAlpha_printed` no longer depend
  on an admission.

The generic Chebyshev machinery is in
`DLMFMathlib/Analysis/SpecialFunctions/ChebyshevSeries.lean`. The new
`DLMFMathlib/Analysis/Complex/TaylorParameter.lean` consolidates differentiation
of parameterized Taylor coefficients and uniform Cauchy bounds; the existing
hypergeometric coefficient theorem is retained as an adapter.

The remaining identities and analytic prerequisites have explicit checkpoints,
not completed admission removals: the Buchholz generating-function PDE and
Taylor-coefficient recurrence; the Ai′ Stieltjes representation and positive
Laplace-mixture estimates; and joint parameter holomorphy and exceptional-tail
reductions for Lommel functions. The final Buchholz identity, sharp Ai′/Bi′
remainders, and Lommel continuation remain open. Chapter 4 acquisition, requested
subsequently, is tracked separately and may add new source admissions.

Three workers used disjoint ownership and temporary staging directories. A
shared lock protected every compiled-import probe; the sole integrating writer
held the exclusive lock through source installation and each ordinary build.
The final build passed (10,099 jobs). Strict direct checks passed for all twelve
changed Lean files and the additional `DLMF.lean` entry point. The axiom audit
removes exactly the ten named direct/downstream dependencies above, with none
entering the admitted set. These counts precede the new Chapter 4 acquisition.

## Chapters 4, 16 and 17 acquisition and Elementary proofs (2026-10-24)

The new entry modules are `DLMF.Elementary`, `DLMF.GeneralizedHypergeometric` and
`DLMF.QHypergeometric`. The chapter ledgers enumerate 510 active in-scope numbered
Chapter 4 equations plus seven exact tables, all 101 Chapter 16 equations, and all
186 Chapter 17 equations. They also cover analytical prose and record numerical,
graphical, application and bibliographic exclusions. Existing Mathlib and TauCeti
results have checked pointers; existing project results receive native tags.
The older `Core.UpstreamElementary` import remains compatible.

The acquisition adds 447 Chapter 4 admissions before its proof round, 165 Chapter 16
admissions and 188 Chapter 17 admissions. These are new analytical statements in an
expanded scope. Branch-family and normalized-continuation constructions are admitted
explicitly; neither their derived definitions nor their downstream theorems are
counted as admission-independent merely because their own bodies contain no `sorry`.
`ToMathlib` receives general ODE-singularity and separating-contour predicates with
Mathlib-only imports and no admissions.

### Parallel admission removal in Chapter 4

Workers stage changes outside the repository. Per-file ownership and SHA-guarded
handoffs prevent edit clashes; an exclusive integration/build lock separates root
writes from shared-lock Lean probes. The completed batch removes **102 admissions**,
leaving **345** in Elementary. Every completed theorem retains its acquired hypotheses
and conclusion and has only the standard three axioms.

- Sixty trig proofs cover integer De Moivre, meromorphy of reciprocal functions,
  inverse/reciprocal identities, exact tables, norm formulas and bounds, integer
  orthogonality, elementary real and complex primitives, principal atan/acot
  calculus and oddness, and all seven Gudermannian/inverse-Gudermannian identities.
- Twenty-six hyperbolic proofs cover reciprocal derivatives, addition and subtraction,
  product/square identities, multiple angles and integer De Moivre.
- Eleven power/logarithm proofs cover magnitudes and phases, general and closed
  power-value inversion, integer powers, square-root cut cases and horizontal/vertical
  exponential images.
- Five logarithm/exponential primitives are proved directly by derivative calculus.

The remaining Chapter 4 source admissions are Hyperbolic 153, Trigonometric 71,
LogExpAnalysis 52, LambertW 43, LogExpIntegrals 11, Generalized 9 and LogExpBasic 6.
The computation and exact Bessel-connection modules have none.

### Source and domain review

The ledgers record branch correlations, both logarithm cut banks, conditional
natural-order series convergence, exceptional terminating parameters, removable values,
resonant limits and the difference between a defining tsum and analytic continuation.
Meijer G keeps its contour geometries and logarithmic sheets. The q-series APIs retain
DLMF's integer phase even when upper/lower lengths differ. Bailey chains now require
successive Bailey-lemma steps; the q-Lauricella dimension-two specialization is proved.

The printed 17.7.E19 and 17.7.E23 have exact Lean counterexamples. Their corrected
forms follow primary Gasper–Rahman references, rather than admitting the false printed
versions. The repeated left side in 17.14.E3 is corrected from its displayed constant
term; its linear coefficient already distinguishes it from the printed expression.
The acosh signs in 4.37.E11/E14 and the n=0 sign in 16.19.E5 are recorded explicitly.
The 17.13.E3 Gamma quotient has both a genuine removable-limit obligation and an
integral statement, rather than relying on a totalized limit without a limit theorem.

### Next proof priorities

1. Finish elementary algebra, derivatives and primitives in Hyperbolic, Trigonometric
   and LogExpAnalysis, checking Mathlib/TauCeti before each family. These give the best
   immediate return and need little new infrastructure.
2. Prove shared branch-qualified log/inverse-function series, product and continuation
   lemmas. They support the remaining Elementary expansions and reduce repeated work.
3. Close the basic qPhi/qPsi convergence and q-calculus bridges using the established
   QSeries and q-Gamma APIs. Prefer full-domain finite identities and exceptional-value
   adapters before broad analytic-continuation claims.
4. Establish normalized generalized-hypergeometric continuation and regularity once,
   then use it for derivatives, differential equations, transforms and Appell formulas.
   Meijer contour independence and resonant asymptotics need larger dedicated work.
5. Continue the older DLMF proof backlog with the now-proved shared tools: Buchholz
   generating identities, sharp Airy remainders and exceptional Lommel continuation.
   AAR-only results retain their lower priority. Askey–Gasper has a Chapter 16
   counterpart and is therefore in DLMF scope.

### Validation

The ordinary build passes (10,339 jobs). All 71 changed Lean files, including the
new chapter umbrellas, and both root entry modules are checked separately with
`autoImplicit=false` and `relaxedAutoImplicit=false`. The final compiled audit finds
14,148 project theorems, 900 depending on `sorryAx`, and no other nonstandard axiom.
A separate check confirms all 102 Elementary proofs, the eight original priority
proofs, their two inverse-series consequences and the 17 new q-series proofs use
only the standard axioms. All 517/101/186 in-scope numbered/table IDs of Chapters
4/16/17 have both tag coverage and ledger entries. The import graph is acyclic;
`ToMathlib` has no admission or forbidden import; the shared Laplace/Carlson files
remain identical. The build topology, toolchain and dependency pins are unchanged.
`git diff --check` and checks of newly introduced whitespace pass.

## Parallel proofs in Chapters 4, 16 and 17 (2026-10-24, second round)

Starting from commit `01ef167`, three workers and the coordinator remove **134
admissions**, all with unchanged theorem statements and only the standard three
axioms. Explicit file ownership, immutable stages, source-hash guards and shared/
exclusive integration locks prevent edits and compiled-import probes from clashing.
The source total falls from **887 to 753**. Completed targets retain their original
statements. A separate review of the remaining backlog found a false multivalued
addition statement, recorded below.

### Elementary: 92 proofs

Sixteen trig proofs establish the principal arcsin/arccos inverse identities,
full-cut-domain derivatives and analyticity, reciprocal-function analyticity,
oddness/complement identities, branch-point equations and complex primitives.
Forty-two hyperbolic proofs cover zeros, addition and multiple-angle identities,
Cartesian/norm formulas, exact values and limits, multivalued reciprocal inverses,
real and continued primitives, and full-domain arcsinh/arctanh/arccsch/arccoth
calculus and real restrictions. The hyperbolic file imports the proved trig API
for the rotated inverse-sine construction and norm formulas.

The other 34 proofs cover both logarithms on the negative cut, general powers
of exp(1), exact roots of unity and imaginary powers, logarithmic/exponential
inequalities, complex-power limits on the real axis, a global exponential norm
bound, and general logarithm/power sheet identities. The logarithmic, first-order
linear and second-order constant-coefficient ODE solution formulas now have proofs
on their original connected open domains, including the empty-domain case.

Elementary has 253 remaining admissions: Hyperbolic 111, Trigonometric 55,
LogExpAnalysis 20, LambertW 43, LogExpIntegrals 11, Generalized 9 and LogExpBasic 4.

### Generalized hypergeometric: 14 proofs and a definition cleanup

The new proofs establish uniqueness of a normalized principal continuation,
the Gamma/Pochhammer coefficient bridge, disk and entire series sums, equality
with terminating polynomials, exact radii one/zero, natural-order divergence at
nonzero arguments in the overbalanced case, the regularized 0F1 contiguous adapter,
and the finite cancelled unity-sum family of 16.4.E2_5, including its removable
limit. Exceptional parameters and the full acquired domains are retained.

`regularizedGeneralizedHypergeometric` now guards the existence of a continuation before selecting it,
with the native series as fallback. Local and entire series proofs can therefore
avoid the global existence admission. A proved equality identifies this definition
with the previous one under the existing existence theorem, preserving the germ,
upper cut values and endpoint convention. That equivalence explicitly inherits
`sorryAx`; continuation existence remains admitted. The existing `generalizedHypergeometric_entire`
becomes admission-independent in addition to the 14 source removals.

Finite-product ratio estimates adapt Moritz Doll's private Mathlib proofs, with
module-header and inline attribution, and extend them to positive degree.
There are 151 remaining admissions in this chapter.

### q-hypergeometric: 28 proofs

Twenty-one Basic proofs cover complex-order/natural shifted factorials, reversed
base and index formulas, positive/negative shifts, even/block/square products,
termination with the general integer phase, idem expansion, full complex parameter
limits and the general qPhi series sum on its complete disk/entire domains.
The latter uses the exact term recurrence and a norm-ratio convergence argument;
zero or terminating upper parameters remain allowed.

Seven Calculus proofs establish the Gaussian quotient and integer-upper bridge,
fixed and jointly growing-index limits (including the exact s=0 boundary), the
convergent q-binomial series and Jackson-series summability. They reuse the proved
QSeries APIs. This chapter has 160 remaining admissions.

### Validation and next priorities

The ordinary build passes (10,339 jobs). All ten changed Lean files and both root
entry modules pass separate checks with `autoImplicit=false` and
`relaxedAutoImplicit=false`. The compiled audit confirms all 134 removed admissions
are now independent of `sorryAx`, and separately confirms the newly pure
`generalizedHypergeometric_entire`. The intentional old-definition equivalence dependency remains
visible. The full environment contains 14,169 project theorems, of which 766 depend
on `sorryAx`, with no other nonstandard axiom. The acquisition ledgers are refreshed
from the final compiled declarations, including inherited dependencies of untagged
prose links. The import graph, Mathlib-only layer, mirrored files, unchanged pins,
source census, file modes and whitespace checks pass.

The strongest next steps are qPhi holomorphy and analytic coefficient APIs built
on the new full-domain summability theorem; remaining q-calculus finite differences,
Leibniz identities and Jackson limits; Elementary branch-qualified series/products
and remaining inverse-hyperbolic formulas; and Chapter 16 unit-circle convergence
and continuation foundations. The global continuation existence theorem remains
the central Chapter 16 analytical obligation.

### Nature of the remaining Chapter 4 admissions (second-round snapshot)

At this snapshot there are 253: 166 in trigonometric/hyperbolic modules, 43 for Lambert W,
nine for generalized exponentials/logarithms, and 35 in logarithm/power analysis
and integrals. They are a mixture of routine API adaptation and substantial
complex analysis, rather than a uniform measure of proof difficulty.

Within the 166 trig/hyperbolic admissions, a classification by main proof task gives
18 algebra/table/adapters; 12 inequalities, limits and pole statements; 23 series;
eight product/partial-fraction statements; eight continued fractions; 67 inverse-
function and branch results; seven general ODE classifications; and 23 primitives
or definite integrals. Boundary convergence and compatible branch choices account
for much of the work beyond the corresponding real elementary identities.

Lambert W needs construction and uniqueness of its normalized complex branch
family, followed by real properties, derivatives, coefficient polynomials, nine
series, asymptotics and integral representations. The generalized exponential/log
pair needs finite-iteration and least-iterate arguments, its inverse specification,
continuous differentiability and nonuniqueness. Neither family has a direct API in
the pinned Mathlib or TauCeti.

The other 35 admissions comprise three absolutely continuous path/log integral
statements and a power-value uniqueness criterion; eight bounds, two complex
asymptotic limits, eight log/binomial series and two higher derivative formulas;
six continued fractions, four definite integrals and one primitive. Some are good
adapter targets: Mathlib already proves `iteratedDeriv_succ_log`, for
example, while the logarithm-sheet statement needs the constant-shift bridge.

At this snapshot one acquired statement was identified as **false and needing correction**:
`DLMF.Elementary.arcsinh_values_add` (4.38.E15). At u=v=I, both auxiliary square
roots on its right side may be zero, so the right side contains w=0. On the left,
a+b=0 and sinh(a)=sinh(b)=I would imply I=-I. The set formulation therefore loses
branch compatibility. This is a mathematical counterexample from the definitions;
no Lean counterexample or corrected theorem was claimed in the second round.
The third round below corrects it and related acquisitions, with proved counterexamples.


## Parallel proofs in Chapters 4, 16 and 17 (2026-10-24, third round)

This round removes **47 direct admissions**, taking the source total from
**753 to 706**. Immutable stages, source-hash guards, file ownership and shared/
exclusive locks serialize repository writes and builds while proofs run in parallel.
Every removed admission is independently proved with only `propext`,
`Classical.choice` and `Quot.sound`.

### Elementary: 28 removals

Six logarithm series (4.6.E1–E6) now converge on their complete acquired domains,
including the admissible unit-circle points, the reciprocal half-plane boundary
and the imaginary axis in the Cayley transform. Their statements remain limits
of natural partial sums. Odd series use adjacent finite-term grouping before
passing to an even subsequence. The new Mathlib-only helper
[LogBoundary.lean](DLMFMathlib/Analysis/SpecialFunctions/Complex/LogBoundary.lean)
proves convergence through an integral remainder with a compact-path denominator
bound; its adapted Mathlib argument retains Michael Stoll's attribution.

Seven further analysis proofs establish arbitrary-order derivatives of logarithm
sheets and full complex powers, the full complex and terminating binomial series,
the unit-disk logarithm norm bound, the two-sided punctured-unit-disk exponential
bound, and the complex zero-limit for positive-real-part powers times log.
The power-value uniqueness criterion now proves that general powers are single-
valued exactly for integer exponents. Two further proofs give the exponential-
ratio primitive and the improper Fermi integral with exact value log 2.

Four trig proofs give the complete arcsin/arccos/arctan inverse families and the
multivalued inverse-cosine addition formula. Eight hyperbolic removals give the
complete sinh/cosh inverse families and inverse-function sum/difference sets.
Four former full-set acquisitions were false:
`arcsinh_values_add/sub` (4.38.E15) and
`arcsinh_arccosh_values_add/sub` (4.38.E18). They discarded correlations between
square-root choices and inverse branches. The corrected characterizations retain
all parameters and shared square-root witnesses, and require both the sinh and
cosh equations. Three explicit Lean counterexample declarations cover the former
claims (u=v=i for the pure pair; u=i,v=1 for the mixed pair). These diagnose our
set-valued transcription, not a false printed DLMF identity. All other existing
theorem statements and parameter domains are unchanged.

Elementary now has **225 admissions**: Hyperbolic 103, Trigonometric 51,
Lambert W 43, Generalized 9, LogExpIntegrals 9, LogExpAnalysis 7 and LogExpBasic 3.

### Generalized hypergeometric: six removals

The proofs cover both finite inversion formulas (16.2.E3/E4), odd terminating
Dixon (16.4.E5), normalized bilateral Dougall (16.4.E17), the general analytic
raising-operator identity (16.3.E5), and nominal differential-equation order.
Finite inversions retain only the original retained-product nonvanishing conditions,
including degree zero. The integer Pochhammer/Gamma bridge handles shifted poles
explicitly, so bilateral Dougall includes positive integral lower parameters.
There are **145 remaining admissions**. General continuation existence is still
admitted and is unused by these proofs.

### q-hypergeometric: 13 removals

Three Basic proofs establish qPhi holomorphy on its full disk/entire domains and
entireness of the infinite q-Pochhammer product. Scalar power-series helpers now
provide the coefficient, radius, analytic expansion and all derivatives at zero.
Six q-exponential/sine/cosine expansions retain their original radii and q=0 cases.
Two finite Gaussian bridges prove the terminating ratio and negative-integer upper
parameter identities. The analytic product and germ-continuation pair identifies
the series with the product on the convergent germ, then continues the analytic
function. A divergent totalized tsum is never assigned a continuation value.
The existing proved `zero_phi_zero` declaration moves into Basic to avoid an
import cycle; its name, statement and DLMF tag remain unchanged.
There are **147 remaining admissions**.

### Validation and remaining acquisition defects

The ordinary full build passes (10,341 jobs). All 15 changed Lean files and the
unchanged root DLMF entry point pass strict individual checks with both implicit-
variable options disabled. The compiled audit confirms all 47 removed admissions
are independent of `sorryAx`; all newly introduced declarations have only the
standard axioms. It finds 14,211 project theorems, 719 depending on `sorryAx`,
including 13 inherited dependencies. The old guarded-continuation equivalence
remains explicit. The final tag dump, acquisition links and statuses, import graph,
Mathlib-only layer, identical shared mirrors, unchanged pins and build topology,
source census, file modes and whitespace checks pass.

Two existing hyperbolic acquisitions need correction next:
`hasSum_arctanh` (4.38.E5) and `hasSum_arctanh_large` (4.38.E6) assert unordered
`HasSum` through their unit-circle boundaries. At z=i every term norm is
1/(2n+1), whose series diverges, so those boundary claims are false. The DLMF
formulas require natural-order convergence there; unordered convergence remains
appropriate in the strict interior/exterior. Both statements remain admitted and
are flagged in the ledger. A compiled audit finds no callers of either statement,
so no proved local theorem depends on them. Further priorities are the remaining
inverse-hyperbolic branch calculus and series, q-calculus finite differences and
Jackson limits, and Chapter 16 unit-circle/continuation foundations.


## Parallel proofs in Chapters 4, 16 and 17 (2026-10-24, fourth round)

Seven agents with exclusive file ownership and a shared/exclusive Lake lock remove
**234 source admissions** (706 → 472). No theorem statement, hypothesis or
definition changed; the only moves are within files (`arccos_principal_log_half`,
`generalizedHypergeometric_one_converges_iff`, helper blocks), placed after the results their proofs use.
The full build passes (10,349 jobs) and `git diff --check` is clean.

### Elementary: 155 removals

- Hyperbolic 103 → 26: partial fractions and products of the hyperbolic functions,
  hasSum forms of tanh/coth/csch/sech (sech via the Euler-number sec series),
  inverse analyticity and derivatives, branch points, value-set addition relations,
  cut limits, real, complex and continued primitives, half-argument roots,
  `exists_hyperbolic_logarithms`, the linear ODE and `sin_cos_lt_tanh_lt`.
- Trigonometric 51 → 18, and LogExpBasic, LogExpAnalysis and Generalized cleared:
  cut limits and real/imaginary parts of the inverse functions, general arctan
  addition, the twelfth-angle table, the linear/energy/Riccati ODE solution sets,
  `sin_multiple_product`, the Dirichlet and Fresnel integrals, Euler's sec series,
  path-integral logarithms for absolutely continuous paths, the logarithm/exponential
  inequality cutoffs and the generalized exponential and logarithm.
  LogExpIntegrals 9 → 6 (three dilogarithm integrals). New Mathlib-only module
  `DLMFMathlib/Analysis/Complex/TrigSeriesExtension.lean`.
- Lambert W 43 → 20: uniqueness of the branch family (via a strip-counting
  argument at z = 1), coefficient recurrences, the inverse equation, all-order
  derivatives, primitives, real principal-branch facts, the Maclaurin series of W,
  its powers, reciprocal and square (Lagrange–Bürmann), integrability, and the
  behaviour of nonprincipal branches at 0. Except for `lambertBranchFamily_unique`,
  the coefficient lemmas and the integrability lemmas, these still inherit `sorryAx`
  from `exists_lambertBranchFamily`, which defines `lambertW`.

### Generalized hypergeometric: 33 removals

Appell 43 → 22 (series sums and analyticity of F1–F4, two-variable continuation
uniqueness, Euler integrals of F1, F2, F4, the Bailey product for F4, Horn G2/G3
summability; new module `GHATools.lean`); the 0F1 product formula 16.12.E1;
unit-circle absolute convergence and divergence and the convergence criterion at
z = 1; confluence 16.8.10 and the entire-case expanded ODE 16.8.4; the
large-parameter asymptotic 16.11.11 and two Barnes residue theorems; Meijer G
equation order and singularities. Most remaining balanced-case results wait on the
global continuation existence admission in `Basic.lean`.

**Definition defect (corrected):** in `genAsymptoticEkm` (16.11.E4),
`∏ i, a i - genAsymptoticAugment b j` parses as `(∏ i, a i) - …` (big operators bind
at precedence 67), and likewise the denominator; DLMF means ∏(aᵢ − bⱼ) and
∏(bᵢ − bⱼ). With p = 1, q = 2, a = (0), b = (2, 1/2) the perturbed raw coefficient
grows like 1/(3ε), so `genAsymptoticC_limit` and `genAsymptoticC_recurrence` are
false as defined. **Corrected 2026-10-25 with the user's approval** by parenthesizing
both products, `∏ i, (a i - …)` and `∏ i ∈ univ.erase j, (… - …)`; this is a
transcription defect, not a DLMF erratum. Both statements remain admitted.

### q-hypergeometric: 46 removals

Elementary, Appell and BaileyPairs cleared (q-Eulerian/Stirling/Bernoulli closed
forms, q-Appell and q-Lauricella transformations, 17.12.E4 and E6). Basic 13 → 6
(negative and subtracted index shifts, qPsi sums and splitting), BasicSummations
36 → 22 (Heine contiguous relations 17–24, q-Chu–Vandermonde, the Heine
q-derivative and q-difference equation), Calculus 11 → 6 (bilateral Jackson
limits, iterated finite differences, base-square and alternating q-binomial sums),
Integrals 6 → 5, HigherSummations 23 → 18 (q-Pfaff–Saalschütz 17.7.E4, Jackson's
8φ7 17.7.E14, terminating 6φ5 17.7.E16, bibasic sums 17.7.E20–21). Bilateral
summations wait on Ramanujan's 1ψ1 (`DLMF/QSeries/Identities.lean`, admitted).

### Remaining obstacles

Nonterminating q-Gauss/Heine and Sears transformations; termwise differentiation
of double series (Appell PDEs); continued-fraction convergents (Chapter 4);
binomial and boundary (Abel) series of inverse functions; the global Lambert W
branch construction and range description; global continuation of pFq.


## Chapters 20–23 acquisition (2026-10-25)

Five agents with exclusive directories acquired DLMF Chapters 20–23 (version of
2026-10-25, section pages downloaded once and read locally). New entry modules:
`DLMF.Theta`, `DLMF.RiemannTheta`, `DLMF.JacobiElliptic`, `DLMF.Weierstrass`; ledgers
DLMF20–DLMF23Acquisition.md. Excluded throughout: graphics; all Applications sections
(20.12–20.13, 21.7–21.9, 22.18–22.19, 23.20–23.21; their purely mathematical results,
such as Fay's and Frobenius' identities, Euler's addition theorem, the elliptic-curve
chord–tangent law and modular equations, are listed in the ledgers for a later decision);
methods of computation, tables and software. All formulas were checked with mpmath before
acquisition.

- **Chapter 20** (107 numbered IDs, all covered): nome-form θ_j(z,q) wrappers over the
  existing `jacobiThetaOneTau…FourTau`, products from the project's triple product,
  identities, Watson's expansion, relations, integrals and generalizations. 70 admissions;
  all of 20.2, the zero set, 20.5.E1–E4, 20.7.E26–E33 and the modular properties of k² are proved.
  `th20_carlsonRF` was a local real R_F placeholder; the Chapter 19 acquisition replaced it
  by `DLMF.EllipticIntegrals.symmetricEllipticRF` the same day.
- **Chapter 21** (37 IDs): Riemann theta on any `Fintype` index with the Siegel condition,
  characteristics, absolute and locally uniform convergence and analyticity (proved),
  quasi-periodicity (all proved), modular transformations, Riemann's identity and the
  addition and four-product formulas (proved). 10 admissions. No upstream Siegel space exists.
- **Chapter 22** (235 numbered IDs and 9 exact tables): all twelve Jacobi functions in a
  lattice form `jacobiPQOfTau` (theta quotients, identities proved, including all of
  Table 22.4.3) and a modulus form `jacobiPQ` using the principal complex K(k), K′(k) on
  `jacobiModulusDomain` (Re k > 0, k ∉ [1,∞)). The modulus form rests on two admitted
  foundations, `jacobiTau_im_pos` and the inversion theorem `jacobi_inversion_k` (22.2.2);
  51 proved results and 67 compiled dependencies inherit them. Real bridges to
  `Real.jacobiSnOfParameter/Cnm/Dnm` are admitted. 215 admissions. Existing real Ch. 22 tags were
  corrected: `Real.hasDerivAt_jacobiSnOfParameter/Cnm/Dnm` are Table 22.13.1 entries, not 22.13.E1–E3.
- **Chapter 23** (150 IDs, four by Mathlib pointers only): DLMF half periods (ω1, ω3)
  bridged to Mathlib's `PeriodPair`; Weierstrass ζ and σ, e_j, η_j, invariants, special
  lattices, relations to theta and Jacobi functions, series, addition theorems, integrals,
  asymptotics; λ, Klein's J, Dedekind η (Mathlib's `ModularForm.eta`), Dedekind sums.
  123 admissions. ℘(z; g₂, g₃) chooses a lattice; uniqueness of that lattice is admitted.

### DLMF errata and source corrections

All of the following were found by the acquisition agents and then checked again by an
independent agent with its own scripts from the DLMF text (16 confirmed, two partly; none refuted).
Corrected forms are acquired; docstrings and ledgers record each correction.

- 20.7.E34 holds only up to sign for general τ with principal roots (fails at
  τ = −2.19+1.29i); acquired squared for all τ and as printed for τ = it.
- 20.9.E2 (K = (π/2)θ₃²) fails with the principal K(k) for some complex τ (58 of 308 samples);
  acquired for τ = it. 20.9.E3 needs a branch condition (fails at real z = 1.6, τ = 0.8i);
  acquired for real 0 < |z| ≤ π/2, τ = it, which is correct but narrower than necessary.
- 20.10.E3 has a removable point at s = 1 (0·ζ(1) in Lean's totalization); stated for s ≠ 1
  with the value ln 2 separately.
- 21.5.E4 fails for general symplectic Γ (z-dependent ratio for g = 2) and contradicts 21.5.E7;
  it needs the theta-group condition. 21.5.E8's principal square root fails for g ≥ 3.
  21.6.E4: c_j, d_j are g-dimensional, not h-dimensional. (Representatives of 𝒦 in ℤ^{g×h}T
  are DLMF's own definition, recorded as a formalization note.) 21.2.E6 needs Ω symmetric and
  21.5.E5 needs A ∈ GL_g(ℤ).
- Table 22.5.1: the derivative of dc at K+iK′ is −k, not k. 22.8.E23: the printed determinant
  is nonzero (≈ −0.03+0.04i); a third column sn (or second column sn·dn) makes it vanish.
  22.9.E23: the last summand should be s_{3,3}d_{3,3}.
- 23.6.E29: the last sign is +. 23.6.E17 fails for some generator pairs with the principal
  K(k). 23.8.E1–E2 need |Im(z/ω1)| < 2 Im(ω3/ω1) (absolute value missing). 23.10.E14: the
  product runs over (j, ℓ) ≠ (0, 0), not ℓ ≠ j. 23.10.E15: π² should be π. 23.11.E2 holds
  for 2ω1 = 1 and needs |Re z| + |Re τ| < 1 rather than −1 < Re(z+τ) < 1. 23.11.E3 needs a
  factor 4. 23.18.E4: J has a pole at q = 0, so it is a modular function, not a modular form
  in DLMF 23.15(i)'s sense.
- Nonvanishing hypotheses are added wherever DLMF divides by a theta or elliptic function.

### Validation

The full build passes (10,463 jobs). The four new umbrellas, the root module and the edited
older files (`Elliptic/Theta`, `ThetaAGM`, `Jacobi`, `JacobiIdentities`, `SpecialValues`, only
attribute and docstring lines) pass strict checks with both implicit-variable options off.
No definition or helper contains `sorry`; no axiom or `native_decide` is introduced. The tag
dump (5,074 entries, 395 upstream pointers, no nonstandard axiom) regenerates all ledgers.

### Next steps

The two Chapter 22 foundations (`jacobiTau_im_pos`, `jacobi_inversion_k`) and Chapter 23's
`e_distinct` and 23.3.E12 unlock the most downstream results. Theta-quotient identities in
the lattice form are routine and plentiful. Chapter 19 (Carlson R_F etc.) would replace the
Chapter 20 placeholder.

## Chapter 19 acquisition, errata corrections and the lean-codes dependency (2026-10-25)

### Chapter 19

Five agents (parts A–E, exclusive files) acquired DLMF Chapter 19 (version 1.2.8) into the
new area `DLMF/EllipticIntegrals` (26 modules, umbrella `DLMF.EllipticIntegrals`, imported by
`DLMF.lean`); ledger DLMF19Acquisition.md. Part A: Legendre's integrals for complex φ and k
along the straight path (`incompleteEllipticF/Ek/Dk/Pik`, complete and complementary integrals,
Bulirsch's cel/el1–el3, Cauchy principal values), §§19.2, 19.4–19.8. Part B: §§19.9–19.14
(inequalities, addition, asymptotics, reduction; 19.9.E10 excluded as numerical). Part C:
Carlson's symmetric integrals `symmetricEllipticRF/RJ/RG/RD/R` and the integrand `carlsonRootProduct`, defined
through or bridged to lean-codes' proved `Carlson.carlsonR`, `carlsonRF`, `carlsonRG`,
`carlsonRC` (the R_G bridge 19.16.E17 is admitted); §§19.16, 19.18–19.22. Part D:
§§19.23–19.26. Part E: §§19.27–19.29. Excluded: 19.3, 19.17 (graphics), 19.30–19.35
(applications), 19.36–19.39 (computation). The real `DLMF.Elliptic` integrals, the complex K of
`DLMF.JacobiElliptic` and the AGM are reused; only tags were added in `Elliptic/AGM.lean`.

Totals: 426 tagged IDs on 528 declarations (66 definitions, 163 proved, 299 depending on
admissions); 281 direct admissions. The Chapter 20 placeholder `th20_carlsonRF` was replaced by
`symmetricEllipticRF`, with two new admitted 20.9.E3 forms. Integration fixed one collision: parts A and
D both declared `hasDerivAt_incompleteEllipticF/Ek`; part D's R_D forms (19.25.E6, E12) are now
`hasDerivAt_incompleteEllipticF_symmetricEllipticRD`, `hasDerivAt_incompleteEllipticE_symmetricEllipticRD`.

### DLMF errata

An independent verifier re-checked the eleven Chapter 19 claims numerically against the printed
pages. Confirmed (missing conditions or wrong formulas): 19.7.E2 (b, d) need Re k > 0;
19.25.E30–E31 need 0 < u ≤ K; 19.25.E32, E34 need x ≥ 0 (E33 is fine); 19.26.E9 needs p > 0;
19.26.E13 needs α, β > 0; 19.27.E8 error term O(√(z/g)); 19.27.E12 replaced by the
Carlson–Gustafson bounds (checked numerically, not against the paper); 19.28.E9 needs
x + y ≤ π/2 (sufficient). Corrected after verification:

- 19.20.E3/E23: the acquisition's description "off by a factor −i for complex arguments" was
  wrong; the formulas hold for Re x, Re y > 0 and fail elsewhere in the 19.16(i) domain. Added
  the admitted complex forms `symmetricEllipticRF_lemniscatic_complex`, `symmetricEllipticRD_lemniscatic_complex`.
- 19.26.E27: the acquired statement (with Re x > 0) was false at x = 1, θ = 2, where the left
  side is a principal value. The hypothesis x² − θ ∈ ℂ \ (−∞, 0] was added
  (`symmetricEllipticRC_duplication_theta`; no failure at 3000 random points).
- §19.25(i): DLMF's range is already the complex strip 0 ≤ Re φ ≤ π/2; the failure is for φ and
  k² both nonreal. The Lean statements are for real φ, as before.

Earlier the same day the errata found in Chapters 4 and 20–23 were corrected in docstrings and
statements ("Corrected from the printed DLMF formula: …"), with two new admitted full-domain
forms (`jacobiTheta_reduction_iq_eta`, 20.7.E34; `completeEllipticK_eq_jacobiThetaThreeNullTau_fundamental`,
20.9.E2), and the false `hasSum_arctanh`, `hasSum_arctanh_large` (4.38.E5/E6) were corrected to
the open domains and proved, with natural-order `tendsto_arctanh_series`,
`tendsto_arctanh_large_series` for the DLMF domains. The project-wide register the errata report (reports/DLMFErrata.tex)
now has 62 genuine DLMF errata, 19 fixed transcription defects and 32 formalization notes.

### lean-codes dependency and `DLMFMathlib`

With the user's approval lean-codes is a Lake path dependency (package renamed `Main` →
`LeanCodes`; its modules build into `../lean-codes/.lake/build-codes`). The former mirrors of
`ToMathlib/Analysis/Integral/Laplace.lean` and `ToMathlib/Analysis/Complex/Carlson.lean` were
deleted and are imported from lean-codes. lean-codes' duplicate of TauCeti's
`DifferentiableOn.analyticOnNhd_of_finiteDimensional` was removed in favour of TauCeti's, so
TauCeti's `CauchyIntegralPolydisc` (and the project's Appell module) can be imported together
with lean-codes. Because Lean resolves a module's build files by its top-level prefix, two
packages cannot both own `ToMathlib`; this project's 50 general modules moved to
`DLMFMathlib/` (root module `DLMFMathlib.lean`; namespaces unchanged), and both lakefiles again
use prefix globs. Scripts (`DumpDLMF.lean`, `dlmf_ledgers.py`) and AGENTS.md follow.

### Validation

The full build passes (11,260 jobs). Strict checks (`-DautoImplicit=false
-DrelaxedAutoImplicit=false`) pass on all Chapter 19 modules, the umbrella, the edited Theta,
Elementary and older files, and `DLMFMathlib.lean`; `lake env lean` now resolves lean-codes'
`ToMathlib` modules. The compiled audit finds 16,253 project theorems, 1,328 depending on
`sorryAx`, no other nonstandard axiom; source admissions are 1,173. The tag dump (5,649
entries, 397 upstream pointers) regenerates all ledgers.

### Next steps

Replace the inline Appell F₁ of 19.5.E4 by `DLMF.Hypergeometric.appellF1` now that the import
clash is gone. Prove the domain extensions of the Carlson bridges (one zero argument, limits on
the cut), on which many §§19.20–19.25 statements rest.

## Proof round 1 for Chapters 19–23 (2026-10-25)

Five agents with disjoint files worked from the committed state (commit 81e21fe): p22
(`DLMF/JacobiElliptic`, `Theta/Relations.lean`), p23 (`DLMF/Weierstrass`), p19s (the
`Symmetric*` files of `DLMF/EllipticIntegrals`), p19l (the Legendre-side files) and p20 (the other
`DLMF/Theta` files and `DLMF/RiemannTheta`). Priorities came from a dependency count: four admissions
blocked most of the others (`jacobiTau_im_pos` 52 dependents, `jacobi_inversion_k` 42,
`HalfPeriods.e_distinct` 10, the R_G bridge 6); everything else was a leaf.

Source admissions in the five areas fell from 703 to 334 (EllipticIntegrals 281 → 187, Theta
74 → 22, RiemannTheta 10 → 10, JacobiElliptic 215 → 62, Weierstrass 123 → 53); project-wide
1,173 → 804.

### Highlights

- **Chapter 22.** Both foundations are proved: Im(iK′/K) > 0 on the modulus domain and the inversion
  22.2.2 (k = θ₂²/θ₃², k′ = θ₄²/θ₃², K = (π/2)θ₃² at τ = iK′/K), with 20.9.4–5. Then the twelve
  addition theorems 22.8.1–18 and 22.8.24–25, Table 22.13.1 and 22.13.1–24, all of 22.9 (cyclic
  identities; p = 3 by polynomial certificates), Tables 22.5.1–22.5.4 with the real bridges
  (moved unchanged from `Basic` to `SpecialValues` to avoid an import cycle; proved by ODE
  uniqueness), Table 22.6.1, 22.6.1 and 22.6.14–21, all of 22.15 and most of 22.16.
- **Chapter 23.** 23.3.12 from Mathlib's ℘′² equation; `e_distinct` and lattice uniqueness from
  the invariants via a Liouville lemma for elliptic functions; 23.10.1–10; σ in theta form and
  Legendre's relation 23.2.14 (moved unchanged with 23.2.17 from `Basic` to `Relations`); most of
  §23.6; the lemniscatic roots and invariants (K(1/√2) = Γ(1/4)²/(4√π)); rectangular lattices;
  η³ = θ₁′/2, Euler's pentagonal series, 23.19.2–4 and 23.17.1–2.
- **Chapter 19.** All of §19.4; 19.5.1–3 and 19.5.10; 19.7.1 for complex k, 19.7.2 and 19.7.4–7 by
  the identity theorem and substitutions; 19.8.6, 19.8.11–12; the R_G bridge 19.16.17; most of the
  19.25 Legendre–Carlson bridges for complex k; 19.21 connection formulas; the lemniscate constants
  19.20.2, 19.20.22; 19.18.12, 14, 16; 19.19.2–3; 19.22.2–3, 9–10; 19.26.11. New fully proved
  infrastructure: complex homogeneity of `symmetricEllipticR` (`p19sR1_symEllIntR_mul`, in
  `SymmetricSeries`) and the modules `P19sR1Bounds`, `P19sR1Connection`, `P19sR1Legendre`.
- **Chapter 20.** 20.7.1–24 and 20.7.34 (all forms), the products 20.5.5–8 and log-derivative
  series 20.5.10–13, Jacobi's derivative formula and 20.4.8–12, 20.10.1–2, and the §20.6 lattice
  sums. Chapter 21 was assessed (Siegel transformations, the Riemann identity) and left for later.

### Statements corrected in this round

Recorded in the errata report (reports/DLMFErrata.tex); each was found by an agent and confirmed numerically by the coordinator
or agent before the change.

- 19.8.6 (project defect): the summand used the real root cₙ, so c₀ = 0 for k² < 0; now
  aₙ² − gₙ².
- 19.22.9–14 (project defect): `agmA`/`agmG` skipped a₁, g₁ (Mathlib's `agmSequences n` holds the
  (n+1)-th means); definitions re-indexed.
- 19.19.3 (DLMF erratum): needs ph zₙ + ph(zⱼ/zₙ) ∈ (−π, π), inherited from 19.16.11; hypothesis
  added, then proved.

One weak statement was found: `DLMF.Theta.jacobiThetaOneTau_div_sin_analytic` said nothing at the
zeros of sin z and was proved trivially. With the user's approval it was restated in
removable-singularity form (one F(z, τ), entire in z and analytic in τ, equal to θ₁(z|τ)/sin z where
sin z ≠ 0; likewise θ₂/cos z) and then proved from the Fourier series 20.2.1 with the Dirichlet
kernel sin((2n+1)z) = sin z · Σ_{|k|≤n} e^{2ikz} and Mathlib's locally uniform tsum lemma.

### Integration

Coordinator changes: the three `P19sR1*` modules added to the `EllipticIntegrals` umbrella; the
`JacobiElliptic` umbrella docstring updated; three duplicated bridge lemmas in `Quadratic.lean`
replaced by p19s's originals. `scripts/dlmf_ledgers.py` had two bugs: lines for bare section IDs
(e.g. `4.14`) were not recognized and were re-inserted on every run, and declarations were appended
to every one of several hand-written lines sharing an ID. Both are fixed, the duplicate lines were
removed, and regeneration is now idempotent.

### Validation

The full build passes (11,290 jobs). Strict checks pass on all 46 changed Lean files; no axiom or
`native_decide`. Compiled audit: 16,980 project theorems, 862 depending on `sorryAx` (was 1,328), no
other nonstandard axiom. Tag dump: 5,651 entries, 397 upstream pointers.

### Next steps

Cauchy principal-value infrastructure (blocks 19.2.20–22, 19.6.2–6, 19.6.15, 19.7.3, 19.7.8–10,
19.25.4/16/19/22 and the p.v. parts of 19.20–19.21); R_J quadratic and Landen transformations
(19.22.4, 7, 12, 14); 19.28.5 by the route in p19s's notes; Chapter 22 Fourier, partial-fraction and
Maclaurin series and §22.17; Chapter 23 series 23.9.3–7, 23.6.27–29 (Landen-type) and
uniformization; Chapter 21 (Siegel modular transformations, Riemann's identity).

## Chapters 24–27 acquisition (2026-10-25)

Seven agents with disjoint files acquired DLMF Chapters 24–27 (analytical results only, as
for Chapters 19–23; rules in the coordinator's RULES-ACQ2427 notes): ACQ24A (§§24.1–24.10)
and ACQ24B (§§24.11–24.16) in `DLMF/BernoulliEuler`, ACQ25A (§§25.1–25.10, Riemann zeta) and
ACQ25B (§§25.11–25.15) in `DLMF/Zeta`, ACQ26A (§§26.1–26.8) and ACQ26B (§§26.9–26.18) in
`DLMF/Combinatorics`, and ACQ27 (§§27.1–27.14) in `DLMF/NumberTheory`. Applications
(24.17–18, 25.16–17, 26.19–20, 27.15–17), graphics, computation, tables, approximations and
software sections are excluded; the ledgers list the pure mathematics found in the excluded
Applications sections (Euler–Maclaurin and Boole summation, Euler sums, the Chinese remainder
theorem, Euler–Fermat). Open conjectures (RH, GRH, Goldbach, Hardy–Littlewood's G(k), Lehmer's
τ(n) ≠ 0) are named as `Prop`s or recorded as "conjecture: not acquired"; results conditional on
RH appear only as implications.

Reuse: Mathlib's `bernoulli`, `Polynomial.bernoulli`, `riemannZeta`, `completedRiemannZeta`,
`hardyZ` (proved equal to DLMF's Z), `hurwitzZeta`, `expZeta` (DLMF's F(x, s)),
`DirichletCharacter.LFunction`, `gaussSum`, `catalan`, `Nat.bell`, `Nat.stirlingFirst/Second`
(DLMF's signed s(n, k) is a new ℤ-valued `signedStirlingFirst`), `Nat.largeSchroder`,
`Nat.Partition`, `Equiv.Perm`, `ArithmeticFunction`, Chebyshev ψ/θ, `legendreSym`, `jacobiSym`,
`ModularForm.eta`; the project's `eulerNumber`, `Polynomial.euler`, `polylogSeries`, Dilog,
`dirichletEta`, `catalanConstant`, `partitionFunction`, `qPochhammerInf`, `qBinom`,
`DLMF.Confluent.hurwitzZetaComplex`, `dedekindSum` and `logIntegralLi`. New definitions include
complex Bₙ(x), Eₙ(x) wrappers, periodic B̃ₙ, Nörlund polynomials, Bernoulli numbers of the second
kind, degenerate and character Bernoulli numbers, Genocchi, tangent and Lucas numbers, Stieltjes
constants, Riemann ξ, Riemann–Siegel θ and Z, N(T), general-order Li_s(z) and Lerch's Φ (their
continuations to ℂ \ [1, ∞) chosen from admitted existence theorems — flagged in the ledger),
Delannoy, Motzkin and Narayana numbers, lattice paths, restricted partition counts, plane
partitions, permutation statistics, rook and hit numbers, the twelvefold-way counts, Jordan's
function, complex σ_α, Waring's g(k) and G(k), r_k(n), Ramanujan's τ and DLMF's Δ = (2π)¹²η²⁴.
The existing Ramanujan congruences in `DLMF/Partitions.lean` are DLMF 27.14(v) and now carry that
tag, so they are no longer AAR-only.

Counts (compiled tag dump): Chapter 24: 192 IDs, 238 tagged declarations (28 definitions, 98
proved, 112 admitted or depending on admissions), 37 upstream pointers; Chapter 25: 171 IDs, 212
declarations (22, 45, 145), 43 pointers; Chapter 26: 220 IDs, 295 declarations (49, 84, 162), 82
pointers; Chapter 27: 149 IDs, 212 declarations (33, 83, 105), 49 pointers. New source
admissions: BernoulliEuler 111, Zeta 124, Combinatorics 157, NumberTheory 97 (489 in all).

### DLMF errata and source corrections

The acquisition agents reported 29 suspected errata or missing conditions, each with numerical or
brute-force evidence; an independent verifier re-derived every one from the DLMF page text. 25
were confirmed (some in part) and entered in the errata report (reports/DLMFErrata.tex) (a), Chapters 24–27: among them
24.4.24 (false for every n; corrected by partial fractions), 25.11.23 (denominator), 25.12.13
(branch error introduced by DLMF's V1.2.3 modification), 25.14.7 (no conditions printed),
26.8.31 (insufficient hypothesis; counterexample sin πz proved), 26.9.7, 26.10.9, 26.10.18,
26.12.24, 26.18.4, the inequality claim in §26.10(iv), the transpose-complement definition in
26.12, 27.12.3 (Legendre's formula computes π(x) − π(√x)) and the multiplicativity claim in the
first sentence of §27.3 (false for φ_k, k ≥ 1). The verifier did not confirm 24.14.10 (DLMF
already requires positive indices), 26.8.5 and 26.8.27/33 (k ≤ n is a Lean artifact; listed under
(c)); it found 25.14.7 valid on a wider domain (0 < Re a ≤ 1) than the acquired statement uses.

### Integration

Coordinator: umbrellas `DLMF/BernoulliEuler.lean`, `Zeta.lean`, `Combinatorics.lean`,
`NumberTheory.lean`, imported from `DLMF.lean`. Ledgers DLMF24–DLMF27Acquisition.md regenerated
from the dump (idempotent; older ledgers unchanged). Also on 2026-10-25: four new
`dlmf_upstream` pointers in `DLMF/OrthogonalPolynomials/MathlibCoverage.lean` (18.1.E3
`C_comp_two_mul_X`, `S_comp_two_mul_X`; 18.9.E9 `U_eq_two_mul_T_add_U`; 18.9.E22
`add_one_mul_T_eq_poly_in_U`), from the preparation of a Mathlib PR adding docstrings and
`@[dlmf]` tags to `Mathlib/RingTheory/Polynomial/Chebyshev.lean` (draft `Chebyshev-PR.lean` at the
project root, not part of the library).

### Validation

The full build passes (11,710 jobs). Each agent ran the strict
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` check on its files (only
`sorry` warnings) and `#print axioms` on its proved theorems. Compiled audit: 17,974 project
theorems, 1,385 depending on `sorryAx`, no other nonstandard axiom. Tag dump: 6,796 entries, 582
upstream pointers. Explicit source admissions project-wide: 1,293.

### Next steps

Cheap admissions flagged by the agents (26.8.6 by induction, 26.8.37, 26.6.1, the §26.3(i) path
counts, 26.7.3–4 from 26.7.2, the 24.16.10 generating function from
`hasSum_bernoulliPolyB_mul_pow_div`, p(5) = 7 once a computable partition count is bridged); the
continuation existence theorems for Li_s and Φ; Hurwitz-zeta and L-function identities through
Mathlib's functional equations; the prime number theorem (27.12, 25.16 ψ), which Mathlib lacks
(TauCeti's prime ideal theorem needs a bridge from K = ℚ); Chapter 24 asymptotics and zeros.

## Proof round 1 for Chapters 24–27 (2026-10-25)

Seven agents with disjoint files worked from the uncommitted acquisition tree: p24a and p24b
(`DLMF/BernoulliEuler` parts A and B), p25a and p25b (`DLMF/Zeta`), p26a and p26b
(`DLMF/Combinatorics`) and p27 (`DLMF/NumberTheory`, `DLMF/Partitions.lean`). Direct source
admissions in the four areas fell from 489 to 311: BernoulliEuler 111 → 64, Zeta 124 → 87,
Combinatorics 157 → 95, NumberTheory 97 → 65 (the three Ramanujan congruences in
`DLMF/Partitions.lean` remain). Project-wide 1,293 → 1,115.

### Highlights

- **Chapter 24.** 24.2.7; 24.4.15–17; all of §24.5 (24.5.6–10 by exponential generating
  functions); 24.6.7–12 (explicit formulas by forward differences); 24.7.1, 24.7.2, 24.7.6 (Mellin
  forms; ∫ sech); 24.8.4–5; 24.9.1, 24.9.10; 24.10.1 from Mathlib's von Staudt–Clausen; 24.13.6, 24.13.11;
  24.14.1–10 (the triple and quadruple convolutions by generating-function certificates);
  24.15.6, 8, 11, 12; 24.16.1, 24.16.2, 24.16.10; several §24.12 zero statements.
- **Chapter 25.** 25.2.8–10 (Euler–Maclaurin form of ζ by integration by parts against B̃ₚ and the
  identity theorem); 25.4.5 and with it 25.6.13–14; 25.6.15–19; 25.5.1–4, 25.5.8–9. A new fully proved
  module `DLMF/Zeta/LerchContinuation.lean` continues the Lerch series Σ zⁿ/(a+n)^s to
  ℂ \ [1, ∞) with uniqueness and an integral representation, so `polylog` and `lerchPhi` no longer
  rest on admitted existence theorems; then 25.12.2–6, 25.12.11, 25.12.16, 25.14.2, 25.14.3 (third
  part), 25.14.5, 25.11.1, 11–14, 16, 22, 24, 25, and the trivial-zero description of §25.15(ii).
- **Chapter 26.** `card_perm_numCycles` (permutations by number of cycles, via a cycle-maximum
  bijection) and hence the combinatorial meaning of s(n, k); 26.8.3, 5, 6, 11–13, 31, 37, 41, 42;
  26.7.3–5, 26.7.8; 26.5.2 and the Catalan path count; 26.6.1 and Delannoy path counts; 26.4.2,
  26.4.7; all twelve entries of the twelvefold way (Table 26.17.1); 26.18.2, 26.18.4; 26.11.3, 4, 6;
  26.16.1; 26.15.2, 4, 5, 7; 26.14.9, 14; 26.13.4; most of §26.9 (26.9.3, 5–8). New Mathlib-only file
  `DLMFMathlib/Combinatorics/Surjections.lean` (surjection counts, quotients of maps).
- **Chapter 27.** All of `DirichletSeries` (27.4), `Inversion` (27.5) and `DivisorSums` (27.6–27.7,
  Lambert series); multiplicativity of d_k and Jordan's J_k; character orthogonality, primitivity,
  finite Fourier expansion, Ramanujan sums 27.10.5, Gauss sums; Korselt's criterion. The
  asymptotic (27.11–27.12, PNT-type), additive (27.13) and partition (27.14) files are untouched.

### Statements corrected in this round

Both were found by agents with a proved counterexample; recorded in the errata report (reports/DLMFErrata.tex) (a).

- 25.15(ii) `LFunction_one_sub_conj_eq_zero`: DLMF's "zeros in 0 ≤ ℜs ≤ 1, symmetric about the
  critical line" fails at the trivial zero s = 0 of an even character; hypothesis ρ ≠ 0 added.
- 26.6.12 `catalan_eq_sum_narayana`: false at n = 0 (DLMF prints no condition); restated for n ≥ 1
  and proved.

### Integration

Coordinator: `DLMF.Zeta.LerchContinuation` added to the Zeta umbrella and
`DLMFMathlib.Combinatorics.Surjections` to `DLMFMathlib.lean`; ledger status paragraphs and
regenerated per-line statuses (idempotent); CREDITS entry. New cross-area imports: `DLMF.Zeta.IntegerArguments`
imports `DLMF.BernoulliEuler.IntegralsSums`; `DLMF.BernoulliEuler.RelatedNumbers` imports
`DLMF.Combinatorics.Stirling`.

### Validation

The full build passes (11,724 jobs). Every agent ran the strict check on its changed files (only
`sorry` warnings) and `#print axioms` on samples. Compiled audit: 18,412 project theorems, 1,183
depending on `sorryAx` (was 1,385), no other nonstandard axiom.

### Next steps

Chapter 24: 24.4.11, 24.4.24 (roots-of-unity filter), 24.6.1–6, 24.7.3–5, 24.9.2–8 (Stirling bounds),
24.10.2–9, 24.14.11–12 (Hankel determinants), 24.16.6, 24.16.8 (algebraic). Chapter 25: 25.6.20 (from
24.14.1 at x = 1/2), 25.8.1 (Fubini), a local Euler–Maclaurin for `hurwitzZetaComplex` (unblocks most
remaining Hurwitz items), Clausen 25.12.9, ζ(0, x) = 1/2 − x for Mathlib's `hurwitzZeta`. Chapter 26:
Finpartition counts (26.4.8, 26.7.1-type), the Eulerian insertion recurrence 26.14.8 and its
dependents, MacMahon's maj bijection, PartitionIdentities (finite approximation plus Tannery for
products), plane partitions. Chapter 27: 27.11 elementary partial sums, the four-squares Waring
value, the pentagonal/σ partition recurrences and a computable bridge for p(5) = 7; PNT remains
out of reach without upstream support.

## Proof round 2 for Chapters 24–27 (2026-10-25)

Seven agents with the file split of round 1 (p24a, p24b, p25a, p25b, p26a, p26b, p27) worked on
the uncommitted round-1 tree. Direct source admissions in the four areas fell from 311 to 208:
BernoulliEuler 64 → 35, Zeta 87 → 62, Combinatorics 95 → 62, NumberTheory 65 → 49 (the three
Ramanujan congruences in `DLMF/Partitions.lean` remain). Project-wide 1,115 → 1,012.

### Highlights

- **Chapter 24.** 24.4.11; 24.6.1, 24.6.4–5; 24.7.3–5; 24.8.2–3; 24.9.2–3, 24.9.5–8 (bounds via
  Stirling's formula); 24.10.5; all of §24.11 (uniform limits 24.11.5–6 with explicit error bounds),
  and from them the zero limits 24.12.4, 24.12.5, 24.12.8 and the corrected 24.12.11 by a general
  zero-counting theorem (`r24b_tendsto_zerosGE`: Rolle plus the mean value theorem under uniform
  convergence of the polynomials and their derivatives); 24.15.7; 24.16.4–7 (logarithmic series,
  Bernoulli numbers of the second kind, the Nörlund recurrence, degenerate Bernoulli numbers).
  `DLMF/BernoulliEuler/Asymptotics.lean` is now free of admissions.
- **Chapter 25.** 25.2.3 (alternating series, so `riemannZeta_eq_alternating` is fully proved),
  25.2.5 (Stieltjes sequence); 25.5.5–6, 25.5.17–19 (digamma/polygamma integrals); 25.6.6–8 (25.6.8
  from the project's central-binomial series), 25.6.20; 25.8.1, 25.8.9. A new fully proved module
  `DLMF/Zeta/HurwitzContinuation.lean` continues `hurwitzZetaComplex` by a one-interval
  Euler–Maclaurin argument (holomorphy in s and in a, residue at s = 1) and proves the bridge
  `r25b_hurwitzZetaComplex_mathlib` to Mathlib's `hurwitzZeta`; with it 25.11.5–7, 25.11.15, 25.11.17, 25.11.41. Dirichlet L: L(χ̄, s̄) = conj L(χ, s) by the
  identity theorem, giving the corrected 25.15(ii) symmetry and `LFunction_zero_of_ne_one`.
- **Chapter 26.** The Eulerian insertion recurrence 26.14.8 (from `Perm.decomposeFin'`) and with it
  Worpitzky 26.14.5, 26.14.6–7, 26.14.11–12, 26.14.15–16; 26.14.3 (inversions and major index); the
  excedance characterizations of §26.14(i); §26.13 (inversion number = minimal number of adjacent
  transpositions); §26.9(i) boxed partitions as lattice paths, 26.9.9. Finpartition counts by S(n, k)
  and Bell numbers, 26.4.8, 26.8.19, 26.8.23; partition identities 26.10.2 (first equality), 26.10.3,
  26.10.5–7, 26.10.9, 26.10.11. New Mathlib-only file `DLMFMathlib/Combinatorics/Finpartition.lean`.
- **Chapter 27.** p(5) = 7, 27.14.3, the pentagonal and σ recursions 27.14.6–7, the τ generating
  series 27.14.18; character Fourier expansions and Gauss sums of primitive characters; Legendre's
  sieve for π(x); the elementary partial sums 27.11.4, 27.11.6–7; g(2) = 4, 27.13.5 and Mordell's
  formula for theta powers. New Mathlib-only file `DLMFMathlib/RingTheory/R27PowerSeriesEval.lean`
  (absolutely convergent evaluation of ℤ⟦X⟧ at a complex point).

### Statements corrected in this round

Both corrections rest on proved counterexamples; recorded in the errata report (reports/DLMFErrata.tex).

- 24.12.11 `tendsto_eulerRealZero_odd` (DLMF erratum, (a)): DLMF prints y_{2m}^{(n)} → m − 1/2 for
  odd n; the zeros tend to 1/2, 3/2, 5/2, …, so y_{2m} → 2m − 1/2 and the printed form fails for every
  m ≥ 1. Restated as y_m^{(n)} → m − 1/2 and proved; the counterexample
  `r24b_tendsto_eulerRealZero_odd_counterexample` is proved. Numerical evidence was recomputed
  independently by the coordinator (n = 21, 41, 61).
- 25.11.10 `hasSum_hurwitzZetaComplex_taylor` (formalization note, (c)): at s = 0, −1, −2, … the
  term with n + s = 1 is DLMF's limit, while Lean's `pochhammer s n · ζ(1)` is 0; hypothesis
  s ≠ 0, −1, −2, … added (counterexample at s = 0, a = 1/2 proved). Still admitted.

### Integration

Coordinator: `DLMF.Zeta.HurwitzContinuation` added to the Zeta umbrella;
`DLMFMathlib.Combinatorics.Finpartition` and `DLMFMathlib.RingTheory.R27PowerSeriesEval` added
to `DLMFMathlib.lean`; the two statement corrections; ledger status paragraphs and regenerated
per-line statuses (idempotent); CREDITS entry. New cross-area imports: `DLMF.Combinatorics.Permutations`
imports `DLMF.BernoulliEuler.Explicit`; `DLMF.Zeta.IntegerArguments` imports `DLMF.Polylog.Dilog` and
`DLMF.Hypergeometric.Clausen`; `DLMF.Zeta.IntegralReps` imports `DLMF.Gamma.IntegralRepresentations`;
`DLMF.Combinatorics.PartitionIdentities` imports `DLMF.QSeries.QExponential`. Several lines in the
Chapter 24–27 files exceed 100 characters (from the acquisition and both rounds); they were wrapped
in proof round 3.

### Validation

The full build passes (11,746 jobs). Every agent ran the strict check on its changed files (only
`sorry` warnings) and `#print axioms` on samples. Compiled audit: 18,805 project theorems, 1,076
depending on `sorryAx` (was 1,183), no other nonstandard axiom.

### Next steps

Chapter 24: 24.12.2–3, 24.12.6, 24.12.9–10 (quantitative zero estimates; 24.12.2 checks out
numerically), 24.14.11–12 (Hankel determinants), 24.16.8–9, separability (§24.12(iv)). Chapter 25:
use `r25b_hurwitzZetaComplex_mathlib` to close the admitted `DLMF.Confluent.hurwitzZetaComplex_mathlib`
(`DLMF/IncompleteGamma/ZerosIntegrals.lean`, after moving the lemma upstream); 25.11.19–20, 25.11.27–28
and 25.11.38 (parametric holomorphy, binomial series); Periodic 25.13.1; Clausen 25.12.9; 25.2.4 and
25.6.12 (Laurent coefficients). Chapter 26: Motzkin/Catalan 26.6.13–14, lattice-path generating
functions, 26.10.4/10 (staircase bijection), Rogers–Ramanujan and Schur, plane partitions (23
admissions untouched). Chapter 27: 27.11.2 (hyperbola method), 27.11.3, 27.11.5, Mertens 27.11.8–11,
σ multiplicativity 27.3.7, the Waring statements once `waring_hilbert` is available; PNT-equivalent
results remain out of reach.

## Proof round 3 for Chapters 24–27 (2026-10-26)

Seven agents with the file split of rounds 1–2 (every file of the four areas assigned to one agent)
first wrapped every line over 100 characters in their files (about 170 lines, layout only; no line
in the four areas now exceeds 100 characters), then worked through the round-2 Next steps. Direct
source admissions in the four areas fell from 208 to 150: BernoulliEuler 35 → 25, Zeta 62 → 46,
Combinatorics 62 → 37, NumberTheory 49 → 42 (the three Ramanujan congruences in
`DLMF/Partitions.lean` remain). One Chapter 8 admission was also closed. Project-wide 1,012 → 953.
No statement was changed and no statement was found false.

### Highlights

- **Chapter 24.** The corrected roots-of-unity multiplication formula 24.4.24 (a periodic
  polynomial is constant), so `Properties.lean` is free of admissions; 24.6.2, 24.6.6; the
  quantitative zero bounds 24.12.2, 24.12.3, 24.12.9, 24.12.10 (Fourier series with explicit tail
  bounds; y₂ = (1+√5)/2 is a double zero for n = 5); 24.16.9 in both forms (a holomorphic logarithm
  of t/(eᵗ − 1) on the disk, then identification with the principal power); 24.16.8 (expansion in
  log(1+λt)/λ with the Stirling generating function 26.8.8, coefficient uniqueness, and a polynomial
  identity in λ). `Generalizations.lean` is free of admissions.
- **Chapter 25.** 25.2.4, the Laurent series with Stieltjes constants (the regular part of ζ is
  entire; its Taylor coefficients by Tannery's theorem from 25.2.7); 25.5.13 (theta split of Mathlib's
  completed zeta); 25.8.2–4 and 25.8.8 (25.8.2–3 continued from Re s > 1 by the identity theorem);
  25.11.8, 25.11.9, Lerch's formula 25.11.18, 25.11.19, 25.11.27, 25.11.31, 25.11.38, 25.11.39;
  Periodic 25.13.1 (Dirichlet test, new Mathlib-only module `DLMF/Zeta/DirichletTest.lean`);
  Clausen 25.12.9. The definition `DLMF.Confluent.hurwitzZetaComplex` moved from
  `DLMF/IncompleteGamma/ZerosIntegrals.lean` into the new `DLMF/Zeta/HurwitzEulerMaclaurin.lean` (same
  name, namespace and body), which lets `ZerosIntegrals` close its admitted bridge
  `hurwitzZetaComplex_mathlib` from the round-2 continuation results.
- **Chapter 26.** Lattice paths 26.6.2, 26.6.4–7, 26.6.9, 26.6.13–14 (Motzkin/Catalan, Delannoy
  and Schröder generating functions; new Mathlib-only modules `S26aQuadraticSeries` and
  `S26aSeriesTransform`); Touchard 26.5.5; the Stirling generating functions 26.8.8–9; 26.10.4 and
  26.10.10 (staircase bijection, new `DLMF/Combinatorics/Staircase.lean`) and the
  Rogers–Ramanujan partition identities 26.10.13–14 (from the project's proved analytic identities
  in `DLMF/Bailey.lean`); MacMahon's box formula 26.12.4 and 26.12.21 (bounded semistandard
  tableaux and TauCeti's Jacobi bialternant), the generating function 26.12.20 and recurrence
  26.12.25; §26.13 minimal transposition factorizations (TauCeti); rook numbers 26.15.9–11, 26.15.13.
- **Chapter 27.** The hyperbola method 27.11.2, 27.11.3, 27.11.5; Mertens 27.11.8 and 27.11.10
  (Legendre's formula for ln N! and Mathlib's Chebyshev bound); σ multiplicativity 27.3.7;
  primitivity from separability (§27.10).

### Integration

Coordinator: `DLMF.Zeta.HurwitzEulerMaclaurin` and `DLMF.Zeta.DirichletTest` added to the Zeta umbrella,
`DLMF.Combinatorics.Staircase` to the Combinatorics umbrella, and
`DLMFMathlib.Combinatorics.QuadraticSeries` and `S26aSeriesTransform` to `DLMFMathlib.lean`.
The agent's verbatim copy of the `hurwitzZetaComplex` body was replaced by moving the one definition;
a duplicated proof of 24.6.9 in `Explicit.lean` was removed by moving `bernoulli_eq_explicit₉`
before its use in 24.6.2 (statement and tag unchanged). New imports across areas:
`DLMF.IncompleteGamma.ZerosIntegrals` imports `DLMF.Zeta.HurwitzEulerMaclaurin`;
`DLMF.BernoulliEuler.Generalizations` imports `DLMF.Combinatorics.Stirling`;
`DLMF.Combinatorics.PartitionIdentities` imports `DLMF.Bailey`; PlanePartitions and Permutations import
TauCeti modules (CREDITS entry). Ledger status paragraphs and regenerated per-line statuses
(idempotent).

### Validation

The full build passes (11,816 jobs). Every agent ran the strict check on its changed files (only
`sorry` warnings) and `#print axioms` on samples. Compiled audit: 19,228 project theorems, 1,016
depending on `sorryAx` (was 1,076), no other nonstandard axiom.

### Next steps

TauCeti proves the prime ideal theorem (hence PNT over ℚ), PNT in progressions (Chebotarev) and Hecke
multiplicativity of the discriminant's coefficients; with bridges these would settle 27.2.3–4,
27.12.1, primes in progressions and τ multiplicativity 27.14.19, at the cost of roughly 160–300
TauCeti modules in the build (decision pending). Otherwise: 25.6.12 (ζ''(0), now unblocked by
25.2.4), 25.11.10 (holomorphy of the double series), 25.11.20, 25.11.28, 25.11.42; Narayana 26.6.8 and
the path counts of §26.6(i); plane-partition symmetry classes 26.12.5–17; q-multinomial counts
26.16.2–3; 27.11.9 and 27.11.11 (elementary L(1, χ) estimates); Jacobi's unitCube identity as a formal series
(toward the Ramanujan congruences); real characters as Jacobi symbols. The 24.10 congruences need a
p-integrality toolkit (Adams' theorem) that Mathlib lacks.

## Chapters 28–31 acquisition (2026-10-26)

Six agents with disjoint files acquired DLMF Chapters 28–31 (analytical results only; rules as for
Chapters 24–27): ACQ28A (§§28.1–28.11, Mathieu functions of integer order), ACQ28B (§§28.12–28.19,
noninteger order, and §§28.29–28.31, Hill's equation, Whittaker–Hill and Ince) and ACQ28C
(§§28.20–28.28, modified Mathieu functions) in `DLMF/Mathieu`; ACQ29 (§§29.1–29.17) in `DLMF/Lame`;
ACQ30 (§§30.1–30.12) in `DLMF/Spheroidal`; ACQ31 (§§31.1–31.15) in `DLMF/Heun`. Excluded:
graphics (28.3, 28.13, 28.21, 29.4, 29.13, 30.7), Applications (28.32–28.33, 29.18–29.19,
30.13–30.15, 31.16–31.17; the ledgers list their pure mathematics, such as separation of variables
and Slepian's integral equation 30.15.3) and computation, tables and software sections. Mathlib and
TauCeti have none of these functions, so there are no upstream pointers.

Design. These functions are solutions of linear ODEs, often normalized eigenfunctions, and every
definition is genuine. Explicit constructions are used where they exist: Heun's local solution Hl
(a power series with its three-term recurrence), the Lamé polynomials (from the Chebyshev series of
§29.15 and finite tridiagonal eigenproblems), the radial Mathieu functions (Bessel cross-product
series 28.24.1), the spheroidal coefficients a^m_{n,k} and the Ince polynomials. Elsewhere the
functions are chosen from flagged existence theorems, admitted where not proved, as for the earlier
Lerch and polylog continuations: the Mathieu fundamental solutions w_I, w_II (uniqueness from
initial data proved, so the choice is immaterial), a_n(q) and b_n(q) for real q (ordered elements of
the periodic spectrum), λ_ν(q) and me_ν (endpoint of a continuous continuation along [0, q]), Hill's
global existence, the Lamé eigenvalues and Ec/Es (regular Sturm–Liouville theory), λ^m_n(γ²) and
𝖯s, 𝖰s, 𝑄s, and the Heun function and Stieltjes polynomials. The ledgers flag each choice.
Domain choices: §§28.12(ii)–(iii) and 28.14 for ν ∉ ℤ; Mathieu eigenvalues for real q; spheroidal
radial asymptotics for real γ > 0.

Counts (compiled tag dump; declarations "admitted" include those depending on admissions):
Chapter 28: 369 IDs on 497 declarations (83 definitions, 52 proved, 362 admitted); Chapter 29: 212
IDs on 198 declarations (32, 21, 145); Chapter 30: 76 IDs on 135 declarations (39, 20, 76);
Chapter 31: 121 IDs on 139 declarations (42, 24, 73). New source admissions: Mathieu 314, Lamé 128,
Spheroidal 56, Heun 72 (570 in all). Among the proved results: the equivalence of the N = 3
Fuchsian equation with Heun's equation and Fuchs's exponent relations (31.14), van Vleck's zeros
and the accessory relation of §31.15, the eight finite Fourier series of the Lamé polynomials
(29.15), the Whittaker–Hill to Ince reduction, symmetry relations of λ_ν and me_ν, and the
Mathieu reduction of the spheroidal equation.

### DLMF errata

The agents reported 13 suspected errata or notes, each with numerical evidence; an independent
verifier re-derived every one from the DLMF 1.2.8 page text with its own numerics, and checked the
DLMF errata page (none listed). Confirmed and entered in the errata report (reports/DLMFErrata.tex) (a): 28.5.6 (sign),
28.23.2–5 ("for all z when j = 1" only for integer ν), 28.28.11 (e^{iνπ/2}), 28.28.16 (overall sign,
and — found by the verifier — the lower sign belongs to −π ≤ y ≤ 0, not π ≤ y ≤ 2π; the acquired
statement was corrected accordingly), §28.31(iii) (powers swapped), 30.11.6 (e^{|ℑ(γz)|}), 31.10.8,
31.10.17, 31.10.22–23 (Fuchs's relation violated) and 31.10 Example 2 (accessory parameter not
updated after DLMF's own 31.3.10 erratum). Notes in (c): 28.6.16 at n = 0, 28.5.5 at n = 0, and the
29.8 Ferrers/Legendre notation. Not confirmed: 28.6.12–13, where the agent had misread DLMF's digit
grouping; the statements agree with DLMF and the correction notes were removed.

### Integration

Coordinator: umbrellas `DLMF/Mathieu.lean`, `Lame.lean`, `Spheroidal.lean`, `Heun.lean`, imported
from `DLMF.lean`. `DLMF.Legendre.ferrersP` was moved unchanged from the theorem file
`DLMF/Legendre/Ferrers.lean` to the definitions file `DLMF/Legendre/Basic.lean`, so that
`DLMF/Spheroidal/FerrersDefs.lean` imports only definitions files. The import survey against
`scripts/import_baseline.json` reports nothing new: no new two-way area pairs and no new
definitions-file imports of other areas' theorem files; the four new areas lie in no import cycle.
Theorem files import some theorem files of other areas (`DLMF.Hypergeometric.Riemann`,
`DLMF.Legendre.Ferrers`, `DLMF.Legendre.Associated`, `DLMF.JacobiElliptic.SpecialValues`,
`DLMF.Bessel.Modified`, `DLMF.Bessel.SecondKind`, `DLMF.Elementary.Trigonometric`), which the rule
allows. Ledgers DLMF28–DLMF31Acquisition.md regenerated from the dump (idempotent).

### Validation

The full build passes (12,274 jobs). Every agent ran the strict check on its files (only `sorry`
warnings) and `#print axioms` on samples. Compiled audit: 20,289 project theorems, 1,704 depending on
`sorryAx`, no other nonstandard axiom. Tag dump: 7,998 entries, 582 upstream pointers. Explicit
source admissions project-wide: 1,520 (950 before; the bridge round had proved three τ admissions).

### Next steps

Cheap targets: the existence theorems for linear ODEs with entire coefficients (Mathieu w_I, w_II,
Hill), from which many Mathieu statements follow; Heun's Hl convergence on |z| < min(1, |a|) from the
recurrence; the Lamé polynomial links to Ec/Es; the spheroidal parity and Wronskian relations from
the existence theorem; the Ince polynomial existence. Harder: Sturm–Liouville ordering and zero
counts for the eigenvalue characterizations (DLMFMathlib's Sturm modules), the small-q expansions,
and the Bessel-series expansions of the modified Mathieu functions.

## Ramanujan's τ and the prime number theorem (2026-10-26)

TauCeti was re-pinned from `5cdecf40` to `a049b4264` (Mathlib unchanged at `911003dd`), jointly
in lean-DLMF, lean-codes, lean-CA, lean-LCS and lean-SCV, because they share one TauCeti checkout
in `.lake/packages` (user decision). At the old pin TauCeti's field-theory modules failed against
our Mathlib (deprecations under `warningAsError`); `a049b4264` was tested against a Mathlib only
five commits ahead of ours, and a search showed it uses none of the names those commits add. The
local `ContinuousMap.coe_coe` patch (`TauCeti-4.36.patch`) is no longer needed. All five
projects build at the new pin.

Two agents then proved, without statement changes:
- q27b (Partitions.lean, new `DLMF/NumberTheory/HeckeOperators.lean`): multiplicativity of τ
  (§27.14(vi)), the Hecke relation 27.14.19, and τ(n) ≡ σ₁₁(n) (mod 691) (27.14.20) from
  E₁₂ − E₆² = cΔ (Mathlib's dimension formula) and TauCeti's discriminant eigenform.
- q27a (new `DLMFMathlib/NumberTheory/PrimeNumberTheorem.lean`, Mathlib and TauCeti only):
  the bridge from TauCeti's prime ideal theorem for ℚ (height-one primes of 𝓞 ℚ counted by norm)
  to `Nat.primeCounting`, giving π(x) ~ x/log x (27.2.3), p_n ~ n log n (27.2.4, by inversion),
  27.12.1, θ(x) ~ x and ψ(x) ~ x, and from TauCeti's natural-density Chebotarev theorem the prime
  number theorem in arithmetic progressions (`primeCounting_ap_isEquivalent`, §27.11). Every
  NumberTheory file now imports TauCeti's PNT modules through `Functions.lean`.

Not reachable from these results: 27.11.13–15 (M(x) = o(x) needs a Landau-type argument),
27.11.9 and 27.11.11 (O(1) error terms), 27.12.4–8 (error terms; TauCeti has no zero-free
region) and Rosser's inequality 27.12.2. Admissions in DLMF/NumberTheory: 42 → 36. CREDITS lists
the TauCeti and Mathlib declarations used.

Validation: full build 13,416 jobs (the TauCeti PNT and Chebotarev closure adds about 1,140);
audit 20,301 theorems, 1,700 depending on `sorryAx`, no other nonstandard axiom; tag dump 7,998
entries; import survey: nothing new; ledger 27 regenerated. Project source admissions: 1,517.

## Proof round 1 for Chapters 28–31 (2026-10-26)

Eight agents with disjoint files (rules in the coordinator's RULES-P1-2831 notes): P1ODE (general
linear ODE theory, Mathieu `Basic`, Hill `Defs`/`Floquet`), P1M28A1 (§§28.2, 28.5, 28.7, 28.9),
P1M28A2 (§§28.4, 28.6, 28.8, 28.10, 28.11), P1M28B (noninteger order, Hill eigenfunctions, Ince),
P1M28C (modified Mathieu functions), P1L29, P1S30 and P1H31. Source admissions: Mathieu 314 → 203,
Lamé 128 → 104, Spheroidal 56 → 41, Heun 72 → 43 (570 → 391).

New general files (DLMFMathlib, Mathlib-only imports):
- `Analysis/ODE/P1oEntireLinear`: w'' = p w' + q w with entire p, q has an entire solution for any
  data at any point (majorant series and the identity theorem).
- `Analysis/ODE/P1oLinearGlobal`: global solutions on ℝ of linear systems with continuous
  coefficients.
- `Analysis/ODE/P1oParamHolomorphic`: solutions depend holomorphically on a linear parameter.
- `Analysis/Fourier/EntirePeriodic`: an entire 2π-periodic function is the sum of its Fourier
  series on ℂ; cosine/sine series and Parseval.

Highlights: `exists_isMathieuSolution` (so w_I, w_II and everything built on them are now free of
admissions), `hill_exists_solution` and all of §28.29(ii) (discriminant criterion 28.29.7–9,
28.29.11–14); the Fourier series, recurrences and normalizations 28.4.1–20 and the integral
equations 28.10.1–8 (one kernel lemma); Floquet criteria 28.2.14–16, −q relations 28.2.26–28,
q = 0 values, normalization and orthogonality 28.2.29–32, Table 28.2.1, all of 28.5.3–7 (including
the corrected 28.5.6); absolute convergence of the me_ν series 28.14.1, 28.12.5, 28.14.6,
28.31.4–9; modified-function relations 28.20.2, 28.20.21–25, 28.22.11–14, 28.23.1, 28.28.4–5;
Lamé recurrences 29.6 (all sixteen), Table 29.12.1, 29.2.2–3, 29.10.4; spheroidal 30.2.2, 30.2.4,
the γ = 0 spectrum, 30.4.2–6, 30.8.4, 30.11.1; Heun: convergence of Hl and that it solves the
equation, the local solutions of §31.3 (confirming DLMF's corrected 31.3.10–11), 31.3.13, §31.2
(singularities, exponents, normal and trigonometric forms, homographies), confluent singularities
and the Jacobi form. Many results remain "proved from admissions", chiefly through the Mathieu
eigenvalue existence `mathieuSpecA_exists`/`mathieuSpecB_exists`, `mathieu_ince`, the Lamé and
spheroidal eigen-specs and the radial series 28.24.1.

Statement corrections: 28.2.33 and the second conjunct of §28.4(i) gained `n ≠ 0`, restoring
DLMF's range (DLMF has no se₀; 28.4.3–4 index se_{2n+1}, se_{2n+2}); the Lean junk se₀ gave a
proved counterexample to 28.2.33 and a divergent sine series (the errata report (reports/DLMFErrata.tex) (b); 28.2.33 is now
proved). The Fuchsian normal form 31.14.3–5 gained `Function.Injective a` after a proved
counterexample (the errata report (reports/DLMFErrata.tex) (c)). To watch:
28.12.7 needs that normality excludes coinciding eigenvalues; 28.15.2 may have degenerate cases.

Integration: the four DLMFMathlib files added to `DLMFMathlib.lean`; import survey: nothing new
(new cross-area imports are from theorem files: JacobiElliptic, Weierstrass, Legendre,
OrthogonalPolynomials, Hypergeometric and lean-codes' `Carlson.TwoVariable.RPolynomial`); ledgers
regenerated (idempotent), with status paragraphs.

Validation: full build 13,426 jobs; audit 20,789 theorems, 1,606 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,338 (1,517 before).

Next steps: the Mathieu eigenvalue existence (periodic Sturm–Liouville: real w_I, w_II for real
parameters, analyticity in a from `P1oParamHolomorphic`, Sturm deformation and comparison) unlocks
most of what is proved from admissions in Chapter 28; `mathieu_ince`; Hill's §28.29(iii) (growth of
Δ, Hadamard); the radial series 28.24.1 (coefficient decay, integer-order Y limits);
`spheroidalCoeff_recurrence_of_le` (route known); Heun 31.7.2 (star-shaped domain), Heun
polynomials, 31.10 kernels; the Lamé Weierstrass bridge 29.2.9 and the k = 0 cases of 29.5.

## Proof round 2 for Chapters 28–31 (2026-10-26)

Eight agents with disjoint files (later resumed on freed files), helper prefixes `p2s_` (Mathieu
spectral theory, Hill, zeros), `p2f_` (Mathieu properties and Fourier series), `p2m_` (modified
Mathieu functions), `p2x_` (noninteger order, second solutions), `p2l_` (Lamé eigenvalues and
Fourier series), `p2p_` (Lamé polynomials), `p2y_` (spheroidal) and `p2h_` (Heun). Source
admissions: Mathieu 203 → 173, Lamé 104 → 44, Spheroidal 41 → 35, Heun 43 → 28 (391 → 280).

New general files (DLMFMathlib, Mathlib-only imports):
- `Analysis/ODE/P2sSturmSpectrum`, `P2sGrowth`, `P2sOscillation`: spectra of real Sturm–Liouville
  problems via entire boundary functions (enumeration of a discrete set bounded below, Grönwall
  energy estimates, sign changes for large λ, infinitely many zeros when the coefficient tends to
  +∞).
- `Analysis/ODE/P2lSturmLiouville`: separated Sturm–Liouville theory for w'' = (V − h)w on [0, L]
  (spectrum, discreteness, parity, comparison, enumeration).
- `Analysis/ODE/P2sSturmOsc`: the Sturm oscillation theorem (the k-th eigenfunction has k zeros),
  Dirichlet/Neumann counts and interlacing, signs at the endpoint.

Highlights:
- Mathieu: `mathieuSpecA_exists`/`mathieuSpecB_exists` (the definitions of a_n(q), b_n(q) and
  everything that rested only on them are now fully proved); `mathieu_ince` (§28.5(i)) and
  `IsFloquetSolution.unique` (§28.2(iv)); joint entireness of w_I, w_II in (z, a, q) through
  Hartogs's theorem from lean-codes (`SeveralComplexVariables.SeparateAnalytic`, the first use of
  the SCV modules here); 28.2.18–20; `mathieu_zeros_count`, the imaginary-axis zeros (§28.9) and
  the −q relations 28.2.34–37 by the oscillation theorem; §28.4(i); the stability chart §28.17;
  `hillDiscriminant_order_half` (§28.29(iii)); the radial series 28.24.1–5 and their locally
  uniform convergence, the reality §28.20(iii), the modified Mathieu equation for the series and
  the connection formulas 28.22.1–4 (with the integer-order monodromy 28.20.25).
- Lamé: `Real.lameEigenvalue_spec`/`lameEigenfunction_spec`; Table 29.3.2 and 29.3.1–4; the
  29.6 expansions, normalizations, Parseval sums and positivity; 29.5.1–3; 29.10.1–3; Lamé
  polynomials: 29.15.3, the polynomial form, the Lamé equation (`p2p_lamePolyEk_isLameSolution`),
  29.12.1–8, the 29.15.7 family and the orthogonality 29.14.1–11.
- Spheroidal: 30.8.1, 30.8.4, 30.8.5, 30.8.7, 30.8.8 (corrected), 30.5.3.
- Heun: 31.5.2 and Heun polynomials, 31.4.1, 31.7.2–3, §31.7(ii), 31.14.3–5, 31.15.2, 31.15.4,
  31.8.4–5, 31.10.9, 31.10.19, 31.10.22–23 (corrected form), 31.11.2 (corrected).

Statement corrections (the errata report (reports/DLMFErrata.tex) (b)): 30.8.8 gained γ² ≠ 0 after the proved counterexample
`p2y_not_spheroidalCoeff_ratio_isBigO_four_zero`; 31.11.2 gained the hypotheses that the third Gauss
parameters are not nonpositive integers after the proved counterexample
`p2h_not_heunHypP5_P6_riemann_degenerate`. Both are now proved.

Open decisions and concerns:
- 31.7.4 (`heunLocal_cubic_eq_hypergeometric`) was false on the acquired domain, which has three
  components; DLMF gives no domain (numerical evidence: the sides differ by 0.36–0.60 off the
  component containing 0). By user decision the hypothesis |ph(1 − (3/2 − i√3/2)z)| < π/6,
  which selects that component, was added after integration; still admitted. Errata report (b).
- `IsHeunEigenvalue01` admits any preconnected open U containing 0 and 1, including sets that wind
  around a singularity; it may admit eigenvalues for other path classes (no counterexample yet).
  Affects `IsHeunEigenvalue01.analyticOn_ball`, `heunEigenvalue01_infinite_discrete` and the
  orthogonality statements.
- 28.12.7 is proved under the extra hypothesis λ_{ν+2m}(q) ≠ λ_{ν+2n}(q) (separate theorem);
  28.15.2 may have degenerate cases (c₀ = 0 for complex q).

Integration: new modules added to the umbrellas (Mathieu `P2sBridge`, `Modified.P2mCrossSeries`,
`P2mRadial`, `P2mConnection`; Lamé `P2lFourier`, `Polynomials.P2pBase`, `P2pODE`, `P2pEigen`,
`P2pIdent`; Spheroidal `P2yFerrersTools`) and the five DLMFMathlib files to `DLMFMathlib.lean`.
Definitions and lemmas moved down unchanged: `p1a2_cos_rec`, `p1a2_sin_rec`, `p1a2_deriv_periodic`
(FourierSeries → Properties), three `p1c_` Bessel lemmas (BesselSeries → P2mCrossSeries),
`p1c_isMathieuSolution_comp` (Connection → P2mConnection), `p1l_hasDerivAt_phi`
(→ P2lFourier). New cross-area imports are from theorem files (Legendre `AdditionTools`,
`IntegralTools`, Elliptic `JacobiIdentities`, JacobiElliptic `SpecialValues`, Bessel `Asymptotics`,
Theta `Basic`); import survey: nothing new. Ledgers regenerated (idempotent), with status
paragraphs.

Validation: full build 13,490 jobs; audit 21,765 theorems, 1,453 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,310 (1,338 before, including the 83 new Chapter 32
admissions).

Next steps: Mathieu 28.2.25 (needs comparisons between a_n and b_n of opposite parity), the
analytic branch of a_n(q) at q = 0 (unlocks all 31 SmallQ admissions), §28.7 (simplicity of
eigenvalues, implicit function theorem), Ince-equation spectra (Sturm theory with a first-order
term), 28.24.6–13 at imaginary h, 28.20.21 (needs the 28.20.9–12 asymptotics); Lamé zeros on
K + i[0, K′] (unlocks 29.12.9–13), duality 29.3.7–8, the 29.6 ratio limits (Perron–Kreuser);
spheroidal eigenvalue existence (singular Sturm–Liouville theory on (−1, 1)); Heun: analytic
continuation for `heunFunction01`, Pincherle-type continued fractions, Heine–Stieltjes counting,
the remaining 31.10 kernel PDEs (multivariable chain rule).

## Chapter 32 acquisition (2026-10-26)

Two agents: part A (§§32.1–32.7, prefix `a32_`) and part B (§§32.8–32.17, prefix `b32_`); ledger
DLMF32Acquisition.md. The existing Beals–Wong Painlevé II development in DLMF/Painleve (`IsPIIOn`,
Bäcklund, Airy and rational solutions, Lax pair, tau quotients, poles, local real existence) is
reused: DLMF's PII w″ = 2w³ + zw + α is `IsPIIOn (−α)` (`isPainleveIIOn_iff_isPIIOn`).

Modules (all in DLMF/Painleve): definitions files `Defs` (the six equations in the DLMF
normalization, structures with nonvanishing fields where DLMF divides, Hamiltonians H_I–H_VI,
Lax data) and `SolutionsDefs` (Yablonskii–Vorob'ev and Okamoto polynomials, τ-functions,
rationality and algebraicity predicates, real ODE predicates, PDE predicates for mKdV, KdV,
sine-Gordon and Boussinesq, Tracy–Widom F, Freud moments and Hankel determinants); theorem files
`Equations` (§32.2), `BacklundDLMF` (§32.7), `Hamiltonian` (§32.6), `Isomonodromy` (§§32.4–32.5),
`RationalDLMF` (§32.8), `ElementarySolutions` (§32.9), `SpecialSolutions` (§32.10),
`RealAsymptotics` (§32.11), `Reductions` (§32.13), `Combinatorics` (§§32.14–32.15).

Coverage: 280 in-scope numbered equations, 277 covered (32.2.E8, the Möbius map of the
Painlevé–Gambier classification, and the informal 32.10.E1 and 32.10.E24 are not formalized);
§32.3 graphics, §32.16 applications (no mathematical statements) and §32.17 computation excluded,
§32.12 references only. 358 tag entries: 192 proved, 166 admitted; 83 source admissions. Proved
during acquisition: the PII Bäcklund maps and recurrence, the PIV, PV, PVI symmetries and
coalescences, the Hamiltonian systems and most σ-equations, the PIII Lax compatibility,
Q₂–Q₆ and the rational-solution identities, all five Riccati reductions of §32.10 with the
Airy, Hermite and erfc solutions, the elementary solutions of §32.9 and the PDE reductions.
Design: the Painlevé property (32.2.i) is stated as meromorphic continuation and admitted; the
classification and transcendence statements are not formalized; real asymptotics use
`IsEquivalent`/`IsLittleO`/`IsBigO`, with 32.11.6–10 stated globally on ℝ (stronger than DLMF).

DLMF errata (confirmed by an independent exact symbolic check against DLMF's own definitions;
the errata report (reports/DLMFErrata.tex) (a), Chapter 32): 32.6.26 (θ₁ for θ∞), 32.6.30–31, 32.6.37 (stray θ∞), 32.6.38–39
(signs), 32.7.42–43 (α = ½θ∞², A = ½Θ∞²), §32.9(ii) (one sign only), 32.10.29 (n = 0, not
n = 1). Formalization notes in the errata report (reports/DLMFErrata.tex) (c): the hypotheses σ″ ≠ 0 in 32.6.7–8 and
32.6.14–15, the case m = 1 of 32.10.20, the explicit §32.9(i) companion result, d > 0 in §32.11.

Integration: twelve modules added to DLMF/Painleve.lean; a duplicate PII bridge lemma from part B
removed in favour of `isPainleveIIOn_iff_isPIIOn`. New cross-area imports are from theorem files
(Confluent `Whittaker`, `ParabolicCylinder`, ErrorFunctions `Basic`, OrthogonalPolynomials
`Differential`, Airy `Framework`); import survey: nothing new.

## Proof round 3 for Chapters 20–32 (2026-10-26)

Eight agents with disjoint files, helper prefixes `p3t_` (theta and Riemann theta), `p3j_`
(Jacobian elliptic), `p3w_` (Weierstrass, later Heun 31.2.9–12), `p3q_` (Mathieu small q),
`p3m_` (modified Mathieu, later Graf's theorem), `p3l_` (Lamé and spheroidal), `p3a_` and `p3b_`
(Painlevé). Source admissions in the round's areas: Theta 22 → 13, RiemannTheta 10 → 7,
JacobiElliptic 62 → 35, Weierstrass 53 → 40, Mathieu 173 → 140, Lamé 44 → 41, Spheroidal
35 → 33, Heun 28 → 26, Painlevé 83 → 41 (510 → 376). No statement was changed.

Highlights:
- Theta: 20.11.5, 20.5.14–17, 20.10.3, 20.7.25, 20.6.10; the 20.4.2–6 product chain moved from
  ZeroValues to Products. Riemann theta: modular action preserves the Siegel half-space, a
  continuous square root of the determinant, non-differentiability of the scaled theta.
- Jacobian elliptic: Maclaurin expansions 22.10.1–3 and the power series; the inversion and
  imaginary-argument formulas of OutsideModuli (ODE uniqueness and the identity principle,
  `P3jJacobiODE`); the eight 1/sin-type partial fractions of 22.12 by a Liouville argument on the
  lattice ⟨2, 2τ⟩ (`P3jEisenstein`) and the matching eight Fourier series of 22.11. The two
  mixed-theta lemmas of Addition are now adapters over the Theta versions.
- Weierstrass: existence of a period pair with given invariants via surjectivity of Klein's j
  (new `DLMFMathlib/NumberTheory/ModularForms/KleinJSurjective`); Klein's j and λ as modular
  functions, the eta product for λ, the Laurent series of ζ and the recursion 23.9.5, the
  half-period expansion 23.9.6, reality of ℘, the rhombic discriminant. Heun 31.2.9–12 (sn² as ℘,
  the Weierstrass form of Heun's equation).
- Mathieu: the small-q expansions 28.6.1–14 and 28.6.21–26 by a general three-term recurrence
  perturbation theory (`P3qJacobi` … `P3qCeSeGen`); 28.24.6–13, the Wronskian 28.20.21 (still
  through `mathieuNormalSegment_real`) and the integral representations 28.28.2–5.
- Bessel: Graf's addition theorem 10.23.7 for J at integer order (`hasSum_besselJ_graf`, new
  `DLMF/Bessel/GrafAddition`), stronger than DLMF (no |v e^{±iα}| < |u| restriction).
- Lamé and spheroidal: existence of the spheroidal eigenvalues and of the normalized eigenfunction
  with simplicity and parity (§30.3(i), §30.4(i)); the zeros of the Lamé polynomials on both sides
  of the rectangle (§29.12(i), 29.12.9–10); the Weierstrass form of Lamé's equation 29.2.6–12.
- Painlevé: all Bäcklund transformations of 32.7 including the (corrected) Okamoto map and the
  quadratic and quartic transformations; the coalescence limits of 32.2(iii); 32.2.12; the three
  σ-equation converses of 32.6; the PIII Lax pair; the rational PII solutions and Yablonskii–
  Vorobiev recurrence; all PDE reductions 32.13; PIII Bessel, PIV parabolic-cylinder, PV
  Whittaker (through the contiguous Kummer equations 13.3.13–14) and PVI hypergeometric Riccati
  solutions.

Integration: the existence theorems of `Spheroidal/Basic.lean` moved unchanged into the new theorem
file `Spheroidal/Existence.lean`, so the definitions file imports only definitions files. The
import survey reports one new two-way area pair, JacobiElliptic ↔ Weierstrass, through
`P3jEisenstein → DLMF.Weierstrass.Basic` (a definitions file).

Open issues for review (in the errata report, section (c), pending a decision):
- `painleveVI_picard` (32.10.32–34) is vacuously true: Λ(·, z) is required to be entire with two
  independent periods, which forces w = 0 (`p3b_painleveVI_picard_hyp_false`). Proposed
  restatement: Λ meromorphic with poles on the period lattice, or defined through ℘.
- `mathieuFourierA/B_up/down_small_q` (28.4.22–23) are stated for all real q and look false where
  A^m_m(q) vanishes (numerically A²₂ changes sign near q ≈ 21.3); proposed restriction: eventual
  near q = 0, or A^m_m(q) ≠ 0. 28.4.21 is true but its proof is blocked by an import cycle.
- Landen 22.7: k₁ = (1 − k′)/(1 + k′) can leave `jacobiModulusDomain` (e.g. |k′| = 1); not checked.
- `mathieuNormalSegment_real` (Mathieu/Noninteger/Properties) blocks 28.20.21.

Remaining routes: the cot-type Liouville instance for the other four of 22.11/22.12; ζ in terms of
ns/ds/cs (23.6.27–29); j-injectivity for `IsRhombic.roots`; Graf for Y, H and general order
(28.28.17, 28.28.20–23, 28.23.2–13); the Stieltjes argument 29.12.11–13; general-n determinant
identities for 32.8.9 and the PII Airy Wronskians.

Validation: full build 13,528 jobs; audit 22,426 theorems, 1,266 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,310 → 1,176; ledgers regenerated (idempotent).

## Chapters 33–36 acquisition (2026-10-26)

Six agents: `c1` (§§33.1–33.13), `c2` (§§33.14–33.26), `wj` (Chapter 34), `ma` (Chapter 35),
`cs1` (§§36.1–36.6) and `cs2` (§§36.7–36.15); rules as for Chapter 32 (graphics, applications,
computation and numerical values excluded). New areas and ledgers:
- [Coulomb](DLMF/Coulomb.lean), [DLMF33Acquisition.md](DLMF33Acquisition.md): all 133 in-scope
  numbered equations and 8 prose items; 88 admissions. The existing Coulomb definitions
  (`coulombWave`, `coulombF`, `coulombC`, `coulombSigma`, `coulombTheta`, `coulombHPlus/Minus`,
  `coulombAPlus`, `coulombG`, namespace `DLMF.Confluent`) moved down unchanged into
  `DLMF/Coulomb/Basic.lean`; the r, ε functions f, h, s, c are in `DLMF/Coulomb/Energy`. The
  continuous branch of the phase shift is the new `phaseShift` (Weierstrass product), since
  `coulombSigma` is principal.
- [WignerSymbols](DLMF/WignerSymbols.lean), [DLMF34Acquisition.md](DLMF34Acquisition.md): all 64
  numbered equations; 45 admissions. Rational quantum numbers with the standing conditions as
  predicates; `wigner3j` is Racah's formula 34.2.4, `wigner6j` the sum 34.4.2, `wigner9j` the sum
  34.6.2. Proved: the classical and Regge symmetries of 3j and 6j symbols, special values, the zero
  statements of §34.10.
- [MatrixArgument](DLMF/MatrixArgument.lean), [DLMF35Acquisition.md](DLMF35Acquisition.md): 59
  of 62 numbered equations (35.7.4 and the cited asymptotics 35.7.10–11 not formalized); 47
  admissions. Tau Ceti's measure on symmetric matrices and multivariate Gamma (four upstream
  pointers), the Haar probability measure on O(m), zonal polynomials defined by DLMF's own
  35.4.2–35.4.3, hypergeometric functions of matrix argument as sums over partitions; integral
  identities with `HasIntegralOn`.
- [CoalescingSaddles](DLMF/CoalescingSaddles.lean), [DLMF36Acquisition.md](DLMF36Acquisition.md):
  all 116 in-scope numbered equations and Table 36.6.1; 52 admissions. Canonical integrals as
  absolutely convergent integrals along rotated contours (agreement with DLMF's improper integrals
  admitted). Proved: all bifurcation-set descriptions 36.4.5–13, the scaling relations of §36.6,
  the cuspoid differential equations 36.10.1–10 and the hyperbolic umbilic equations 36.10.15–18.

DLMF errata: 16 entries, all confirmed by an independent check with fresh scripts (mpmath at
30–40 digits, sympy exact): 33.9.4, 33.11.7, 33.12.3, the line after 33.14.15, 33.16.15,
33.16.17, 33.16.18, 33.19.3; the tetrahedron sentence of §34.4; 35.2.2, 35.7.8, §35.8(i), 35.8.6,
35.8.7, 35.8.13; 36.11.7–8 (valid only as z → +∞). Each is acquired in corrected form. The same
check confirmed 35.4.9, 35.5.8, 35.6.4, 35.7.5 and 35.8.12 as printed. Errata report: section (a)
"Chapters 33–36", formalization notes in section (c).

Integration: umbrellas `DLMF/Coulomb.lean`, `DLMF/WignerSymbols.lean`, `DLMF/MatrixArgument.lean`,
`DLMF/CoalescingSaddles.lean` added to `DLMF.lean`. The import survey reports one new two-way area
pair, Confluent ↔ Coulomb (`Confluent.Coulomb → Coulomb.Basic` after the move-down).

Validation: full build 13,662 jobs; audit 23,152 theorems, 1,513 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,176 → 1,408 (232 new); ledgers regenerated
(idempotent).

## Restatement of Picard's solution 32.10.32–34 (2026-10-27)

With user approval, `painleveVI_picard` was restated. The first formulation required `Λ(·, z)` to
be entire with two independent periods, which made its hypotheses contradictory
(`p3b_painleveVI_picard_hyp_false`, kept as a documented remark). The new statement uses the new
definitions `picardG₂`, `picardG₃`, `picardLambda` in `Painleve/SolutionsDefs.lean` (which now
imports `DLMF.Weierstrass.Basic`): `Λ(u, z) = 4℘(u + ω₀(z); g₂(z), g₃(z)) + (1 + z)/3`, with
`g₂ = (z² - z + 1)/12`, `g₃ = -(1 + z)(2 - z)(2z - 1)/432`, `℘(ω₀) = -(1 + z)/12`, `2φ₁(z)`,
`2φ₂(z)` a basis of the period lattice, and `w` off the poles and off `{0, 1, z}`. Checked
numerically beforehand through the Jacobi form `Λ = z sn²(u/2, k)`, `k² = z`, `φ₁ = 2K`,
`φ₂ = 2iK'` (PVI(0, 0, 0, 1/2) residual below 1e-40). The new `picard_hypotheses_nonempty`
(proved) shows that the lattice hypotheses can be met at every `z ∉ {0, 1}`. The theorem is now
admitted (Painlevé 41 → 42, project 1,408 → 1,409); errata entry moved from section (c) to (b).

## Proof round 2 for Chapters 33–36 (2026-10-27)

Seven agents with disjoint files, helper prefixes `q2a_` (Coulomb ρ, η: properties, series,
representations), `q2b_` (Coulomb limits and asymptotics), `q2e_` (Coulomb r, ε), `q2w_` (Wigner
symbols), `q2m_` (matrix argument), `q2s_` and `q2t_` (coalescing saddles). Source admissions:
Coulomb 88 → 49, WignerSymbols 45 → 34, MatrixArgument 47 → 36, CoalescingSaddles 52 → 35
(232 → 154). No statement was changed; no statement was found false.

Highlights:
- Coulomb: the continuous-branch phase shift (`phaseShift_spec`, by Euler's Gamma limit), the
  recurrences 33.4.3–4 (so 33.2.13 and 33.4.2 are fully proved), 33.2.1 for G, 33.2.7, 33.13,
  the power series 33.6.1–2 and 33.6.4, the integral representations 33.7.1, 33.7.2 and 33.7.4
  (a full −π/2 rotation of the U integral), the continued fraction 33.8.1, all of §33.5, 33.10.6,
  33.10.10, 33.11.5–6; for r, ε: the ODE 33.14.1 for f, the Laguerre form of the hydrogen
  functions, 33.16.3/4, 33.16.6, 33.16.8/10, 33.16.12–13, the corrected 33.16.18, 33.17.1,
  33.17.3, 33.19.1 (new `Energy/Q2eRegular`).
- Wigner symbols: 34.3.2–3, the recursion 34.3.13 for all arguments (stronger than DLMF),
  34.5.2–7, 34.7.1 and the 9j transposition symmetry (new `Q2wHelpers`).
- Matrix argument: the multivariate Gamma and Beta integrals 35.3.1–3 and 35.3.8 (Cholesky
  congruence and Fubini, on Tau Ceti's measure), the Laplace convolution 35.2.3, the symmetric
  polynomial form of the zonal polynomials and their Laplace integral 35.4.8, 35.5.3, 35.5.6,
  35.6.2, 35.6.8 (new `Q2mMatrixIntegrals`).
- Coalescing saddles: agreement of the rotated-contour definitions with DLMF's improper integrals
  for the cuspoids (36.2.4, 36.2.10; so the Pearcey integral 36.2.14 is fully proved), 36.2.9,
  36.2.17 (moved unchanged to DifferentialEquations to avoid an import cycle), 36.2.20, the
  critical-point counts 36.4.1–2, the cusp Stokes set 36.5.2, all of §36.10 (including the
  elliptic umbilic 36.10.13–14, 36.10.17), the series 36.8.1 and 36.8.3, and the limits 36.11.3
  (y → +∞) and 36.11.6 (z → +∞).

Remaining blockers: analyticity of Kummer functions in their parameters (Coulomb analyticity in
η); limits in ε defining h at removable points (most r, ε results for h); U asymptotics uniform in
the parameters and Airy transition-region asymptotics (33.10.3–9, 33.12); terminating ₄F₃ and
Dixon transformations, orthogonality and Biedenharn–Elliott machinery (Chapter 34); 35.4.6
(Σ_κ Z_κ = (tr T)^k), on which most of Chapter 35's series results rest; uniform Airy bounds for
the umbilic improper integrals 36.2.5, 36.2.11; saddle-point asymptotics with oscillatory
secondary terms (36.11); explicit constant-Re Φ paths for the Stokes sets.

Note: some proof-local auxiliary definitions (`q2m_jac`, `q2m_phi`, `q2m_zonalPoly`, …) sit in
theorem files of MatrixArgument; they are not DLMF objects.

Validation: full build 13,676 jobs; audit 23,583 theorems, 1,425 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,409 → 1,331; ledgers regenerated (idempotent);
import survey: nothing new.

## Chapters 1–2 acquisition (2026-10-27)

DLMF Chapters 1 (Algebraic and Analytic Methods) and 2 (Asymptotic Approximations) were acquired
by eight agents with disjoint subdirectories: g1a §§1.1–1.3 (`Algebra`), g1b §§1.4–1.7
(`Calculus`), g1c §§1.8–1.10 (`Fourier`, `Complex`), g1d §§1.11–1.13 (`Polynomials`,
`ContinuedFractions`, `ODE`), g1e §§1.14–1.15 (`Transforms`, `Summability`), g1f §§1.16–1.18
(`Distributions`, `Spectral`) under `DLMF/AlgebraicAnalytic/` (namespace
`DLMF.AlgebraicAnalytic`), and g2a §§2.1–2.5 (`Basics`, `Integrals`, `Mellin`), g2b §§2.6–2.11
(`Distributional`, `ODE`, `Sums`, `Remainders`) under `DLMF/AsymptoticApproximations/` (namespace
`DLMF.AsymptoticApproximations`). Each subdirectory has its own `Defs` file and, where something
is upstream, a `MathlibCoverage` file. With Chapter 3 out of scope (user decision), this
completes the DLMF coverage. Ledgers: `DLMF1Acquisition.md` and `DLMF2Acquisition.md`, assembled
from the agents' parts.

Coverage: every in-scope numbered equation is covered by a project declaration or a
`dlmf_upstream` pointer (447 pointers in the new coverage files; much of Chapter 1 is in Mathlib
or Tau Ceti: binomial and matrix algebra, Cauchy–Schwarz/Hölder/Minkowski, Fourier series on
`AddCircle`, Cauchy's theorem, residues, Mellin and Fourier transforms, distributions).
Exclusions: notation, references-only paragraphs, worked numerical examples (1.11.E8), Table
2.11.1 and the numerical items of §2.11, Figure 1.4.2.
Admissions at acquisition: AlgebraicAnalytic 304 (Algebra 1, Calculus 37, Fourier 11, Complex 46,
Polynomials 3, ContinuedFractions 7, ODE 11, Transforms 94, Summability 35, Distributions 34,
Spectral 25), AsymptoticApproximations 136 (Basics 13, Integrals 22, Mellin 18,
Distributional 25, ODE 27, Sums 24, Remainders 7).

Notable proofs at acquisition: Krattenthaler's determinant 1.3.16–17 over any commutative ring;
Cardano and Ferrari branch-free; Euler's continued fraction 1.12.18 and Pringsheim's theorem
1.12.25 (both stronger than DLMF); fundamental pairs, Abel's identity and variation of parameters
(§1.13); the Fourier-transform bridge `fourierTransform_eq_fourier` and the power rule 1.15.50
for fractional integrals; the Gaussian δ-sequence and the eigenfunction specs of §1.18; Watson's
lemma, Euler–Maclaurin 2.10.1 (for any integer a), Case I of §2.8 with explicit error bounds,
the Liouville–Green recessive solutions 2.7.20–27, and the terminant identities of §2.11 as
corollaries of the project's Chapters 6 and 8.

Design: DLMF normalizations throughout, with proved bridges to Mathlib's conventions (Fourier
kernel `e^{-2πi⟪x,ξ⟫}`, inner products linear in the second argument, `charpoly = det(XI − A)`,
transposed circulant); contours are Tau Ceti's piecewise-C¹ curves (the Jordan curve theorem is
admitted); distributions are Mathlib's `Distribution`; Poincaré expansions use
`HasAsymptoticExpansion` of `DLMFMathlib`; conditionally convergent integrals and series are
limits of truncations. The bridge `Complex/GeneratingFunctions` and the theorem files of §1.17 and
Chapter 2 import other areas' theorem files, which the import rule allows.

DLMF errata confirmed by the coordinator (analytically from the page text or with fresh mpmath
scripts) and added to `reports/DLMFErrata.tex` as the new subsections "Chapter 1" and
"Chapter 2" of (a), 15 entries: 1.2.51, 1.7.1–3 (equality cases), 1.7.11 (strict inequality),
1.9.51 (Cauchy product on the boundary), 1.10.25 (zₙ ≠ 0, |zₙ| → ∞), §1.13(viii) (periodic
conditions under the Liouville transformation), 1.14.45 (constant A_p^p), Table 1.14.2 row 11
(log of the quotient), Table 1.14.4 rows 15–17 (conditions), §1.15(v) (−ℋf), 1.15.53 (missing
hypothesis), 1.17.19–20 (continuity insufficient), 1.18.54 (Plemelj needs Hölder),
2.5.11/15/16 (sign and range of the residue sum), §2.10(iv) (α ∈ (0, π)). Formalization notes
added to (c), subsection "Chapters 1–2": 1.10.24, §1.10(ii), Table 1.14.5 rows 3 and 7, 1.18.38,
2.3.26, 2.5.10. Report counts now 135 / 27 / 58; one stale label (33.16.18, proved in round 2)
fixed.

Validation: full build 14,336 jobs; audit 24,662 theorems, 1,884 depending on `sorryAx`, no other
nonstandard axiom; project source admissions 1,331 → 1,771; ledgers regenerated (idempotent on
the third run); import survey: nothing new from Chapters 1–2.

## Code and organization review (2026-10-28)

The main maintenance issues are repeated definitions and proofs, oversized chapter files,
definitions layers that import theorem files, and unfinished API naming and documentation.
The division into mathematical areas and a separate `DLMFMathlib` layer remains useful.
There is no reason to reorganize the whole library by its historical book sources or to
impose a hierarchy between mathematical areas.

This review covers all 858 library files: 777 under `DLMF/`, 79 under `DLMFMathlib/`, and the
two library umbrellas, totaling 511,344 physical lines. It matches all 25,724 explicit
library declarations against compiled declaration ranges and documentation. `Main.lean`
and the cross-reference dumper were also inspected. Whole-library structural scans were
combined with targeted reading of repeated and long proofs and searches in the pinned
Mathlib and TauCeti sources. This is not an exhaustive semantic-equivalence check of half
a million lines of mathematics. Admissions and their removal are outside this review.

The detailed [inventory](CodeReviewInventory.json) records every library file, all 76 files
over 1,500 lines, all 894 recorded long tactic proofs, every missing declaration and field
docstring, build warnings, and further duplication candidates. Its type-hash candidates
need inspection; identical hashes alone are not a proof that two results are interchangeable.
The confirmed examples below have been inspected separately.

### Repeated definitions and general infrastructure

These are the clearest consolidation targets. They should be addressed before large file
moves, so the moves do not preserve several copies of the same foundation.

- **Improper integrals and segment primitives:**
  [Airy/Framework](DLMF/Airy/Framework.lean), lines 35–56, redeclares
  `HasIntegralAtTop`, `HasIntegralAtBot`, `HasIntegralWholeLine`, `improperAtTop`,
  `lineIntegral` and `primitive`, already represented in
  [Core/Framework](DLMF/Core/Basic.lean), lines 33–54. Lean accepts `rfl` for all six
  comparisons, including `Airy.lineIntegral = DLMF.Core.segmentIntegral`. Use one implementation
  in the common layer and update users; a compatibility abbreviation can retain an old name.
  The Airy and core principal-value predicates have different arguments and assumptions and
  must remain distinct unless an explicit equivalence with those assumptions is proved.
- **Parabolic-cylinder coefficients and filters:**
  [AsymptoticsZeros](DLMF/ParabolicCylinder/AsymptoticsZeros.lean), lines 26, 30 and 46,
  repeats `pcfSect_uTerm`, `pcfSect_vTerm` and `pcfSect_logWedge` from
  [SectorAsymptotics](DLMF/ParabolicCylinder/SectorAsymptotics.lean), lines 334, 642 and 554,
  as `pcfUTerm`, `pcfVTerm` and `pcfLogWedge`. All three equality checks close with `rfl`.
  The former file already imports the latter. Move the canonical definitions below the
  theorem layers and retain one set of mathematical names. Several adjacent theorem
  adapters already use the stronger sector results correctly.
- **Legendre square-root branch:** `legInt_root` in
  [IntegralRepresentations](DLMF/Legendre/IntegralRepresentations.lean), line 302, and
  `legQAdd_sq` in [QAdditionTools](DLMF/Legendre/QAdditionTools.lean), line 429, are
  definitionally equal at every complex argument. Both are
  `exp ((log (z - 1) + log (z + 1)) / 2)`. Put that exact branch definition in a shared
  lower file, with the more general square identity alongside it. Do not replace it by
  an unqualified `sqrt (z^2 - 1)`, whose principal-branch behavior can differ.
- **Power-series uniqueness:**
  [GeneralizedCalculus](DLMF/Hypergeometric/Basic/GeneralizedCalculus.lean), line 294,
  and [TrigR4SeriesExtension](DLMFMathlib/Analysis/Complex/TrigSeriesExtension.lean),
  line 27, contain the same 23-line proof. The newer
  `Complex.eq_of_hasSum_mul_pow_ball` in
  [OfScalarsUnique](DLMFMathlib/Analysis/Analytic/OfScalarsUnique.lean), line 59, has
  exactly the required interface and a four-line proof using its zero-series theorem.
  Likewise, the zero-coefficient helpers in `Heun/LocalSolutions.lean:564` and
  `Spheroidal/P3lSpectrum.lean:228` match `Complex.eq_zero_of_hasSum_mul_pow_ball`.
- **Elementary sign lemmas:** the groups beginning at
  [Confluent/ZeroTools](DLMF/Confluent/ZeroTools.lean), line 99, and
  [Legendre/ZeroTools](DLMF/Legendre/ZeroTools.lean), line 81, repeat the derivative-sign,
  endpoint-nonnegativity and constant-sign proofs now available in
  [Calculus/Deriv/Sign](DLMFMathlib/Analysis/Calculus/Deriv/Sign.lean), lines 30–72.
  Replace these copies with the `HasDerivAt`, `ContinuousAt` and `ContinuousOn` APIs.
- **Trigonometric bounds:** use `Complex.norm_sin_le_exp_abs_im` and
  `Complex.norm_cos_le_exp_abs_im` from
  [Trigonometric/Bounds](DLMFMathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean),
  lines 36 and 42. Their exact statements recur in Gamma, Confluent, Hypergeometric,
  Legendre, Mathieu, JacobiElliptic, Theta, Struve and ParabolicCylinder files. For example,
  `Gamma/Integrals.lean:498` and `Hypergeometric/Identities.lean:266` reprove the sine
  estimate; `Confluent/Integrals.lean:744` and `Legendre/Series.lean:76` share a copied
  cosine proof. The general cosine-sign lemma in the same support file also repeats in
  `Confluent/TricomiRotated.lean:55` and `WatsonRotated.lean:266`.
- **Gamma strip bounds:** `incRep_Gamma_bound`, `incRep_Gamma_bound_pt` and
  `incRep_norm_Gamma_le` in
  [IncompleteGamma/Representations](DLMF/IncompleteGamma/Representations.lean), lines
  921, 977 and 729, are repeated as `pcfBC_Gamma_bound`, `pcfBC_Gamma_bound_pt` and
  `pcfBC_norm_Gamma_le_ratio` in
  [BarnesContinuation](DLMF/ParabolicCylinder/BarnesContinuation.lean), lines 40, 96 and
  113. The strip-bound proof alone is 51 lines in each file. Put the common results in
  the Gamma bounds layer; they currently depend on `DLMF.Gamma` results, so they cannot
  simply be moved to `DLMFMathlib` with those imports unchanged.
- **Elementary improper integrals:** `struvePrim_integral_log` in
  [Struve/Asymptotics](DLMF/Struve/Asymptotics.lean), line 1150, repeats the result now
  in [ImproperIntegralsExtra](DLMFMathlib/Analysis/SpecialFunctions/ImproperIntegralsExtra.lean),
  line 43. The two Euler-constant integral proofs at
  `Airy/ScorerAsymptotics.lean:253` and `Struve/Asymptotics.lean:1212` are also copied.
  The latter depend on Gamma integral lemmas; share them at a layer that can import those
  lemmas, or first move the general prerequisites down.
- **Finite-sum bookkeeping:** `BernoulliEuler/Properties.lean:1018` repeats the proof of
  `Finset.sum_range_two_mul` in
  [Algebra/BigOperators](DLMFMathlib/Algebra/BigOperators.lean), line 25. The more
  specialized copies in `Gamma/RationalSeries.lean:102` and
  `Zeta/S25bHurwitzCore.lean:126` can use that general interface. The even-sum helpers
  in `BernoulliEuler/IntegralsSums.lean:812` and `RelatedNumbers.lean:480` are another pair.
- **Bailey limits:** the private boundedness and Tannery helpers in
  [Bailey](DLMF/Bailey.lean), lines 869 and 881, were copied into
  [QHypergeometric/BaileyPairs](DLMF/QHypergeometric/BaileyPairs.lean), lines 96 and 102.
  The latter file already documents the copying. Extract the finite-sum dominated-limit
  lemma into general series infrastructure instead of retaining two 19-line proofs.
- **Copies within one area or file:**
  `incompleteEllipticPi_special_k'` and `incompleteEllipticPi_special_k` in
  [EllipticIntegrals/SpecialCases](DLMF/EllipticIntegrals/SpecialCases.lean), lines 332
  and 635, have identical statements and 20-line bodies. Keep the documented DLMF theorem
  and update callers of the undocumented prime version. The Jacobi identities
  `Addition.lean:1138` and `ElementaryIdentities.lean:49` repeat the same 23-line
  `sn² + cn²` / `k² sn² + dn²` proof: move one theorem below both users.
  `Zeta/IntegerArguments.lean:47` also repeats the five-line `riemannZeta_six` proof
  now in `DLMFMathlib/NumberTheory/LSeries/ZetaValues.lean:26`.

Do not count every matching statement as a duplicated proof. Many DLMF-facing theorems are
already useful one-line adapters to implementation lemmas; examples include the Mathieu
`BesselSeries`/`P2mRadial` interfaces and the spherical-harmonic theorems over `ZonalTools`.
Real and complex Chebyshev coefficients also have different target types and an existing
comparison theorem. Their similar formulas are not a reason to delete the real interface.

### Direct Mathlib and TauCeti reuse

The following replacements were checked by compiling examples with the existing hypotheses
and conclusions. The referenced upstream results have only `propext`, `Classical.choice`
and `Quot.sound` among their axiom dependencies.

- [Zeta/IntegerArguments](DLMF/Zeta/IntegerArguments.lean), line 39:
  `DLMF.Zeta.riemannZeta_four` repeats `_root_.riemannZeta_four`, already in
  `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`, line 232. Record the DLMF reference
  with an upstream pointer and update callers, as the acquisition policy requests.
- [Bessel/SecondKind](DLMF/Bessel/SecondKind.lean), line 138:
  `sin_int_mul_pi_complex` repeats `Complex.sin_int_mul_pi`.
- [Confluent/BasicProperties](DLMF/Confluent/BasicProperties.lean), line 211:
  `sin_pi_mul_ne_zero_of_mem` repeats Mathlib's root `sin_pi_mul_ne_zero`, in
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent`, line 140.
- [Struve/LargeOrderTools](DLMF/Struve/LargeOrderTools.lean), line 490:
  `struveLO_pow_div_factorial_le_exp` can directly use
  `Real.pow_div_factorial_le_exp x hx m`, in `Mathlib.Analysis.Complex.Exponential`,
  line 258, rather than proving the term bound from a partial sum again.
- [IncompleteGamma/Representations](DLMF/IncompleteGamma/Representations.lean), line 275:
  `ofReal_exp_cpow_eq_exp_mul` repeats `TauCeti.ofReal_exp_cpow` from
  `TauCeti.Analysis.SpecialFunctions.Pow.Complex`, line 87. The hypergeometric
  `hcub_ofReal_cpow_exp` already uses that upstream result as an adapter.
- [Pow/ComplexReal](DLMFMathlib/Analysis/SpecialFunctions/Pow/ComplexReal.lean), lines
  38 and 54: `ofReal_sq_cpow` and `mul_ofReal_cpow_of_ne_zero` follow directly from
  `TauCeti.ofReal_pow_cpow` and `TauCeti.ofReal_mul_cpow`, with a cast normalization or
  commutativity rewrite. TauCeti's second result even permits a zero complex factor;
  the existing interface can be preserved without repeating the branch argument.

Existing reuse of TauCeti's real incomplete Gamma, Hermite orthogonality/Fourier theory
and Rouché theorem is already visible in `Statistical/IncompleteGamma`,
`OrthogonalPolynomials/Integrals` and `Core/ZeroCounting`. These are substantial useful
bridges. Their real domains and normalizations do not provide blanket replacements for
the project's complex functions or logarithmic-plane continuation.

### Definitions layers and import organization

`DLMFMathlib` has no imports of `DLMF`, and the separate top-level prefix avoids collision
with lean-codes' `ToMathlib`. Preserve this arrangement. All 79 support files are below
1,500 lines; the largest has 1,339 lines.

The import survey reports 46 areas, 734 non-umbrella area modules, and 14 two-way area
pairs. Three pairs are new relative to `scripts/import_baseline.json`:

- `Confluent <-> Coulomb`;
- `Confluent <-> ErrorFunctions`;
- `JacobiElliptic <-> Weierstrass`.

Two-way area pairs are allowed and do not imply a Lean module cycle. They should be reported,
not removed merely to force a chapter order.

The survey also finds 24 definitions-file imports of other areas' theorem files. Seven are
new relative to the baseline and require attention under the project's current rule:

- `ErrorFunctions.Basic -> Confluent.FresnelAsymptotics`;
- `ExpIntegrals.Basic -> Confluent.ExpIntegral`;
- `GeneralizedHypergeometric.Basic -> Hypergeometric.Solutions`;
- `GeneralizedHypergeometric.Basic -> Hypergeometric.ArgumentContinuation`;
- `IncompleteGamma.Basic -> Statistical.IncompleteGamma`;
- `Lame.Basic -> Elliptic.Jacobi`;
- `Struve.Basic -> Confluent.Relations`.

Move needed definitions and their minimal supporting lemmas down unchanged, and move
cross-function identities to bridge files. For example, the generalized-hypergeometric
`Basic` file currently combines parameter definitions, continuation objects and uniqueness
proofs, while importing Gaussian solution and continuation theory. Splitting a small
definitions layer from the continuation/bridge layer would make this dependency explicit.
The old `Confluent`, `Statistical` and new `IncompleteGamma` layers need the same treatment.
Do not resolve these dependencies by copying their definitions into the newer area.

The remaining 17 cross-area definitions-file edges are recognized by the baseline, but
that grandfathering lasts only until those files are edited under the local instructions.
The survey exits 1 because of the ten new items above; the baseline was not changed.

### Long proofs and useful decomposition

There are 894 theorem/lemma tactic bodies longer than 60 physical lines and 108 longer
than 120, excluding bodies containing a direct `sorry`. This measures source length,
not transitive proof completeness. The inventory gives every name and location.
The most valuable decompositions expose mathematical steps or remove a second derivation;
arbitrary 60-line cuts would add little value.

- **Logarithmic hypergeometric connections:**
  [ConnectionFormulas](DLMF/Hypergeometric/ConnectionFormulas.lean), lines 647 and 1060,
  has 236- and 268-line digamma proofs; the stronger reciprocal-Gamma versions in
  [LogConnectionsRecipGamma](DLMF/Hypergeometric/LogConnectionsRecipGamma.lean), lines
  93 and 413, have 239- and 266-line proofs. The newer file explicitly says that it repeats
  parameter differentiation. Extract the nonlogarithmic connections and derivative tools
  into a lower module, prove the pole-free formulas once, and obtain the restricted
  digamma forms by specialization. The present import from the newer file to the older
  one must be reorganized before reversing this reuse. Within each core proof, coefficient
  derivatives, low-index/pole terms, shifted tails, and the final `HasSum` assembly are
  useful separate lemmas. Preserve the exceptional-parameter distinction.
- **Jacobi cyclic identities:**
  [Cyclic](DLMF/JacobiElliptic/Cyclic.lean), lines 401, 1442 and 1727, has 260-, 270-
  and 257-line proofs. Much of the length is enormous polynomial certificates, rather
  than a readable mathematical argument. Extract the algebraic identity over variables
  satisfying the two quadratic relations and the third-period relations, then apply it
  to the Jacobi values. Keep addition-value extraction and denominator nonvanishing
  separate. The line at 1553 alone has 10,367 characters; wrapping it is necessary,
  but factoring the certificate is the substantive improvement.
- **Positive-parameter cylinder expansion:**
  [UniformLG2](DLMF/ParabolicCylinder/UniformLG2.lean), line 2301, has a 264-line proof of
  `pcf_positive_parameter_uniform`. Its existing internal blocks already separate
  eventual bounds for the Borel normalizer, the normalizer expansion, the normalized
  function expansion and the derivative expansion. Promote those blocks to lemmas,
  sharing the eventual nonvanishing estimates and quotient-remainder bound.
- **Liouville–Green existence:**
  [LiouvilleGreenExpansion](DLMFMathlib/Analysis/ODE/LiouvilleGreenExpansion.lean),
  line 60, and [LiouvilleGreenFinite](DLMFMathlib/Analysis/ODE/LiouvilleGreenFinite.lean),
  line 387, have 208- and 211-line approximate-solution proofs. The finite-endpoint and
  infinite-endpoint theorems have genuinely different hypotheses. Share continuity and
  residual algebra, and split Volterra construction, differentiability of the resulting
  correction, and final ODE/error verification. Do not identify the endpoint conditions.
- **Painlevé transformations:**
  [BacklundDLMF](DLMF/Painleve/BacklundDLMF.lean), lines 1869 and 2186, has 197- and
  260-line transformation proofs. Extract formulas for the transformed first and second
  derivatives and the rational residual identity. Keep denominator/domain conditions
  visible; several algebraic steps already require a locally raised recursion bound.
- **Integral proofs:**
  [IncompleteGamma/ExponentialIntegral](DLMF/IncompleteGamma/ExponentialIntegral.lean),
  line 1168, has a 159-line `expIntegralE_product_integral`. The choice of auxiliary
  exponents, double-integral integrability, Fubini calculation and final real/complex
  bridge are reusable units. Similar local domination and remainder-bound blocks account
  for much of the longer Airy, Struve and error-function proofs.

### Oversized files and proposed splits

Seventy-six files exceed the requested hard 1,500-line limit. All are in `DLMF/`.
The first five account for 27,673 lines:

- [Struve/Asymptotics](DLMF/Struve/Asymptotics.lean), 6,953 lines:
  split fixed-order Watson expansions, integrated Struve functions (section begins at
  880), large-order expansions (2222), scaled large-order/binomial estimates (2659/3060),
  and turning-point/scaled expansions (4462). Some of these blocks themselves need more
  than one file to respect the limit. Move duplicated Gamma/integral helpers first.
- [Airy/Asymptotics](DLMF/Airy/Asymptotics.lean), 5,819 lines:
  split rotated-sector expansions, negative-axis oscillatory expansions (1105/1308),
  real-axis remainders (2275), Stieltjes/sector bounds (2755/3248), and oscillatory
  remainder bounds (4156). The existing `StieltjesForm`, `ErrorBoundTools` and
  `ModulusTools` modules provide natural lower layers; check their dependencies before
  adding another family of helpers.
- [OrthogonalPolynomials/Integrals](DLMF/OrthogonalPolynomials/Integrals.lean), 5,680
  lines: separate Rodrigues/orthogonality and norms, Gegenbauer/Legendre angular
  representations, Hermite integral and Fourier transforms, Laguerre fractional/product
  transforms, and double Laplace integrals. Keep these under their existing area.
- [Elementary/Hyperbolic](DLMF/Elementary/Hyperbolic.lean), 4,772 lines:
  extract function/domain definitions, direct hyperbolic identities and series,
  principal inverse functions, and branch/cut-side inverse identities. The adjacent
  3,865-line `Trigonometric` file needs an analogous split.
- [Confluent/Integrals](DLMF/Confluent/Integrals.lean), 4,449 lines:
  separate Hankel-kernel transforms (524), large-parameter Bessel transforms (1591),
  Gauss/Stieltjes representations (3222), and Gauss transforms (3958), retaining a
  compatibility import file where that helps callers.

`Selberg/Basic.lean` (2,602), `Weierstrass/Basic.lean` (1,778) and
`JacobiElliptic/Basic.lean` (1,540) also need splits; a file called `Basic` does not
need to carry its entire area's foundational theorem development.

The pinned Mathlib linter calls 1,500 a soft default and supports per-file exceptions.
For this project, this review applies the user's hard limit. The downstream default of
`linter.style.longFile` is currently zero, and `lakefile.toml` does not enable it, explaining
why the ordinary build does not flag these files. Enable that check with a 1,500-line
bound after planning the migration, together with a source-size check that enforces the
project's hard limit.

### Names, namespaces and file names

The [Mathlib naming guide](https://leanprover-community.github.io/contribute/naming.html)
uses `UpperCamelCase` for propositions/types and file names, `lowerCamelCase` for data
definitions, and `snake_case` for proofs, with existing mathematical names retained
inside theorem names. Most central names such as `kummerM`, `besselY` and
`regularizedGaussHypergeometric` fit this scheme. The largest naming problem is the helper API.

- The scan finds 4,400 non-private declarations with work-round prefixes such as `p22R1_`,
  `q27_` and `s26a_` under its recorded prefix pattern. Many are implementation lemmas
  exported by a blanket `public section`. Rename reusable results by their content,
  and make genuinely file-local helpers private. Keep DLMF equation identifiers in
  attributes and docstrings, rather than encoding a proof round in an API name.
- Predicates such as `genDenRegular`, `genTerminates`, `genSeriesConvergesTo` and
  `genSeriesAbsolutelyConverges` in
  [GeneralizedHypergeometric/Basic](DLMF/GeneralizedHypergeometric/Basic.lean), lines
  53–70, should use proposition-style capitalization, for example `LowerParametersRegular`,
  `IsTerminating` and `HasGenSeriesSum`, after choosing clear mathematical terminology.
  `qDenominatorRegular`, `qBalanced` and `qWellPoised` have the same issue in
  `QHypergeometric/Basic.lean`. Likewise, `kzt_IsSol`, `lzt_IsSol` and `airySq_IsProdSol`
  combine an implementation prefix with a predicate name instead of exposing an ODE API.
- The lower-case predicates in
  [SeparatingContour](DLMFMathlib/Analysis/Complex/SeparatingContour.lean), lines 26–45,
  and [ODE/Singularities](DLMFMathlib/Analysis/ODE/Singularities.lean), lines 33–67,
  need the same capitalization review. This is a naming issue, independent of their proofs.
- Most `DLMFMathlib` extensions correctly use namespaces such as `Complex`, `Polynomial`,
  `ODE`, `MeasureTheory` and `Asymptotics`. However,
  [StieltjesRemainder](DLMFMathlib/Analysis/Asymptotics/StieltjesRemainder.lean), line 46,
  exports a family of `stRem_*` declarations at the root, and
  [PowerSeriesEvaluation](DLMFMathlib/RingTheory/PowerSeriesEvaluation.lean), line 30, does the
  same with `r27_*`. A named Stieltjes-transform API and a predicate such as
  `PowerSeries.HasAbsEval`, with methods `.unique`, `.mul`, `.add`, would be easier
  to discover. Root-level general facts are legitimate; the concern is these coherent
  families hidden behind temporary prefixes.
- The inherited placement of incomplete Gamma and parabolic-cylinder declarations in
  `DLMF.Confluent` is a discoverability issue, not a Lean namespace error. Likewise,
  `DLMF.Elliptic.Real` is an intentional project namespace. Document these ownership
  choices and preserve interfaces during any migration; do not automatically relocate
  every declaration to the namespace spelled by its file path.
- Fifty-four modules retain work-round names. Examples with straightforward descriptive
  replacements are `P1oEntireLinear` → `LinearEntire`, `P1oParamHolomorphic` →
  `LinearParameterHolomorphy`, `T27aPrimeNumberTheorem` → `PrimeNumberTheorem`,
  `P3wJSurjective` → `JInvariantSurjective`, and `R27PowerSeriesEval` →
  `PowerSeriesEvaluation`. The prefixes happen to satisfy UpperCamelCase but
  describe development history rather than mathematical contents.
- `Gamma/IntegralRep.lean` specifically contains integrals of digamma and log Gamma,
  whereas `IntegralRepresentations.lean` covers DLMF §5.9. Rename the former to
  `DigammaIntegrals` or similar; `IntegralRep` beside `IntegralRepresentations` and
  `Integrals` makes the distinctions hard to find. Prefer consistent descriptive forms
  such as `DifferentialEquations` over mixing that with `DiffEq`.

### Documentation coverage and quality

Not every declaration has a docstring. `Lean.findDocString?`, including inherited
documentation, finds 1,149 undocumented explicit library declarations:

- 1,101 non-private declarations: 584 theorems, 513 lemmas, one definition and three
  named instances, in 118 files;
- 48 private declarations;
- separately, 91 of 205 structure fields have no docstring.

Generated constructors, recursors and equation lemmas are excluded from these totals.
All 858 library files contain a module doc comment. Mathlib does not require a separate
prose explanation for every trivial helper; the project's shared instruction for new
declarations and the user's requested coverage set the expectation here.

The largest non-private documentation gaps are `EllipticIntegrals/Connection` (59),
`Struve/Asymptotics` (55), `JacobiElliptic/SpecialValues` (50), `Bessel/SecondKind` (34),
and `JacobiElliptic/Basic` (34). The sole undocumented definition is
`q2m_diagFactor` in [MatrixArgument/GammaBeta](DLMF/MatrixArgument/GammaBeta.lean),
line 332. The undocumented instances are in `MatrixArgument/Zonal.lean`, lines 48–62.
Undocumented fields include the Painlevé equation/domain hypotheses, the coefficients
and error-control structures in `AsymptoticApproximations/ODE/Defs`, and the boundary
conditions in `AlgebraicAnalytic/Calculus/Defs`. Document the meaning of each assumption,
including why it is needed, rather than only restating its type.

Docstring presence is not the same as adequate documentation. Examples such as
`/-- pcfUTerm. -/`, `/-- pcfLogWedge. -/` and
`/-- regularizedGamma eq. -/` give little help beyond the declaration name.
Replace these with the coefficient formula's role and normalization, the logarithmic
sector's geometry, or the domain on which the two normalizations agree. Function and
continuation definitions deserve explicit branch conventions and exceptional values;
several existing module headers already explain these distinctions well.

The current top-level README inventory is historical: for example it lists 23 Gamma
submodules and 14 Bessel submodules, while these directories now contain 33 and 28 Lean
files. The opening status of this review also predates several acquisitions.
Keep historical round reports dated, and add a current structural index generated from
the source tree. `DLMF.lean` still has an AAR-only module title, and `DLMFMathlib.lean`
says its modules import Mathlib only despite its lean-codes imports; refresh those headers.

### Formatting and current linter output

The [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html)
recommends 100-character lines, spaces around infix operators and declaration punctuation,
and module documentation immediately after imports. The source scan finds 4,238 lines
longer than 100 characters under the library directories. Some large algebraic certificates
have thousands of characters on a single line. Dense forms such as `z^2*...` and
`f z=g z-g 0` also recur, especially in acquired chapters. Reformat those as the affected
files are split and reviewed.

The successful ordinary build replays 1,443 non-admission warnings in 125 project library
files, including 605 unused simp arguments, 271 unused/unreferenced-variable warnings,
155 tactic-sequencing warnings and 131 unreachable-tactic warnings, plus ineffective
tactics and deprecated syntax. These are concrete existing Mathlib-linter findings, not
only aesthetic suggestions. Remove dead tactics and obsolete simp arguments; use the
diagnostics to determine whether a hypothesis is redundant or only referenced implicitly.
Do not indiscriminately remove mathematical hypotheses or silence the linters.

Several recently acquired files also have very broad collections of tactic imports,
for example `Zeta/Polylog`. Audit them after extracting the lower layers, using the
project's import-minimization tooling where available. Their appearance alone is not
evidence that every listed import can be deleted.

### Suggested cleanup order and validation

1. Consolidate the confirmed repeated definitions and general helper proofs, repairing
   the seven new definitions-to-theorem imports while doing so.
2. Use the checked Mathlib/TauCeti replacements, and reorganize logarithmic connection
   proofs around their pole-free versions. Preserve branches, totalization and existing
   theorem interfaces; record new upstream adoption in `CREDITS.md` when implemented.
3. Split all 76 oversized files along mathematical boundaries. Promote reusable proof
   steps in the longest analytic proofs and isolate algebraic certificates.
4. Rename work-round modules and reusable declarations, make local helpers private,
   complete documentation, and clear the existing linter warnings. Regenerate the
   structural README inventory and enable the relevant style checks.

Review validation at source commit `0ae4729`:

- `lake build > /tmp/DLMF-build.log 2>&1` passed, 14,148 jobs.
- Compiled metadata covered all 25,724 explicit library declarations; the separate
  structure-field audit covered 205 fields.
- The thirteen checked replacement statements and ten definitional equalities compiled in
  temporary Lean probes using `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
- Axiom checks of the twelve named upstream/general results used in those probes found
  only the three standard axioms. No project-wide admission audit was performed.
- `python3 scripts/import_survey.py --baseline scripts/import_baseline.json` reported the
  ten baseline differences described above. No baseline was rewritten.
- No Lean library file, theorem statement, dependency pin or build setting was changed.
  The repository changes are this review and its JSON inventory.

### Complete list of files over 1,500 lines

- `DLMF/Struve/Asymptotics.lean` — 6,953 lines.
- `DLMF/Airy/Asymptotics.lean` — 5,819 lines.
- `DLMF/OrthogonalPolynomials/Integrals.lean` — 5,680 lines.
- `DLMF/Elementary/Hyperbolic.lean` — 4,772 lines.
- `DLMF/Confluent/Integrals.lean` — 4,449 lines.
- `DLMF/Elementary/Trigonometric.lean` — 3,865 lines.
- `DLMF/Gamma/IntegralRepresentations.lean` — 3,772 lines.
- `DLMF/Airy/ModulusPhase.lean` — 3,497 lines.
- `DLMF/Struve/Representations.lean` — 3,388 lines.
- `DLMF/ErrorFunctions/Integrals.lean` — 3,302 lines.
- `DLMF/Mathieu/Properties.lean` — 3,108 lines.
- `DLMF/ParabolicCylinder/UniformLG2.lean` — 3,052 lines.
- `DLMF/JacobiElliptic/SpecialValues.lean` — 2,997 lines.
- `DLMF/IncompleteGamma/Asymptotics.lean` — 2,991 lines.
- `DLMF/Legendre/Integrals.lean` — 2,774 lines.
- `DLMF/OrthogonalPolynomials/Series.lean` — 2,735 lines.
- `DLMF/Combinatorics/Permutations.lean` — 2,702 lines.
- `DLMF/OrthogonalPolynomials/Hahn.lean` — 2,683 lines.
- `DLMF/Selberg/Basic.lean` — 2,602 lines.
- `DLMF/ErrorFunctions/BoundsAsymptotics.lean` — 2,498 lines.
- `DLMF/Painleve/BacklundDLMF.lean` — 2,458 lines.
- `DLMF/Hypergeometric/Identities.lean` — 2,344 lines.
- `DLMF/Confluent/BasicProperties.lean` — 2,336 lines.
- `DLMF/Hypergeometric/Solutions.lean` — 2,322 lines.
- `DLMF/Legendre/Associated.lean` — 2,273 lines.
- `DLMF/Airy/Integrals.lean` — 2,208 lines.
- `DLMF/Confluent/IntegralRepresentations.lean` — 2,163 lines.
- `DLMF/Gamma/Multidimensional.lean` — 2,116 lines.
- `DLMF/BernoulliEuler/Zeros.lean` — 2,108 lines.
- `DLMF/Legendre/Continuation.lean` — 2,101 lines.
- `DLMF/Struve/AngerWeber.lean` — 2,064 lines.
- `DLMF/Airy/Scorer.lean` — 2,054 lines.
- `DLMF/Legendre/UniformCoordinates.lean` — 2,036 lines.
- `DLMF/Hypergeometric/FurtherTransformations.lean` — 2,002 lines.
- `DLMF/JacobiElliptic/Cyclic.lean` — 1,993 lines.
- `DLMF/CoalescingSaddles/DifferentialEquations.lean` — 1,985 lines.
- `DLMF/Gamma/Asymptotics.lean` — 1,980 lines.
- `DLMF/Airy/Relations.lean` — 1,956 lines.
- `DLMF/Confluent/Recurrence.lean` — 1,953 lines.
- `DLMF/Lame/FourierSeries.lean` — 1,946 lines.
- `DLMF/IncompleteGamma/SineCosine.lean` — 1,910 lines.
- `DLMF/Legendre/IntegralTools.lean` — 1,902 lines.
- `DLMF/Combinatorics/Stirling.lean` — 1,897 lines.
- `DLMF/BernoulliEuler/Generalizations.lean` — 1,884 lines.
- `DLMF/Combinatorics/PlanePartitions.lean` — 1,866 lines.
- `DLMF/NumberTheory/Asymptotics.lean` — 1,866 lines.
- `DLMF/Gamma/Integrals.lean` — 1,852 lines.
- `DLMF/CoalescingSaddles/CanonicalIntegrals.lean` — 1,845 lines.
- `DLMF/OrthogonalPolynomials/Differential.lean` — 1,838 lines.
- `DLMF/Combinatorics/PartitionIdentities.lean` — 1,837 lines.
- `DLMF/GeneralizedHypergeometric/Appell.lean` — 1,828 lines.
- `DLMF/Elementary/LambertW.lean` — 1,821 lines.
- `DLMF/ExpIntegrals/TransformTools.lean` — 1,815 lines.
- `DLMF/Weierstrass/Basic.lean` — 1,778 lines.
- `DLMF/Mathieu/Modified/CrossConnection.lean` — 1,764 lines.
- `DLMF/IncompleteGamma/Representations.lean` — 1,747 lines.
- `DLMF/Legendre/Zeros.lean` — 1,734 lines.
- `DLMF/OrthogonalPolynomials/BoundsZeros.lean` — 1,729 lines.
- `DLMF/Hypergeometric/Elementary.lean` — 1,702 lines.
- `DLMF/Legendre/IntegralRepresentations.lean` — 1,700 lines.
- `DLMF/Spheroidal/FerrersSeries.lean` — 1,679 lines.
- `DLMF/Gamma/BetaFunction.lean` — 1,676 lines.
- `DLMF/Theta/Products.lean` — 1,654 lines.
- `DLMF/Zeta/Hurwitz.lean` — 1,640 lines.
- `DLMF/Confluent/Zeros.lean` — 1,633 lines.
- `DLMF/Confluent/ParabolicCylinder.lean` — 1,623 lines.
- `DLMF/Airy/Zeros.lean` — 1,608 lines.
- `DLMF/Confluent/Asymptotics.lean` — 1,587 lines.
- `DLMF/OrthogonalPolynomials/QFamilies.lean` — 1,585 lines.
- `DLMF/Gamma/BarnesG.lean` — 1,580 lines.
- `DLMF/Zeta/IntegralReps.lean` — 1,575 lines.
- `DLMF/Mathieu/Modified/RadialSeries.lean` — 1,558 lines.
- `DLMF/Spheroidal/Spectrum.lean` — 1,558 lines.
- `DLMF/JacobiElliptic/Basic.lean` — 1,540 lines.
- `DLMF/ParabolicCylinder/Weber.lean` — 1,538 lines.
- `DLMF/Weierstrass/Relations.lean` — 1,503 lines.

## Foundational Basic layer (2026-10-30)

The foundational entry point is now `DLMF.Basic`. It imports the 59 area and subarea
`Basic.lean` entry points. Small collections remain directly in `Basic.lean`; larger
collections use descriptive leaves below `Basic/`. Substantive developments have names
such as `Airy.Properties`, `Bessel.RegularizedSeries`, `Confluent.KummerProperties`,
`Mathieu.FundamentalSolutions`, `Mathieu.SpectralExistence`, `Theta.SeriesAndZeros`,
`QHypergeometric.Convergence` and `IncompleteGamma.ContinuedProperties`.

The reorganization covers all legacy `Defs.lean` files and the suffix forms
`Painleve.SolutionsDefs` and `Spheroidal.FerrersDefs`. Chapter 1 and Chapter 2 subareas
use `Basic.lean`; larger Mathieu, Painlevé, Coulomb and coalescing-saddle collections
have descriptive leaves. Distinct Painlevé source normalizations remain in separate
files and retain their original namespaces and predicates. The spheroidal Ferrers
existence and characterization theorems are separated from the raw Ferrers data.

Definitions previously interleaved with theorem developments have been moved down
rather than copied. These include Gauss continuation data, Tricomi and incomplete-Gamma
functions, exponential-integral and Fresnel primitives, parabolic-cylinder functions,
Appell families and Euler branches, classical orthogonal polynomials, elliptic amplitudes,
Jacobi regularized functions, and Weierstrass lattice and invariant data. Definitions keep
their existing public names even when the appropriate file is in a different area.

A foundation may use another area's foundations. It may not import a DLMF theorem file,
including one in its own area. The import survey now checks the entire `Basic/` tree,
missing project modules and file cycles; old exceptions cannot bypass these checks.
`DLMF.Core.*` remains the permitted framework family. Imports of Mathlib, TauCeti,
lean-codes and `DLMFMathlib` remain governed by the existing dependency rules.

There is one new two-way area pair relative to the start of this reorganization:
`Confluent <-> ParabolicCylinder`. This records the existing two mathematical interfaces
at their foundational homes; the actual file graph remains acyclic. Area pairs alone
are not a layering violation. All foundational leaves are reachable from `DLMF.Basic`,
and all library modules remain reachable from the complete `DLMF` entry point.

The source and compiled preservation audit and complete module migration map are in
[OrganizationRound20261030.json](OrganizationRound20261030.json). Definition catalogues
and acquisition ledgers are refreshed to the relocated declaration sites. Importing an
old theorem-heavy `Basic` file may require an additional explicit theorem import; old
`Defs` paths and renamed theorem paths should be updated using the migration map.

The complete build passes (14,914 jobs), as do all 367 required strict Lean checks and
the compiled foundational-entry-point audit (120 project modules, no theorem modules).
The import policy passes seven positive and negative fixture checks. All 1,201 Lean
source files satisfy the 1,500-line limit; the largest library file has 1,454 lines.
The audit preserves all 25,382 public source declarations and all 3,484 definition
bodies. The only proof edits replace three uses of a private Mathieu adapter by Lean’s
`dite_eq_left`; the duplicate adapter is removed. Public declaration docstrings and
the axiom sets of all public source-range theorems are unchanged.

Both definition catalogues retain their mathematical text and ordering; 303 and 1,581
source links respectively are refreshed. All 10,703 DLMF tag entries retain their
declarations, equation numbers, kinds, axiom dependencies and proof statuses. The
organization itself removes no admissions and introduces none: the direct count remains
1,553, after the preceding nine-proof round.

The type audit distinguishes mathematical interfaces from raw expression hashes.
Narrower imports lead Lean to choose definitionally equal normed-ring and normed-space
instances; file moves also change hygienic names of bound universe parameters. The
organization report records exact baseline-hash reconstructions and kernel equality
checks for these elaboration differences.
The baseline stores expression hashes rather than every original type expression;
reconstructed comparisons supplement exact source preservation. Surviving old compiled
modules provide direct comparisons for the independently checked structural cases.

All 1,089 changed type fingerprints are accounted for: each reconstructed baseline
fingerprint matches and the corresponding type passes the kernel equality check (with
positionally matched bound universe parameters in the two generated Lamé cases). The
four generic Backlund cases also retain their original universe parameters.

## Comprehensive Mathlib-style review (2026-10-30)

The post-reorganization review is in [MathlibReview20261030.md](MathlibReview20261030.md),
with the full candidate lists and audit programs in
[MathlibReviewInventory20261030.json](MathlibReviewInventory20261030.json).
It covers all 1,199 library files and matches all 26,262 explicit named declarations to
compiled metadata. All declarations and 205 directly declared structure fields have
formal docstrings; no library file exceeds 1,500 lines, although 134 exceed 1,000.

The main verified findings are 341 individually removable binders in 291 admission-free
theorems, three further hypothesis simplifications checked in Lean, 27 pairs of identical
public definitions, and 80 exact upstream theorem-type matches (62 with accessible public
matches). Naming, semantic documentation, repeated proof families and near-limit files
still need attention. The report also lists the unchanged false admitted formulations
and distinguishes them from the pending Leibniz/Haar hypothesis questions.

The full build passes (14,914 jobs), as do the import and file-length surveys, every
narrowed-proof kernel check, the strict hypothesis experiments and a reduced-import
experiment. This review changes documentation only; it does not change statements,
proofs, imports, admission counts or the foundation reorganization.

## Review cleanup: statement corrections and shared APIs (2026-10-30)

This implements a first substantial batch from [the Mathlib-style review](MathlibReview20261030.md).
The review and its inventory remain a record of the state before these changes. The exact
renames, removed hypotheses and validation results are recorded in
[ReviewCleanup20261030.json](ReviewCleanup20261030.json).

The nine identified false admitted formulations have been corrected: Great Picard requires
positive comparison radii; the logarithmic product M-test gives local uniform convergence;
Cesàro regularity is restricted to nonnegative orders; the Liouville–Green asymptotic
normalization requires singular-endpoint conditions; the three even theta logarithmic
series use their shifted zero lattices; the multivariate elliptic mean expansion requires
compatible arguments; and the squared-argument Carlson RC identity excludes the negative
real cut. Two Leibniz statements now assume existence of the partial derivative, and Haar's
lemma assumes holomorphy of each comparison function. These additional hypotheses are
explained at the declarations and in [the errata report](reports/DLMFErrata.tex).

The corrected `symmetricEllipticR_half_hasSum_mean` has a proof from the existing Taylor expansion
and homogeneity theorem. Its nonempty-index condition follows from the nonzero mean.
The shifted theta radii now have nonnegativity, pointwise upper-bound and positivity lemmas.
The order-zero Cesàro mean is identified with the ordinary partial sum by a proved simp lemma.
The other corrected admissions remain explicit; correcting their mathematical statements
is separate from proving them.

Hypothesis cleanup removes 224 of the individually kernel-verified binders in the frozen
review: 212 propositional binders and twelve redundant typeclass assumptions. Further
simplifications derive continuity for entire primitives, absolute convergence of the
monomial series from its `HasSum` assumption, positivity of the mean's index count, and the
modulus instance for a Dirichlet-character conjugation wrapper. The two Wigner
`AtLeastTwo` numeral guards are retained, and the other audit candidates still require
caller or API review. The Jacobi value at one is now `jacobiPolynomialP_one`, without an
unnecessary positivity restriction on its first parameter.

All 76 lowercase predicate definitions identified by the review have been migrated to
Mathlib capitalization. In particular, the power-series evaluation predicate is now
`PowerSeries.HasSumAt`, which stores just convergence: complex summability already implies
norm summability. Its multiplication, power, sum and finite-product lemmas share this
single convergence hypothesis.

Canonical shared objects replace the copied definitions and proofs:

- `DLMF.Core.Framework` supplies the improper-integral and primitive definitions used by Airy.
- `Function.mulDerivMul` and `Function.oneSubMulDerivMul` provide scalar-generic differential
  operators in `DLMFMathlib.Analysis.Calculus.DifferentialOperators`.
- `ODE.wronskian` in `DLMFMathlib.Analysis.ODE.Wronskian` replaces the four ordinary
  two-function Wronskians; weighted uses share `ODE.sturmWronskian`. The spectral
  `wronskianC` retains its distinct multiplication convention.
- `periodicBernoulli` and `antiperiodicEuler` are the canonical periodic functions, with the
  original endpoint conventions. Their DLMF tags are attached at their definitions.
- The existing Carlson homogeneity theorem replaces its duplicate in `SymmetricSeries`.
- Mathlib supplies `Complex.sin_int_mul_pi` and `riemannZeta_four`; pinned TauCeti supplies
  `TauCeti.integrable_exp_neg_mul_abs`; lean-codes supplies `Complex.ofReal_cpow_eq_exp`.
  Local duplicate proofs and their callers have been migrated, with attribution in CREDITS.

The theta coefficient and lattice definitions now live in `Theta/Basic/PowerSeries`, and
Carlson's symmetric-integral definitions in `EllipticIntegrals/Basic/Symmetric`, exposed by
a new `EllipticIntegrals.Basic` umbrella. `DLMF.Basic` now imports 60 foundational entries.
These moves preserve the foundational import restrictions. The catalogues and acquisition
ledgers track the canonical names and locations.

Repeated proof families have been reduced using mathematical helper statements. Four
compositional shift identities shorten all twelve Jacobi quotient shift proofs. Two
finite-support lemmas replace 53 repeated zero-residual cases in thirteen Mathieu
small-parameter eigenvalue proofs; their nonzero coefficient calculations are retained.
The Jacobi file decreases from 1,242 to 1,107 lines, and Mathieu `SmallQ` from 1,384 to
1,222 lines. Remaining priorities include the restricted versus reciprocal-gamma
hypergeometric logarithmic connection proofs, the larger Jacobi coefficient certificates,
and the unprocessed hypothesis and development-prefix naming candidates. The review's
other long-proof and duplicate candidates are not claimed to be resolved by this batch.

Validation for this cleanup: the full build passes all 14,924 jobs, and all 281 changed
Lean files pass direct checks with both implicit-variable options disabled. The compiled
audit matches all 26,256 explicit named declarations and all 205 directly declared fields:
no missing or name-only docstrings, no remaining lowercase predicate definitions from the
flagged group, and no nonstandard axiom dependencies beyond the existing admissions.
The direct admission count is 1,552. All 13,353 checked catalogue/ledger/review source links
resolve, and acquisition-ledger regeneration is idempotent. The import survey reports no
new two-way area pairs, no forbidden foundational dependencies, no missing modules and no
file-import cycles. Every Lean file respects the 1,500-line limit. The errata PDF rebuilds
successfully with the reports' LuaLaTeX configuration.

## Parallel proof round after the review cleanup (2026-10-30)

The subsequent parallel proof round removes **70 direct admissions**, reducing the
cleanup baseline from **1,552 to 1,482**. The complete declaration inventory, source
hashes, axiom results and reproduction programs are in
[ProofRound20261030g.json](ProofRound20261030g.json). Its completed targets have no `sorryAx`
dependency; the compiled audit also records downstream theorems that become independent
without changing their proofs.

The work covers Fourier transforms of distributions and polynomial differential operators,
the derivative of the sign distribution, the nonregularity of Dirac delta, Gaussian
regularization, infinite products and the discriminant product formula. Calculus additions
include repeated primitives, differentiation of improper parameter integrals, normal-domain
integration in two and three dimensions, the Cauchy integral and a Poisson-kernel tail limit.
TauCeti supplies the Hermite oscillator equation and Hilbert basis after an explicit
normalization equality. Fabry's transformation and coefficient identities, the Stokes
transition limit and sign, and its first exact coefficient values are proved.

Later chapters gain both unit-argument contiguous hypergeometric recurrences, q-Karlsson–Minton
summations, an annular bilateral-series analyticity result, the one-phi-one sum, the Jackson
integral limit, q-Laguerre orthogonality and matrix Laplace-transform analyticity. The elliptic
proofs cover integral representations, the wave and Laplace equations, lemniscatic formulas,
addition and duplication, third-kind bounds, an interpolation integral, the ellipse perimeter
and endpoint-inclusive small-argument asymptotics. The Struve relative-error bound and
terminating Lommel expansion are proved, as are the multiple-series zeta formula and the
second zeta derivative at zero and the even-zeta summation 25.8.10.

Two acquired domains needed correction. Parameter analyticity for an ODE now requires a
connected spatial domain (`IsPreconnected D`); the corrected theorem remains admitted.
Fabry's coefficient identities now require `t ≠ 0`, and the corrected identities are proved.
Independent Lean counterexamples, importing no corresponding admitted theorem, are embedded
in the manifest. These are formalization corrections, recorded in category (c) of
[the errata report](reports/DLMFErrata.tex). The Struve bound needs only a positive lower
bound on the parameter distances; redundant non-pole and minimum-attainment hypotheses
have been removed. Three derived inequalities have likewise been removed from the
symmetric elementary addition theorem.

Shared APIs now cover iterated distribution derivatives, the cosine-squared substitution,
compact regions between continuous graphs, polynomially weighted hypergeometric coefficient
decay, and endpoint normalization independent of analytic-continuation existence. Four
canonical node-derivative declarations move unchanged into `SymmetricNodeDerivatives`,
avoiding a duplicate proof and an import cycle. A dedicated `RelativeBounds` module contains
the Struve estimate. The q-Laguerre proof uses a separate monomial orthogonality lemma; the
elliptic families share node-chain rules, root algebra and duplication coordinates.

Validation: the full project build passes **15,006 jobs**,
and all **43 changed Lean files** pass direct checks with
both implicit-variable options disabled. The compiled audit matches
**26,344 named declarations** and
all **205 directly declared fields**;
docstrings are present and informative, and no new nonstandard axioms are introduced.
All Lean sources respect the 1,500-line limit. The import survey reports no new two-way
area pairs, forbidden foundational imports, missing modules or file-import cycles.
Catalogue and acquisition-ledger links are refreshed, ledger regeneration is idempotent,
and the errata PDF rebuilds successfully.

The ledger resolver now distinguishes exact qualified source names from tagged suffixes,
so the continued incomplete-beta functions keep their own links rather than being redirected
to the similarly named `Real` functions. All 25 ledgers regenerate idempotently.

## Splitting the files at the length limit (2026-11-01)

Following [the status review](reports/MathlibReview.tex), the four files at or near the
1,500-line limit are split along their mathematical sections. Each original module is kept as
an umbrella that imports its pieces and keeps the original module docstring, so no importer
changes. Declarations, names, namespaces, statements and proofs are moved verbatim; each piece
has its own module docstring with a main-results list.

- `MatrixArgument/GammaBeta` (1,500 lines): `GammaBeta/LaplaceTransform` (§35.2),
  `CholeskyCoordinates`, `GammaIntegrals` (35.3.1, 35.3.2, 35.3.4 and the Laplace integrals over
  `Ω`) and `BetaIntegrals` (35.3.3, 35.3.6–35.3.8).
- `Zeta/Sums` (1,474): `Sums/ShiftedSeries` (25.8.1–25.8.3), `PowerSeries` (25.8.4–25.8.8) and
  `OddEven` (25.8.9–25.8.10).
- `QHypergeometric/BasicSummations` (1,463): `BasicSummations/OnePhiZero` (17.5.2–17.5.4 and the
  product continuation), `QGauss` (17.5.5, 17.6.1–17.6.3) and `Heine` (17.6.4–17.6.29). The four
  Heine-representation definitions move with their only users into `Heine`.
- `QHypergeometric/Calculus` (1,427): `Calculus/QBinomial` (17.2.6–17.2.40), `QDerivative`
  (17.2.41–17.2.44 and the limit `q → 1`) and `JacksonIntegral` (17.2.45–17.2.48). The
  q-derivative and Jackson-integral definitions move into the corresponding pieces.

The largest new file has 707 lines. No private declaration is used across pieces. Each piece
keeps the original file's import list; `lake shake` suggestions were not applied.

Validation: the full build passes 15,032 jobs; all 17 changed Lean files pass direct checks with
both implicit-variable options disabled; the direct `sorry` counts per file family are unchanged
(1, 0, 19, 0). The import survey reports no new two-way area pairs, forbidden foundational
imports, missing modules or file-import cycles, and all Lean sources are at most 1,500 lines.
Catalogue and ledger links into the moved declarations are remapped, and regeneration of all
ledgers is idempotent.

## Implicit binders, API generality and duplicates (2026-11-01)

The follow-up work requested after [the status review](reports/MathlibReview.tex).

- Binder cleanup. Explicit arguments that every caller can infer from a hypothesis or the goal
  are made implicit, and unused binders are removed, iterated to a fixpoint: two passes with
  141 edits and five further iterations with 77 edits, after which no candidate remains. Seven
  explicit binders are kept on purpose: the Wigner `ratFactorial`/`ratInvFactorial` `ofNat` lemmas, the four
  Mathieu `hasDerivAt_{zero,one}_in_{t,z}` lemmas and `abs_two_mul_cos_two_mul_le_add_one`,
  where the argument is used for rewriting or `simp` instantiation.
- API generality. `PowerSeries.HasSumAt` is generalized from `ℂ` to an `R`-algebra `A`; the
  multiplicative derivative operators `mulDerivMul` and `oneSubMulDerivMul` move to the root
  namespace with general coefficient rings.
- Duplicates. 55 exact copies of upstream (Mathlib or TauCeti) declarations are removed and
  their users redirected; 10 pairs of project definitions with identical bodies are
  consolidated into one canonical home (for example `NumberTheory.partitionsAtMost` into
  `Combinatorics.partitionCountAtMostParts`). Ledger links to removed copies now point to the
  upstream declarations. Left for review: single local copies of private upstream lemmas,
  pairs whose bodies agree only after unfolding (`arctanCutPlane`/`arcsinhDomain`), and `cbinom`,
  which could become `Ring.choose`.

## Removing development-round names (2026-11-01)

Declarations, files, tactic macros and section labels named after development rounds
(`p22R1_…`, `q2t_…`, `ei19c_…`, `P3qCeSe`, …) are renamed in Mathlib style. The full map is in
`reports/RenameMap20261101.tsv` (columns kind, old, new, note).

- 5,223 declarations are renamed: 3,486 of them become `private` and 177 were private
  already. A theorem is made private when it is untagged, carries no
  attribute and is used only in its own module. Eleven such helpers stay public because a
  public definition, instance or tactic macro in another module uses them.
- Camel-case theorem names become snake case (`mittag_leffler`, `residue_theorem`,
  `general_bailey_transform`, `IsPainleveVIOn.elliptic_form`, …), and single-letter helper
  definitions get descriptive names (the q-Gamma `D`/`K`/`L`/`G`/`T` become `logPartialSum`,
  …; Dixon's `H`/`Lh`/`P`/`K`/`Rh` become `wzCertificate`, …).
- `ModularForm.p3wJ` becomes `ModularForm.kleinJ`; rewrites that could now resolve to
  `DLMF.Weierstrass.kleinJ` are qualified.
- 53 files are renamed (for example `P3qCeSe` → `SmallQCeSe`, `S25bHurwitzCore` →
  `HurwitzEulerMaclaurin`, `T27aPrimeNumberTheorem` → `PrimeNumberTheorem`), with imports,
  module docstrings and catalogue links updated.
- Six primed duplicates of declarations available elsewhere are deleted and redirected.
  Left for review: 22 public primed wrapper/proof pairs (mostly Mathieu `BesselSeries`,
  `Connection` and `Integrals` forwarding to proof files), `strictMono_jacobiAmOfParameter'`, and some
  private primed duplicates. Area prefixes such as `airyDer_`, `kzt_` and `legFS_` are not
  round names and are kept.

## Module docstrings in Mathlib style (2026-11-01)

About 1,135 module docstrings are rewritten to the Mathlib layout: a title, a short
introduction naming the functions, DLMF sections and conventions, then `Main definitions`,
`Main results`, `Implementation notes` and `References` as applicable. History and process text
(dates, rounds, admission counts, "added", "acquired") is removed; conventions, branch choices,
statements stronger than DLMF, errata and references are kept. Umbrella files get a title and a
sentence; the MathlibCoverage pointer files are unchanged. Errors found on the way are fixed
(stale declaration names, wrong module pointers, wrong claims such as an unproved statement
called stronger than DLMF), and errata notes are surfaced from declaration docstrings into the
module docstrings. Declaration docstrings are untouched apart from one citation
(`barnesGSucc_eq_Gamma_mul`: DLMF 5.17.1, not 5.17.2). Open declaration-docstring items: 48
dated notes ("corrected 2026-10-22", "added on 2026-10-20") in 35 files, a copied docstring
(`lzero_ext_count`), a docstring naming a missing hypothesis (`associatedP_cosh_integral`),
citation mismatches (`sum_divisors_sq_dvd_moebius`, `mathieuSe_three_sub_isBigO` and
siblings, a "5.13.?" in `Gamma_mul_one_add_cpow_neg`), and admitted statements whose
docstrings do not say so (`det_hankel_*`, LambertW `exists_lambertBranchFamily`, three each in
Mathieu `Noninteger/Properties`, Spheroidal `FerrersProperties` and Selberg `Applications`).

Validation: the full build passes 15,032 jobs; `git diff --check` is clean; all 1,225 Lean
sources are at most 1,500 lines. The import survey reports no forbidden foundational imports,
missing modules or file-import cycles, and one new two-way area pair, AsymptoticApproximations
↔ Zeta: `Zeta.Riemann` imports `AsymptoticApproximations.Integrals.Basic` (the consolidated
`cbinom`), and `AsymptoticApproximations.Sums.PowerSums` imports `Zeta.Riemann`. The ledgers are
regenerated from a fresh tag dump (10,697 entries); every link resolves and regeneration is
idempotent.

## The Basic layer as the entry point for TauCeti and Mathlib (2026-11-01)

Following [the review of the Basic layer](reports/BasicLayerReview.tex), the foundational
files are reorganized so that they can be offered to the TauCeti and Mathlib communities on
their own. AGENTS.md now states the purpose and the content of the layer: the central
definitions of each chapter with their basic API (special values, symmetries, analyticity, the
defining equations and Wronskians, bridges to Mathlib and TauCeti), proved from foundational
imports only, with no admitted dependency.

Imports:

- `DLMF/Core/Framework.lean` is renamed `DLMF/Core/Basic.lean`; no declaration changes, and its
  36 importers are updated. It is now part of the foundational layer.
- `symmetricEllipticR` (DLMF 19.16.8), the only definition in a Basic file built on lean-codes
  (Carlson's `R`-function), moves unchanged to `DLMF/EllipticIntegrals/Symmetric.lean`, and
  `EllipticIntegrals/Basic/Symmetric.lean` imports Mathlib only. The import closure of
  `DLMF.Basic` dropped 183 lean-codes modules and now contains none.
- `scripts/import_survey.py` fails when a foundational file imports anything but Mathlib,
  TauCeti, `DLMFMathlib` or another foundational file, and when the closure of `DLMF.Basic`
  reaches a module outside those libraries.

Content: eight parallel agents, one per group of areas, moved central definitions into the
Basic layer unchanged and moved down their basic theorems, deleting them from the theorem
files; a few proofs were rewritten from foundational imports (for example the Gauss ODE on the
cut plane and Kummer's transformation via ODE uniqueness), and about 45 small facts were added
(values at `0`, parity, differentiability). The layer grew from 122 files with 15,265 lines,
1,233 public definitions and 180 public theorems to 225 files with 45,036 lines, 1,590 public
definitions and 1,656 public theorems. New Basic layers exist for Elementary, Constants, Zeta and
NumberTheory. Highlights:

- Ch. 4–5, 17: log/exp and general powers (§4.2), reciprocal and inverse trigonometric and
  hyperbolic functions with their DLMF branches, the Gudermannian, Catalan's constant, the real
  digamma, Barnes `G` (5.17.1–2) and Glaisher–Kinkelin, q-shifted factorials (17.2.2–26), the
  q-binomial and q-Gamma basics, q-exponentials and q-trigonometric functions, q-Appell.
- Ch. 6–8, 12–13: Kummer's ODE, transformation, contiguous relations and analyticity; Whittaker
  `M`, `W`; the series, derivatives and segment integrals of erf, Dawson, Fresnel, Ein, Si, Cin;
  the inverse error functions and Voigt functions; the real incomplete beta function; Weber's
  equation, recurrences, Wronskians and connection formula for `U`, `V`.
- Ch. 9–11, 33: the Airy Maclaurin series, Wronskians, connection formulas, modulus and phase
  and Scorer functions, now independent of the 137-module stack that `Airy.Equation` needed;
  Bessel's equation, recurrences, continuity in the order and Wronskians for `J`, `Y`, `I`, `K`,
  the Hankel functions; Anger, Weber and Lommel functions; Coulomb normalizations.
- Ch. 14–16: the Gauss series, ODE, Kummer solutions and Wronskians, parameter analyticity and
  cut-plane continuation; the generalized hypergeometric §16.2 basics and Meijer `G`; `legendreQ`,
  the associated Legendre and Ferrers functions, conical functions, spherical harmonics, and
  Legendre's and Ferrers' equations.
- Ch. 18, 34: `IsOrthogonalPolynomials` with the three-term recurrence and Christoffel–Darboux,
  norms and kernels, the Askey scheme and q-families, associated, Pollaczek and Bessel
  polynomials, Mathlib bridges for Hermite, shifted Legendre and Chebyshev `U`; the 3j selection
  rules.
- Ch. 19–23: the Legendre-form and Bulirsch integrals with 19.2.8–9, the elementary symmetric
  integral facts, the inverse Jacobian functions, Jacobi's `ε` and `Z`, Glaisher's relations,
  theta series, quasi-periodicity and analyticity (§20.2), Riemann-theta convergence and the
  genus-one reduction (§21.2), all of §23.2, and the modular functions (`kleinJ`,
  `modularLambda`, `dedekindSum`).
- Ch. 24–27: higher-order Bernoulli and Euler polynomials, Genocchi and tangent numbers, the
  §24.2 generating functions; ξ, χ, the Stieltjes constants, Riemann–Siegel `θ` and `Z`, the
  construction of `hurwitzZetaComplex`, polylogarithm and Lerch `Φ`; lattice-path numbers, signed
  Stirling numbers, permutation statistics, partition, composition and plane-partition counts;
  all of §27.2, Dirichlet characters, Ramanujan and Gauss sums, `ramanujanTau`.
- Ch. 28–32, 36: the Mathieu fundamental solutions, Wronskian, Floquet criteria and
  eigenfunction basics; the whole of Heun §31.2; the spheroidal and Lamé equation forms; the
  Painlevé alternative forms and coalescence cascade (`Painleve/Equations.lean` keeps only its
  admitted results); the coalescing-saddle symmetries.

Renamed modules: `DLMF.Core.Framework` → `DLMF.Core.Basic`; `DLMF.Elementary.LogExpBasic` →
`DLMF.Elementary.Basic.LogExp`; `DLMF.Heun.Equation`, `DLMF.Mathieu.FundamentalSolutions`,
`DLMF.RiemannTheta.Convergence` and `DLMF.Weierstrass.LatticesAndSigma` move below their areas'
`Basic/` directories. The former single-file `Polylog.Basic` and `BernoulliEuler.Basic` are now
umbrellas, so their module names are unchanged. `Airy.Properties`, `Bessel.SecondKind`,
`Elliptic.Jacobi` and `Zeta.HurwitzEulerMaclaurin` remain as thin entry modules for their
importers.

Left for review:

- Overlapping definitions: three polylogarithms (`Polylog.polylogSeries`, `Zeta.polylog`,
  `Polylog.Real.dilog`); two `kleinJ` (`ModularForm.kleinJ` in `DLMFMathlib`,
  `Weierstrass.kleinJ`); `completeEllipticK` in JacobiElliptic beside its siblings in
  EllipticIntegrals; spherical harmonics in `SphericalHarmonics.Basic` and
  `Legendre.Basic.Harmonics`; `jacobiPolynomialP` and the matrix-argument `matrixJacobiP`;
  `arctanCutPlane` and `arcsinhDomain`; `hurwitzZetaComplex` still in namespace `DLMF.Confluent`.
- Duplicate lemmas: private copies of general power-series, continuity and Gamma/Pochhammer
  helpers (`besselBasic_*`, `airyBasic_*`) that should move to `DLMFMathlib`;
  `airyRot_neg_connection_*` and `airyDer_*_ofReal_im` duplicating the new Basic Airy results; `half_ne_neg_nat`,
  `three_half_ne_neg_nat`, `pochhammer_succ_left`, `Gamma_one_half_eq_sqrt` in several areas.
- Not moved because the proofs are deep or admitted: the Lambert `W` definitions (admitted
  existence), the Laguerre, Jacobi and Gegenbauer recurrences, the Legendre and Kummer
  Wronskians, the Struve §11.2 series, the incomplete gamma §8.2 results, θ zeros (triple
  product), Mathieu results needing Hartogs or the spectral stack.

Validation: the full build passes 15,226 jobs. All 6,672 constants defined in foundational
modules depend only on `propext`, `Classical.choice` and `Quot.sound`, and all 1,754 DLMF-tagged
declarations there are proved. The project-wide count of direct admissions is unchanged at
1,482. The import survey reports no foundational or closure violations, missing modules or
file-import cycles; its only new item is the AsymptoticApproximations ↔ Zeta pair recorded
above. All Lean sources are at most 1,500 lines, `git diff --check` is clean, the ledgers are
regenerated from a fresh tag dump (10,698 entries) and regeneration is idempotent, and every file
link in the Markdown catalogues resolves.

## Consolidation of overlapping definitions (2026-11-01)

These follow the overlap list above; the renames and removals are rows of
`reports/RenameMap20261101.tsv`.

- `hurwitzZetaComplex` moved from namespace `DLMF.Confluent` to `DLMF.Zeta` (its file,
  `DLMF.Zeta.Basic.Hurwitz`, is unchanged), with a new docstring.
- `AsymptoticApproximations.cbinom` is removed; its uses (binomial series coefficients of §2.3,
  the Euler–Maclaurin form of `ζ`, the power-sum expansion) now use Mathlib's `Ring.choose`,
  with `Ring.choose_eq_descPochhammer_div` from `DLMFMathlib.RingTheory.Binomial` where a proof
  needs the falling factorial. `Zeta.cbinom_one` is replaced by `Ring.choose_one_right`.
  `Zeta.Riemann` no longer imports `AsymptoticApproximations.Integrals.Basic`.
- Klein's invariant: `ModularForm.kleinJ = E₄³/(E₄³ - E₆²)` in `DLMFMathlib` is the one
  definition. `Weierstrass.kleinJ` (the theta formula 23.15.7, a function on `ℂ`) is removed and
  23.15.7 is now the theorem `Weierstrass.kleinJ_eq_jacobiTheta` on `ℍ`, proved through the
  lattice form 23.19.3 and the Eisenstein series. `Weierstrass.kleinJ_smul` duplicated
  `ModularForm.kleinJ_smul`, which now carries the 23.18.4 tag. The statements of
  `kleinJ_special` (now at `upperHalfPlaneI` and `upperHalfPlaneRho`) and
  `isModularFunction_kleinJ` (for `kleinJ ∘ ofComplex`) changed accordingly; the other `kleinJ`
  theorems keep their statements. `Weierstrass.Basic.Modular` imports the `DLMFMathlib` file, so
  `kleinJ` stays in the closure of `DLMF.Basic`.
- Polylogarithm: `Zeta.polylog` is the canonical polylogarithm and `Zeta.polylogSeries`
  (renamed from `polylogSeriesC`) the canonical series 25.12.10. `Polylog.polylogSeries` of
  natural order is removed; the theorems of the `Polylog` area now speak of
  `Zeta.polylogSeries (n : ℂ)`, using the new `polylogSeries_natCast`, `polylogSeries_ofNat`
  and `polylogSeries_zero_arg` of `Zeta.Basic.Polylog`. The real integral forms
  `Polylog.Real.dilog` and `Polylog.Real.trilog` remain as the real functions, bridged by
  `Zeta.polylog_two_ofReal_eq_dilog` (made public, renamed from the private
  `polylog_two_ofReal`), and
  `Zeta.polylog_natCast_eq_polylogSeries` identifies `Li_n` with the series on the closed disk.

## Remaining overlaps and shared helpers (2026-11-01)

These are rows of `reports/RenameMap20261101.tsv` as well.

- `completeEllipticK` and `completeEllipticKPrime` (complete integrals as functions of the modulus `k`) moved
  from `DLMF.JacobiElliptic` to the new foundational file `DLMF.EllipticIntegrals.Basic.Complete`
  in namespace `DLMF.EllipticIntegrals`. `EllipticIntegrals.Basic.Legendre` still uses
  `jacobiComodulus`, so EllipticIntegrals ↔ JacobiElliptic is a new two-way area pair.
- Not duplicates, now cross-referenced in docstrings: `MatrixArgument.matrixJacobiP` and
  `OrthogonalPolynomials.jacobiPolynomialP`; the spherical harmonics of `SphericalHarmonics.Basic`
  and `Legendre.sphericalHarmonic`. `arcsinhDomain = arctanCutPlane` is the new theorem
  `arcsinhDomain_eq_arctanCutPlane` (`rfl`).
- General helpers moved to `DLMFMathlib`: power-series lemmas
  (`HasFPowerSeriesOnBall.deriv_ofScalars` and four others) to
  `Analysis.Analytic.OfScalarsDeriv`; the noninteger-complement lemmas to
  `Analysis.Complex.NonInteger` (namespace `Complex`, with the new
  `three_div_two_ne_neg_natCast`); parameter continuity of `dslope` and of dominated `tsum`s to
  `Analysis.Complex.ParameterContinuity`; the `1/Γ(a + n)` bounds to
  `Analysis.SpecialFunctions.Gamma.Bounds`. The private `besselBasic_*` and `airyBasic_*`
  copies in the Bessel and Airy Basic files are removed, and `Bessel.Basic.SecondKind` no longer
  imports a Hypergeometric file.
- `DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values` no longer imports
  `DLMFMathlib.Analysis.Complex.BarnesResidue`, which depends on lean-codes; `analyticAt_Gamma`
  proves its open-set step directly. Basic files may now import `Values`.
- `Gamma_add_nat_eq_pochhammer_mul_Gamma` (from `DLMF.Gamma`) and `pochhammer_ne_zero_of_re_pos` (from
  `DLMF.OrthogonalPolynomials`) moved to `DLMF.Hypergeometric.Basic.Pochhammer`.
- Removed duplicates: `Gamma.poch_succ_left`, `Gamma.poch_succ_left'`, the `half_ne_neg_nat`
  family (four copies), `Confluent.Gamma_one_half_eq_sqrt`, `airyRot_neg_connection_ai/bi`,
  `airyDer_ai/biDeriv_ofReal_im`, the private copy of `jacobiThetaOneTau_zero` in
  `Theta.Identities` (the public one moved to `Elliptic.Basic.ThetaPeriodicity`), the
  `Lame`/`JacobiElliptic` continuity lemmas for real `sn`, `cn`, `dn` (now
  `Real.continuous_jacobiSnOfParameter`, `…Cnm`, `…Dnm` and `Real.jacobiSnOfParameter_zero` in
  `Elliptic.Basic.Jacobi`), and the wrapper `OrthogonalPolynomials.deriv_kummerM_regular` of
  `Confluent.deriv_kummerM` (DLMF 13.3.15).

## Project-wide proof round (2026-11-02)

Ten agents with disjoint directories, prioritized by leverage (admitted declarations on which
otherwise proved results depend) and by how recently an area was acquired; the older areas (Airy,
Legendre, IncompleteGamma, PCF, Struve, Confluent and others, about 175 admissions after fourteen
rounds) and AAR-only items were deferred. Source admissions: 1,482 → 1,409. No statement was
changed except 33.6.5 below; all new theorems use only the standard axioms.

- AlgebraicAnalytic 180 → 167: Laurent's theorem 1.10.6 and the §1.10(iii) consequences,
  `IsSimpleClosedContour.rouche` (via the new `DLMFMathlib.Analysis.Complex.RoucheFilledHull`,
  Rouché on TauCeti's filled hull), second-order ODE existence on simply connected domains (TauCeti's
  Riemann map and the new `DLMFMathlib.Analysis.ODE.BallLinear`) and 1.13.8, kernel integrals
  1.15.12–13, 1.15.16, two summability results. New `DLMFMathlib.Analysis.Complex.LaurentAnnulus`.
- AsymptoticApproximations 99 → 89, CoalescingSaddles 35 → 33: 2.6.40, 2.5.48–49, the Bleistein
  transform 2.3.24, rotated Watson, Liouville transformation 2.8.1–4, 2.11.10, §2.9(i), 36.9.1–2.
- Elementary 45 → 34: `exists_lambertBranchFamily` proved by an explicit construction (new
  `Elementary/LambertW/BranchConstruction.lean`, Mathlib-only: the inverse of `w ↦ w + log w`
  on the slit plane, real inverses on the cut), freeing the Lambert W results that depended only on
  it; 4.13 special values and asymptotics, 4.34.8–14.
- EllipticIntegrals 142 → 134: 19.11.1–2, 19.14.4–6 and 19.14.8 (freeing 19.14.7, 9, 10),
  19.29.19 (with a stronger form without the integrability hypothesis), 19.29.23, two 19.20.8 cases.
- Mathieu 140 → 139: `mathieuNormalSegment_real` (§28.12(i)), freeing results on stability and on
  the modified functions; new `Noninteger/RealContinuation.lean`, and `Noninteger/ExpSeries.lean`
  split unchanged from `Properties.lean`.
- QHypergeometric 85 → 81, QSeries 1 → 0: Ramanujan's 1ψ1 sum (new `QSeries/RamanujanPsi.lean`,
  Ismail's proof), 17.8.2, 17.13.3–4. GeneralizedHypergeometric unchanged: the cut-plane continuation
  `principalContinuation_exists` is the main blocker (estimated 2,000 lines).
- Coulomb 49 → 42: 33.14.7, 33.14.15 (hydrogen orthonormality), 33.16.2, 33.16.5, 33.16.7.
  Wigner and matrix argument unchanged (blockers: Whipple 4F3, Zeilberger certificates, 35.4.6).
- Weierstrass 35 → 27: 23.12.1–4, 23.6.27–29, §23.5(ii) `IsRectangular.e_two_g₃`.
- Combinatorics 36 → 33, Partitions 3 → 1: Ramanujan congruences mod 5 and 7 (new
  `NumberTheory/RamanujanCongruences.lean`), 26.10.8 via Gauss's identity (new
  `Combinatorics/PartitionIdentities/GaussIdentity.lean`), 26.9.10, 26.14.4.
- Spheroidal 33 → 31, Lamé 41 → 40: 30.5.1 (with a stronger form), 30.11.3, §29.6(i)
  `lameEc_even_fourierA_eq_zero` (moved unchanged to `Lame/Polynomials/Series.lean`).

Statement correction (user decision): `hasSum_coulombHPlus_log` and `hasSum_coulombHMinus_log`
(33.6.5) gained the hypothesis `η ≠ 0`; at `η = 0` Lean's right-hand side is `0` while the series is
not (mpmath). Recorded in `reports/DLMFErrata.tex` (b). A pole-free form valid for all real `η` is a
candidate for the next Coulomb round.

Next-round leads: the residue at a double pole (unlocks three Chapter 2 residues); the Laurent and
Darboux items of Chapter 2 now that Laurent's theorem is proved; θ₃² as a Lambert series from 1ψ1
(sums of squares 27.13); cot-series Liouville infrastructure (Jacobi Fourier series 22.11, partial
fractions 22.12); the Jordan curve theorem for the argument principle; Lambert W into the
foundational layer (its construction is now Mathlib-only); the pfq continuation.

## Stronger forms, line wrapping and Lambert W in the foundational layer (2026-11-02)

- Where a proof used fewer hypotheses than its statement (`have _ := h` patterns), 34 theorems
  `foo'` were added with the unneeded hypotheses dropped, the same tags and a "stronger than DLMF"
  docstring; `foo` is proved from `foo'`, with unused binders prefixed by `_`. Rows of kind
  `statement` in `reports/RenameMap20261101.tsv`. Points to note: the compEllInt/incEllInt bridges to
  `R_F`/`R_D` without the modulus hypothesis (branch conventions), Hurwitz zeta at `a = -m`
  (Lean's totalized function), Lerch without the admissibility hypothesis, and the spheroidal
  eigenvalue for `m > n` (no longer DLMF's `λ^m_n`).
- All Lean lines of `DLMF/`, `DLMFMathlib/` and the root files are at most 100 characters.
  Statements written on one dense line still break at awkward places in some files.
- Lambert W moved to the foundational layer: `Elementary/Basic/LambertWConstruction.lean` (was
  `Elementary/LambertW/BranchConstruction.lean`) and `Elementary/Basic/LambertW.lean` (was
  `BranchesAndCalculus.lean`); the asymptotic-coefficient definitions went to the theorem-layer file
  `Elementary/LambertW/Asymptotics.lean`.
- `reports/BasicSynopsis.tex`: a chapter-by-chapter mathematical synopsis of the
  foundational layer.

## Second project-wide proof round (2026-11-02)

Ten agents with disjoint directories. Source admissions: 1,409 → 1,336. No statement was changed;
all new theorems use only the standard axioms.

- GeneralizedHypergeometric 93 → 86: `principalContinuation_exists` proved (new
  `GeneralizedHypergeometric/Basic/PrincipalContinuationExistence.lean`: induction on `q` through Euler's
  integral 16.5.2, contiguous relations for the other parameters, values on the cut by a rectangle
  contour shift), with 16.8.3 and 16.8.5 (stronger forms without the lower-parameter hypothesis),
  16.3.1, 16.3.7, 16.12.2 on the cut plane and analyticity on the cut plane.
- AlgebraicAnalytic 167 → 152: Lagrange inversion, Lagrange–Bürmann and the extended inversion
  formulas 1.10.12–17, the Weierstrass product 1.10.22, Mittag-Leffler 1.10.25, even and odd parts
  1.12.23–24, kernel integrals 1.15.20, 1.15.23, 1.15.42–43, the implicit function theorem. New
  `DLMFMathlib.Analysis.Complex.{LagrangeInversion, MittagLeffler}` and
  `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.OneSubCosIntegral`.
- AsymptoticApproximations 89 → 79: residues at simple and double poles (new
  `Mellin/Residues.lean`), 2.5.11, 2.5.14 (uniform Stirling on vertical lines), 2.5.25, 2.5.27,
  2.5.46–47, the Laurent expansion and Darboux's method 2.10.25–29, 2.10.31, 2.10.34–35.
- JacobiElliptic 28 → 19, Weierstrass 27 → 25: a cotangent Eisenstein series with a Liouville-type
  uniqueness theorem (new `JacobiElliptic/EisensteinCotSeries.lean`) gives the partial fractions
  22.12.4, 7, 10, 13, the Fourier series 22.11.3, 6, 9, 12, 22.16.9 and 23.8.3–4.
- Elementary 34 → 26, Zeta 42 → 41: Lambert's continued fractions 4.25.1, 4.39.1, the exponential
  fractions 4.9.3–4 (new `Elementary/OddContinuedFraction.lean`), 4.38.2–3, 25.11.42.
- QHypergeometric 81 → 73: 17.6.5, Heine's second and third transformations 17.6.7–8, 17.7.1–2
  (new `QHypergeometric/TwoPhiTwoSums.lean`, with 17.7.3 moved unchanged), 17.9.1, 17.9.19–20.
- NumberTheory 36 → 32: θ² as a Lambert series from 1ψ1 and `r₂(n) = 4(δ₁(n) − δ₃(n))`
  27.13.6–7 (new `NumberTheory/ThetaSquareLambert.lean`), the Möbius limits 27.11.13–14 (new
  `NumberTheory/Asymptotics/MoebiusSums.lean`). `Chebyshev.psi_isEquivalent` and
  `theta_isEquivalent` in `DLMFMathlib.NumberTheory.PrimeNumberTheorem` are now public.
- Coulomb 42 → 38: 33.6.5 adapters, analyticity 33.2(ii)–(iii), and the pole-free forms
  `hasSum_coulombHPlus_log_recipGamma`/`…Minus…` valid for all `η` (checked with mpmath).
- Legendre 33 → 31, IncompleteGamma 36 → 35: 14.3.19, 14.20.9, §8.27(i).
- Airy 36 → 34: 9.13.31 (new `Airy/GeneralizedFinitePart.lean`) and the Bi′ error bound of §9.7(iii)
  (new `Airy/Asymptotics/DerivativeErrorBounds.lean`).

Not covered this round: Mathieu, EllipticIntegrals, Painlevé, Lamé, Heun, Spheroidal.

Leads: 2.5.41 contour shift (half done; unlocks 2.5.42–44, 2.5.15); 17.6.4 by a two-step
continuation (proved with `|b| < 1`); analyticity of `gammaUniformC k` at 0 (three IncompleteGamma
targets); 14.3.17 by the 14.3.19 template; Pincherle for 8.9.2/8.19.17 with complex `a`; Ai′ error
bound 9.7.17 in the third sector; 23.10.11–12 and 23.17.3–5; the Lambert W series 4.13.6 needs a
continuation of `w(t)` to the disk of radius `2√π`. Possible overlap to review:
`DLMFMathlib.Analysis.Complex.LagrangeInversion` (residue form) against `LagrangeBurmann`
(derivative form). The existence of the pFq continuation is now proved; whether the definition and
existence can move to the foundational layer depends on the imports of the new file.

## pFq existence in the foundational layer, namespace policy and upstream bridges (2026-11-02)

- The existence and analyticity of the principal continuation of `q+1Fq` for all complex
  parameters are now foundational:
  `DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence` holds
  `principalContinuation_exists`, `regularizedGeneralizedHypergeometric_eq_original` and
  `analyticOnNhd_regularizedGeneralizedHypergeometric` (moved unchanged from the deleted
  `ParameterAndSeriesProperties`). Its supporting modules moved with it:
  `DLMF.Hypergeometric.{SeriesProperties, Series, Generalized, GeneralizedCalculus,
  GeneralizedIntegral}` became `DLMF.Hypergeometric.Basic.{SpecialValues, RealPochhammer,
  GeneralizedEquation, GeneralizedCalculus, GeneralizedIntegral}`.
- Namespace policy recorded in AGENTS.md ("Namespaces and upstream functions"): every
  declaration under `DLMF/` is in `DLMF.<Area>`; DLMFMathlib uses Mathlib namespaces; three
  patterns for functions that exist upstream (checked pointer, own definition plus bridge,
  thin wrapper). The survey of upstream namespaces is
  [reports/UpstreamNamespaces.tex](reports/UpstreamNamespaces.tex).
- The Gamma area (113 declarations in `Real`, `Complex`, `MeasureTheory`) moved into
  `DLMF.Gamma` and `DLMF.Gamma.Real`; `tendsto_ordinaryHypergeometric_nhdsWithin_one` moved
  into `DLMF.Hypergeometric`; the `stRem_*` and `dblZero_*` helpers in DLMFMathlib became the
  namespaces `StieltjesRemainder` and `DoubleZeroSqrt` (the `AnalyticAt.dblZero_*` dot lemmas
  keep their names). All renames are rows of `reports/RenameMap20261101.tsv`.
- New bridges: `DLMF.Bessel.re_besselI_ofReal` and `besselI_ofReal` to TauCeti's
  `Real.besselI` (foundational, `DLMF/Bessel/Basic/RealModified.lean`), and
  `Real.logIntegralLi_eq_logIntegralLi_two_add_logIntegral` to `TauCeti.Real.logIntegral` (theorem
  layer, `DLMF/ExpIntegrals/AnalyticProperties.lean`; a foundational proof needs the
  derivative of `li` from foundational imports).
- Full build green (15,304 jobs); tag dump unchanged (10,744 entries, no item lost).

## Correction of `xPlusDistrib` and 1.16.21 (2026-11-02)

The definition `DLMF.AlgebraicAnalytic.xPlusDistrib` and the statement
`xPlusDistrib_eq_iterDeriv` (1.16.21) contained `(ascPochhammer ℝ n).eval (α + 1) ⁻¹`, which
Lean parses as evaluation at `(α + 1)⁻¹`, not as the reciprocal `1/(α+1)ₙ` of DLMF (the two are
equal by `rfl`). A counterexample at `α = -3/2`, `n = 2` showed the old statement false. Both
now read `((ascPochhammer ℝ n).eval (α + 1))⁻¹`, names and tags unchanged, and 1.16.21 is
proved (axioms: propext, Classical.choice, Quot.sound). The correction was approved by the
user.

## Correction of 25.11.37 (2026-11-02)

`DLMF.Zeta.hasSum_hurwitzZeta_log_gamma` assumed real `a ≥ 1` and
`exp_tsum_hurwitzZeta_eq_prod_gamma` assumed `Re a ≥ 1` (with a `Summable` claim). At `a = 1`
each term of `∑ (-1)^{k+1}/(k+1) ζ(n(k+1), a)` has norm at least `1/(k+1)`, so the series
converges only conditionally and Lean's unconditional `HasSum`/`Summable` fail; a compiled
counterexample (`not_summable_hurwitzZeta_log_gamma_one`) is in the round-3 scratch notes. Both
hypotheses are now strict (`1 < a`, `1 < a.re`), names and tags unchanged; both remain
admitted. The correction was approved by the user.

## Third project-wide proof round (2026-11-02)

Ten agents with disjoint directories. Source admissions: 1,336 → 1,275 (with the proof of 1.16.21
after the `xPlusDistrib` correction). Apart from the two approved corrections above, no statement
was changed; all new theorems use only the standard axioms. Unused hypotheses were removed in
primed stronger forms (`arctan_general_integral'`, `arctanh_path_values'` and others below).

- ParabolicCylinder 19 → 18: `parabolicCylinderU_chebyshev_infinite` (§12.20), with the new
  `DLMFMathlib/Analysis/SpecialFunctions/ChebyshevSeriesDecay.lean`.
- Mathieu 139 → 137: `infinite_hillDiscriminant_eq` (§28.29(iii)) and
  `charExp_set_infinite_discrete` (§28.2(v)), with the new
  `DLMFMathlib.Analysis.Complex.EntireFiniteZeros` and `DLMFMathlib.Analysis.ODE.PerturbedOscillator`.
- AlgebraicAnalytic 152 → 142: 1.10.20 (`prod_mtest_log`), regularity of Cesàro `(C, α)` means
  (§1.15(ii)), Cesàro and Abel means of integrals (§1.15(iv)), 1.18.55, 1.16.20–21 and the Mellin
  transforms of `arctan`, `arccot` and `log(1 + 1/x)` (Table 1.14.5).
- Weierstrass 25 → 21: 23.10.11–13 (with primed forms) and 23.17.4. JacobiElliptic 19 → 17:
  22.16.7–8 (new `JacobiElliptic/AmplitudeExpansions.lean`).
- EllipticIntegrals 134 → 125: 19.25.32–34 (moved unchanged to the new
  `EllipticIntegrals/SymmetricInverseJacobi.lean`, primed forms for 19.25.32–33), 19.2.15,
  §19.2(iii), 19.14.1–2, 19.6.2 and 19.12.7.
- AsymptoticApproximations 79 → 74: the Laplace inversion 2.4.2–3, 2.5.41, 2.10.4–5, §2.10(i) and
  the Borel–Ritt theorem of §2.1(iii) (with a primed form), with the new
  `DLMFMathlib/Analysis/Fourier/DirichletKernel.lean`.
- GeneralizedHypergeometric 86 → 80: 16.3.2–4, the singularities of the ODE in §16.8(i) (both with
  primed forms) and Dixon's sum 16.4.5 in the terminating even case. Wigner 34 → 33: 34.3.4 in the
  even case, from Dixon's sum.
- QHypergeometric 73 → 66: 17.6.4 and its companion (moved to the new
  `QHypergeometric/BasicSummations/HeineParity.lean`), 17.6.26, 17.6.28 with its parameter limit,
  and 17.7.3.
- BernoulliEuler, NumberTheory, Elementary and Zeta 156 → 147: the series for `B₂ₙ` 24.8.6–8 from
  Mathlib's level-one Eisenstein series and their `q`-expansion, Jacobi's four-square formula
  (§27.13(iv); new `NumberTheory/ThetaFourthPowerLambert.lean`), 4.23.1–3, 4.37.1 and 4.37.3 (new
  `Elementary/PathLifts.lean`).
- Heun 26 → 21: 31.7.4 and the kernel equations 31.10.1–6, 31.10.12–18 and 31.10.20–21, all with
  primed forms (new `Heun/IntegralPath.lean`,
  `DLMFMathlib.Analysis.Calculus.Deriv.CompCurve` and
  `DLMFMathlib.MeasureTheory.Integral.PathParametric`).

Unchanged: Spheroidal, Coulomb, Theta, RiemannTheta, MatrixArgument, Painlevé and Lamé.

New area imports: AlgebraicAnalytic → Bessel, AsymptoticApproximations → Gamma and → BernoulliEuler,
Wigner → GeneralizedHypergeometric and NumberTheory → Theta. The import survey reports no new
two-way pair apart from Elementary ↔ IncompleteGamma, which awaits acceptance into the baseline.
The errata report was brought up to date with the dump: 20 entries listed as admitted are now
proved, and the names removed in the 2026-11-01 renaming pass were replaced.

Suspected false statements (no counterexample yet, argument only):
- 2.4.9 `haar_isLittleO_pow`: the boundary terms seem to prevent the stated little-o bound.
- `heun_kernel_example₁_pde`, `heun_kernel_example₂_pde`: they appear to need `γ, δ ∉ −ℕ`.

Leads and blockers: 9.7.17 in the third sector; 14.3.17 (about 400 lines by the 14.3.19 template);
8.9.2 with complex `a` needs the Scott–Wall parabola theorem; 8.17.22 needs the Gauss continued
fraction beyond `x < 1/2`; `gammaUniformC` needs the Stirling coefficients; the Mathieu `QsC`
construction by a conformal map; 23.17.3 needs Γ(1/3) (23.5.9) and 23.17.5 needs λ to order `q⁸`;
23.6.30–35 are feasible but long; 22.10.4–9 need joint analyticity in `k`; Cauchy principal-value
theory for many of 19.x, and 19.9.1 needs the sharp limit of `K − log(4/k′)`; 2.5.6–7 need a
rectangle residue theorem (they unlock 2.5.42–43), and `DirichletKernel` may give the Fourier and
Laplace inversion admissions of Chapter 1; 16.8.11 needs confluence domination and 16.4.6–8 Watson
and Whipple infrastructure; the arccosh branch 4.37.2 needs smooth gluing; 29.12.13 is feasible but
long; MatrixArgument needs zonal polynomials.

After the round `DLMF/AlgebraicAnalytic/Complex/Functions.lean` exceeded the 1,500-line limit;
§1.10(ix)–(xi) (infinite products, partial fractions, generating functions) moved unchanged to the
new `DLMF/AlgebraicAnalytic/Complex/InfiniteProducts.lean`. The two Lagrange inversion files do not duplicate
each other; their `lagB_` prefix is not Mathlib style.

## Namespaces, spelled-out predicate names and round identifiers (2026-11-02)

User decisions after the status reviews: ParabolicCylinder, IncompleteGamma, ErrorFunctions and
ExpIntegrals stay in `DLMF.Confluent`, GeneralizedHypergeometric stays in `DLMF.Hypergeometric`;
no declarations directly in `DLMF`; no `…Aux` namespaces; no round identifiers; predicate names
spelled out; `multivariateGamma_ofReal` in the foundational layer. `AGENTS.md` records the rules.
All renames are in `reports/RenameMap20261101.tsv`; statements and proofs are unchanged.

- `DLMF/Core/` (`Core.Basic`, `ZeroCounting`, `Upstream`) is in `DLMF.Core`; the 88 files that use
  the shared conventions `open DLMF.Core`. The `zcnt_` prefix was dropped (`DLMF.Core.…`).
- `sphericalJ`, `sphericalI` moved from `DLMF.Core.Basic` to `DLMF.Bessel` in
  `DLMF/Bessel/Basic.lean` (DLMF §10.47).
- `sphSeries_*`, `sphProd_*` and `erfZ_*` became `DLMF.Bessel.SphericalSeries`,
  `DLMF.Bessel.SphericalProduct` and `DLMF.Confluent.ErfZeros`.
- `RamanujanAux`, `CarlsonAux`, `DixonAux`, `DougallAux` became `RamanujanIntegral`,
  `CarlsonTheorem`, `DixonWZ`, `DougallSeries`.
- Predicates: `KumDecBnd` → `KummerDecayBound`, `KumZQ` → `HasSignedZeroPattern`,
  `PcfLGGood` → `HasParityDegreeSupport`, `PcfLG2HasExp` → `HasInversePowerExpansion`,
  `StruveLOGood` → `LargeOrderFactorNonvanishing`, `StaircaseGood` → `DominatesStaircase`,
  `LegendrePathOK` → `LegendrePathInSlitPlane`, `EllRedHyp` → `SymmetricReductionConditions`,
  `EllRedPerm` → `IsReductionIndexPermutation`, `LztIsSol` → `IsLegendreTypeSolution`,
  `KztIsSol` → `IsSturmTypeSolutionIoi`, `IsLinODE2SolOn` → `IsLinearODE2SolutionOn`,
  `IsLGSolOn`/`IsLGData` → `IsLiouvilleGreenSolutionOn`/`IsLiouvilleGreenData`,
  `AirySqIsProdSol` → `IsAiryProductSolution`, `IsDescendingPP`/`DescendingPPIn` →
  `IsDescendingPlanePartition`/`DescendingPlanePartitionIn`, `MBSeriesData` →
  `MellinBarnesSeriesData`, with the theorem names built on them.
- Round identifiers: `p3lyR`, `p3lyR'` → `frobeniusSolutionReal`, `frobeniusSolutionRealDeriv`;
  module `DLMFMathlib.Analysis.Fourier.P1a2EntirePeriodic` → `…Fourier.EntirePeriodic`.
- `multivariateGamma_ofReal` and `multivariateGamma_one` moved unchanged to
  `DLMF/MatrixArgument/Basic.lean`.
- `DLMF.Mathieu.SpectralExistence` moved unchanged to `DLMF.Mathieu.Basic.SpectralExistence`: the
  existence of the characteristic values (`mathieuSpecA_exists`, `mathieuA_spec`, …) is the basic
  API of the definitions by choice `mathieuA`, `mathieuB`. It imports only Mathieu Basic files
  and DLMFMathlib ODE files.
- Further renames, all recorded in the rename map: `extendedInversion`, `extendedInversion'`,
  `extendedInversion_comp'` → `lagrange_inversion_extended`, `lagrange_inversion_extended'`,
  `lagrange_burmann_extended'`; the Airy asymptotics `airy_ai_…`, `airy_aiDeriv_…`, `airy_bi_…`,
  `airy_biDeriv_…`, `airy_R_hyper_…`, `airy_S_hyper_…` → `airyAi_…`, `airyAiDeriv_…`, `airyBi_…`,
  `airyBiDeriv_…`, `airyHyperR_…`, `airyHyperS_…`; the `airySq_*` helpers → namespace
  `DLMF.Airy.AiSquare` (`scale`, `tailIntegral`, `wronskian3`, `mellinKernel`, `realKernel`,
  `ExpDecay`, …); `regularizedGaussHGAux` → `regularizedGaussHGByShifts`.
  `DoubleZeroSqrt.signedSqrt` is now a definition, `(x - x₀) √(2 Q(x))`, and the former theorem
  is split into `analyticAt_signedSqrt`, `hasDerivAt_signedSqrt`, `eventually_eq_sq_signedSqrt`
  and `eventually_signedSqrt_eq_sign_mul_sqrt`. Lines lengthened by the renames were rewrapped.
- The `igAsy_*` helpers of the incomplete gamma asymptotics (97 names in
  `IncompleteGamma/Asymptotics/{LargeArgument,PartialSums}.lean`) are now in
  `DLMF.Confluent.IncompleteGammaAsymptotics`; single-letter names that clashed with local variables
  were spelled out (`igAsy_phi` → `phi`, `igAsy_Q` → `phiQuotient`, `igAsy_W` → `ibpPrimitive`,
  `igAsy_F` → `laplaceIntegrand`, …; see the rename map).

## Fourth project-wide proof round (2026-11-02)

Ten agents with disjoint directories. Source admissions: 1,275 → 1,212. No statement was changed;
all new theorems use only the standard axioms.

- AlgebraicAnalytic 142 → 126: Fourier inversion 1.14.3–4 and 1.14.11–12 (with stronger forms),
  Laplace inversion 1.14.20 and Lerch's uniqueness theorem, the Dirac-delta kernels 1.17.9 and
  1.17.12, the principal-value Mellin transform 1.14.34, 1.18.59 and rows of Tables 1.14.2–3, with
  the new `DLMFMathlib/Analysis/Fourier/DirichletJordan.lean`.
- Weierstrass 21 → 12: the rectangular-lattice integrals 23.6.30–35 (moved unchanged to the new
  `Weierstrass/RectangularIntegrals.lean`, on the new `Weierstrass/RealPaths.lean`), the
  equianharmonic roots and invariants 23.5.7–8 and the special values η(i), η(e^{πi/3}) of 23.17.3.
- Mathieu 137 → 132: the continued fractions 28.6.16–19 by a Pincherle argument (new
  `Mathieu/ContinuedFractionTails.lean` and `Mathieu/SmallQContinuedFractions.lean`). Spheroidal
  31 → 29: primed forms of 30.6.1 and 30.6.3 (new `Spheroidal/CutPlaneSolutions.lean`).
- GeneralizedHypergeometric 80 → 73: the Fields–Wimp expansion 16.10.1 and the Euler integral
  16.5.2 (both with primed forms), 16.15.3 and the conditional convergence of `ₚFₚ₋₁` at unit
  argument (new `GeneralizedHypergeometric/Appell/TriangleDirichlet.lean`).
- EllipticIntegrals 125 → 120: 19.5.4, 19.6.15, 19.9.1 (with `tendsto_completeEllipticK_sub_log`),
  19.24.1 and 19.11.6.
- QHypergeometric 66 → 61: 17.6.10, the very-well-poised sums 17.7.15 and 17.7.7, the bilateral
  `₃ψ₃` sum 17.8.5 and its continuation (new `QHypergeometric/VeryWellPoisedSums.lean`).
- BernoulliEuler 21 → 17: the integral representations 24.7.7–10 on the strip `0 < Re x < 1` (new
  `BernoulliEuler/IntegralKernels.lean`). Zeta 41 → 40: 25.11.23.
- Lamé 40 → 36: 29.12.11–13 and 29.3.7–8 (new `Lame/Polynomials/Comodulus.lean`).
- AsymptoticApproximations 74 → 71: the Mellin inversion shift 2.5.6–7, a primed form of 2.5.42 and
  2.6.57, with the new `DLMFMathlib/Analysis/Complex/VerticalLineShift.lean`.
- Legendre 31 → 30: 14.3.17 (new `Legendre/Continuation/SquareHypergeometric.lean`). Airy 34 → 33:
  9.7.17 for `Ai′` in all sectors.

Unchanged: Coulomb, JacobiElliptic, Theta, RiemannTheta, MatrixArgument (zonal polynomials are
missing), Combinatorics, NumberTheory, Elementary, Polylog, Painlevé, Heun, CoalescingSaddles and
Wigner.

New area imports: Spheroidal → AlgebraicAnalytic and Weierstrass → Gamma. The import survey reports
no new two-way pair; Elementary ↔ IncompleteGamma still awaits acceptance into the baseline. The
abbreviated helper names of `DLMF.Mathieu.ContinuedFractionTail` (`Good`, `mat`, `num`, `den`) were
spelled out at integration (`DenominatorsNonzero`, `coefficients`, `numerator`, `denominator`).

Suspected statement defects, reported and left unchanged:
- 2.4.9 `haar_isLittleO_pow`: the boundary terms seem to prevent the stated little-o bound.
- 2.5.43 `laplace_expansion_residues`: hypotheses are missing (integrability on `Re z = l − δ`,
  continuity of the second integral, holomorphy and decay in the strip).
- 28.15.2 `mathieuLambda_contFrac`: needs `c₀ ≠ 0`. 28.12.7: the statement is speculative.

Leads for the next round: `heun_kernel_typeI_angles` is numerically true and should follow like
`typeII_uvw'`; 34.2.6 and 34.4.3 are numerically true and need Sheppard's `₃F₂` transformation and
the balanced `₄F₃` 16.4.14; 26.8.27 and 26.8.33 are numerically true; 25.11.21 should yield to the
odd-part technique of 25.11.23; the lower bound of 19.9.8. General real-analysis helpers in
`Weierstrass/RealPaths.lean` (`injOn_Icc_of_hasDerivAt_ne_zero` and others) and
`BernoulliEuler.eqOn_strip_of_eq_ofReal` are candidates for `DLMFMathlib`.

## Hypotheses added to 2.5.43 and 28.15.2 (2026-11-02)

Approved by the user after the fourth proof round.

- 2.5.43 `laplace_expansion_residues` now assumes `VerticalIntegrable` of `Γ(1 - z)𝓜h(z)` on the
  line `ℜz = l - δ`. Without it, `mellinInv` (a Bochner integral) is `0` on a non-integrable line
  and the last term of 2.5.43 loses its meaning; DLMF assumes the convergence implicitly.
  Integrability on the starting line `ℜz = p` is automatic (a bounded Mellin transform times the
  exponentially decaying `Γ(1 - z)`) and was not added. The theorem remains admitted.
- 28.15.2 `mathieuLambda_contFrac` now assumes `mathieuMeCoeff ν q 0 ≠ 0`. The forward continued
  fraction equals `q c^ν_2/c^ν_0`; normality along the segment only makes `c^ν_0` continuous with
  value `1` at `q = 0`, so at a normal `q` with `c^ν_0(q) = 0` the approximants diverge. With the
  hypothesis the theorem is proved, from Pincherle's theorem
  `tendsto_mathieuContinuedFractionTail_of_tendsto_zero` applied to `(c^ν_{2k})_{k ≥ 0}` and `(c^ν_{-2k})_{k ≥ 0}`
  and the recurrence 28.14.4 at `m = 0`.
- 2.4.9 `haar_isLittleO_pow` and 28.12.7 `integral_mathieuMe_orthogonal` were reviewed and are
  believed true as stated. For 2.4.9 the boundary terms of the integration by parts vanish because
  uniform convergence bounds `Q - F` on the line and averaging in `t` kills the limit. For 28.12.7
  the bilinear form `∑ c^{(m)}_j c^{(n)}_j` vanishes where the eigenvalues differ and extends by
  continuity along the path.

## Renaming of the abbreviated prefix families (2026-11-02)

Six agents replaced about 120 abbreviated name-prefix families by descriptive sub-namespaces, as
AGENTS.md now requires; 3,808 declarations (public and private) were renamed, and every rename is
in `reports/RenameMap20261101.tsv`. Statements, proofs and `@[dlmf]` tags are unchanged, apart from
`_root_.` qualifiers where a new short name would have shadowed a Mathlib lemma.

- Airy (756): `airyMod_` → `DLMF.Airy.ModulusPhase`, `airyInt_` → `IntegralRepresentation`,
  `airyDer_` → `DerivativeRemainders`, `airyRot_` → `RotatedExpansions`, `airySt_` →
  `StieltjesBounds`, `scorerZ_` → `ScorerZeros` and ten more.
- Legendre, Lamé and spherical harmonics (889): `legInt_` split into `EllipseTransport`,
  `ExteriorIntegral`, `MehlerDirichlet`, `LaplaceIntegrals`, `OrthogonalityIntegrals` and
  `ToroidalIntegral`; `legAdd_` → `AdditionTheorem`, `legPI_` → `FerrersGreen`, `lzt_` →
  `LegendreSturm` and others. Two files were split to stay below 1,500 lines
  (`Legendre/FourierCoefficients.lean`, `Legendre/FourierEstimates.lean`).
- Parabolic cylinder and error functions (621): `pcfLG_` → `CylinderLiouvilleGreen`, `pcfLG2_` →
  `CylinderUniformExpansion`, `pcfCt_` → `CylinderContour`, `fresMB_` → `FresnelMellinBarnes` and
  others; the parity lemmas became dot-notation lemmas on `HasParityDegreeSupport`.
- Incomplete gamma, exponential integrals and confluent functions (780): `incG_` split by file
  (`IncompleteGammaBounds`, `GeneralizedExpIntegral`, `IncompleteGammaUniform`, …), `eiTr_` →
  `ExpIntegralTransforms`, `kzt_` → `KummerUZeroCount`, `kumCF_` → `KummerContinuedFraction` and
  others.
- Struve, Bessel, Gamma, elliptic integrals and elementary functions (448): `struveSc_` →
  `ScaledAnger`, `struveAs_` → `AngerAsymptotics`, `vb_` → `DLMF.Gamma.VerticalBeta`, `ellRed_` →
  `SymmetricReduction`, `trig_`/`hyper_` → `DLMF.Elementary.Trigonometric`/`Hyperbolic`.
- DLMFMathlib, orthogonal polynomials and hypergeometric functions (314): `cfConv_` → Mathlib-style
  names in `GenContFract`, `barnesRes_` → `Complex.BarnesResidue`, `hcub_` split into
  `CubicTransformation`, `LargeDenominator` and `DLMF.Confluent.KummerLargeParameter`, `gaussCF_` →
  `GaussContinuedFraction` and others.

General helpers moved to DLMFMathlib: `injOn_Icc_of_hasDerivAt_ne_zero`, the two `image_Ioo_of_…`
lemmas and `strictAntiOn_Ioc_of_tendsto_atTop` (`DLMFMathlib/Analysis/Calculus/Deriv/InjOn.lean`),
`MeasureTheory.integral_image_one_div_sqrt` (`DLMFMathlib/MeasureTheory/Function/JacobianSqrt.lean`)
and `Complex.eqOn_strip_of_eq_ofReal` (`DLMFMathlib/Analysis/Complex/IdentityTheoremStrip.lean`).

Open naming items: the camelCase notation definitions `ellRedRoot`, `ellRedS`, `ellRedU`, … of
§19.29; the sub-namespace `DLMF.Confluent.Core` in `ErrorFunctions/ZeroClassification.lean`, easily
confused with `DLMF.Core`; `reidAiry_*` (named after Reid's functions) was kept; a few helpers
share their short name with the public theorem they support
(`genSinInt_complement`); `LiouvilleGreen.exp_sub_one_le_mul_exp`
duplicates `Real.exp_sub_one_le_mul_exp`.

## Fifth project-wide proof round (2026-11-02)

Ten agents with disjoint directories, after the renaming of the prefix families. Source
admissions: 1,211 → 1,163. No statement was changed; all new theorems use only the standard
axioms. Unused hypotheses were removed in primed stronger forms (`haar_isLittleO_pow'`,
`tendsto_fourierPartialSum_of_oneSidedDeriv'`, `tendsto_gaussian_integral_jump'`,
`tendsto_stieltjesTransform_jump'`, `fourierSinTransform_exp_neg_div'`,
`heun_kernel_typeI_angles'`, `genAsymptoticC_limit'`).

- AlgebraicAnalytic 126 → 114: 1.14.28, the one-sided case of 1.8.11, termwise differentiation of
  Fourier series (§1.8(iii)), 1.17.7, the Dirichlet-kernel limits 1.17.18–21 and §1.17, rows 7–8
  of Table 1.14.3, 1.14.49, Stieltjes inversion 1.18.53 and Sokhotski–Plemelj 1.18.54, and the Abel
  means 1.15.37 (new `DLMFMathlib/Analysis/Fourier/PoissonKernel.lean`).
- QHypergeometric 61 → 53: Sears' balanced `₄φ₃` transformation 17.9.14 and the terminating
  transformations 17.9.2, 17.9.4, 17.9.5 and 17.9.8–11 (new
  `QHypergeometric/SearsTransformation.lean`).
- EllipticIntegrals 120 → 114: the bounds 19.9.6–8 and 19.24.9, 19.20.19, and Gauss's
  transformation 19.8.18–19 from the Landen transformations of lean-codes.
- Zeta, Combinatorics and Elementary 94 → 89: 25.11.21, both forms of 25.11.37, the large Schröder
  count of §26.6(i) and the arccosh path values 4.37.2.
- AsymptoticApproximations 71 → 67: Haar's method 2.4.9 (believed true in the last round and now
  proved), 2.6.6, 2.6.51 and 2.11.1–2.
- GeneralizedHypergeometric 73 → 69: the balanced `₄F₃` transformation 16.4.14, Watson's
  terminating sum 16.4.6 (both parities, by Sheppard's transformation and Dixon's sum) and the
  limit 16.11.4–5.
- Coulomb 38 → 35: 33.16.11, the corrected 33.16.17 and 33.21.2.
- OrthogonalPolynomials 24 → 21: the exceptional Laguerre and Hermite orthogonality 18.36.6 and
  18.36.10 (new `OrthogonalPolynomials/ExceptionalOrthogonality.lean`) and the continuous
  `q`-Hermite orthogonality 18.28.17 (new
  `OrthogonalPolynomials/QFamilies/ContinuousQHermite.lean`).
- Mathieu 131 → 129: the orthogonality 28.12.7 as stated, by showing that the continued
  eigenvalues `λ_{ν+2m}` and `λ_{ν+2n}` never meet along the segment
  (`IsMathieuLambdaPath.lambda_ne`, new `Mathieu/Noninteger/CoefficientPaths.lean` and
  `DLMFMathlib/Analysis/SpecificLimits/QuarterRecurrence.lean`), and 28.4.21 (the §28.4(vi) block
  moved to the new `Mathieu/SmallQFourierCoefficients.lean`).
- Heun 21 → 20: the type-I kernel equation 31.10.7–8 (new `Heun/KernelAngles.lean`).

Unchanged: Spheroidal, Painlevé, Lamé, WignerSymbols, MatrixArgument, CoalescingSaddles,
NumberTheory, BernoulliEuler, Theta, JacobiElliptic, Weierstrass, RiemannTheta and the older
areas apart from OrthogonalPolynomials. The import survey reports no new two-way pair.

Suspected statement defect, corrected with approval on 2026-11-03 (next section): 2.5.43
`laplace_expansion_residues` still lets `P₂` omit the pole `z = 1` of `Γ(1 - z)H(z)`, since `hHd`
excludes `{1}` regardless of `P₂`. For `h(t) = e^{-t}`, `H = Γ(z, 1)`, `P₂ = ∅` all hypotheses hold
and the right side misses the residue `H(1) = e^{-1}` (mpmath, `ζ = 0.5, 0.1`, `l = 2, 3`). Fix:
require `1 ∈ P₂`, or differentiability of `Γ(1 - z)H(z)` on `{p ≤ ℜz ≤ 1} \ P₂`.

Leads for the next round: 5.6.8 `Gamma_ratio_norm_le` by rotating the Laplace integral of
`Γ(z+a)/Γ(z+b)` (`integral_cexp_neg_mul_mul_eq_rotate`); 1.15.45 by the Fubini argument of 1.15.37;
25.11.20 through `hurwitzZetaComplex_eulerMaclaurin_two` (about 250 lines, new file); the Rogers
constant terms 17.14.2–5 by the Jacobi triple product (500–700 lines); the ascending Landen
transformation 19.8.16–17 (assignment `(cos φ, Δ, 1)` found); 22.14.16–17 by the theta quotient
for `sn`; `heun_kernel_example₁/₂_pde` for generic parameters from the identity proved for
31.10.8; 34.2.6 by three Sheppard steps to Racah's sum. About fifteen elliptic-integral targets
need a change of variables inside `HasPrincipalValueIoi`.

## Follow-up corrections and renames (2026-11-03)

- 2.5.43 `laplace_expansion_residues` gained the hypothesis `h1P₂ : (1 : ℂ) ∈ P₂`, so the pole
  `z = 1` of `Γ(1 - z)` and its residue `H(1)` are always counted; the docstring says so. The
  theorem remains admitted.
- The notation of §19.29 moved into the namespace `DLMF.EllipticIntegrals.SymmetricReduction`
  with spelled-out names (`ellRedRoot` → `linearRoot`, `ellRedS` → `quarticProduct`, `ellRedS3`
  → `cubicProduct`, `ellRedDet` → `factorDet`, `ellRedU` → `pairU`, `ellRedI` →
  `reductionIntegral`, `ellRedQuadS` → `quadraticS`, …); `ellRedQuadU` became the area-level
  `quadraticPairU`. `SymmetricReduction.lean` and `Reduction.lean` open the namespace.
- The sub-namespace `DLMF.Confluent.Core` of `ErrorFunctions/ZeroClassification.lean`, which
  could be confused with `DLMF.Core`, became `DLMF.Confluent.ZeroClassification` (32
  declarations).
- `LiouvilleGreen.exp_sub_one_le_mul_exp` was removed as a duplicate of
  `Real.exp_sub_one_le_mul_exp` (`DLMFMathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean`).
- All renames are recorded in `reports/RenameMap20261101.tsv`.

Helpers sharing a short name with an area theorem. A scan of the environment found 42 helpers
in sub-namespaces whose last name component is that of a theorem of the enclosing area.
- Twenty had the statement of the area theorem. The area theorem, with its name, statement,
  docstring and `@[dlmf]` tag, now sits where the helper was and carries the helper's proof; the
  second copy is gone. This concerns `genSinInt_complement`, `genCosInt_complement`,
  `genSinInt_value_at_infinity`, `genCosInt_value_at_infinity`,
  `gamma_rotated_oscillatory_integral`, `expIntegralE_nat_digamma_series`, `expIntegralE_nat_laplace`,
  `expIntegralE_parameter_derivatives`, `gammaUniformC_first`, `gammaUniformEta_derivative`,
  `gammaUniformEta_normalization` (same file), `expIntE1_digamma_series` (to
  `IncompleteGamma/ExponentialIntegral.lean`), `lowerIncompleteGamma_bound_ge/le` (to
  `IncompleteGamma/RealIntegrals.lean`), `associatedP_addition` (to `Legendre/AdditionTools.lean`),
  `associatedP_complex_addition` (to `Legendre/QAdditionTools.lean`), `associatedP_cosh_integral`
  (to `Legendre/IntegralRepresentations/Exterior.lean`) and 4.38.9, 4.38.11
  `hasDerivAt_arcsinh/arctanh` (to the foundational `Elementary/Basic/InverseHyperbolic.lean`).
  The two copies of `z / Γ(z+1) = Γ(z)⁻¹` in Struve became `Complex.div_Gamma_add_one` in
  `DLMFMathlib/Analysis/SpecialFunctions/Gamma/Values.lean`.
- `FerrersGreen.ferrersP_isFerrersSolution` and `FerrersGreen.ferrersQ_isFerrersSolution`, the
  case `μ = 0` of the area theorems, were removed in favour of `ferrersP_isFerrersSolution ν 0`.
- Fifteen helpers with other statements were renamed after their content
  (`FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric`, `GeneratingSeries.legendreP_one_left`,
  `GeneratingSeries.legendreP_nat_recurrence`, `ZeroClassification.norm_erfc_le_one_of_nonneg`,
  `SaffVarga.seriesCoeff` with `SaffVarga.seriesCoeffRatio`, …); the local definitions
  `HahnMoments.moment` and `PollaczekMoments.moment` became `fourGammaMoment` and
  `reversedMoment`, and the Basic-layer
  `Struve.hasDerivAt_phase`, a derivative of `νt - z sin t` unrelated to `ScaledAnger.phase`,
  became `Struve.hasDerivAt_mul_sub_mul_sin`.
- `HalfPeriods.weierstrassZeta` and `HalfPeriods.weierstrassSigma` stay: they are the
  dot-notation API `ω.weierstrassZeta` on lattice data.

All changes are in `reports/RenameMap20261101.tsv`. The two-way import pair Elementary ↔
IncompleteGamma (`Elementary.LogExpIntegrals` uses the continued-fraction tools of
`IncompleteGamma.FractionTools`; `IncompleteGamma.SpecialValues` uses `LogExpIntegrals`) was
accepted into `scripts/import_baseline.json`.

## Correction of 28.4.22–28.4.23 (2026-11-03)

With the user's approval, `mathieuFourierA_up_small_q`, `mathieuFourierB_up_small_q`,
`mathieuFourierA_down_small_q` and `mathieuFourierB_down_small_q`
(`Mathieu/SmallQFourierCoefficients.lean`) now require the identity
`A^m_{m±2s}(q) = (c (q/4)^s + ε(q)) A^m_m(q)` only for `q` near `0` (`∀ᶠ q in 𝓝 0`) instead
of for all real `q`. The global form was false at the real zeros of `A^m_m(q)` (for example
`A^2_2(q) = 0` at `q ≈ 21.299` with `A^2_4 ≈ -0.683`); DLMF states the expansion for small `q`,
so this was a translation error. The four theorems remain admitted.

## Correction of 2.5.43 (2026-11-03)

With the user's approval, the analyticity hypothesis `hHd` of `laplace_expansion_residues`
(`AsymptoticApproximations/Mellin/SmallParameter.lean`) now concerns `Γ(1 - z)H(z)` instead of
`Γ(1 - z)(𝓜h₁(z) + H(z))`, on the same strip `p ≤ ℜz ≤ l - δ` minus `P₂ ∪ P ∪ {1}`. The old
form was false when `p < -c`: there Lean's `mellin (mellinTruncLow h)` diverges and is `0`, so
`hHd` constrained only `Γ(1 - z)H(z)` on `p ≤ ℜz ≤ -c` and `H` could be chosen piecewise
(counterexample `h(t) = t^{-1/2}`, `p = -1`, `l = 2`, `δ = 1/2`, `P₂ = {1/2, 1}`, `P = ∅`; at
`ζ = 0.5` the two sides are 2.50663 and 2.04869). With the new form `H` is the continuation of
`𝓜h₂` by the identity theorem, as DLMF intends, and `𝓜h₁` is analytic for `ℜz > -c`. The
alternative hypothesis `-c < p` was rejected because it would force `-c < ℜβ₀`, which DLMF
does not assume. The theorem remains admitted.

## Hypotheses added to the Heun kernel examples (2026-11-03)

With the user's approval, `heun_kernel_example₁_pde` (31.10.10) gained `γ, δ ∉ -ℕ` and
`heun_kernel_example₂_pde` (31.10.11) gained `ε, α - β + 1 ∉ -ℕ` (`DLMF/Heun/Integral.lean`).
At those parameters Mathlib's `ordinaryHypergeometric` truncates the series (`0⁻¹ = 0`), and
the kernel equations fail numerically (residuals of order `10⁻²`, against `10⁻³²` for generic
parameters; scripts `ex1.py`, `ex2b.py` of the sixth proof round). DLMF's kernels are the
genuine hypergeometric functions, so this is a translation issue. Both theorems remain admitted.

## Sixth project-wide proof round (2026-11-03)

Eleven agents on disjoint directories reduced the admissions from 1,163 to 1,104; the tag dump
moved 59 entries from admitted to proved and lost none. Build 15,420 jobs.

- Mathieu 129 → 125: the four continuity statements of §28.9 for the zeros in `(0, π/2)`, with
  the continuity of `a_n(q)` and `b_n(q)` (`continuous_mathieuA`, `continuous_mathieuB`; new
  `Mathieu/SpectralContinuity.lean` and `DLMFMathlib/Analysis/ODE/SturmDeformationContinuity.lean`).
- EllipticIntegrals 114 → 111: the ascending Landen transformation 19.8.16–17, 19.21.15 for both
  signs of `p` and 19.20.9, with new principal-value infrastructure
  (`DLMFMathlib/Analysis/Integral/PrincipalValueExcision.lean`,
  `EllipticIntegrals/SymmetricPrincipalValue.lean`).
- AlgebraicAnalytic 114 → 101: Abel and Cesàro means of Fourier series (§1.15(iii), 1.15.24–28),
  1.15.38, 1.15.45, 1.15.46, 1.15.49–50 and the composition of fractional derivatives on powers
  (new `DLMFMathlib/MeasureTheory/Integral/ApproximateIdentity.lean`); five stronger primed forms.
- GeneralizedHypergeometric 69 → 68 and WignerSymbols 33 → 31: Whipple's terminating sum 16.4.8
  by a WZ certificate, and 34.2.6 and 34.4.3 (new `ClearedTerminating.lean`,
  `WhippleTerminating.lean`, `WignerSymbols/RacahPochhammer.lean`).
- AsymptoticApproximations 67 → 64: §2.10(i) `powerSum_remainder_bound`, 2.7.i and 2.6.23.
- QHypergeometric 53 → 48: the Rogers constant terms 17.14.2–5 and the quintuple product 17.8.3
  (new `QHypergeometric/QuintupleProduct.lean`).
- Lamé 36 → 24: the eight Fourier ratio limits of §29.6 and the continued-fraction equations of
  §29.3 (moved unchanged to the new `Lame/FourierSeries/ContinuedFractions.lean`; new
  `CoefficientRatios.lean` and `DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean`).
- Zeta 37 → 30: 25.11.20 (and a primed form), Apéry's series 25.6.9, 25.5.7 (and a primed form),
  25.5.15, 25.5.16, 25.11.26, 25.11.28 (new `Zeta/Hurwitz/IteratedDerivatives.lean`; §25.11(xii)
  moved to the new `Zeta/HurwitzAsymptotics.lean`).
- JacobiElliptic 17 → 15, Theta 13 → 12, Weierstrass 12 → 11: 22.14.16–17 by Jensen's formula for
  the theta product, the real form of 20.9.3 and §23.5(iv) `IsRhombic.roots` (new
  `Theta/Products/LogNormIntegral.lean`).
- Gamma 2 → 1, IncompleteGamma 35 → 34, ParabolicCylinder 18 → 17: 5.6.8 by the rotated Laplace
  integral, 8.20.6 and 12.11.6.
- Legendre 30 → 29 and OrthogonalPolynomials 21 → 20: 14.18.8 (`ferrersP_zonal_series`, new
  `Legendre/ZonalSeries.lean`) and 18.33.14 (new `OrthogonalPolynomials/SzegoAskeyOrthogonality.lean`).

Unchanged: CoalescingSaddles, Painlevé, Spheroidal, Heun, Coulomb, MatrixArgument, RiemannTheta,
Combinatorics, NumberTheory, BernoulliEuler, Elementary, Airy and the remaining older areas.

Integration: the duplicate definition `SzegoAskeyOrthogonality.poly` was removed and
`szegoAskey` (18.33.13) moved unchanged from `UnitCircle.lean` into
`SzegoAskeyOrthogonality.lean`, which `UnitCircle.lean` imports. The new
`DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean` states Pincherle's theorem for nested
real fractions beside the `GenContFract` form in `Pincherle.lean`; the two are candidates for
consolidation. `HurwitzIntegrals.lean` has private copies of two `periodicBernoulli` helpers of
`Zeta/Riemann.lean`. The import survey reports no new two-way pair.

Statement corrections approved during the round are recorded in the sections on 28.4.22–28.4.23,
2.5.43 and the Heun kernel examples. Still suspected: 2.6.60
`mellin_continuation_eq_mellin_remainder` (the domain `U` may wind around a logarithmic branch
point; argument only) and the simple zeros of Scorer functions (no counterexample).

Leads for the next round: the general change of parameter 19.21.12 (500–800 lines; unlocks
19.20.13–14, 19.20.17, 19.7.8–10, 19.6.5, 19.25.4, 19.25.16); 19.20.12 (`p → +∞` routine);
23.5.9 through the inverse of the modulus map; 14.15.23 (about 400 lines); 2.6.24 with a sharper
dominator; 36.2.19; 5.13.5 from Wilson orthogonality 18.25.2; 17.13.1 together with the Fine and
Heine expansions 17.6.9–16; 28.2.25 from 28.6.15; small-`q` normality for 28.14.10, 28.15.1, 28.15.3.


## Seventh project-wide proof round (2026-11-03)

Eleven agents on disjoint directories reduced the admissions from 1,104 to 1,058; the tag dump
moved 47 entries from admitted to proved, lost none and gained five primed forms. Build 15,452
jobs.

- Mathieu 125 → 118: the corrected 28.4.22–23 (four theorems, with primed forms that also allow
  `s = 0`), the interlacing 28.2.25 for both signs of `q` (moved unchanged to the new
  `Mathieu/EigenvalueInterlacing.lean`) and 28.6.15 (`mathieuA_sub_mathieuB_small_q`).
- EllipticIntegrals 111 → 106: 19.2.21, 19.23.4, 19.23.5, 19.16.12 and both limits of 19.20.12.
- AlgebraicAnalytic 101 → 92: Table 1.14.5 rows 6, 11 and 12, Table 1.14.1 row 6, 1.15.48,
  1.15.51, 1.15.52, 1.4.34 and Leibniz's rule 1.5.22 (new `Transforms/StieltjesPower.lean`; Table
  1.14.5 moved unchanged to the new `Transforms/MellinTable.lean`).
- WignerSymbols 31 → 28: the 3j recursions 34.3.14–15 and the 6j recursion 34.5.11–13 by
  telescoping certificates (moved unchanged to the new `ThreeJRecursion.lean` and
  `SixJRecursion.lean`). GeneralizedHypergeometric unchanged at 68.
- AsymptoticApproximations 64 → 62: 2.6.24 and 2.8.9.
- QHypergeometric 48 → 46: the bibasic sums 17.7.22 and 17.7.23 (new `BibasicBilateral.lean`).
- Painlevé 42 → 40 and Heun 20 → 18: §32.11(i) `painleveI_not_global`, 32.15.3 through a Freud
  orthogonal-polynomial development (new `Painleve/FreudWeight.lean`) and the Heun kernel
  examples 31.10.10–11 (new `Heun/KernelExamples.lean` and
  `DLMFMathlib/Analysis/Calculus/Deriv/MulComp.lean`).
- Zeta 30 → 26: the loop integrals 25.5.20, 25.5.21 and 25.11.30 (new
  `Zeta/HurwitzLoopIntegral.lean`, `DLMFMathlib/Analysis/Complex/KeyholeIntegral.lean`) and the
  series form of 25.11.35 with a primed form.
- Weierstrass 11 → 8: 23.17.5 (with 23.17.4 moved unchanged to the new `ModularExpansions.lean`),
  23.5.9 (new `EquianharmonicModulus.lean`) and §23.5(ii) (new
  `Theta/ImaginaryAxisMonotonicity.lean`).
- IncompleteGamma 34 → 33 and ExpIntegrals 2 → 1: 8.17.22 (new `BetaContinuedFraction.lean`) and
  6.12 `expIntegralEi_remainder_bound`.
- Airy 33 → 30 and Legendre 29 → 27: the zero interlacing of `Gi` and `Gi'` (§9.12(ix)), 9.12.23,
  14.15.1 and `cylinderEnvelopeCross_spec` (new `UniformCoordinates/CylinderCrossing.lean`).

Unchanged: CoalescingSaddles, Lamé, Spheroidal, Combinatorics, NumberTheory, BernoulliEuler,
Elementary, Coulomb, MatrixArgument, JacobiElliptic, Theta, RiemannTheta, OrthogonalPolynomials,
Selberg and the remaining older areas.

The import survey reports one new two-way pair, EllipticIntegrals ↔ Weierstrass
(`EllipticIntegrals.SymmetricRelations → Weierstrass.EllipticFunctionsAndInvariants`,
`Weierstrass.EquianharmonicModulus → EllipticIntegrals.Reduction`); it awaits acceptance.

Findings that await a decision:
- 2.6.60 `mellin_continuation_eq_mellin_remainder` is false: a proved Lean counterexample uses
  `f(t) = (max(log t, 0))^{1/2}`, `U` the slit plane and `M(w) = Γ(3/2)(-i)w^{-3/2}`, which equals
  `-𝓜f` at `z = -1/2 - i/2` because of the monodromy of `w^{-3/2}`.
- 2.5.43 `laplace_expansion_residues` is still false after the correction of 2026-11-03: the
  poles of `Γ(1 - z)𝓜h₁(z)` at `2, …, l - 1` need not lie in `P` (`h` the indicator of `(0, 1]`,
  `l = 3`, `P = ∅`, `H = 0`: the sides differ by `ζ/2`). Proposed: require
  `Γ(1 - z)(𝓜h₁(z) + H(z))` differentiable on `{1 < ℜz ≤ l - δ} \ P`.
- `ContDiff ℝ ⊤` means analytic in current Mathlib. Hence `IsCompactTest` (§2.6) holds only for
  `0`, `IsDeltaSequence` (1.17.3–4) quantifies over analytic test functions, the test functions of
  33.14.13 `coulombEnergyS_orthogonality_dirac` vanish, and five hypotheses of
  `AsymptoticApproximations/ODE/Parameter.lean` ask for analytic `ψ`. Proposed: `∞` in place of
  `⊤`; the proved delta-sequence theorems use only continuity.
- `scorerGi_simple_zeros` and `scorerHi_simple_zeros` assert simple zeros in all of `ℂ`, while
  DLMF §9.12(ix) asserts it for real zeros (now proved:
  `scorerGiDeriv_ne_zero_of_scorerGi_ofReal_eq_zero`); numerics show no counterexample.

Leads for the next round: 19.21.12 (500–800 lines); the Hermite formula 25.11.29 with 25.5.11–12
(about 450 lines, draft in the round's scratch); 17.8.4 by Ismail's method (about 500 lines);
17.4.2 by Tannery's theorem; 27.8 by a CRT decomposition; Faà di Bruno 1.4.13 against
`OrderedFinpartition`; complex slit-plane convergence for 8.9.2 and 8.19.17; Motzkin paths
§26.6(i). The general Gram–Schmidt results in `Painleve/FreudWeight.lean` belong in
`OrthogonalPolynomials`.

## Corrections of 2.5.43, 2.6.60 and the smoothness classes (2026-11-04)

Approved by the user after the seventh proof round.
- 2.5.43 `laplace_expansion_residues` gained `hPd`: `Γ(1 - z)(𝓜h₁(z) + H(z))` is differentiable
  on `{1 < ℜz ≤ l - δ} \ P`, so that `P` contains every pole in that strip, including the poles
  of `Γ(1 - z)` at `2, …, l - 1`. Without it the statement failed for `h` the indicator of
  `(0, 1]`, `l = 3`, `P = ∅`, `H = 0` (the sides differ by `ζ/2`).
- 2.6.60 `mellin_continuation_eq_mellin_remainder` gained `hUc : Convex ℝ U`. On the slit plane
  the continuation of `Γ(3/2)(-i)w^{-3/2}` is `-𝓜f` at `z = -1/2 - i/2` for
  `f(t) = (max(log t, 0))^{1/2}` (a proved counterexample). With `U` convex, `U` meets the
  half-strip on which `∫₀¹ f_n t^{z-1} dt + ∑ a_j/(z + j + α - 1) + ∫₁^∞ f t^{z-1} dt` is
  analytic in a convex set containing both the convergence set `V` and `z`.
- `ContDiff ℝ ⊤` denotes analyticity in current Mathlib. `IsCompactTest` (§2.6),
  `IsDeltaSequence` (1.17.3–4), the test function of 33.14.13 `coulombEnergyS_orthogonality_dirac`
  and the hypothesis `hψ` of the five theorems of 2.8 in `ODE/Parameter.lean` now use
  `(⊤ : ℕ∞)` (smooth). The proved delta-sequence theorems use only continuity and are
  unchanged.

All rows are in `reports/RenameMap20261101.tsv`. Build 15,452 jobs.

## Scorer tags and the equianharmonic module (2026-11-04)

The eleven §9.12(ix) theorems of `Airy/Scorer/ExpansionsAndZeros.lean` now carry
`@[dlmf 9.12.ix]`. DLMF states that all zeros of `Gi` and `Hi`, real or complex, are simple, so
`scorerGi_simple_zeros` and `scorerHi_simple_zeros` are DLMF's statements (admitted); the real
case for `Gi` is tagged as a special case.

`EquianharmonicModulus.lean` (the singular modulus `k₃` and `∫₁^∞ dt/√(t³ - 1)`) moved unchanged
from `Weierstrass/` to `EllipticIntegrals/`, namespace `DLMF.EllipticIntegrals`; three
declaration rows and one module row are in the rename map. The two-way pair EllipticIntegrals ↔
Weierstrass remains, because `Weierstrass.SpecialLattices` (23.5.9) needs `K` from Chapter 19
while `EllipticIntegrals.SymmetricRelations` (§19.25(vi)) needs `℘`; the pair was accepted
into `scripts/import_baseline.json` (22 pairs).

## DLMF errata report restricted to DLMF errata (2026-11-04)

`reports/DLMFErrata.tex` now holds only confirmed errata (a, 139 entries) and suspected errata
and unstated conditions (b, 20 entries). Removed: the 30 fixed transcription defects of the
project, the formalization notes that concern only Lean's conventions or the project's own
statements (including the corrected 28.4.22–23 statements), DLMF's own published errata that
the project follows (22.16.14, 23.18.7), the errors in AAR and Beals–Wong (recorded in the
docstrings of `kummerM_kummer_transform`, `nearly_poised_3F2` and `DLMF/Painleve/Airy.lean`) and
the two items checked and cleared (11.5.8, 11.11.16). Twenty former notes that point to a
defect of DLMF itself moved to (b); 8.10.8, 14.12.4, 4.8.5 and 28.6.16 were rechecked against the
DLMF page text. History text (correction dates, round references, former interfaces) was
removed from the entries of (a); former "borderline" entries in (a) are marked "suspected".

## TauCeti name-map decisions (2026-11-04)

The six decisions of `reports/TauCetiNameMap.tex` §6 were adopted, with these refinements:
the complex incomplete gamma and beta families mirror TauCeti's real names
(`Complex.regularizedGamma` for `P`); `AlgebraicAnalytic.hermiteFunction` is replaced by
TauCeti's function (equal up to the cast to `ℂ`); `dlmfResolventCubic` becomes
`eulerResolventCubic`, because TauCeti's `resolventCubic` is the Ferrari cubic; the §33.14
Coulomb functions become `coulombEnergyF/H/S/C`; theta functions keep spelled-out numbers, since
Mathlib's `jacobiTheta₂` is θ₃(πz|τ); the suffix `Big` stays.
The table has 732 rename proposals (370 definitions).

## TauCeti renaming round (2026-11-04)

The renames of `reports/TauCetiNameMap.tsv` were applied in both layers: 3,221 declarations,
including the lemmas that follow a renamed definition, in 643 files (Lean sources, ledgers,
`DEFINITIONS*.md` and reports). Every rename has a row in `reports/RenameMap20261101.tsv`. A
fresh declaration scan finds no old name and every new name; the tag dump is unchanged
(10,814 tags, 9,458 proved, 1,356 admitted), and the build is green.

- Correction to the decisions above: `Statistical.Real.normIncBetaI` has complex parameters and a
  real argument, so it is not TauCeti's `regularizedIncompleteBeta`; it was renamed
  `Statistical.Real.regularizedIncompleteBeta` and receives a bridge on real positive parameters
  instead of being replaced.
- `AlgebraicAnalytic.hermiteFunction` was removed in favour of `TauCeti.hermiteFunction`; the
  former `hermiteFunction_eq_ofReal` is the bridge `ofReal_hermiteFunction` (1.18.E42), and
  `hermiteFunction_eigen` and `hermiteFunction_hilbertBasis` are stated with its cast to `ℂ`.
- Real-variable forms moved into `DLMF.<Area>.Real` (Airy, the §2.10 sums, spheroidal); inside
  such namespaces the shadowed complex names are written `Airy.airyAi`, and `open Real` after an
  area namespace with a `Real` sub-namespace must be written `open _root_.Real`.
- The longer names pushed three files past 1,500 lines. They were split along DLMF subsections:
  `GeneralizedHypergeometric/UnitArgumentDougall` (Dougall's sums),
  `Hypergeometric/QuadraticConnections` (§15.8(iv)) and `EllipticIntegrals/IncompleteInequalities`
  (§19.9(ii)); nine helpers of `EllipticIntegrals/Inequalities` became public for the latter.
- Two old names were shared by different areas. The rewriter applied the first entry to both;
  `Weierstrass.mobius` was then corrected by hand to `modularMobius` (23.15.3), while
  `AlgebraicAnalytic.mobius` is `mobiusMap`.
- Not renamed in this round: the Carlson `R` family (`symEllIntRF/RC/RD/RG/RJ`, 319 names), whose
  map targets clash with the lean-codes `Carlson.carlsonR*` functions; the `P`/`Q` duplicates of
  the incomplete gamma area, which differ from the totalized quotients at the poles of `Γ` and
  need a proof round before merging; and the merges of general-area duplicates.


## Carlson names and the P/Q merge (2026-11-04)

Carlson's symmetric integrals took names of their own in the style of `completeEllipticK`, distinct
from the lean-codes `Carlson.carlsonR*`: `symEllIntRF/RC/RD/RG/RJ` became
`symmetricEllipticRF/RC/RD/RG/RJ`, `symEllIntR` became `symmetricEllipticR`, and the helpers
`symEllIntT`, `symEllIntE`, `symEllIntPm`, `symEllIntDupLambda` and `symEllIntRConj` became
`homogeneousHypergeometricPolynomial` (19.19.1), `elementarySymmetric` (19.19.4),
`quadraticTransformationP` (19.22.5), `duplicationLambda` (19.26.19) and
`symmetricEllipticRConjugateExponent` (19.16.10); 407 public and 53 private names, including six
Theta theorems on `R_F` that were named `carlsonRF_…`. Names with `carlsonR` keep referring to
the lean-codes functions. `EllipticIntegrals/SymmetricSpecialCases` passed 1,500 lines, and
§19.20(iv)–(v) moved to `EllipticIntegrals/SymmetricSpecialCasesRD`.

The two definitions of `P` and `Q` were merged. The totalized quotients
`Statistical.regularizedIncompleteGammaPQuotient` and `…QQuotient` were removed; the continued
`Confluent.regularizedGamma` (`P = z^a γ*`) and `regularizedIncompleteGammaQ` (`1 - P`) are the
only definitions. The new module `IncompleteGamma/Regularized` holds the bridges
`regularizedGamma_eq` (`P = γ/Γ` for `a ∉ -ℕ`) and `regularizedIncompleteGammaQ_eq'`
(`Q = Γ(a,z)/Γ(a)` for every `a` and `z ≠ 0`; at `a = -n` both sides vanish), together with
the P/Q theorems formerly in `Statistical/IncompleteGamma` (8.2.5, 8.2.7, 8.4.10–8.4.11,
8.8.5–8.8.6 and the TauCeti
bridges), restated for the continued functions with unchanged hypotheses. Stronger primed forms
were added for 8.2.4 (`Q`), 8.2.5 (no hypotheses; it replaces `normIncGammaContinued_complement`)
and 8.2.7 (all `a`). Every other theorem already stated its result for the continued functions;
twenty were renamed from `…Quotient…` names. The only parameter where the two `P` definitions
differed, `a = -n`, is excluded by the hypotheses of every theorem that used the quotient. The tag
count is unchanged (10,814 tags, 9,458 proved, 1,356 admitted).

## General-area duplicate merges (2026-11-04)

The duplicate definitions of Chapters 1, 2 and 19 were merged into one canonical home each:
- `AsymptoticApproximations.stieltjesTransform` (2.6.8) was removed.
  `AlgebraicAnalytic.stieltjesTransform` (1.14.47) is the definition, and 2.6.8 is the theorem
  `stieltjesTransform_eq`.
- `AsymptoticApproximations.IsLinearODE2SolutionOn` (2.7.1) was removed. The §2.7 theorems use
  `AlgebraicAnalytic.IsLinearODE2SolutionOn f g 0`, and 2.7.1 is the theorem
  `isLinearODE2SolutionOn_iff_isODE2SolutionOn`, which relates it to `Painleve.IsODE2SolutionOn`.
  The structure `Heun.IsLinearODE2On` became an abbreviation of the homogeneous case, with the
  API `differentiableAt`, `hasDerivAt_deriv` and `mk`.
- `AsymptoticApproximations.laurentCoeffAtZero` was removed in favour of
  `AlgebraicAnalytic.laurentCoeff f 0`. 2.10.26 is `laurentCoeff_zero_eq`, and `laurent_expansion`
  is stated with it.
- `AsymptoticApproximations.forwardDiff` was removed in favour of Mathlib's `fwdDiff 1`.
- `EllipticIntegrals.segmentIntegralFromZero` was removed in favour of `Core.primitive`, with the
  unfolding lemma `EllipticIntegrals.primitive_eq_integral`. The lemmas named
  `…segmentIntegralFromZero…` became `…primitive…`.
- `BernoulliEuler.binomialSeriesCoeff` (a polynomial over `ℚ`) and
  `AsymptoticApproximations.binomSeriesCoeff` (its complex value) are both kept. For rational ratios
  `pⱼ/p₀`, the bridge `binomSeriesCoeff_eq_eval_binomialSeriesCoeff` identifies them.

The names that contained "DLMF" were spelled out:
- `fourier_inversion_dlmf` became `fourierTransform_inversion_integral`.
- `dlmfExamplePerm…` became `examplePermutation…`.
- `dlmf_12_13_6_counterexample` became `parabolicCylinderU_half_zero_ne_erfc_mul`.
- `askey_gasper_dlmf` became `askeyGasperPolynomial_pos`.
- `dlmf_14_27_no_boundary_zero` became `not_tendsto_associatedP_one_neg_half_zero`.
- `zonalPolynomial_eq_dlmf` became `zonalPolynomial_eq_integral_leadingMinor`.
- `isCarmichael_iff_dlmf` became `isCarmichael_iff_composite_pow_modEq`.
- The Weierstrass instance became `instNonemptyPeriodPair`.

The infrastructure names `Core.dlmfUpstream` and `UpstreamPointer.dlmf` were kept. The tag count is
unchanged (10,814 tags, 9,458 proved, 1,356 admitted). The tagged definitions of 2.6.8, 2.7.1 and
2.10.26 are now tagged theorems. No new two-way area pairs were introduced.


## Parallel DLMF proof round (2026-11-04)

This round removes **25 direct admissions**, reducing **1,058 to 1,033**. Three agents worked
in parallel with the coordinating zeta development. The requested aspiration of about 200 removals
was not reached. The work concentrated on shared analytic identities with useful corollaries;
existing public theorem statements and mathematical definition bodies are unchanged.
The [machine-readable manifest](ProofRound20261104.json) records the exact theorem inventory,
axiom checks, coverage comparison, and deferred statement issues.

### Completed proofs

**Elliptic integrals: eight admissions.** [Expansions](DLMF/EllipticIntegrals/Expansions.lean)
proves `incompleteEllipticF_hasSum`, `incompleteEllipticE_hasSum`,
`incompleteEllipticPi_hasSum` (19.5.4₁–₃), and `completeEllipticK_eq_nome_series` (19.5.8).
[SymmetricConnection](DLMF/EllipticIntegrals/SymmetricConnection.lean) proves
`symmetricEllipticRJ_change_parameter` (19.21.12–13), including negative-parameter principal
values and a zero node. Its primed extension also permits `p = x` or `q = x`, retains both
DLMF tags with the stronger-form comment, and makes the original a corollary.
[SymmetricSpecialCases](DLMF/EllipticIntegrals/SymmetricSpecialCases.lean) proves
`symmetricEllipticRJ_special_p` (19.20.13), `symmetricEllipticRJ_principalValue`
(19.20.14–15), and `symmetricEllipticRJ_principalValue_complete` (19.20.17).
The parameter-change proof uses a smooth logarithmic primitive after subtracting comparison
kernels at every pole, avoiding a change of excision intervals for the two-pole case.

**Elementary and Lambert functions: six admissions.** The
[Lambert series](DLMF/Elementary/LambertW/Series.lean) now has independent proofs of
`lambertC_hasSum` and `lambertC_real_branches` (4.13.6), through the already proved incomplete
Gamma inverse series and coefficient recurrence. The continued-fraction proofs establish
`log_one_add_continuedFraction` (4.9.1), `log_ratio_continuedFraction` (4.9.2),
`arctan_continued_fraction` (4.25.4), and `arctanh_continued_fraction` (4.39.3) on their original
complex domains. The shared logarithmic Jacobi fraction is identified on the real axis by its
minimal Legendre solution, then continued using pole-free value bounds and Vitali's theorem.
Even contraction supplies the fraction for `log(1+z)`.

**q-hypergeometric functions: six admissions.** The proofs complete `bilateral_two_sum`
(17.8.4), `bilateral_two_continues`, the analytic `qPhi_classical_limit` (17.4.2),
`heine_classical_derivative_limit`, `heine_fine_expansion_third` (17.6.11), and
`heine_fine_expansion_fourth` (17.6.12). The bilateral identity uses Ismail continuation from
Bailey–Daum with cleared infinite products. A uniform successive-term ratio supplies Tannery's
majorant for the classical limit. Fine's third and fourth transformations follow from checked
functional recurrences and vanishing iteration remainders; neither uses the false first formula.

**Zeta functions: five admissions.** [HurwitzIntegrals](DLMF/Zeta/HurwitzIntegrals.lean)
completes `hurwitzZetaComplex_hermite` (25.11.29) and
`tendsto_integral_alternating_hurwitz` (25.11.35), including its conditionally convergent
imaginary-axis case. [ElementaryKernels](DLMF/Zeta/IntegralReps/ElementaryKernels.lean)
completes `riemannZeta_eq_integral_arctan_cosh`,
`riemannZeta_eq_integral_arctan_exp_sub_one`, and
`riemannZeta_eq_integral_arctan_exp_add_one` (25.5.10–12). Hermite's formula follows from the
Bose–Einstein sine transform, Gamma Laplace integrals, Fubini, and continuation in the order.
The hyperbolic-cosine formula uses the hyperbolic-secant Fourier transform, obtained from the
second beta integral and Gamma reflection. Conditional convergence is proved before Abel damping
identifies the alternating integral's boundary value.

### Reusable support and validation

General results live in `DLMFMathlib`, including uniform-ratio Tannery convergence, positive
continued-fraction convergence and Jacobi value regions, normalized Taylor products, positivity
propagation, punctured half-planes, improper tail derivatives, logarithmic principal-value
comparison kernels, Gamma Fourier convergence, beta half-line integrals, vertical principal
powers, Laplace sine/cosine integrals, and the Bose–Einstein and hyperbolic-secant transforms.
The existing Gamma half-line beta and Binet APIs are adapters to the factored shared results.
Upstream reuse is recorded in [CREDITS.md](CREDITS.md).

The ordinary full build passes **15,516 jobs**. Every changed or new Lean file passes
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`, after rebuilding its imports.
Every completed original theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
The fresh full audit finds 1,059
source-ranged theorem declarations depending on admissions, down from
1,084.
The tag dump records **10,816 reference/declaration entries**:
**9,485 proved**, **1,331 admission-dependent**, and no nonstandard
axioms. All 1,031 upstream pointers remain. The two new entries are the stronger elliptic
parameter-change theorem's tags; no existing entry is removed or regresses.

`import_survey.py --baseline scripts/import_baseline.json` reports no new two-way area pair,
foundational imports outside the permitted layer, closure violations, missing modules, or file
cycles. Existing public source headers and definition bodies compare unchanged against the
starting commit. All changed/new Lean lines are at most 100 characters; all 1,452 project Lean
files are at most 1,500 lines; `git diff --check` passes. The Chapter 4, 6–8, 17, 19 and 25
acquisition ledgers are refreshed from the compiled dump. That refresh also corrects stale ledger
statuses from earlier rounds; only the 25 manifest entries are credited to this round.

### Statement issues identified in the proof round

At the end of this round the tagged statements below were unchanged pending user approval.
The [approved repairs](#approved-chapter-17-statement-repairs-2026-11-05) are now applied.
The retained counterexamples describe the original printed forms and use only standard axioms.

* **Fine's first transformation, 17.6.9:** the original `heine_fine_expansion` has regular terminating
  parameters `q=1/2`, `a=4`, `b=3/4`, `z=0` for which the left side is `1` and the right side
  is `1/5`. The permanent proof is
  [`fine_first_transformation_counterexample`](DLMF/QHypergeometric/BasicSummations/FineCounterexample.lean).
  The formula and its displayed constraint match the [current DLMF page](https://dlmf.nist.gov/17.6.E9).
  A checked functional recurrence suggests replacing the first series denominator
  `(azq²/b;q)ₙ` by `(aq²/b;q)ₙ`. The latter is already regular under the existing `aq/b`
  regularity hypothesis; the `azq²/b` regularity condition becomes unnecessary. Temporary Lean
  checks prove the recurrence, the proposed denominator's regularity, and the repaired
  counterexample's series sum `5/2` and right side `1`. This is an **inferred repair**: the full
  repaired transformation has not been proved, and Fine (1988), pp. 12–15, was inaccessible.
* **Terminating q-Dixon sum, 17.7.6:** the original `q_dixon_terminating` permits `q=1/2`, `n=1`, `b=3`,
  `c=1/3`. The lower parameters satisfy its finite regularity assumptions. Its series is
  `-9/10`, whereas the uncancelled printed quotient has `(bc;q)₁=0` in its denominator and
  totalizes to `0`. See
  [`qDixon_terminating_quotient_counterexample`](DLMF/QHypergeometric/HigherSummationCounterexamples.lean)
  and the [DLMF formula](https://dlmf.nist.gov/17.7.E6). This is an exceptional-parameter issue
  in the local literal quotient. A repair should cancel the shifted-factorial factors before
  division, or require regularity of the right-hand denominator.

### Next priorities

1. Prove the two corrected Chapter 17 summations; the approved statement repairs below
   remove their known counterexamples.
2. Use the proved symmetric principal-value machinery to bridge Legendre's `Π` to `R_F/R_J`.
   This is expected to unlock 19.7.8–10, 19.6.5, and 19.25.4,16.
3. Extend the zeta parameter-calculus API to the remaining Hurwitz derivative integrals and
   digamma moments (25.11.32,34), with endpoint estimates and differentiation under integrals.
4. Continue q-transformations through reusable recurrence and analytic-continuation packages.
   Treat exceptional product zeros explicitly before using literal quotient identities.
5. Plan the large Mathieu, spheroidal, and general asymptotic blocks as separate analytic
   infrastructure projects. Their admission counts alone do not make them short proof rounds.
   Supporting-source-only statements without a DLMF counterpart retain lower priority.


## Approved Chapter 17 statement repairs (2026-11-05)

The user approved both repairs after reviewing the counterexamples and proposed formulas.
This section records the specification-only stage. Both core summations were left admitted
at that stage; the following proof round proves both.

* `heine_fine_expansion` now uses `(aq²/b;q)ₙ` as its first-series denominator, with
  `QDenominatorRegular [b*q,a*q/b] q`. The obsolete `azq²/b` regularity condition is dropped.
  Its `dlmf` comment explicitly records the difference from the printed DLMF 17.6.9 formula.
  The recurrence supporting this repair was checked in the preceding round, and the permanent
  `fine_first_shifted_denominator_rhs` verifies right side `1` at the original counterexample.
  The full transformation was left admitted at this stage; the inferred reference typo was not
  independently confirmed against Fine (1988).
* `q_dixon_terminating'` is the cancelled-product form in
  [Dixon](DLMF/QHypergeometric/Dixon.lean). It retains the original finite lower-parameter
  regularity hypotheses and has right side
  `(q^(n+1),bc*q^n;q)_n / (b*q^n,c*q^n;q)_n`. Its two denominator parameters are regular under
  those hypotheses: a zero would force `b` or `c` to equal `q^(-n-j)`, `0 ≤ j < n`, which
  makes a retained lower factor zero. The theorem was left admitted at this stage. The primed name and tag
  comment record its extension to removable zeros of the printed quotient.
* `q_dixon_terminating` retains the literal printed quotient and adds the explicit hypothesis
  `(q,bc;q)_n (b,c;q)_(2n) ≠ 0`. It became an algebraic corollary of the primed theorem,
  using `(x;q)_(2n) = (x;q)_n (x*q^n;q)_n`; it therefore depended on that admission at this stage.
  The two declarations live together in `DLMF/QHypergeometric/Dixon.lean`, imported by the
  area umbrella and `HigherSummations.lean`, keeping the latter below the file-length limit.
  The permanent `qPhi_qDixon_eq_cancelled_quotient` verifies agreement with `-9/10` at the
  original `bc=1` counterexample, independently of the admitted summation.

Both original counterexamples are retained as evidence about the printed expressions.
The statement changes are recorded in `reports/RenameMap20261101.tsv`; the Chapter 17
acquisition ledger distinguishes the corrected formulas, the literal quotient's extra domain
hypothesis, and the proof obligations at this stage. The preceding proof-round manifest is retained
as a dated snapshot; this section supersedes its deferred-repair status.

Validation at the repair stage: the full build passed 15,518 jobs. All six changed/new Lean modules pass strict
source checks with `autoImplicit=false` and `relaxedAutoImplicit=false`. Both positive
exceptional-parameter checks and both original counterexamples use only `propext`,
`Classical.choice`, and `Quot.sound`; the two core summations and the literal q-Dixon corollary
depended on `sorryAx` at this stage. The fresh tag dump reports no nonstandard axioms.
The import survey reports no new two-way area pairs, foundational/closure violations, missing
imports, or file cycles. Source comparison finds exactly the two approved public statement
changes and no definition-body changes or missing declarations. Direct admissions remained
1,033. Formatting checks pass, all changed Lean lines are at most 100 characters, and all
1,453 Lean source files are at most 1,500 lines.

## Parallel DLMF proof round (2026-11-05)

This round removes **25 direct admissions**, reducing **1,033 to 1,008**. Three parallel
agents worked with the coordinating zeta development. The baseline is the working tree after
the approved Chapter 17 repairs; the preceding round's uncommitted work is retained.
The [manifest](ProofRound20261105.json) records the completed declarations and validation.
Existing public statements and public and private definition bodies are preserved.

### Completed proofs

**Elliptic integrals: twelve admissions.** The new
[Legendre principal-value bridge](DLMF/EllipticIntegrals/LegendrePrincipalValue.lean) connects
Legendre's `Π` to `R_F` and `R_J`, including interior poles. Its cutoff is transformed into
asymmetric excision intervals whose distance ratio tends to one. This proves:

- `completeEllipticPi_of_one_lt` and `completeEllipticPi_of_one_lt_special` (19.6.5–6),
  including the characteristic and modulus limits in the three-part second statement;
- `incompleteEllipticPi_special_RC` (19.6.12), with its principal-value cases;
- `incompleteEllipticPi_add_first`, `incompleteEllipticPi_add_second` and
  `incompleteEllipticPi_add_third` (19.7.8–10);
- `tendsto_symmetricEllipticRJ_zero` and `tendsto_symmetricEllipticRJ_zero_left`
  (19.20.7,10), including both signs of the parameter approaching zero;
- `completeEllipticPi_pv_eq` and `incompleteEllipticPi_pv_eq` (19.25.4,16);
- `bulirschCel_eq_symmetricElliptic` and `bulirschEl3_eq_symmetricElliptic` (19.25.19,22),
  including negative-parameter principal values.

The first addition formula has a new primed extension to real moduli satisfying `k² < 1`,
with the original statement retained as a corollary and both tagged. Supporting results cover
parameter continuity, repeated nodes, cutoff convergence and principal-value homogeneity.
[SpecialCases](DLMF/EllipticIntegrals/SpecialCases.lean) now has no direct admissions.

**Basic hypergeometric functions: eight admissions.** The corrected
`heine_fine_expansion` (17.6.9) is proved by contiguous relations, finite telescoping and a
uniform series limit in [FirstFine](DLMF/QHypergeometric/BasicSummations/FirstFine.lean).
The cancelled-product `q_dixon_terminating'` (17.7.6) is proved from a denominator-free
polynomial identity, preserving removable zeros and `n = 0`; the literal quotient's existing
corollary `q_dixon_terminating` is now proved from this form.

The finite polynomial and q-difference machinery proves `four_phi_three_parity` (17.7.9),
`four_phi_three_base_square_first` (17.7.12) and `four_phi_three_base_square_second` (17.7.13).
Finite-to-infinite limits prove `qPhi3_sears_first` and `qPhi3_sears_second` (17.9.6–7).
Coefficientwise q-Pfaff–Saalschütz proves `qPhi3_terminating_quadratic` (17.9.17), whose
unchanged statement moves into
[TerminatingQuadraticTransformation](DLMF/QHypergeometric/TerminatingQuadraticTransformation.lean).
All original finite regularity and exceptional-parameter cases remain covered.

The proved finite bilateral support, shift and continuity API is retained in
[FiniteBilateralTransformations](DLMF/QHypergeometric/FiniteBilateralTransformations.lean)
for subsequent bilateral work. It introduces no admissions.

**Zeta functions: five admissions.**
[HurwitzDerivativeIntegrals](DLMF/Zeta/HurwitzDerivativeIntegrals.lean) proves
`integral_pow_mul_digamma` and `integral_deriv_hurwitzZetaComplex` (25.11.32,34).
Joint holomorphy gives commuting order and argument derivatives. The shift recurrence isolates
the logarithmic endpoint at zero; a harmonic correction makes the order derivatives an Appell
family, whose alternating binomial combination gives the digamma moments.
[HurwitzIntegrals](DLMF/Zeta/HurwitzIntegrals.lean) now has no direct admissions.

[HurwitzAsymptotics](DLMF/Zeta/HurwitzAsymptotics.lean) proves
`hurwitzZetaComplex_asymptotic`, `deriv_hurwitzZetaComplex_neg_one_asymptotic` and
`deriv_hurwitzZetaComplex_neg_two_asymptotic` (25.11.43–45). The one-step Euler–Maclaurin
formula is extended to the principal slit plane. Uniform sector bounds and compact uniformity
in the order give the remainder estimates; Cauchy's estimate controls its order derivative.
The finite-tail derivatives come from the simple-root derivative of a Pochhammer polynomial.
This file now also has no direct admissions.

### Foundational and general support

The existing Hurwitz parameter API moves unchanged into
[Basic.HurwitzProperties](DLMF/Zeta/Basic/HurwitzProperties.lean), which also provides joint
analyticity and the mixed derivative formula. It uses only foundational imports. The new
[Pochhammer derivative module](DLMF/Hypergeometric/Basic/PochhammerDerivatives.lean) gives the
value of the derivative at a negative integer when the rising factorial has a simple zero.

The new general modules in `DLMFMathlib` provide Appell antiderivatives, logarithmic monomials
on complex rays, slit-plane translation bounds, bounds for decaying powers and principal-value
level-set cutoffs. All are registered in the umbrella. Source attribution is in
[CREDITS](CREDITS.md#special-function-proof-round-2026-11-05).

### Validation

Every completed original theorem has a compiled axiom audit containing only `propext`,
`Classical.choice` and `Quot.sound`. The complete project audit covers 70,574 declarations.
The DLMF dump has 10,818 entries:
9,512 proved, 1,306 admitted and none with nonstandard axioms, with all 1,031 upstream
pointers retained. All baseline entries remain; 26 existing entries are newly proved, and
the stronger 19.7.8 statement adds one proved entry. These figures are recorded by the manifest.
The full build (15,566 jobs) and strict checks of 47 changed/new modules and
entry points pass, with `autoImplicit` and `relaxedAutoImplicit` disabled.

The independent source comparison covers 22,777 baseline public declarations and all existing
public and private definition bodies: no missing declaration, changed public header, changed
definition body, new admission or new axiom. Thirteen public declarations move files while
retaining their names and statements. The import survey reports no new two-way area pair,
foundational or closure violation, missing import or file cycle; the existing 22 two-way pairs
are unchanged. All 1,477 project Lean files satisfy the 1,500-line limit; changed/new Lean lines
satisfy the 100-character limit; `git diff --check` passes. The Chapter 17, 19 and 25 acquisition
ledgers are refreshed from the compiled tag dump.

### Next priorities

1. Continue the remaining finite and bilateral Chapter 17 transformations. The finite bilateral
   shift API is ready; the Watson-type bilateral transformation still needs its product
   prefactor and an extension across exceptional shifted lower products.
2. Apply the elliptic principal-value and parameter-continuity APIs to the remaining endpoint
   asymptotics and conversions, preserving the distinction between convergent integrals and
   principal values.
3. Develop the logarithmic expansions of Lerch's transcendent and the polylogarithm
   (25.14.3 and 25.12.12). The Hurwitz order-calculus API now supplies the needed analytic
   input, but the expansions require additional series or contour arguments.
4. Treat the large Mathieu, spheroidal and general asymptotic blocks as separate infrastructure
   projects. Their admission counts do not imply correspondingly short proof rounds.

## Continued parallel DLMF proof round (2026-11-05)

This round removes **13 direct admissions**, reducing **1,008 to 995**.
The baseline is commit `1e4cfe603822948f9f46b42f1db41fded4b3fd59`, containing the preceding
proof round. Three parallel agents worked with the coordinating Lerch and polylogarithm
development. The [manifest](ProofRound20261105b.json) records the completed original
admissions, compiled axiom checks and preservation audit. Existing public statements and
public and private definition bodies are preserved.

### Completed proofs

**Basic hypergeometric functions.** The terminating q-Whipple product
`four_phi_three_infinite_product` (17.7.11) follows a finite telescoping recurrence and two
initial values. Paired upper parameters are combined before division, retaining vanishing
upper parameters and product values.

The terminating q-Clausen identity `qPhi4_square` (17.9.18) is proved by finite
recurrences with explicit rational telescoping certificates. Squaring the two-step
four-phi-three recurrence gives the same three-step recurrence as the five-phi-four
series; three initial values identify them. Laurent polynomial continuation and separate
zero-parameter cases cover every terminating alternative in the original statement.

Three bilateral identities are proved with their original hypotheses:

- `qPsi8_terminating_to_qPsi4` (17.10.3): a bilateral shift reduces the doubly terminating
  sum to the project's finite Watson identity. Finite product reversal gives the prefactor;
  finite-prefix regularity and continuity retain exceptional shifted lower products.
- `qPsi2_gaussian_bilateral` (17.10.4): a two-sided limit of the terminating formula,
  using a summable Gaussian majorant and convergence of the shifted products.
- `qPsi2_transformation_two` (17.10.2): applying the Gaussian formula with exchanged
  parameter pairs gives the cleared identity. Joint annular continuity and polynomial
  avoidance remove the extra intermediate product exclusions.

**Elliptic integrals.** The endpoint regularization proves
`symmetricEllipticRD_asymp_small_z` (19.27.8),
`symmetricEllipticRJ_asymp_large_p` (19.27.11),
`symmetricEllipticRJ_asymp_small_xp` (19.27.14) and
`symmetricEllipticRJ_asymp_small_x` (19.27.15). Subtracting the singular leading kernel
makes the remaining integrals absolutely convergent. Exact square-root shift integrals
control the joint small-node errors and the first-order remainder at a single zero node.
These estimates retain the original exceptional-node and parameter ranges.

`symmetricEllipticRF_asymp_large_z` (19.27.2) uses the comparison pole
`σ = (√x + √y)²/4`. The difference between the pair-root kernel and `1/(t+σ)` has
zero integral. Subtracting a constant outer weight produces a rational majorant with
an explicit logarithmic integral. Combining that estimate with the `R_C` logarithmic
remainder gives the original two-node asymptotic uniformly along its approach set.

**Zeta functions.** `polylog_add_exp_mul_polylog_inv` (25.12.13) follows the Hurwitz
functional identity on the unit circle, continuation to a logarithmic strip and the
polylogarithm derivative recurrence. Negative integer orders, where the Gamma factor
vanishes, are handled directly.

`lerchPhi_neg_eq_mellinBarnes` (25.14.8) uses Gamma reflection to bound the vertical kernel
by a polynomial times `exp(-π|y|)`. Mellin inversion and Fubini prove an initial domain;
continuation in the order and logarithmic argument gives the full stated branch domain.

`tendsto_lerchPhi_hermite` (25.14.6) uses the Gamma–Laplace integral and the Bose–Einstein
sine integral in an initial half-plane. Integrable uniform bounds continue the formula
in the order and logarithmic argument. Dominated convergence proves the unit-circle
boundary for `Re s > 1`, and the finite ray integrals converge to the required limit.
The theorem's docstring now correctly describes absolute convergence in that boundary
range; its statement is unchanged.

### Foundational and general support

The proved Lerch continuation and parameter API moves into
[Basic.LerchContinuation](DLMF/Zeta/Basic/LerchContinuation.lean) and
[Basic.LerchProperties](DLMF/Zeta/Basic/LerchProperties.lean). The proved polylogarithm
special-value, derivative and analytic API moves into
[Basic.PolylogProperties](DLMF/Zeta/Basic/PolylogProperties.lean). Existing names,
definitions, statements and DLMF tags are retained. The foundational layer supplies the
entire order dependence of Lerch's function in the unit disk. The former continuation
module remains an import shim; `Polylog.lean` is an umbrella for its theorem modules.

New general modules cover horizontal-strip exponential integrals, polynomial power bounds,
a linear exponential bound for the complex sine, weighted Bose–Einstein integrability,
two-sided integer sums, and square-root and logarithmic comparison integrals. All are
registered in `DLMFMathlib.lean`. The Gamma-product Barnes kernel moves to the Gamma area;
the existing hypergeometric declaration remains an adapter. Attribution is recorded in
[CREDITS](CREDITS.md#continued-special-function-proof-round-2026-11-05).

### Deferred statement correction

`lerchPhi_transformation` (25.14.7) is false as a pointwise identity at positive integer
orders under Lean's totalized Gamma function. The independent
[check](scripts/CheckLerchTransformation.lean), importing only proved foundational
modules, establishes `Re Φ(1/2, 1, 1/2) ≥ 2`; the right-hand side is zero because
`Γ(1-1) = 0`, regardless of its finite bracket. Both checking lemmas use only standard
axioms. The tagged statement and its admission are left unchanged pending approval.
The proposed repair excludes `s = n + 1` for every natural `n`; positive integer orders
would require a separate limiting formulation. This exclusion was subsequently approved
and applied in the [2026-11-06 repair](#lerch-transformation-order-exclusion-2026-11-06).

### Validation

The full build passes with 15,634 jobs. All 55 changed/new modules and entry points pass
strict checks with `autoImplicit=false` and `relaxedAutoImplicit=false`; their recorded
source hashes match the final files. All 13 completed original theorems have only
`propext`, `Classical.choice` and `Quot.sound` as axioms. The complete compiled dependency
and axiom audit covers 71,396 declarations, with no additional nonstandard axioms and
no admitted dependencies in the foundational layer.

The fresh DLMF dump contains 10,818 entries: **9,525 proved**, **1,293 admitted**, and
zero with nonstandard axioms. All 1,031 upstream pointers and all baseline entries remain;
13 existing entries become proved and no tag is added or removed. The Chapter 17, 19
and 25 acquisition ledgers are refreshed from this dump; older stale status prose is
reconciled without counting those earlier proofs as new completions.

Independent preservation checks compare 23,069 baseline public declarations, all existing
public and private definition bodies, and 8,795 tagged declarations: zero missing names,
changed headers, changed definition bodies, changed tags, new admissions or new axioms.
The 54 declaration moves retain their statements and bodies. The import survey reports
no new two-way area pairs and no foundational/closure violations, missing modules or
file cycles; the existing 22 pairs are unchanged. All 1,512 project Lean files satisfy
the 1,500-line limit, changed Lean lines satisfy the 100-character limit, and
`git diff --check` passes. The new counterexample script also passes its strict check
and a standard-only axiom audit. No changes were committed by the agents.

### Next priorities

1. Use annular continuity and the bilateral Gaussian identities for the remaining
   two-psi-two transformation and the eight-psi-eight and ten-psi-ten connections.
2. Apply the Carlson logarithmic comparison to 19.20.11 and 19.27.13, then extend the
   regularized-kernel estimates to the remaining endpoint asymptotics.
3. Derive the Lerch and polylogarithm logarithmic expansions (25.14.3 and 25.12.12), using
   the new Barnes representation and the foundational derivative API.
4. Develop the large Mathieu and spheroidal admission blocks as dedicated infrastructure
   projects; their high counts do not imply short independent proofs.

## Lerch transformation order exclusion (2026-11-06)

The user approved the positive-integer exclusion for DLMF 25.14.7. The statement of
`DLMF.Zeta.lerchPhi_transformation` now includes
`(hs : ∀ n : ℕ, s ≠ (n : ℂ) + 1)`. All other hypotheses, the conclusion and the DLMF tag
are unchanged. No definition body changes. The theorem remains admitted, so the direct
admission count remains 995. Positive integer orders require a separate limiting formulation.

The existing [counterexample check](scripts/CheckLerchTransformation.lean) remains as evidence
for the exclusion: `Re Φ(1/2, 1, 1/2) ≥ 2`, while the pointwise Gamma-factor expression
vanishes at `s = 1`. The preceding proof-round manifest retains its original proof counts
and records this approval as a subsequent statement repair.

Validation: `lake build > /tmp/DLMF-build.log 2>&1` passes (15,634 jobs). Strict checks
of `DLMF/Zeta/Lerch.lean`, `DLMF.lean` and the counterexample script pass with both
implicit-variable options disabled. The counterexample lemmas retain only standard
axioms. A comment-stripped source comparison confirms the extra hypothesis is the only
Lean code change in this repair. The import survey, file/line limits and `git diff --check`
pass. No definition, conclusion, DLMF tag or admission count changes; no commit was made.

## Parallel DLMF proof round (2026-11-06)

This round begins at commit `4a5735564cebeceea6e0ea7093d5aadcb62f4f59`, after the
approved Lerch positive-integer exclusion. It removes **11 direct admissions**, reducing
**995 to 984**. The [manifest](ProofRound20261106.json) lists each completed original
statement and its compiled axiom dependencies. Existing tagged statements, definition
bodies, normalizations, branches and exceptional-parameter domains are preserved.

### Bilateral basic hypergeometric identities

The first two-psi-two transformation, `qPsi2_transformation_one` (17.10.1), follows by
transposing two convergent Gaussian bilateral sums. Joint annular continuity retains
the zero lower parameter, so the proof covers the full original statement.

`bilateral_six_sum` (17.8.7) follows from a denominator-cleared six-phi-five identity,
a semi-finite shift and holomorphic continuation of the root-free kernel. The argument
retains zeros of shifted lower infinite products and does not divide by `(q/a;q)_∞`.
An integer-index cancellation theorem handles the principal square roots, including
negative indices. `bilateral_six_continues` then follows from the analytic product side
and equality of the series germ on the original convergence annulus.

### Symmetric elliptic endpoint estimates

`symmetricEllipticRJ_zero_asymptotic` (19.20.11) and
`symmetricEllipticRJ_asymp_small_xy` (19.27.13) follow by subtracting the singular
first-kind and degenerate third-kind kernels. The regularized numerator is bounded by
`a/(t+a)`, where `a=(x+y)/2`; integrating this bound gives a logarithmic remainder.
The negative third-kind parameter in 19.20.11 uses the existing principal-value
parameter-change identity, rather than a positive-parameter restriction.

`symmetricEllipticRD_asymp_large_z` (19.27.7) and
`symmetricEllipticRG_asymp_large_z` (19.27.4) use the first-kind logarithmic estimate
and exact relations between Carlson's symmetric integrals. Their error comparisons
retain one-zero-node endpoints where the original statements allow them.

`symmetricEllipticRJ_asymp_large_x` (19.27.16) follows from a pair-root substitution
that identifies the leading quadratic `R_C` term exactly. The difference is bounded
by `(3/x) * ‖R_F‖`, uniformly in the positive third-kind parameter. The first-kind
logarithmic estimate then gives the stated joint small-node limit.
`symmetricEllipticRD_asymp_large_x` (19.27.9) is the specialization with the third-kind
parameter equal to the repeated node, with the relative error controlled by a positive
lower bound for the elementary leading factor.

### Lerch logarithmic expansions

`hasSum_lerchPhi_log` (25.14.3_1) regularizes the Hermite representation by an entire
incomplete-Gamma/Kummer term. Its derivatives lower the order, and its Taylor
coefficients at zero are the Hurwitz zeta values. An identity theorem extends the
negative-real logarithmic calculation to the principal slit strip. Finite parameter
shifts give the full admissible complex-parameter domain.

`hasSum_lerchPhi_log_nat` (25.14.3_2) uses an order-one primitive normalized by the
Binet digamma integral. Successive normalized holomorphic primitives give the higher
orders; their derivatives and boundary limits identify the logarithmically corrected
Lerch expression. Taylor expansion omits exactly the coefficient at `n=m-1`.
Parameter shifts retain all originally allowed nonpositive-real nonintegral parameters.
Both proofs preserve the entire original domains and their principal branches.

The foundational Lerch API now includes its proved finite parameter recurrence,
the cut-plane bridge to the polylogarithm, the weighted order-lowering derivative
and the absolutely convergent unit-circle boundary limit. General logarithmic
boundary estimates live in `DLMFMathlib`, with no theorem-layer imports into the
foundations. Attribution is recorded in [CREDITS](CREDITS.md#special-function-proof-round-2026-11-06).

### Polylogarithm branch correction

The literal statement `hasSum_polylog_log` (25.12.12) uses `Complex.log (1/z)` in its
singular term. At `z=-1`, this principal logarithm is `πi`, whereas `-Complex.log z`
is `-πi`. At order `s=0` the inverse singular terms differ, and uniqueness of the
convergent series gives a contradiction. All original hypotheses hold at this point.
The [independent Lean check](scripts/CheckPolylogLogarithm.lean) proves the negation
of that instance with standard axioms only.

`PolylogLogarithmic.hasSum_regularized` proves the corrected formula with `-log z`
on the entire existing domain, by specializing the proved Lerch expansion at `a=1`.
The repair replaces only `Complex.log (1/z)` by `-Complex.log z` in the original
tagged statement and adjusts its documentation. It was left pending approval at the
end of the proof round and is not counted among that round's eleven removals. The
subsequent [approved correction](#approved-polylogarithm-logarithm-correction-2026-11-06)
applies it and proves the original tagged theorem.

### Next priorities

1. Specialize Bailey's six-psi-six sum to the remaining four-psi-four identity while
   retaining removable central-parameter exceptions; derive its analytic continuation.
2. Use the uniform elliptic remainder estimates for the remaining coupled endpoint
   limits and degenerate specializations.
3. Prove the repaired Lerch transformation (25.14.7); its positive-integer exclusion
   is already approved. The large-argument formula (25.14.9) needs additional inversion
   and parameter-derivative continuation infrastructure.
4. Treat the large Mathieu and spheroidal admission blocks as dedicated projects.
   Their numerous admissions share substantial spectral and asymptotic prerequisites.

### Validation

The full build passes with 15,686 jobs. All 38 changed/new modules and entry points
pass strict checks with `autoImplicit=false` and `relaxedAutoImplicit=false`, with
source hashes matching the final files. All eleven completed original theorems have
only `propext`, `Classical.choice` and `Quot.sound` as axioms. The counterexample script
also passes strict compilation and an independent standard-only axiom audit. The
complete compiled dependency audit covers 71,868 project declarations, with no
additional nonstandard axioms and no admitted dependencies in the foundational layer.

The fresh DLMF dump contains 10,818 entries: **9,535 proved**, **1,283 admitted**,
and zero with nonstandard axioms. All 1,031 upstream pointers remain. Ten existing
entries become proved; no tag is added, removed or changed. The untagged analytic
continuation of Bailey's summation accounts for the eleventh direct admission removal.
The Chapter 17, 19 and 25 acquisition ledgers are refreshed from this dump; stale
statuses of earlier Chapter 17 proofs are reconciled without counting them as new
completions.

Independent checks compare 23,424 baseline public declarations, every existing public
and private definition body, and all 8,804 source-attached DLMF attributes: zero missing
names, changed headers, changed definitions, changed tags, new admissions or new axioms.
Seven declaration moves preserve their statements and names. Independent mathematical
reviews of the Lerch and elliptic endpoint packages find no branch, normalization or
domain defects; their recorded source hashes match the final files.

The import survey reports one new allowed two-way area pair, **IncompleteGamma ↔ Zeta**:
the integer Lerch base uses the canonical incomplete-Gamma special-value theorems.
The reverse area import already existed. The file graph remains acyclic, and there are
no foundational import, `DLMF.Basic` closure, missing-module or file-cycle violations.
The baseline records the new pair, bringing its total to 23. No dependency pins,
build settings or toolchain files change. All 1,539 project Lean files meet the
1,500-line limit; changed Lean lines meet the 100-character limit, and
`git diff --check` passes. No changes were committed by the agents.

## Approved polylogarithm logarithm correction (2026-11-06)

The user approved the branch correction for DLMF 25.12.12.
`DLMF.Zeta.hasSum_polylog_log` now uses `(-Complex.log z) ^ (s - 1)` in its singular
term, preserving its full domain, every hypothesis and the `@[dlmf 25.12.E12]` tag.
Its proof applies `PolylogLogarithmic.hasSum_regularized`, the proved parameter-one
specialization of Lerch's logarithmic expansion. The theorem is fully proved, reducing
**984 to 983 direct admissions**. No definition body changes. The earlier proof round's
eleven removals remain recorded separately in its [manifest](ProofRound20261106.json),
which also records this subsequent approved repair.

The [counterexample](scripts/CheckPolylogLogarithm.lean) remains as evidence against
the original inverse-logarithm formulation at `s=0`, `z=-1`. The repaired formula retains
the negative real axis rather than restricting its domain.

Validation: the full ordinary build passes with 15,686 jobs. Strict checks of the
changed module and `DLMF.lean` pass with both implicit-variable options disabled.
The compiled original theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
A comment-stripped source comparison confirms that only the approved expression,
proof wrapper and its import change; all previous proof-round source hashes remain
unchanged. The fresh index has 10,818 entries: **9,536 proved**, **1,282 admitted**,
zero with nonstandard axioms and all 1,031 upstream pointers retained. Only 25.12.12
changes status. The Chapter 25 acquisition ledger is refreshed. Import, line/file
length and whitespace checks pass, with no additional area pairs or file cycles.
No changes were committed.

## Olver proof-source review (2026-11-06)

The added [reference](References/Olver1997AsymptoticsSpecialFunctionsCorrectedEd-TaylorFrancis.pdf)
is F. W. J. Olver, *Asymptotics and Special Functions*, corrected A K Peters edition
(1997); the PDF imprint also records the CRC 2010 reprint. The edition preface explains
that it reprints the 1974 text with corrections. It is not a replacement for later
papers on every DLMF asymptotic development.

The [proof-source map](OlverProofMap20261106.json) identifies **26 current directly
admitted declarations**, of which **25 are in the Chapter 2 asymptotic-method area**
and one is Nicholson's integral. These are selected matches, not a count of everything
in the project to which Olver could apply, and not completed Lean proofs. The direct
admission count remains **983**. No Lean source or theorem statement changes in this
review. The map records exact declaration names, source locations, book sections,
printed and PDF pages, existing proved support and the remaining formalization work.

Page numbers below are printed Arabic pages. Add 19 for the PDF page number. The
embedded OCR drops formulas and misreads some page numbers; critical formula pages
were inspected as images rather than trusting the extracted text alone.

### The principal shared proof mechanism

Chapter 6, §10, pp.218–220, gives a theorem for singular Volterra integral equations
with weighted bounds for a solution and its derivative. The proof uses successive
approximations, factorial bounds on successive differences, uniform convergence on
compact sets, differentiation of the resulting series and an exponential majorant.
Theorem 10.1 includes a derivative term in the equation; its specialization without
that term already covers important Airy and Bessel applications. Implement that
specialization first unless an application needs the greater generality.

This is the mechanism explicitly reused in Chapter 11's Airy and Chapter 12's Bessel
error estimates. It gives a concrete common proof project rather than a collection
of independent coefficient computations.

The project already has a proved rank-two, tail-integral specialization in
`DLMFMathlib/Analysis/ODE/LiouvilleGreenVolterra.lean` and concrete exponential and
oscillatory forms in `LiouvilleGreenReal.lean`. Those files already cite Olver.
The remaining work is to extend the interval and weighted-kernel interfaces, provide
the corresponding derivative bounds, and prove the special-function kernel estimates.
The half-line specialization alone does not supply the full finite-interval or
turning-point theorems.

### Direct matches to remaining admissions

- **Finite-interval Liouville–Green: four admissions.** Chapter 6, Theorem 2.1,
  pp.193–196, constructs the two error-controlled solutions. Sections 3.1–3.5,
  pp.197–199, give normalized recessive uniqueness and dominant solutions.
  Section 3.6, p.200, works the exact `w''=(x+ln x)w` example of
  `liouvilleGreen_example`. These match `liouvilleGreen_interval`,
  `liouvilleGreen_interval_isEquivalent`, `liouvilleGreen_dominant` and the example.
  Preserve the singular-endpoint conditions and normalize the integration constant
  in the example. Extending the tail solution across the part where `x+ln x` is
  negative also needs the existing ordinary-ODE theory.

- **Real Laplace method: three admissions.** Chapter 3, Theorem 7.1, pp.81–82,
  and Theorem 8.1, pp.85–87, match `laplace_method`, `laplace_method_Ioi` and
  `laplaceCoeff_hasAsymptoticExpansion`. Olver explicitly allows merely asymptotic
  local series. Substitute `v=p(t)-p(a)` near the endpoint, revert the expansion,
  apply Watson's lemma, and bound the far tail using the strict phase gap.
  Our Watson theory and first three coefficient formulas are proved; the main
  missing bridge identifies the reverted coefficients with `laplaceCoeff` at every
  order. The formal asymptotic-inversion API is available in `DLMFMathlib`.

- **Complex Laplace and simple saddles: two admissions.** Chapter 4, §§6–7,
  pp.121–126, gives the contour proof for `laplace_method_contour` and
  `saddle_point`. The work is an analytic local inverse, consistent logarithmic
  powers on the path, rotated Watson estimates and control of the two saddle
  branches. The project's Watson sector and rotated-ray results supply support.

- **Endpoint stationary phase: three admissions.** Chapter 3, §§12–14,
  pp.98–104, supplies preliminary oscillatory integral lemmas, the endpoint
  approximation proof and its all-order extension. This is the proof route for
  `stationaryPhase_watson`, `stationaryPhase_endpoint` and
  `stationaryPhase_endpoint_infinite`. Repeated integration by parts controls the
  nonstationary tails; the endpoint model is a scaled oscillatory Gamma integral.
  The existing cubic stationary-phase result does not already prove these general
  endpoint theorems.

- **Singular Darboux and the Legendre example: three admissions.** Chapter 8,
  §9.3 and §§10.1–10.2, pp.310–313, directly address `darboux_singular`,
  `darboux_smooth_singular` and `legendrePolynomialP_cos_asymptotic`.
  The basic and smooth Darboux results and the comparison-function coefficients
  are already proved locally. What remains is integrable boundary traces at
  finitely many algebraic singularities, uniform radial convergence and integration
  by parts for their derivatives. In the Legendre example the residual near each
  branch point is a constant plus `O(distance^(1/2))`; applying the singular
  derivative version with `m=1` gives the required `o(1/n)` error. Olver uses
  `0<alpha<pi`, agreeing with the project's corrected domain.

- **Fuchs–Frobenius solutions: two admissions.** Chapter 5, Theorem 4.1 and §5,
  pp.148–152, supplies a Cauchy-majorant proof of convergence and a reduction-of-order
  construction of the resonant logarithmic solution. These match
  `frobenius_solutions` and `frobenius_log_solution`. The latter needs an adjustment
  by a multiple of the first solution to enforce the project's omitted resonant
  coefficient. The proof must retain the full stated convergence radius.
  TauCeti's `Analysis/ODE/Frobenius` is the integrability theorem for total
  differential equations, not this regular-singular series theorem.

- **Rank-one irregular solutions and connection formulas: two admissions.**
  Chapter 7, §§1–2, pp.229–236, provides a residual integral equation, its convergent
  successive-approximation construction, and the rotated-solution argument for
  the Stokes constants. These address `rankOne_exists_unique_solutions` and
  `rankOne_stokes_multipliers`. Recessive uniqueness identifies the same solution
  for every truncation order. The project's logarithmic-plane branches and sectors
  of opening approaching `3pi` must be retained. This source does not by itself
  settle the separate late-coefficient resurgence admission.

- **Airy turning-point templates: two admissions.** Chapter 11, Theorem 7.1,
  pp.410–411, supplies the exact remainder equation and invokes Chapter 6,
  Theorem 10.1. Section 7.4 converts the weighted remainder to a compound expansion.
  This matches `caseII_airy_expansion` and `caseII_airy_envelope`. For the project's
  indexing use Olver's `n = Lean n - 1`, and interchange his Bi-first and Ai-second
  labels. The substantial missing work is the weighted Airy Green-kernel estimate
  and a comparison of Olver's `E,M,N` functions with the project envelopes.

- **Bessel simple-pole templates: three admissions.** Chapter 12, §§2–5,
  pp.439–448, contains the `I/K` and `J/Y` constructions, Theorems 3.1 and 4.1,
  and their asymptotic consequences. These match `caseIII_bessel_expansion_pos`,
  `caseIII_bessel_expansion_neg` and `caseIII_bessel_envelope`. The positive-kernel
  argument is explicit; the negative case uses modulus estimates and the same
  Volterra theorem. Again use Olver's `n = Lean n - 1`. Weighted kernel and
  derivative bounds near zero are essential.

- **Uniform endpoint/saddle transition: one admission.** Chapter 9, §§9–10,
  pp.344–351, outlines Bleistein's method and works its uniform error estimate.
  For `bleistein_uniform`, integrate the supplied amplitude remainder against the
  positive Gaussian weight, rescale by `tau=sqrt(x)*w`, and control the discarded
  upper tail using `kappa-a2>0`. The exact centered moments and all the project's
  uniform parameter hypotheses still need to be checked in that estimate.

- **Nicholson's integral: one admission.** Chapter 9, §7, pp.340–342, gives a full
  proof of `DLMF.Bessel.nicholson_integral`. The integral satisfies the third-order
  equation for products of Bessel solutions; large-argument asymptotics determine
  the three constants. This is a direct proof source, but requires dominated
  differentiation, a third-order solution-basis argument and the complex-order
  convergence bounds. It is not an immediate consequence of the integral definition.

### Applications and limits of the review

Chapter 12, §§12–13, pp.463–474, gives worked Legendre identifications and conical
examples. These can follow the Bessel model development, with separate work for
normalization and simultaneous large-order/large-degree regimes. Chapter 6, §6,
pp.206–207, works a leading parabolic-cylinder approximation for a large positive
parameter; the remaining negative-parameter and turning-point statements require
additional transformations and normalizers. Chapter 11, §§5–6 and §8, gives Airy
zero arguments, but the project's combined all-order real/complex zero statement
also needs the complex enumeration and coefficient identifications.

There are also useful proofs for inverse Laplace asymptotics in Chapter 8, §11,
pp.315–320, and series reversion in Chapter 1. They are recorded as secondary
candidates, not included in the selected 26.

No matching complete treatment was identified for every modern hyperasymptotic
statement, the Chapter 2 distributional-asymptotics block or general difference-
equation asymptotics. Mathieu occurs as an application/exercise, not a treatment
of all 118 remaining Mathieu admissions. The book also does not supply the main
missing matrix-argument, Painleve, combinatorial or number-theoretic developments.

Recommended proof order: singular Darboux and finite-interval Liouville–Green
extensions; real Laplace and its all-order coefficient bridge; the weighted
Airy/Bessel Volterra estimates and five model templates; then complex contour and
irregular-ODE extensions. These are proof projects of different sizes, not an
estimate that 26 admissions can be removed in a short batch.

Validation for this documentation review: every selected name resolves to a current
direct admission, with no duplicate targets; the book's critical formula pages and
normalizations were checked; existing upstream and project support was inspected.
No Lean source, definition, statement, dependency or build setting was changed.


## Olver-based asymptotic proof round (2026-11-06)

The proof-source matches above have now been used to remove seven original admissions,
reducing the project from **983 to 976** direct admissions. The inventory and compiled
checks are recorded in [OlverProofRound20261106.json](OlverProofRound20261106.json).
The [source map](OlverProofMap20261106.json) retains its original 26-target review and
records the subsequent proof status separately.

- **Finite-interval Liouville–Green:** `liouvilleGreen_interval`,
  `liouvilleGreen_interval_isEquivalent` and `liouvilleGreen_dominant`, following
  Olver, Chapter 6, §§2–3, pp.193–200, and §10, pp.218–220. Singular endpoints are
  handled by factorial Picard bounds for improper Volterra tails. Wronskian
  uniqueness identifies the normalized recessive solutions; an independent initial-value
  solution with Wronskian one, scaled by two, supplies the dominant solution.
  General support includes open-interval linear ODE existence, signed monotone
  endpoint divergence and one-sided L’Hôpital with an unbounded denominator.
- **Singular Darboux:** `darboux_singular` and `darboux_smooth_singular`, following
  Olver, Chapter 8, §§9–10, pp.310–313. Integrable chord majorants control radial
  limits at finitely many algebraic singularities. Dominated convergence and
  Riemann–Lebesgue give coefficient decay; exact Laurent derivative identities
  give the higher-order result without boundary integration by parts at singular points.
- **Legendre large degree:** `legendrePolynomialP_cos_asymptotic` applies the
  derivative Darboux theorem to the two principal inverse square roots of the
  generating function. The subtracted derivative has order `distance^(-1/2)`
  at each root. The Gamma-ratio remainder is `O(n^(-3/2))`, which preserves the
  stated `o(n^(-1))` error. The existing angle restriction `0 < alpha < pi`
  and principal branches are unchanged.
- **Laplace coefficients:** `laplaceCoeff_hasAsymptoticExpansion`, following
  Olver, Chapter 3, §§7–8, pp.81–87. Formal Lagrange–Bürmann extraction and
  binomial powers identify the exact weighted coefficients after ramified
  reversion. The proof allows nonconvergent asymptotic power series and arbitrary
  positive real leading exponents; it introduces no analyticity assumption.

The full `x + log x` Liouville–Green example remains admitted. The square-root
expansion is already proved, and Olver §3.6 supplies its phase normalization, but
extending tail solutions to `(0,infinity)` and controlling the integrated phase
remainder are separate tasks. The Airy/Bessel model templates, complex contours,
stationary phase and Nicholson integral remain further proof projects.

### Two Laplace integral statements requiring approval

**Subsequent update:** the user approved these repairs; they are applied in the
[correction below](#approved-laplace-integrability-correction-2026-11-06). The discussion
here records the statements and approval status at the end of the proof round.

The tagged `laplace_method` and `laplace_method_Ioi` assume integrability at a single
parameter `x0`, while assuming regularity of the phase and amplitude only near the
endpoint. Those hypotheses do not ensure measurability of the integrands at larger
parameters. Olver requires absolute convergence for all sufficiently large parameters.
The two existing statements and their admissions have been left unchanged.

A concrete mathematical counterexample to `laplace_method` takes `a=0`, `b=2`,
`delta=lambda=mu=1`, `pc=qc=(1,0,...)`, `q=1`, `x0=0`, and `p(0)=0`. Set `p(t)=t`
for `0<t<1`, and let `p` take values one and two on `(1,2)` according to a
non-Lebesgue-measurable subset. Every local expansion and regularity hypothesis
holds, the phase gap holds with `eta=min(epsilon,1)`, and the integral at `x0`
is the integral of one. For every `x>0` the integrand fails almost-everywhere strong
measurability, so its Lean totalized integral is zero. This contradicts the required
nonzero leading term `1/x`. For `laplace_method_Ioi`, use `q=1` near zero and
`q=exp(-t)` for `t>=1`, with the same nonmeasurable phase on `(1,2)` and `p=1`
beyond two. The same argument applies. These are mathematical counterexamples;
no claim of a compiled Lean counterexample is made.

The proposed source-faithful repairs replace the single-parameter hypotheses by:

```lean
-- laplace_method
(hint : ∀ x, x₀ ≤ x →
  IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ioo a b))

-- laplace_method_Ioi
(hint : ∀ x, x₀ ≤ x →
  IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ioi a))
```

All other hypotheses and conclusions would be retained. This change is pending
approval under `AGENTS.md`: “Changing the statement of a tagged theorem or the body
of a definition needs the user's approval.” The coefficient theorem proved in this
round is unaffected by either issue.


Final validation: the ordinary full build passes (15,728 jobs), and all 28 changed/new
or entry modules pass strict checks with both implicit-variable options disabled.
The compiled graph contains 72,136 project declarations; all seven completed originals
and every theorem in the 20 new modules use only standard axioms. Independent comparison
of 23,605 baseline public declarations finds no missing or changed statement headers,
public/private definition bodies or DLMF tags, and no new admissions or axioms.
All 8,804 source DLMF attribute annotations are preserved. Compiled DLMF entries change from 9,536 proved
and 1,282 admitted to **9,555 proved and 1,263 admitted**, with no nonstandard axioms:
19 existing entries become proved. The Chapter 2 acquisition ledger has been refreshed.
The import survey retains the same 23 two-way area pairs, with no foundational,
closure, missing-module or cycle violations. All 1,559 Lean files meet the 1,500-line
limit, all changed source lines meet the 100-column limit, and `git diff --check` passes.


## Approved Laplace integrability correction (2026-11-06)

The user approved replacing single-parameter integrability in `laplace_method` and
`laplace_method_Ioi`. Both now assume
`∀ x, x₀ ≤ x → IntegrableOn (fun t => Real.exp (-x * p t) • q t) S`, with
`S = Ioo a b` and `S = Ioi a`, respectively. Their docstrings state this same
large-parameter convergence condition. This rules out the nonmeasurable-phase
counterexamples described above and matches Olver's absolute-convergence assumption.

All other hypotheses, conclusions, declaration names and DLMF attributes are preserved.
The two proofs remain admitted; this statement correction removes no admission, so the
project total remains **976**. The proved coefficient expansion is unchanged.


Validation of the approved correction: the full build passes (15,728 jobs); strict
checks of `Laplace.lean` and `DLMF.lean` pass. A source comparison confirms that only
the two approved integrability hypotheses and their docstrings changed in Lean.
All 10,818 compiled DLMF entries retain their proof status (9,555 proved, 1,263
admitted, zero nonstandard axioms), and the Chapter 2 ledger links have been refreshed.
The coefficient theorem still has only standard axioms. Import, file-length,
line-length and whitespace checks pass; no new two-way area pair is introduced.


## Six-book statement acquisition (2026-11-14)

Audited all 927 synopsis entry groups against pinned Mathlib, TauCeti and the local
project, with parallel book/chapter ownership. The exact mappings are linked from
`BookAcquisition.md`; missing valid statements have mathematical Lean targets with
source provenance. The acquisition adds 481 modules and 1,581 explicit admissions.
The project total is 2,401 literal admissions, including the 820 already present.
Definitions and completed proofs are distinguished from admission-dependent targets
by source checks and transitive axiom audits. New proofs include Bessel origin and
order identities, spin/Pauli identities, polynomial Legendre addition, Airy order
properties, ordinary alternating digamma sums, exponential majorants, Lipschitz
transfer, circuit basis change and the recessive circuit multiplier.

The ordinary full build passes, 19,494 jobs; all 550 affected source/entry modules
pass strict Lean checks with matching final hashes. The final import survey has
zero foundational violations, Basic-closure leaks, missing imports or file cycles.
Eleven new two-way area pairs are listed in `BookAcquisition.md` and the exact
integration record `reports/BookAcquisition20261114.json`. File/line limits and
`git diff --check` pass. The q-Gegenbauer zero lemma moved unchanged into Basic;
the generic slit-plane estimate was renamed to avoid its new upstream counterpart,
with the rename and credit recorded. Dependency pins and build settings are unchanged.

The six SYNOPSIS files were not edited. Twenty-one mathematical qualifications are
retained in `BookAcquisition-RevisionNotes.md`, including false exceptional-parameter
variants and source/synopsis sign, truncation, rate, branch and normalizer issues.
The printed Olver higher-even-pole coordinate obstruction and finite Debye denominator
qualification are additionally documented in `ERRATA-Olver.md`. No existing tagged
statement or mathematical definition body was repaired in this acquisition round.

## Approved synopsis, errata and logarithmic API corrections (2026-11-14)

Applied the approved corrections to the Olver, AAR, Rao–Lakshminarayanan and
Kristensson synopses, preserving their entry identifiers and theorem census.
Temme and Duverney needed no additional changes. Errata records distinguish
printed defects from synopsis transcription and interpretation corrections.
The false strict refinement of AAR (7.3.29) is withheld pending its precise
boundary formulation; the proposed 9-j phase repairs remain conjectural.
Olver's spectral action error follows the source's O(1/u), and the higher-pole
coordinate and inner-path assertions retain their necessary qualifications.

Renamed the raw logarithmic expressions to kummerUConnectionOnLog and
whittakerWConnectionOnLog, updated all internal callers, and retained deprecated
aliases for all ten public renames. The raw W-to-U algebraic lemma has a
foundational home. Its definition-level noninteger bridge and the raw exceptional
zero values are proved. Canonical continued definitions retain whole-parameter
limits. Proved the two principal-strip bridges to the principal Tricomi and
Whittaker functions; their axiom audits contain no sorryAx. Four checked
specializations distinguish the raw zero values from the actual continued values.
The direct admission count falls from 2,401 to 2,399; no admission is introduced.

Textual comparison preserves 233 existing declaration signatures modulo the
recorded renames. Dependency pins and the Lake symlink are unchanged.
Final validation is recorded in reports/BookCorrections20261114.json; acquisition
snapshot records remain unchanged. BookAcquisition-RevisionNotes.md records the
applied dispositions and separates the remaining mathematical questions.

Validation: the full ordinary build passes (19,494 jobs), all 16 affected source/entry
checks pass with matching final hashes, and all seven axiom-audited declarations
have only standard axioms. Import, file/line-length and whitespace checks pass;
no new two-way area pair is introduced. No approval request remains outstanding.

## Elliptic reference-book additions (2026-11-14)

Surveyed the nine elliptic-function books in References against all existing elliptic
areas, Mathlib and the pinned TauCeti. The selection and source sections are recorded
in BookAcquisition-Elliptic.md; the scope includes general function theory beyond
DLMF Chapter 20 and avoids duplicating existing Chapters 19, 22 and 23 material.

Six modules add 41 proved theorems and four definitions: integer quadratic equations
and integrality of lattice multipliers; induced lattice-curve homomorphisms and the
square count of division points; scalar-automorphism classification; finite zeta sums
with prescribed simple principal parts; and sigma-product constructions with exact
divisors, including the sufficient direction of Abel's theorem modulo the lattice.
The multiplier ring, uniformization, lattice classification and torsion coordinates
are used directly from upstream. The foundational zeta bridge identifies the two
existing lattice series without changing either definition or its totalized values.
The private zeta-meromorphy proof in Series is replaced by the public foundational result.

No admission is added. Existing tagged statements and mathematical definition bodies
are preserved. The existing admitted general divisor-count and rational-representation
targets remain identified in the acquisition note. The validation record is
reports/EllipticBooksValidation.json.

Validation: the full ordinary build passes (19,778 jobs), the ten-module targeted
build passes (14,169 jobs), and all ten direct source checks pass. The six new
modules pass with warnings treated as errors. All 45 new declarations have only
standard axioms. Import, file/line-length and whitespace checks pass, with no new
two-way area pairs or foundational closure violations.

## Igusa, Mumford and Beals–Wong theta additions (2026-11-14)

Surveyed seven relevant PDFs from the sibling CKMA reference collection. The selected
scope, overlap with existing classical theta coverage and remaining geometric topics
are recorded in BookAcquisition-Theta.md. ERRATA-BealsWong.md records checked source
defects in the negative-real-part convergence bound, the general translation formula,
and the exact-order converse for theta quotients.

Eight substantive modules add 54 proved theorems and eight definitions: joint entire
analyticity, theta section spaces and their product API, higher-order theta functions,
the alternative normalization, exact half-characteristic counts and odd vanishing,
second-order addition, Heisenberg translation relations, and meromorphic genus-one
quotients with all lattice periods. The entire-analyticity proof directly reuses
TauCeti's Osgood lemma. Full basis, representation and geometric vanishing theorems
are not claimed.

A ninth module moves the existing Symmetry mathematical body into Basic/Periodicity.
The seven public theorem names, one definition, tagged statements, docstrings and
mathematical bodies are preserved. Symmetry remains an import-compatible umbrella;
the move makes automorphy available to the foundational higher-order definitions.
No existing definition body or tagged theorem statement is changed. No admission is
added, and no new declaration depends on an existing admission.

Validation: the ordinary build passes (19,796 jobs), the targeted build of all twelve
affected modules and both entry modules passes (19,475 jobs), and all twelve direct
source checks pass with warnings treated as errors. All 62 new declarations and all
eight relocated public declarations have only standard axioms. Import, file/line-length
and whitespace checks pass, with no new two-way area pairs or foundational violations.

The inventory, source hashes and check results are in reports/ThetaBooksValidation.json.

## Parallel proof round (2026-11-14)

Removed 29 direct admissions from nine existing modules, reducing the project count
from 2,399 to 2,370. Three parallel proof tasks and an integration task covered
independent areas, with ordinary builds serialized against the shared build directory.

- Elementary functions: eight exponential-tail results, including summability,
  recurrences, convergence to zero, the regularized-Gamma bridge, unbounded relative
  contamination and backward-summation error. ExponentialTailStability is admission-free.
- Theta functions: joint local uniform convergence of all four partial-sum families,
  joint analyticity and the angular heat equation, using a common shifted Gaussian
  theta series for termwise differentiation. JointConvergence is admission-free.
- Exponential integrals: all five enveloping-model admissions, the strict Gibbs
  overshoot inequality, the exact converging-factor differential equation, its first
  coefficient polynomials and uniqueness of the full coefficient sequence. Two proved
  helpers identify the normalized remainders with generalized exponential integrals.
  EnvelopingModel is admission-free, and its complete asymptotic expansion no longer
  depends on admissions.
- Gamma functions: the normalized asymptotic-ratio characterization of Gamma and
  residue minus one at every digamma pole, including all nonpositive integers.
- General polynomial support: the finite inverse of `c-D`, uniqueness of its solution
  and its degree bound; the common-denominator numerator of simple partial fractions,
  its top two coefficients and its degree drop when the residue sum vanishes.
  Both general modules retain their original field/ring hypotheses and are admission-free.

The initial-error propagation corollary and the constrained partial-fraction coefficient
corollary are also free of admitted dependencies. The exact theorem inventory and axiom
audits are in ProofRound20261114.json. The whole-project preservation audit is
reports/ProofRound20261114Preservation.json: all 28,054 existing public declarations
retain their statements and tags, and existing mathematical definition bodies are unchanged.
No new admission, axiom, renamed public name or suspected-false statement is introduced.

The remaining admissions in the edited modules are the three Fourier/Gibbs approximation
and extremum targets in GibbsLimit and the rotated-integral and uniform growing-index
remainder targets in ConvergingFactors. Larger theta modular/product and natural-boundary
targets, inverse-hyperbolic series and the other project admissions are unchanged.

Validation: the ordinary full build passes (19,798 jobs), every changed module passes its
targeted build and direct source check, and all resolved results, both new helpers and
the three dependent corollaries use only standard axioms. The seven admission-free
modules pass direct checks with warnings treated as errors. Import, file/line-length
and whitespace checks pass, with no new two-way area pairs or foundational violations.

## Quadrature, Heun and remainder proofs (2026-11-14)

Removed 21 further direct admissions, reducing the working-tree baseline from 2,370 to
2,349. The preceding parallel round remains intact. Three parallel tasks covered
orthogonal polynomials, exponential-integral remainders and error functions; the
integration task covered telescoping and Heun coefficient criteria.

- Orthogonal polynomials: six proofs give explicit recurrence coefficients, positive
  canonical Gaussian weights and their squared-norm formula, the reciprocal diagonal
  kernel formula, derivative-quotient weights, polynomial exactness and second-kind
  polynomial evaluation. A shared exactness helper identifies the canonical weights
  with the existing proved quadrature construction.
- Exponential integrals: the first finite Gibbs peak and all five Euler transformation
  results, including factorial coefficients and both signed remainder estimates.
  A new general polynomial Laplace integrability module is registered in DLMFMathlib.
- Error functions: Cornu-curve speed, arc length and curvature, the strict positive-axis
  erfc remainder bound, and divergence of its asymptotic terms. The existing Gaussian
  remainder proof is factored through a new strict-positivity theorem; its original
  non-strict sign theorem keeps its statement and becomes a corollary.
- Heun functions: the exact coefficient-termination criterion and the undivided
  degree-one accessory quadratic, including the original exceptional accessory values.
- Summation support: finite-support creative telescoping over a general commutative
  ring, and its ordered-limit version over a normed field. No unconditional convergence
  hypothesis is substituted for the ordered symmetric sums.

The whole-project preservation comparison uses the saved working tree after
ProofRound20261114.json, because that round had not been committed. It checks all
28,056 existing public declarations and preserves their statements, DLMF tags and
mathematical definition bodies. No public name is renamed, no admission or axiom is
introduced, and no suspected-false statement is used. The record is
reports/ProofRound20261114bPreservation.json.

The remaining admissions in the edited theorem modules are the three general Heun
polynomial/characteristic-polynomial targets, two Gibbs approximation/profile targets,
six quadrature/kernel targets and two quadrature-error/strict Stieltjes targets.
The rest of the project's admissions are unchanged.

Validation: the full ordinary build passes (19,800 jobs), every changed module passes
its targeted build and direct source check, and the combined audit of 21 resolved
results, three new helpers and the refactored sign theorem contains only standard
axioms. All seven admission-free theorem modules pass direct checks with warnings
treated as errors. Import, file/line-length and whitespace checks pass, with no new
two-way area pairs or foundational violations. ProofRound20261114b.json records the
inventory, commands, final source hashes and remaining admissions.

## ODE, recurrence and Mathieu proofs (2026-11-15)

Removed 26 further direct admissions, reducing the saved working-tree baseline from
2,349 to 2,323. Earlier uncommitted proof rounds remain intact. Three agents worked
in parallel on Euler equations, Mathieu functions and Laguerre continuation; integration
covered recurrence and Miller estimates. The Laguerre agent also supplied the continuant
proof, adapted from Mathlib's Cartan-matrix determinant expansions.

- Euler equations: eleven proofs cover principal-power and repeated-root equations and
  Wronskians, the inverse-exponential derivative, equation and Wronskian, and equations
  and Wronskians on arbitrary analytic logarithm branches. Nine derivative helpers
  support these identities without imposing a principal branch on an arbitrary logarithm.
- Recurrences: ten proofs cover the continuant determinant recurrence and its initial-value
  solution, product normalization, unique fundamental-pair coordinates, dominant ratio
  limits, the exact weighted-convolution recurrence and eventual multiplier contraction,
  Miller convergence, its exact relative error and a certified norm bound. Totalized
  divisions and the original nonvanishing hypotheses are retained.
- Laguerre polynomials: the differential equation, first derivative, three-term recurrence
  and repeated derivative are proved for all complex parameters, including exceptional
  parameters. A finite-sum analyticity helper extends the existing classical identities.
- Mathieu functions: all four components of the positive-order second-solution limit as
  the parameter tends to zero are proved. Thirteen continuity and zero-parameter helpers
  control the fundamental solutions, secular coefficients and normalization integrals.
  SecondSolutions and the new SecondSolutionContinuity module are admission-free.

The whole-project preservation comparison checks all 28,059 existing public declarations
against the saved tree after ProofRound20261114b.json. Their statements, DLMF tags and
mathematical definition bodies are unchanged. No admission, axiom or renamed public
name is introduced. The inventory is ProofRound20261115.json and the preservation
record is reports/ProofRound20261115Preservation.json.

Two existing modified-Mathieu uniqueness statements are flagged rather than changed:
`eq_modMathieuM_three_of_isBigO` and `eq_modMathieuM_four_of_isBigO` assume only
`0 < δ`. At the allowed value `δ = 2π`, their imaginary strips are respectively
`[π, 0]` and `[0, -π]`. Both filters are bottom, so the asymptotic hypotheses impose
no condition, although the differential equation has multiple entire solutions.
The empty-filter witnesses are Lean-checked. A restriction ensuring a nonempty strip
is needed before attempting these uniqueness proofs; no corrected statement is adopted.

The edited modules retain twelve Euler-equation, eleven recurrence and three Laguerre
admissions. The remaining Euler targets concern basis completeness, singularity types,
Möbius pullbacks and confluence; the recurrence targets concern fundamental-pair
existence, continued-fraction equivalence and asymptotic estimates. Laguerre Rodrigues
and two Jacobi-to-Laguerre limits remain. All 37 modified-Mathieu integral admissions
remain; the completed continuity result supplies connected prerequisite theory.

Validation: the full ordinary build passes (19,802 jobs), every changed module passes
its targeted build and direct source check, and entry modules are rebuilt. The combined
axiom audit checks all 26 resolved results and 23 new helpers, with standard axioms only.
The three admission-free Mathieu modules pass direct checks with warnings treated as
errors. Import, file/line-length and whitespace checks pass, with no new two-way area
pairs or foundational violations. Final source hashes and validation commands are
recorded in ProofRound20261115.json.

## Solution bases, polynomial limits and asymptotic proofs (2026-11-15)

Removed 22 further direct admissions, reducing the saved working-tree baseline from
2,323 to 2,301. Earlier uncommitted rounds remain intact. Three agents worked in parallel
on Euler solution spaces, polynomial limits and shared singularity/turning-point theory;
integration supplied Euler coefficient algebra, Aitken acceleration and tail majorants.

- Euler solution spaces: five proofs give distinct and repeated principal-power bases,
  unique coordinates on arbitrary analytic logarithm branches, and the inverse-exponential
  basis. Two helpers prove the general analytic fundamental-pair principle from initial
  values and its normalized Euler-equation adapter. Empty domains and vanishing individual
  basis values are handled without adding hypotheses.
- Polynomial continuation: all three remaining LaguerreContinuation admissions are closed:
  Rodrigues's formula, the locally uniform Jacobi-to-Laguerre limit and every iterated
  derivative limit at the origin. Jacobi endpoint values at both endpoints and reflection
  with swapped parameters are also proved. Two finite-sum identities support these results.
  The continued polynomials retain every exceptional complex parameter.
- Singularity and turning-point support: finite partial-fraction equations are at most
  regular, their weighted local values have the prescribed residues, and rational gauges
  preserve finite regularity. Two generic removable-pole helpers cover coincident poles
  and empty index sets. Real turning-point normalization and a local analytic Liouville
  amplitude are proved, including either prescribed square-root branch.
- Asymptotic support: Euler coefficient transforms compose by addition of their translation
  parameters and agree with geometrically rescaled forward differences. The inverse-transform
  corollary is consequently free of admitted dependencies. Three transform helpers and an
  exact Aitken error identity yield both fixed-index acceleration estimates, including the
  case where the first omitted coefficient vanishes. Integrable power majorants give tail
  integrability; little-oh power bounds give little-oh tail bounds. The existing local
  integrability and complete normed-space assumptions are retained.

The whole-project preservation comparison checks all 28,082 existing public declarations
against the saved tree after ProofRound20261115.json. Statements, DLMF tags and mathematical
definition bodies are unchanged. No public name is renamed; no new admission
or axiom is introduced. The records are ProofRound20261115b.json and
reports/ProofRound20261115bPreservation.json.

Remaining admissions in the edited modules are seven Euler, one real fundamental-pair,
eight Fuchsian classification, eleven turning-point, four Jacobi, four growing-primitive
majorant and two Euler-series transformation targets. LaguerreContinuation is now free
of direct admissions. The Mathieu investigation identified kernel connection and Bessel
transmutation/normalization theory as prerequisites for the remaining integral identities;
all 37 modified-Mathieu integral admissions remain. No new suspected-false statement
was found; the two previously flagged Mathieu uniqueness statements remain unchanged.

Validation: the ordinary full build passes (19,802 jobs), all eight changed modules pass
targeted and direct checks, and all three entry modules are rebuilt (19,801 jobs).
The combined axiom audit checks 22 resolved results, ten new helpers and the inverse
Euler-transform corollary; all 33 use only standard axioms. LaguerreContinuation passes
its direct check with warnings treated as errors. Import, file/line-length and whitespace
checks pass, with no new two-way area pairs or foundational violations. The round record
contains the complete inventory, commands, source hashes, remaining admissions and
small-case checks.

## Bessel branches, Jacobi identities and primitive bounds (2026-11-15)

Removed 22 further direct admissions, reducing the saved working-tree baseline from
2,301 to 2,279. Three agents worked in parallel on Bessel functions, continued Jacobi
identities and Mobius-Euler equations. Integration completed the primitive power and
logarithmic majorants and refactored their continuous comparison API.

- Bessel functions: ten proofs cover the large-argument coefficient recurrence, four
  principal-logarithm bridges, first-kind half-turn monodromy, I/J rotation, positive-axis
  I/K argument monotonicity and the exact squared magnitude at orders plus or minus one
  half. Integer-order Y/K limits, scaling and exponential phase factors are preserved.
- Jacobi continuation: five proofs give the highest derivative, the denominator-cleared
  recurrence, the differential equation, the Gauss bridge at every admissible lower
  parameter and Rodrigues's formula for arbitrary complex parameters on the interior
  real interval. Three helpers supply parameter analyticity, the continued first
  derivative and a canceled finite Gauss sum. Degree drops and exceptional parameters
  retain their original meanings.
- Mobius-Euler equations: the chosen-logarithm elementary solution and both distinct
  and repeated solution bases are proved. Eight branch-calculus, logarithmic-companion
  and Wronskian helpers support the bases without choosing a new branch. Empty domains
  are handled explicitly.
- Primitive estimates: all four remaining IntegralMajorants admissions are closed.
  Big-oh and little-oh power bounds integrate to the next power, and inverse-linear
  bounds integrate to logarithmic bounds. Four general comparison/growth helpers require
  only finite-interval integrability. The old continuous little-oh comparison keeps its
  statement and becomes a corollary; the original complete-space assumptions are retained
  in the four admission-removal targets. IntegralMajorants has no direct admissions.

The whole-project preservation comparison checks all 28,092 existing public declarations
against the saved tree after ProofRound20261115b.json. Statements, DLMF tags and mathematical
definition bodies are unchanged. No public name is renamed, and no new admission or axiom
is introduced. The records are ProofRound20261115c.json and
reports/ProofRound20261115cPreservation.json.

Remaining edited-module admissions are eleven CylinderMagnitude, six logarithmic Bessel
asymptotic and eight logarithmic Bessel monodromy targets; four Euler coefficient-confluence,
singularity and infinity targets; two Jacobi Mehler-Heine limits and three Jacobi generating
or circle-integral targets. Both integral-comparison modules have no direct admissions.
No new suspected-false statement was found. The previously flagged Mathieu uniqueness
statements remain unchanged.

Validation: the full ordinary build passes (19,802 jobs), all eight changed modules pass
targeted and direct checks, and entry modules are rebuilt (19,801 jobs). The combined
axiom audit covers 22 resolved results, fifteen new helpers and the refactored continuous
comparison: all 38 use only standard axioms. Both admission-free integral modules pass
direct checks with warnings treated as errors. Import, file/line-length and whitespace
checks pass, with no new two-way area pairs or foundational violations. The round record
contains the theorem inventory, remaining admissions, small-case checks, commands and
final source hashes.

## Lifted Bessel, polynomial integrals, infinity classification and series (2026-11-15)

Removed 30 further direct admissions, reducing the saved working-tree baseline from
2,279 to 2,249. Three proof agents worked in parallel, with a fourth integrating the
changes and completing asymptotic-series support. Earlier uncommitted work is preserved.

- Bessel functions: nine proofs give joint order/argument analyticity on the logarithmic
  cover, ordinary and modified derivative recurrences, all six lifted cylinder equations,
  Y and K integer-half-turn monodromy, the I/K connection, strict K order monotonicity,
  and the exponential Poisson integral on the full principal slit plane. The integer-order
  completions, negative half-turn counts and principal branches retain their original
  definitions. Nine helpers provide joint divided-slope and sine-quotient analyticity,
  first-kind analyticity and negative-integer order identities.
- Orthogonal polynomials: nine proofs complete the three remaining JacobiContinuation
  targets, general-contour Schlafli, the multiplication recurrence and its weighted matrix,
  uniform reciprocal Chebyshev convergence, and both Charlier coefficient and generating
  formulas. Two helpers identify the continued Jacobi generating coefficients and the
  Schlafli numerator derivatives. The old restricted coefficient theorem becomes a
  corollary of the all-complex-argument identity. Exceptional parameters and the n=0
  recurrence retain their existing conventions.
- Differential equations: all four remaining EulerEquation admissions and four Fuchsian
  targets are closed. These include coalescing coefficients, explicit irregular poles,
  Mobius-Euler ordinary infinity, the analytic reciprocal germ, the residue condition for
  regular infinity, the four moment conditions for ordinary infinity, and the vanishing
  of entire coefficients under regularity at infinity. Seven general helpers supply the
  second-order reciprocal formulas and uniqueness of finite principal parts.
- Asymptotic analysis: the primitive expansion with its integration constant and both
  Euler coefficient transformations are proved. The convergent transform uses an absolutely
  summable double series; the asymptotic transform applies that result to finite truncations,
  imposing no convergence condition on the original series. The analytic counterexample
  shows that decreasing nonzero terms and a full asymptotic expansion give no prescribed
  finite-point error bound. Two helpers provide the transformed geometric coefficient
  bound and a convergent inverse-power series' full asymptotic expansion over a general
  normed field. The latter has its own registered DLMFMathlib module.

The preservation comparison checks all 28,107 existing public declarations against the
saved tree after ProofRound20261115c.json. Statements, DLMF tags and mathematical definition
bodies are unchanged. No public declaration is renamed and no admission or axiom is added.
The records are ProofRound20261115d.json and reports/ProofRound20261115dPreservation.json.

The touched files retain one lifted two-exponential Bessel asymptotic, ten cylinder
magnitude targets, two classical Bessel integrals, one Chebyshev Dirichlet-Jordan theorem
and four Fuchsian classification targets. JacobiContinuation, JacobiContours,
JacobiMultiplication, CharlierCoefficientNormalization, EulerEquation, PrimitiveExpansion,
EulerTransformation and ExactRemainders now have no direct admissions. The unchanged
Jacobi Mehler-Heine and lifted K remainder estimates remain nearby prerequisites.
No new suspected-false statement was found; previously flagged statements remain unchanged.

Validation includes the ordinary full build, targeted builds of all 17 changed Lean files,
the three entry modules, and direct checks with the package's implicit-variable settings.
The twelve changed files without admissions also pass with warnings treated as errors.
The combined axiom audit checks all 30 resolved results, twenty new helpers and the
refactored Jacobi coefficient theorem: all 51 depend only on standard axioms. Import,
file/line-length and whitespace checks pass, with no new two-way area pairs or foundational
violations. The manifest records exact commands, build counts, source hashes, small cases
and the complete theorem inventory.

## Bessel convergence, Legendre integrals and complete Fuchsian classification (2026-11-15)

Removed 28 further direct admissions, reducing the saved working-tree baseline from
2,249 to 2,221. Three agents worked in parallel, with integration completing eleven
asymptotic results. Earlier uncommitted work is preserved.

- Bessel functions: seven proofs give normal convergence of the J/I generating series,
  normal convergence of the J addition series, locally uniform convergence of the symmetric
  generating cutoffs, uniform convergence of the I cosine series over all real angles,
  and uniform nonvanishing of J near the origin across the stated order range. One new
  factorial majorant includes all integer orders and zero arguments. The generating
  parameter retains its puncture, and the zero-free result retains its closed argument
  bound and exceptional order-range cases.
- Orthogonal polynomials: six proofs give bounded-variation Chebyshev convergence with
  specified one-sided limits, the complex Legendre Laplace integral, its complex cosh bound,
  the Rodrigues-Cauchy formula at any complex center and positive radius, the duplicate
  Laplace integral statement, and complementary Mehler. Either square root in the complex
  Laplace formula is retained, including the degenerate roots at the endpoints. Two new
  helpers provide the interior BV cosine-kernel limit and the Rodrigues numerator derivative.
  The former absolutely-continuous kernel theorem and the old Legendre Laplace integral
  and recurrence become corollaries, keeping their statements.
- Fuchsian equations: all four remaining admissions are closed: finite partial fractions,
  the obstruction to ordinary coefficients everywhere on the sphere, the rational big-oh
  characterization of ordinary infinity, and Papperitz uniqueness. Nine helpers provide
  entire representatives of punctured analytic germs, coefficient decay, simple- and
  double-pole removal, bounded meromorphic extension, inversion-scaled bounds and the
  Papperitz algebra. Isolated exceptional totalizations are handled explicitly. The old
  entire-zero theorem reuses the coefficient-decay result.
- Asymptotic analysis: eleven proofs cover multiplication of compatible expansions, the
  exact cosine Laplace remainder, the signed factorial Laplace remainder with strict bounds,
  factorial-term divergence, the quantitative inverse-error theorem, and three explicit
  counterexamples. The compatible scale reduces to powers of its first term, allowing reuse
  of the proved formal power-series multiplication theorem. The inverse bound uses continuity,
  strict monotonicity and equivalence alone, with arbitrary real error exponent. The null
  expansion and its nonflat derivative, and the failure of exponentiation to preserve
  equivalence, keep their explicit original functions and all their statements. Three
  further bounds give global Gamma majorants, local majorants with the absolute tail
  retained, and exponential phase-gap control over an arbitrary measure space.

The preservation comparison checks all 28,127 existing public declarations against the
saved tree after ProofRound20261115d.json. Statements, DLMF tags and public and private
mathematical definition bodies are unchanged. No public name is renamed and no admission
or axiom is added. The records are ProofRound20261115e.json and
reports/ProofRound20261115ePreservation.json.

All five touched polynomial/Fourier modules, all six touched asymptotic modules,
FuchsianClassification and GeneratingConvergence have no direct admissions. The other
Bessel modules retain two Hankel/Poisson targets and eight order/zero targets. The uniform
zero-free neighborhood for the derivative remains open. No new suspected-false statement
was found; previously flagged statements remain unchanged.

Validation includes the ordinary full build, targeted builds of all 15 changed Lean files,
the three entry modules, and direct checks with the package's implicit-variable settings.
All thirteen changed files without admissions pass with warnings treated as errors. The
combined axiom audit covers 28 resolved results, twelve new helpers and five refactored
proofs: all 45 use only standard axioms. A redundant tactic wrapper in the existing Hermite
Laplace proof is removed for strict validation, with its statement unchanged. Import,
file/line-length and whitespace checks pass,
with no new two-way area pairs, foundational violations, missing modules or cycles.
The manifest records exact commands, build counts, hashes, small cases and the full inventory.


## Bessel zeros, Liouville coordinates, least squares and Laplace convergence (2026-11-15)

Removed 25 further direct admissions, reducing the saved working-tree baseline from
2,221 to 2,196. Three agents worked in parallel, with integration completing nine
series, reversion and Laplace results. Earlier uncommitted work is preserved.

- Bessel functions: six proofs establish uniform nonvanishing of the J derivative near
  zero over the stated order range, the sharp complex bound by `exp(abs(im z))`, the
  normalized Dini bridge, reality of normalized and ordinary zeros, and orthogonality
  at distinct positive Dini zeros. Two new helpers provide a uniform regularized-series
  tail bound and its entire Poisson-cosine representation. The half-order endpoint,
  principal complex power and all exceptional-parameter conventions are retained.
- Weighted primitives and turning points: six proofs give weighted-ray integrability,
  its value at zero, complex analyticity, analytic Liouville coordinates at simple zeros
  and simple poles, and analytic extension of the pole perturbation. Four helpers provide
  the complex derivative and Euler differential equation, a local inverse identity and
  a normalized analytic Euler primitive. Complex powers are normalized near one; arbitrary
  complex phases and the prescribed cube root at a simple zero remain intact.
- Orthogonal polynomials: four proofs establish general orthogonal-polynomial projection
  optimality, the full square-integrable Legendre error identity, summability of weighted
  squared coefficients, and uniqueness of the least-squares polynomial. Two helpers give
  the error identity for arbitrary finite index sets and the finite Legendre span of every
  polynomial of bounded degree. The continuous error identity reuses the stronger proved
  helper; one redundant conditional rewrite in the existing Laplace proof is cleaned up.
  Both old statements stay unchanged in their original module.
- Series, reversion and Laplace analysis: nine proofs give local uniform convergence,
  entire analyticity and real summability of factorial-power series, the cubic McMahon
  coefficient, uniqueness of normalized improper Laplace primitives, convergence to the
  right of a convergent damping parameter and of the convergence abscissa, comparison of
  conditional and absolute abscissae, and absolute convergence to the right of its abscissa.
  Two helpers give the scalar factorial majorant and an improper primitive from an
  absolutely integrable kernel. Conditional convergence is proved using a bounded
  convergent primitive, without assuming absolute integrability of the original kernel.

The preservation comparison checks all 28,139 existing public declarations against the
saved tree after ProofRound20261115e.json. Statements, DLMF tags and public and private
mathematical definition bodies are unchanged. No public name is renamed and no admission
or axiom is added. The records are ProofRound20261115f.json and
reports/ProofRound20261115fPreservation.json.

LargeOrder, LeastSquaresProjection, Legendre, McMahonCoefficients and LaplaceDomain have
no direct admissions. The edited Bessel modules retain seven order/zero, two classical
integral, one Hankel and five Dini targets. WeightedRayPrimitive retains four real
smoothness/derivative targets; TurningPointCoordinates retains eight real-coordinate and
transformed-equation targets. LegendreSeries retains six convergence and coefficient
results. FactorialPowerSum retains its quantitative asymptotic estimate, and
ConditionalLaplace retains the two explicit examples distinguishing its abscissae.
No new suspected-false statement was found; previously flagged statements remain unchanged.

Validation includes the ordinary full build, targeted builds of all 14 changed Lean files,
the three entry modules, and direct checks with the package's implicit-variable settings.
The five changed files without admissions pass with warnings treated as errors. The
combined axiom audit covers 25 resolved results, ten new helpers and two refactored proofs:
all 37 use only standard axioms. Local annotations preserve an existing redundant Robin
hypothesis and completeness parameter without changing their APIs. Import, file/line-length
and whitespace checks pass, with no new two-way area pairs, foundational violations,
missing modules or cycles. The manifest records commands, build counts, hashes, small
cases and the complete inventory.


## General code review of DLMF (2026-11-15)

This review covers all 1,791 Lean files under `DLMF/`: 708,358 physical lines and
31,324 explicit named declarations. Every named declaration was matched to its compiled
constant by module, user name and source range. The inventory and reproducible audit
programs are in [CodeReview20261115.json](CodeReview20261115.json).
The working tree includes the earlier uncommitted proof rounds. This review changes
review documentation and the inventory only; it changes no Lean declaration, proof,
import, definition body, name, tag or admission count.

Mechanical checks cover the entire subtree. Mathematical reading concentrates on
hypotheses, the largest proofs, repeated proof families, exact upstream matches,
documentation gaps and module organization. The generality and semantic documentation
review is a focused review, rather than a certification that every theorem is maximally
general or every existing docstring is sufficient. Compiler-generated declarations are
excluded from the named-source count; directly declared structure fields are audited
separately. Anonymous instances are outside that count.

The checked dependencies are the current pinned Mathlib and TauCeti with Lean
`v4.36.0-rc2`. The successful ordinary full build has 19,822 jobs. No dependency,
toolchain or build-directory setting changes.

### Statement correctness and hypotheses

Two previously flagged admitted Mathieu uniqueness statements remain false:
`eq_modMathieuM_three_of_isBigO` and `eq_modMathieuM_four_of_isBigO` in
`DLMF/Mathieu/Modified/Properties.lean`, at lines 238 and 247.
Take `ν = 0`, `h = 1` and the permitted `δ = 2π`. Both strip endpoints are reversed,
so `reAtTopStrip` is the bottom filter and every asymptotic hypothesis holds.
The zero solution and the normalized fundamental solution `mathieuWI a q (I*z)`
provide distinct entire solutions of the same modified equation. The new temporary
experiments prove full counterexamples satisfying the ODE and big-oh premises and
failing the conclusion; their axiom audits contain only the standard axioms.
The statements remain unchanged. Any correction needs a domain and uniqueness review
and the approval required for changes to tagged statements; merely removing the
admission would not address the formulation.

The compiled proof audit finds 160 individually removable binders in 129 theorems
whose proofs depend only on standard axioms: 154 ordinary logical premises, two
instance binders and four data arguments. Removing each binder from both the type and
elaborated proof, adjusting bound-variable indices, is checked by the kernel.
Simultaneous removal of the identified binders in each of the 129 theorems is also
kernel-checked. Of these, 121 are public theorems and eight are private.

These figures include deliberate interfaces. There are 90 primed companions; 83 have
exactly the type obtained by removing all identified binders, accounting for 100 of
the 160 binders. Seven further primed companions have different, often more general,
types. There are 31 public theorems without a primed companion. Two of these are the
intentional `ratFactorial_ofNat` and `ratInvFactorial_ofNat` numeral-instance interfaces;
the four unused private data arguments likewise support the existing derivative adapters.
The inventory distinguishes these cases; 160 is not a count of unaddressed API defects.
The original DLMF statements and their correctly documented stronger companions should
continue to coexist according to project policy.

Verified opportunities without the same primed companion include:

- `integral_besselJ_mul_eq_zero_of_diniZeros`: `0 ≤ A + ν` is unnecessary for
  orthogonality. The Robin boundary conditions cancel for arbitrary real `A`.
  Preserve the existing interface and expose the stronger orthogonality result.
- `exists_norm_Gamma_le_positive_strip`: the order condition `u ≤ v` is unused;
  the conclusion also handles the empty strip.
- `existsUnique_zero_of_rouche`: `0 < R` is unnecessary in its current conclusion;
  the zero-count hypothesis already rules out an empty ball.
- The inventory also records parameter and regularity exclusions in elliptic addition,
  incomplete Beta, spheroidal and other results. Each proposed change needs its DLMF
  interface and existing stronger results checked before editing the statement.

There is a further verified simplification beyond syntactically unused binders:
`isLinearODE2SolutionOn_elim_first` in
`DLMF/AlgebraicAnalytic/ODE/Transformations.lean` assumes both an open complex domain,
a primitive `F` with derivative `f`, and `DifferentiableOn ℂ f D`.
The latter follows from the first two hypotheses by complex analyticity. A temporary
stronger theorem omitting it passes Lean with standard axioms. This argument depends
on complex holomorphy; it does not justify the corresponding claim for arbitrary
real differentiable primitives.

The complex and real scalar settings of the central special functions are generally
appropriate to their analytic branches and DLMF normalization. General algebraic and
analytic helpers offer better opportunities for broader settings than indiscriminately
generalizing the special-function statements themselves. In particular, the two local
complex Wronskian definitions can use the existing general `ODE.wronskian` in
`DLMFMathlib/Analysis/ODE/Wronskian.lean`; both bridges were proved in temporary files.

### Formal documentation and mathematical descriptions

All 1,791 files have `module`, a module docstring, a module title, and their initial
module docstring before the declarations. All 56 explicit structures and all seven
explicit inductive declarations have declaration docstrings.

There are 258 missing effective declaration docstrings: nine definitions, 21 theorems
and 228 lemmas. Of these, 257 are private. The sole public omission is
`DLMF.QSeries.RamanujanPsi.term_negSucc` in `DLMF/QSeries/RamanujanPsi.lean:124`.
Private omissions are concentrated in `Mathieu/Noninteger/RealContinuation` (32),
`Mathieu/SpectralContinuity` (24), `Weierstrass/Addition` (16),
`EllipticIntegrals/LogarithmicExpansions` (15), `Spheroidal/CutPlaneSolutions` (14),
and `BernoulliEuler/IntegralKernels` and `Mathieu/Noninteger/Properties` (13 each).
The inventory gives every name and source location. Effective documentation includes
inherited docstrings where Lean provides them.

Of 249 directly declared structure fields, 53 have no docstring:
36 fields across `SchlafliPBasedLoop` and `SchlafliQOppositeLobes` in
`Legendre/AssociatedSchlafliContours`, and all 17 fields of the parameter-data structure
in `AsymptoticApproximations/ODE/RankOneParameterDependence`.
The surrounding structure prose does not replace formal field documentation.

Existence of a docstring does not settle its quality. Examples worth expanding are
`struveH`, `struveL`, their entire normalized cores and their logarithmic-plane forms
in `Struve/Basic/Functions`: state the complex domain, principal power, normalization
and logarithmic coordinate explicitly. The introduction to the 1,129-line
`Legendre/UniformCoordinates/InverseCoordinates` names neither the coordinate functions
nor their parameter domains or principal inverse results. Several shorter descriptions
in large incomplete-Beta and bilateral-series modules also deserve inspection; the
inventory lists 15 modules over 500 lines with fewer than 50 introductory words as
candidates, not automatic documentation defects. A small umbrella or an exact identity
can be well documented briefly.

There are 54 declaration-docstring candidates in 34 files containing dates, proof-round
history or similar process text. Examples include the dated correction parenthesis in
`airyErrorMultiplier`. Section docstrings in `Spheroidal/Angular` still mention
"proof round P1, agent S30". Keep the mathematical errata, branches, totalizations and
exceptional cases; move the historical dates and development labels into this review log.

### Names and namespaces

All explicit declarations lie in an appropriate `DLMF.<Area>` namespace, apart from
three natural dot-notation extensions on `DifferentiableOn`, `HasFPowerSeriesOnBall`
and `DirichletCharacter`. There are no declarations directly in `DLMF`, unrelated root
namespace declarations, or `Aux` helper namespaces. Area namespaces spanning multiple
source directories follow the project convention.

Naming is largely consistent, but some helper families and conclusion-first names
remain to clean up:

- Data definitions `heine_q`, `gegAdd_coef`, and `gegAdd_term` should use lower camel
  case and descriptive words. Suggested names are `heineChebyshevApproximant` and
  `GegenbauerAddition.coefficient` / `GegenbauerAddition.term`.
- `Mathieu.SpectralContinuity` has private data definitions `W`, `R`, `D`, `I`, `F`,
  and `G`, with lemmas such as `R_real` and `D_eq`. The real solution, its derivative,
  characteristic function and difference slope should have descriptive names.
- `IncompleteGammaBounds.gautschiComparison_continuous` should become
  `IncompleteGammaBounds.continuous_gautschiComparison`.
  The existential zero-continuity statements such as
  `mathieuCe_even_zeros_continuous` are better named
  `exists_continuous_zeros_mathieuCe_even`.
- `meijerGLog_analytic` concludes `AnalyticOnNhd` and should say so in its name;
  its parameter-continuity statement concludes `Tendsto`.

The inventory includes three snake-case data-definition candidates, 20 uppercase
helper-data candidates and 283 uppercase theorem-name candidates. These are candidate
lists, not violation counts: names of existing objects such as `Gamma` and `I` retain
their capitalization inside theorem names. The eight flagged coefficient-field names
such as `A_zero` likewise need their mathematical naming context checked. Public renames
must be recorded in the rename ledger.

Some general helpers still belong in a more general API, or should disappear in favor
of one: `Legendre.iteratedDeriv_eval_polynomial`, `Gamma.intervalIntegrable_ofReal`,
and the generic finite-zero continuity helpers currently private to
`Mathieu/SpectralContinuity`. The last group concerns real function families and contains
no Mathieu function in its statement. Move a genuinely shared theorem together with
its prerequisites to `DLMFMathlib`, without introducing a dependency back to `DLMF`.

### Upstream reuse, shared definitions and repeated proofs

Exact expression comparison finds 47 local declarations whose theorem types match
Mathlib or TauCeti. Of these, 34 have at least one public upstream counterpart.
All 46 distinct upstream declarations in the full match list were axiom-audited and
use only standard axioms. Thirteen local matches have only private upstream
counterparts and cannot simply be replaced by a normal import and invocation.
Some tagged statements and normalization bridges are intentional interfaces.

Concrete public APIs that can replace local proofs include:

- `Polynomial.iteratedDeriv` for `Legendre.iteratedDeriv_eval_polynomial`.
- `TauCeti.integral_pow_mul_exp_neg_mul_Ioi` and
  `TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi` for the corresponding private
  lemmas in `BernoulliEuler/IntegralKernels`.
- `Complex.norm_Gamma_le_Gamma_re` for the Gamma bound in `Gamma/Integrals/BarnesAndRamanujan`.
- `PeriodPair.hasDerivAt_weierstrassP` and
  `PeriodPair.hasDerivAt_derivWeierstrassP` for the local derivative adapters.
- `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi` for the Lerch-continuation
  exponential-power integrability helper.

The inventory records the exact modules, local source locations, privacy and axiom lists.
Check branches, tags and import costs before removing an interface. Use upstream pointers
for exact DLMF coverage where appropriate.

There are nine pairs of explicitly declared public definitions with identical types and
bodies. The Wronskian pair is a clear consolidation target with an existing general API.
Other examples include paired cut domains, equal elementary averaging helpers and the
two Fuchsian coefficient sums. Some express distinct mathematical roles; identical bodies
alone do not make every pair a deletion target. Generated `casesOn`/`recOn` equalities are
excluded from this count.

There are 1,281 completed source proofs over 60 physical lines, including 315 over
100. The longest are the 516-line `jacobi_cyclic_scdd_three` and the 404-line
`jacobi_cyclic_sdcc_three`; most of their size is expanded algebraic certificates.
Separate the analytic/domain reduction from named algebraic lemmas and investigate a
field-general algebraic core or a smaller normalization certificate.

Other high-value refactoring candidates are:

- The 250- and 283-line logarithmic connection proofs, repeated in their reciprocal-Gamma
  versions. Factor the parameter-differentiation and coefficient tools; after reorganizing
  their imports, derive the nonpole formulations from the entire reciprocal-Gamma forms.
  The reciprocal-Gamma module currently imports the old connection module, so the
  dependency direction must be addressed first.
- The twelve Jacobi modulus-limit proofs in `SpecialValues/ModulusLimits`, which share
  the same modular-swap and hyperbolic simplification. A `JacobiLetter`-indexed theorem
  would expose the common proof.
- The eight Lamé operator recurrences in `Polynomials/DifferentialEquation`, and the
  repeated finite residual and small-parameter estimates in Mathieu `SmallQ` / `SmallQCeSe`.

The eight-line-fragment scan reports 630 repeated groups within files. It suppresses
heavily overlapping windows, but still generates refactoring candidates rather than
630 independent mathematical duplications. The inventory retains representative fragments
and every occurrence. Short wrappers around established stronger theorems are usually
helpful API structure and do not need helper lemmas merely to shorten them further.

### File size, import organization and exports

No `DLMF/` file exceeds 1,500 lines. There are 196 files over 1,000 lines and
17 over 1,400. `ParabolicCylinder/Integrals.lean` and
`Airy/Scorer/ExpansionsAndZeros.lean` are exactly 1,500 lines and should be split first:
representations versus the later integral identities in the former; asymptotic expansions,
real-zero theory and principal-value theory in the latter. Next are
`Weierstrass/SpecialLattices` (1,496), `Mathieu/SecondSolutions` (1,489), and
`Legendre/SpecialValues` (1,486). Preserve names, statements, definitions and tags when
moving the content, and register the new modules immediately.

The file graph is acyclic and has no missing imports, forbidden foundational imports
or forbidden modules in the closure of `DLMF.Basic`. All 264 foundational modules and
all 2,248 explicit foundational theorems are present in the compiled review; none of
those theorems depends on `sorryAx`. All modules are reachable from `DLMF.lean`, and
all foundational modules are reachable from `DLMF.Basic`. There are no new two-way area
pairs relative to the preceding proof-round survey; mutual area dependencies are allowed.

Area entry points are less complete: 11 modules are absent from their own area umbrella's
import closure. Examples are `Airy.ComplexEnvelopes`, `Bessel.Basic.RealModified`,
`Gamma.Simplex.GammaPochhammer`, `JacobiElliptic.NomeBounds` and
`Theta.Basic.FourierDerivatives`; the other omissions are foundational umbrellas themselves.
All 11 missing area edges can be added without creating a file cycle in the current graph.
There are also 13 `Basic/` submodules absent from their area's `Basic` entry point.
For some, adding the import directly would create a cycle because the submodule imports
the existing definition-containing `Basic.lean`. Convert the larger legacy collections
into a definitions file plus a `Basic.lean` umbrella, retaining canonical definitions
and names. The complete omission lists are in the inventory.

There are two redundant import lines involving `Painleve.Basic`, in `Painleve.lean` and
`Painleve/Isomonodromy.lean`. Proof-only imports such as `Mathlib.Tactic.Basify` and
`Mathlib.Tactic.ENatToNat` in the hypergeometric connection files should be plain imports.
The shared instructions prohibit blanket expose sections, but 1,512 files currently use
`@[expose] public ... section`. This is a systematic export-policy follow-up: replace it
selectively with declaration-level exposure and validate callers' definitional reductions,
rather than deleting the annotation globally. There are also 16 lines over 100 characters
in five files, listed in the inventory.

### Recommended order and validation

1. Resolve the two Mathieu statement defects, then expose verified stronger forms for the
   remaining useful hypothesis simplifications while preserving the DLMF interfaces.
2. Complete area entry points and split the two files already at the hard limit.
3. Add the missing declaration and field documentation, remove process history from
   mathematical docstrings, and make the confirmed descriptive/conclusion-first renames.
4. Adopt the public exact upstream results and the common Wronskian API; then refactor
   the repeated hypergeometric, Jacobi, Lamé and Mathieu proof families.
5. Audit public versus proof-only imports and selective exposure with targeted builds.

Validation passes: the ordinary full build; source-to-compiled matching of all 31,324
explicit names; 160 individual and 129 joint binder-removal kernel checks; 46 upstream
axiom checks; four strict generality/Wronskian probes; three strict Mathieu counterexample
proofs; the import survey; the 1,500-line check across all 2,273 project Lean sources;
and whitespace checks. All new mathematical experiments use only standard axioms.
The inventory retains source hashes and the complete working audit programs.

## General code-review cleanup (2026-11-15)

This implements the findings of the preceding general review, with the user's approval to
address them in the reviewed order. The original review remains in
`CodeReview20261115.json`; `ReviewCleanup20261115.json` records the implementation and
validation. The saved source baseline includes all earlier uncommitted proof-round work.

### Statements, generality and canonical APIs

The two modified-Mathieu uniqueness statements now quantify their asymptotic assumption
over every positive interior-strip margin. A single unrestricted margin allowed an empty
strip, making the asymptotic premise vacuous. The corrected statements follow the
interior-sector convention of [DLMF §28.20(iii)](https://dlmf.nist.gov/28.20#iii). Their two existing admissions remain; this
cleanup does not claim proofs of the corrected uniqueness theorems.

Thirty useful stronger statements have been added. Twenty-nine omit premises verified to
be unnecessary by kernel checking of the existing proofs. The thirtieth derives the
regularity of a complex derivative from its holomorphic primitive. Original DLMF-facing
statements remain corollaries, with their tags, and stronger tagged forms carry the
required explanatory comments. Existing suitable primed companions and deprecated
factorial aliases are retained. Ignored coordinates and universal-set membership arguments
in private derivative or Sturm callbacks remain where they provide the shape required by
the consuming API.

The common Wronskian is `ODE.wronskian`. The hypergeometric and Mathieu names remain as
deprecated aliases, and internal callers use the canonical function. Its product order is
equivalent over the commutative complex field; affected derivative proofs use that order
explicitly. The finite-rank selector is generalized to `Set.nthLeast`, with a deprecated
Mathieu alias and its zero fallback preserved. Other identical definition bodies that
express different mathematical roles retain their interfaces.

The general layer now contains arbitrary-measure, `RCLike`-valued interval integrability,
shrinking-segment integral limits for real normed spaces with complete target, order
statistics on linearly ordered types, continuous simple-zero enumeration, a complex
cosine-square chain rule, complex trigonometric-kernel bounds, and continuity across a
period lattice for arbitrary Hausdorff targets with zero. Generic square-root branch tools extend the general complex API, and the logarithm
branch proof reuses the existing `Complex.log_sq_of_re_pos` in its canonical argument/logarithm
module. These modules are registered in
`DLMFMathlib.lean` and do not import DLMF theorem modules. The sigma derivative and
spheroidal solution-congruence theorem are exposed in the foundational layer.

### Documentation, naming and upstream reuse

All 258 missing named declaration docstrings and 53 missing structure-field docstrings from
the original review have been supplied. Short introductions have been expanded, and new
modules describe their mathematical scope, branch or domain conventions, and principal
results. Process history has been removed from mathematical docstrings. Mathematical
warnings about singular parameters, totalized values, convergence and actual source errata
are retained. The history is preserved in the review records rather than module prose.

The confirmed naming changes use descriptive mathematical names and conclusion-first
lemma names. They include the Heine approximant, Gegenbauer addition helpers, incomplete
Gamma continuity lemmas, Meijer regularity and limit lemmas, Mathieu zero-continuity
results, and the Airy, parabolic-cylinder and zero-counting helper families. The rename
ledger records public name and module changes, including the later general-API moves.

Thirty-two exact public upstream matches replace local proof bodies; where a local
adapter adds no useful interface it is removed and callers use the public upstream theorem.
In particular, polynomial iterated derivatives and elementary complex square roots use
TauCeti's APIs directly. Private upstream declarations are not treated as public APIs.
The module headers and `CREDITS.md` record the adoptions.

### Proof structure and module organization

The logarithmic hypergeometric connection arguments share parameter-derivative tools;
nonpole statements follow from the entire reciprocal-Gamma versions. A `JacobiLetter`-indexed
modulus-one limit theorem supplies the twelve quotient corollaries. The large cyclic Jacobi
certificates have a field-general algebraic core, separate from the analytic domain
reduction. A common coefficient-support result and complex recurrence row serve the eight
Lamé polynomial operator cases. Existing Mathieu finite-residual, support and big-O helpers
already capture the repeated arguments; distinct explicit polynomial certificates remain.

All eleven missing area-umbrella imports and thirteen missing foundational-submodule
imports from the review have been supplied. Airy, Bessel, Gamma, Heun and Wigner definitions
have descriptive canonical homes below `Basic/`, with complete `Basic.lean` umbrellas.
Duplicate Painlevé imports have been removed. Proof-only tactic imports are plain imports,
and blanket exposed sections under `DLMF/` have been replaced by definition-level exposure.

Nineteen large collections have been split along mathematical boundaries, retaining their
old import paths as umbrellas. They include all seventeen files previously above 1,400
lines, the Lamé polynomial operator development, and Legendre fractional/Laplace tools.
The hypergeometric and Jacobi proof extractions further separate common tools from their
applications. There are 1,840 files under `DLMF/`; none exceeds 1,400 lines and the maximum
is 1,399. The 176 files between 1,001 and 1,399 lines remain coherent topic modules and are
listed in the cleanup inventory. The 1,000-line figure remains a review threshold; the
1,500-line limit is enforced across the project.

### Validation

Validation passes: the ordinary full build, all three entry points, explicit module builds
and direct Lean checks for all 1,586 changed library sources, the import survey, file and line
length checks, whitespace checks, and public-name uniqueness. All 31,340 named DLMF
declarations and all 249 direct structure fields match the compiled inventory and have
formal documentation; the 21 declarations in the general modules touched by these API
moves also have documentation. All area and foundational entry points are complete, with
269 foundational modules and no new two-way area pairs.

Kernel checking validates simultaneous premise removal for 132 theorems and the narrowed
types of all thirty new stronger APIs, including parameters made vacuous by premise removal.
The compiled audit checks 2,406 foundational theorem constants: none depends on `sorryAx`.
All new public theorem constants and the general APIs use only standard axioms, and no
existing public proof acquires an admitted dependency. The source preservation check covers
34,183 original declarations, with all differences accounted for by the approved corrections,
renames and canonical API migrations. There are no unexplained tag or definition changes.

The library-wide admission count remains 2,196: 1,792 under `DLMF/` and 404 under
`DLMFMathlib/`. The two corrected Mathieu uniqueness statements retain their admissions.
The manifest contains source hashes, per-file check results, retained long-file summaries,
the audit programs and the detailed preservation record.


## Long proof run started 2026-11-16

The user authorized approximately 36 hours of parallel proof work, with accepted Lean
changes saved as the work progresses and questions deferred until the end. The run starts
from commit `b7f06a28651723c8db3cf2bee6f94268c7def1d6`. `ProofRun20261116.json` records
its changing inventory and validation checkpoints; this section is an interim record.

At the source-preservation checkpoint with 120 resolved original declarations, direct
admissions fell from 2,196 to 2,076. The checker found no changes to existing public
statements, tags or definition bodies. New proofs retain exceptional parameters,
principal complex branches and totalized conventions. No statement correction or
suspected-false statement has been reported.

The completed mathematical batches include:

- Exact incomplete-gamma tails, error-function tail integrals and full-domain elementary
  hypergeometric special values.
- Reciprocal q-gamma analyticity and zeros, local uniform Prym convergence, the
  fixed-radius all-parameter Hankel formula for reciprocal Gamma, exact Stieltjes
  remainders with sharp angular and signed real bounds, the periodic Stirling formula,
  canonical Stirling coefficient identities, and the scaled-Gamma and reciprocal
  expansions on full closed slit-plane sectors.
- Bessel zero simplicity, complete positive-zero enumerations and interlacing,
  exceptional-order imaginary derivative zeros, logarithmic Hankel representations,
  Mellin convergence, order ratios and minimality, and forced modified-Bessel
  truncation residuals and rational-coefficient pole bounds.
- Legendre convolution and Neumann/weighted integrals; full-parameter Jacobi
  Mehler–Heine limits, indexed zero-angle convergence and polynomial transformations;
  q-polynomial generating functions and recurrences; Gegenbauer norms, dimension-two
  limits and the full positive-parameter addition formula; and the Christoffel extremum.
- Weighted ray primitives, smooth and analytic turning-point/simple-pole coordinates,
  Liouville transformations, formal coefficient recurrences and Frobenius majorants,
  Scorer shifted moments, and Airy rotation and envelope properties.

General helpers live in `DLMFMathlib`, including analytic zero uniqueness and counting,
Wronskian zero separation, periodic Bernoulli integration, asymptotic coefficient limits
and exponentiation, bounded power/exponential kernels, series integrability and a
polynomial-power quotient derivative. Their upstream dependencies and adaptations are
recorded in `CREDITS.md`. The foundational import restrictions remain in force.

The first cumulative checkpoint passed the full build (19,954 jobs) and a compiled
159-name audit using only `propext`, `Classical.choice` and `Quot.sound`. Later saved
batches have individual accepted proof and axiom checks; their expanded cumulative
build and compiled-name audits are still running. Intermediate builds whose import
plans predate newly added imports can report temporarily missing object files; these
are not counted as successful validation. Fresh final validation remains required.

The second cumulative checkpoint validates 136 resolved original admissions, leaving
2,060 direct admissions. A fresh full build and a build targeting every changed module
passed; all 317 declarations in the combined compiled audit use standard axioms only.
All 35 root-owned source directs passed. The agent suites additionally checked the
Bessel, polynomial and ODE source inventories and their complete compiled-name lists.
Source hashes stayed fixed during the checkpoint. Import and length surveys passed,
with no new two-way area pairs relative to the committed baseline, no foundational
violations and no file cycles. `git diff --check` also passed. Work continues after
this checkpoint on further proof targets.

A formal counterexample to `frobenius_log_solution` (tagged DLMF 2.7.6) shows that
the two root hypotheses do not enforce multiplicity when both parameters coincide.
For the zero equation and both parameters 0, the asserted logarithmic correction
cannot be analytic at 0. Four strict Lean proofs verify the obstruction with standard
axioms only. The original theorem and admission remain unchanged. The exact original
and proposed heads, counterexample source and validation log are retained in
`FrobeniusLogReview.json`; user review is deferred until the end of the authorized run.
The recommended checked change adds `hdouble : N = 0 → 2 * α₁ + fs 0 - 1 = 0`
after `hN`, requiring a repeated root only when the indices coincide. This retains all
old hypotheses without making the second-root hypothesis redundant.

The counterexample review packet now also contains a complete, strict Lean proof of
the proposed corrected theorem on the entire coefficient disc. Only the conditional repeated-root
hypothesis is added; the logarithmic solution, convergence, normalization and independence
conclusions remain intact. This proposed correction is not applied pending user approval.

The next source audit records 155 resolved original admissions, leaving 2,041.
The additional proofs include the full-radius Euler generating function, logarithmic and
positive-order modified-Bessel limits, uniform Stieltjes and leading Darboux expansions,
and real-analytic simple-pole coefficient existence, uniqueness and finite residuals.
Complex-order Bernoulli reflection, global weighted cylinder bounds and the normalized
Bessel Green-kernel bound are checked supporting results. The import graph gains the
allowed Legendre–OrthogonalPolynomials two-way area pair through the proved Stieltjes
bridge; foundational imports and the file graph remain valid.

The third cumulative checkpoint passed a fresh 20,026-job full build, a build targeting
every changed module, all 387 compiled axiom checks and all 50 root actual-source checks.
It records 161 original admissions removed and 2,035 remaining, with no changes to
existing statements, tags or definition bodies. Source hashes stayed fixed throughout;
import, length, diff and audit-regression checks passed. The source hold is released,
and the next checked Gamma, Airy, Bessel and Rogers batches are being saved.

The polynomial review has identified a second suspected statement issue: the local
Fourier–Legendre convergence theorem assumes only ordinary global integrability.
The endpoint power `(1-t)^(-3/4)` is integrable and locally smooth at zero, while its
Legendre summands on degrees divisible by four are expected to tend to a positive
constant. Formal verification is in progress; the theorem remains unchanged.
`LegendreConvergenceReview.json` distinguishes this pending evidence from the fully
verified Frobenius counterexample and replacement.
The Legendre obstruction is now formally verified: a strict 221-line Lean proof shows
that `(1-t)^(-3/4)` satisfies the exact global interval-integrability and local linear
bound hypotheses at zero, yet its Legendre partial sums converge to no complex value.
All 12 audited declarations use standard axioms only. Source, SHA256 and the validation
log are embedded in `LegendreConvergenceReview.json`; the original theorem remains
unchanged. Any correction is deferred to the final review.

The next source audit records 195 original admissions removed and 2,001 remaining.
Joint complex Gamma integrals are admission-free, including both Binet kernels and
Malmsten’s formula with absolute convergence. Both angular Sonine formulas, the full
complex trigonometric beta integral and the Liouville–Green logarithmic coefficient
file are proved. The first fourth-checkpoint build caught a missing Topology notation
scope in the new arctangent API; its one-line correction passes the actual module’s
strict check. The replacement combined checkpoint is queued while sources stay fixed.


The replacement fourth checkpoint passed a fresh 20,054-job build, all changed-module
targets, all 524 compiled axiom checks and all 66 root actual-source checks. It confirms
195 original admissions removed and 2,001 remaining. Source hashes were unchanged
throughout, and imports, lengths and audit regressions passed. Removing the final blank
lines in the two edited Markdown records resolved the only diff-format issue; no Lean
source changed. The source hold is released for the next proof batches.

The next saved-source audit records 209 original admissions removed and 1,987 remaining,
with no changes to old statements, tags or definition bodies. The six new root removals
close both local uniform Gamma product statements and the four trigonometric lattice
statements. Their general supporting APIs retain product zeros, totalized lattice poles
for convergence, arbitrary bounded sets and arbitrary index filters. The new Jacobi
Darboux proof introduces the allowed OrthogonalPolynomials–AsymptoticApproximations
two-way area pair; the actual file graph and foundational imports remain valid.
Further full and compiled-source validation is queued for these batches.

The fifth combined checkpoint passed on a fixed source snapshot: 221 original admissions
removed and 1,975 remaining. A fresh 20,080-job full build, every changed-module target,
all 623 canonical compiled axiom checks and all 82 root actual-source checks passed.
The exact axiom inventory matched and contained only the three standard axioms;
source hashes were unchanged throughout. Import rules, both documented new area pairs,
file lengths, diff formatting and the four preservation-audit regressions passed.
The source hold is released. The next saved root batch closes both elementary
Bernoulli–Euler bounds and both tangent-coefficient admissions. The tangent recurrence
moves unchanged into the foundational layer with its derivative proof; no mathematical
definition, old statement, tag or moved docstring changes.

The next fixed-source checkpoint is prepared at 240 original admissions removed.
The real Gamma saddle-coordinate file is now admission-free: the positive coordinate
is an increasing bijection, its canonical inverse is real analytic everywhere, the
full derivative includes its unit value at the saddle, and the Gaussian integral
substitution converges absolutely. The original definition bodies and theorem heads
are unchanged. The complete 558-line exact-scope preflight passes strongest unused-variable
checks and eight audited outputs have standard axioms only.
The Askey–Wilson orthogonality and beta-integral development adds the allowed
OrthogonalPolynomials–QHypergeometric two-way area pair; the actual file graph remains
acyclic and foundational imports remain valid. Generic Volterra iteration and estimates
are organized into descriptive leaves to keep their files below the soft length limit.

The sixth combined checkpoint passed: 240 original admissions removed, 1,956 remaining;
fresh 20,100-job full build, all changed-module targets, 728 exact compiled axiom outputs
using only the three standard axioms, and 94 root actual-source directs. Source hashes
were stable throughout; imports, lengths, diff formatting and audit regression tests
all passed. The three new area pairs are AsymptoticApproximations–OrthogonalPolynomials,
Legendre–OrthogonalPolynomials, and OrthogonalPolynomials–QHypergeometric. Their file graph
is acyclic and their foundational import closures satisfy the project rules.
The source hold is released; the complete general Volterra existence proof is the next
accepted agent batch.

The root saved the unchanged q-gamma positivity/logarithmic-convexity statement on the
whole positive real ray. Three prototype proof declarations pass the strongest direct
settings with standard axioms only. The first ordinary snapshot exposed missing local
namespace openings; these are corrected in source and a fresh ordinary build is queued.

The unchanged q-gamma comparison above two is now saved. Its three supporting
logarithmic convexity and base-comparison lemmas and the original theorem pass the
strongest exact-source check, standard axioms only. The current q-gamma leaf has
two untouched admissions, characterization and multiplication; ordinary rebuilds continue.

The q-Bohr–Mollerup characterization is saved with its unchanged original assumptions.
A registered Mathlib-only convex recurrence uniqueness theorem supplies the main
argument; its proof and the exact full characterization prototype use standard axioms
only. The q-gamma multiplication formula is the sole remaining admission in this leaf.

All six original admissions in `Gamma/QGammaExtensions.lean` are now closed. The final
multiplication formula includes every complex parameter, with no pole exclusions. Its
residue-class infinite-product lemma is registered in the QSeries foundational entry.
The exact-source preflight checks four canonical outputs with standard axioms only;
full builds are queued. Root total is71 old admissions removed. The latest global
source audit before this final save found248 removals/1948 remaining, preserving every
old public head, tag and definition body. The import survey is clean and records the
additional Bessel–OrthogonalPolynomials pair, for four new pairs in this run.

Checkpoint7 source hold began after the full q-gamma, Bessel I and Liouville–Green
exponential saves. The four proof streams continue in temporary files while the
combined full-build/source-preservation/canonical-axiom/import/length snapshot waits
behind the earlier broad sector-support rebuild. Expected direct removals are251;
this count will be confirmed by the fresh source audit rather than assumed from tokens.

Checkpoint7 PASSED at2026-11-17 05:02:54UTC:251 original admissions removed,1945
remaining; fresh20,120-job full build and every changed target passed. All822 exact
canonical axiom outputs matched, using only propext, Classical.choice and Quot.sound.
All100 root actual-source checks passed. Source hashes remained unchanged; import
survey, committed-baseline area-pair comparison, file lengths, diff check and all four
audit regressions passed. Source hold released to all proof streams.

The two original Barnes absolute-convergence admissions are saved: the binomial
kernel on the full principal cut and the four-Gamma Barnes first kernel for arbitrary
separating contour data. Four proved supporting Gamma lemmas live in the registered
`Gamma/BarnesContours/Integrability` leaf. Six strict prototype axiom outputs are
standard-only, and the exact four-helper source preflight passes; full/actual-parent
checks follow compiled leaf objects. Root total is73 original removals.

The Barnes convergence batch is fully validated: ordinary full20,124 passed; both
actual source scopes pass the strongest direct settings, and all six canonical
compiled axiom outputs are standard-only. Global source audit37 confirms256 original
admissions removed/1940 remaining, with no old-head, tag, or definition-body changes.

Five incomplete-Gamma transition admissions are proved with unchanged statements and
definitions. Exact functional bridges identify the signed transition and Gamma saddle
coordinates, including their epsilon-chosen inverses; monotonicity/bijectivity, the
complex-branch comparison, inverse analyticity and central derivative follow. The
coefficient recurrence uses a new punctured-strip holomorphy lemma and the real
chain rule. Strict prototype axiom outputs are standard-only; ordinary full20,132
passed after the concurrent duplicate generic helper was removed. Root total is78.
Source audit38 reports262 original removals/1934 remaining, with no preservation issues.
The new Gamma–IncompleteGamma area pair is acyclic and leaves the foundational layer
unchanged; the complete import survey and committed-baseline comparison are rerun.

All three parameter-remainder admissions are proved and saved. The all-real-shape
upper tail follows by the exponential substitution and a tangent-line bound for
`exp`; the finite integration-by-parts remainder is its norm corollary. The exact
stable density identity follows from the proved positive-axis scaled-Gamma/Binet
bridge and Mathlib's Gamma recurrence and logarithm laws. The generic exponential
tail estimate is exported from `DLMFMathlib.Analysis.Integral.ExponentialSubstitution`.
Strict preflights use standard axioms only, and ordinary full20,132 passes. Root total81.

The generalized exponential-integral Stieltjes representation now holds on the full
principal cut plane, with absolute integrability proved. The Gamma density is
majorized using the existing local slit-plane denominator separation; the identity
is the proved incomplete-Gamma Stieltjes representation and principal-power
cancellation. Exact strict preflight is standard-only and ordinary full20,132 passes.
Root total82. Source writes are held for checkpoint8 while the Hilb proof's explicit
proof dependency is corrected; all streams continue their next proofs in temporary files.

Checkpoint8 PASSED at2026-11-17 06:29:30UTC:271 original admissions removed,1925
remaining;20,136-job ordinary build and all changed targets passed. All910 exact
canonical axiom outputs are standard-only; all108 root actual-source checks passed.
Source hashes were stable. Imports, committed-baseline area comparison, lengths,
diff and all four audit regressions passed. Five new two-way area pairs are recorded,
including Gamma–IncompleteGamma; there are no forbidden foundational imports or file
cycles. The source hold is released.

The general normalized analytic saddle-map existence and uniqueness admissions are
now proved and saved. Mathlib's analytic Taylor factorization gives an analytic
quadratic factor over any complete characteristic-zero nontrivially normed field.
Normalized complex square roots and analytic local inversion produce the prescribed
map; the analytic identity principle and its nonzero first derivative determine its
germ uniquely. Six exact-source axiom outputs are standard-only, including the
existing canonical-choice specification. Root total84; ordinary validation queued.

The two beta symmetric-saddle germ admissions are proved and saved: the inverse
has its exact imaginary normalization, and the pole-subtracted amplitude is analytic
at the center, including the central transition. The general Morse file is231lines
and admission-free. The beta saddle file is241lines and retains only the coefficient
identification admission. Ordinary full20,136 passes for both batches. Twelve fresh
canonical compiled outputs use standard axioms only; actual module checks pass.
The general removable logarithmic-derivative adapter reuses pinned TauCeti's
principal-part splitting for arbitrary integer meromorphic order. Root total86.

The decreasing beta-to-gamma local inverse is proved with its exact prescribed
normalization. Four exported phase-calculus helpers are valid at every point off
the specified principal cuts, with arbitrary real parameter. The generic Morse
specification then applies at positive parameters after checking both curvatures
and the squared real-power branch. Strict precise-source checks give five standard
axiom outputs; ordinary full20,138 passes. Root total87.

The inverse-Laplace gamma kernel is absolutely integrable on every original
admissible line, on either side of zero. A positive real-part gap for `1+s` and
nonzero real part for `s` give a vertical power majorant of order `a+1`; the existing
Japanese-bracket integrability theorem applies. Every original hypothesis remains,
and the positive argument controls the uniform exponential constant. Strongest
precise-source preflight is standard-only and ordinary full20,138 passes. Root total88.

The positive-line gamma inverse-Laplace evaluation is proved and saved by Mathlib
Fourier inversion, DLMF8.14.1 and TauCeti's continuous clamped Gamma CDF. The general
`Complex.integral_vertical_laplace_eq` adapter permits any real abscissa and complete
complex normed targets. Its exact whole-source strongest check also removed three
old unused proof bindings/tactics, preserving all old heads. Three precise-source
canonical Gamma outputs are standard-only; ordinary full20,140 passes. Root total89.
The upper-ratio contour evaluation is being proved by shifting across the simple pole.

The upper-ratio inverse-Laplace contour evaluation is proved and saved: shift
across the simple pole at zero, use the proved principal-power exterior estimate
to make horizontal connectors vanish, and apply the existing Barnes simple-pole
shift theorem. The precise original left-line proof passes strict/std prototype
checks. GammaInversion is now260lines with no admissions. Root total90. Its full
canonical scope and ordinary checks await fresh compiled imports after an in-flight
broad build snapshot missed the newly saved Airy normalization leaf; that snapshot
failure is retained and will not be reported as a successful full build.

The beta-to-gamma moment recursion is proved by a division-free weighted binomial
transform. Three general lemmas live in the registered BinomialTransform leaf: the
Pascal and index-weight identities hold over any semiring, including noncommutative
ones; the centered falling-factorial recurrence needs only a commutative ring and no
characteristic hypothesis. Strict concrete and generic prototypes use standard
axioms only. Root total91.

Checkpoint9's mathematical checks passed290/1906, full20,144,978 exact canonical
standard-only outputs,116 root actual-source checks and stable hashes, but diff check
found trailing whitespace in RogersAndHermite. Only those trailing spaces were
trimmed. Checkpoint9b then PASSED the complete fresh sequence, including full20,144,
all changed targets,978 exact standard-only outputs,116 source checks, stable hashes,
preservation/imports/lengths/diff and four audit regressions. Source hold released.

The Ei converging-factor batch closes five original admissions: upper-bank
continuation, adjacent-index recursion, the differential equation, central
pole-subtracted amplitude analyticity and the first effective coefficient. The
Gamma saddle inverse now has its exact second derivative `2/3`. The new general
DSlope leaf proves the central derivative formula over any nontrivially normed
field with values in a complete normed vector space, without a characteristic
restriction. Exact strongest source checks and eleven compiled canonical axiom
outputs pass; ordinary full20,154 and all three targets pass. Root total96.
Independent source audit44 counts298 removals and1898 remaining admissions with
no preservation issues; agent-specific validation is recorded in their reports.

The exact Ei converging-factor principal value is proved with its original
symmetric excision and separate improper-tail convergence intact. A registered
78-line PrincipalValueMoments leaf derives the natural-order indented Gamma
recurrence from the proved DLMF8.6.9 formula and logarithmic-plane recurrence.
Existing Ei continuation supplies the initial moment; finite remainder algebra
supplies all orders. Ordinary full20,158, targets, actual source checks and four
compiled canonical standard-only outputs pass. Root total97.

Every Ei saddle coefficient is now proved polynomial in the real shift. The
formal normalization follows by evaluation commuting with substitution and the
formal exponential. The central amplitude follows from the shared divided-
difference germ and polynomial dependence of derivatives of an exponential-type
composition with analytic amplitude. That generic API permits any complete
nontrivially normed field, no characteristic or normalization restriction; the
old complex exponential theorem is preserved as a corollary. The divided-
difference derivative API now covers all orders over any base field, still with
complete normed vector-space targets. Ordinary20,166, all targets, strongest
source checks and nine compiled canonical standard-only outputs pass. Root98;
source audit46 confirms305 removed/1891 remaining, no preservation issues.

Both classical quadratic hypergeometric germs are proved by restricting the
existing DLMF15.8.13/.16 transformations to a common neighborhood of zero. The
original parameter exclusions and principal powers remain intact; no duplicate
transformation proof is introduced. ClassicalQuadraticGerms is admission-free.
Ordinary20,166, exact strongest source and both compiled standard-only canonical
outputs pass. Root total100.

Checkpoint10 PASSED the complete source-held sequence: full20,166, all changed
module targets,1052 exact compiled standard-only canonical outputs (including the
new bounded-holomorphic algebra completeness instance),126 root source directs,
stable source hashes, preservation/imports/lengths/diff and four audit regressions.
It records309 removed/1887 remaining admissions. The source hold is released;
all original hypotheses, tags and definition bodies are preserved.

The inverse square-root quadratic hypergeometric germ is proved by combining
DLMF15.8.13/.15 on one neighborhood. An explicit logarithm tending to zero fixes
the principal-power identity before the transformation is applied. Exact original
head/branches preserved; ordinary20,166, target6887 and actual/strongest pruned
source checks pass, with the canonical theorem standard-only. Root101.

The finite inverse quadratic identity is proved with only its original retained
lower-factor exclusions. Clearing the argument gives an entire polynomial
identity; the analytic identity principle proves it for regular parameters, and
continuity extends it through excluded higher-order poles. The unconditional
terminating Gauss bridge lives in foundational SeriesProperties. An old unused
local proof binder there was removed after the strongest direct check identified
it; no theorem head changed. The final strongest whole-source recheck passes.
QuadraticGerms is admission-free. Root102.

The exact rotated E1 converging-factor integral is proved by the Stieltjes
representation and positive real rescaling. The principal argument factor reduces
to the modulus, so the whole slit-plane statement is retained. Root103. Fresh
ordinary full20,174, all connected targets, actual/strongest source checks and six
compiled canonical standard-only outputs pass. Source audit47 records313 removed
and1883 remaining admissions with no preservation issues.

The Gamma saddle support now identifies every Stirling coefficient with a normalized
odd derivative of the actual inverse saddle coordinate. It derives the alternating
convolution from the existing positive-axis Gamma and reciprocal expansions. The
new generic GaussianTransport leaf proves analytic transport and the exact central
derivatives over any complete characteristic-zero nontrivially normed field.
A shared WatsonSector adapter embeds the positive real axis in every sector with
parameter at most one; five unused local bindings were removed without changing
old declaration heads. Strongest exact-source preflights and prototype standard-only
axiom checks pass; ordinary fresh integration and compiled audits remain pending.

Source audit49 records336 removed/1860 remaining admissions with no preservation
issues. Bessel83, ODE115 and polynomial43 batches are saved and held for checkpoint11.
The obsolete20,180-job graph failed because it lacked a newly registered Bessel
module; its log is retained. A fresh20,184-job graph is rebuilding the shared
asymptotic dependency closure. The checkpoint is queued behind the serialized
ordinary validations; source edits remain held while research continues in /tmp.

The Gamma transition batch removes four original admissions: all-order central
analyticity in the real coordinate, full-disk Maclaurin convergence, the two-index
coefficient recurrence and the exact six central coefficients. The proof identifies
the chosen complex inverse with the real saddle inverse near zero, transports
all odd derivatives by Mathlib's continuous-linear-map derivative formula, and
uses the proved alternating Stirling convolution to cancel each pole. The filled
limUnder values equal the analytic transport values. Thirteen connected strongest
preflight outputs depend only on standard axioms. Root total107.

Three exact tagged theorem heads, tags and docstrings move from UniformAsymptotics
to GammaTransitionCoordinates, keeping the coefficient theory downstream of the
Gamma saddle expansion and avoiding a dependency cycle. Both existing modules
remain registered; no definitions or original hypotheses change. Source audit50
checks81 moved docstrings and records344 removed/1852 remaining, no issues.
Actual canonical compiled checks and the fresh ordinary graph remain queued.

Checkpoint11 stopped at a full-build failure: the newly added global simp attribute
on regularizedGaussHypergeometric_zero evaluated a value before two old Airy
rewrites. The polynomial agent removed only that new attribute after a strongest
source preflight. Airy proofs are unchanged. Source hold released; failed build
logs are preserved and a fresh checkpoint will use the corrected graph.

BetaEndpointError is admission-free after three original removals. Comparing the
positive endpoint moment with the full Gamma integral gives the exact Pochhammer
constant. Mathlib's real Lagrange remainder supplies the precise N! normalization,
and the existing normalized Beta Laplace integral carries the finite error. The
proved Gamma ratio limit turns this into a uniform absolute O(a^-N) estimate on
the complete closed argument interval, including0 and1. All four connected exact
canonical preflight outputs use only standard axioms and the strongest source
check passes. Root110; actual compiled/ordinary checks queued.

Source audit52 confirms352 removed/1844 remaining admissions, no statement, tag
or definition-body changes, and81 moved public docstrings checked. All sources
are held for checkpoint11b. The old20,184 graph also predates the new SlitDisc and
Hypergeometric.LogarithmicEndpoint leaves; its expected missing-object failures
are preserved and will be superseded only by a successful fresh complete graph.
Research continues in /tmp while ordinary validations drain.

Checkpoint11b PASSED at11:49:17 UTC: fresh full20,192 and every changed target,
1163 exact compiled canonical outputs with only standard axioms,141 actual-source
root checks, no changed source hashes, preservation/imports/comparison/lengths/diff
and four audit regressions. It confirms352 original removals and1844 remaining.
All held Gamma/Beta support and all current agent batches are integrated; failed
obsolete graphs remain recorded. The source hold is released for the next batch.

BetaOrderMinimality now proves all three original admissions: the complete
upper-parameter equivalent, consecutive ratio tending to the fixed beta argument,
and decay relative to the constant recurrence solution. The fixed-argument DLMF
remainder and Gamma-ratio limit supply the equivalent, and Mathlib affine-quotient
limits and exponential-power decay give the other two results. The proof uses the
actual Real integral API through the proved positive-domain continuation bridge.
The two additional continuous-parameter helpers and all three originals pass the
strongest exact-source preflight; all five outputs are standard-only. Root113;
ordinary and actual canonical checks queued. Every old hypothesis is retained.

BetaOrderMinimality actual target, strongest complete source and all five exact
canonical compiled axiom outputs now pass. Source audit54 records360 removed and
1836 remaining admissions with no preservation issues; later envelope/Poisson
batches are saved and counted in their own reports.

The general principal-value API now attaches an integrable upper half-line tail
directly to asymmetric local excision, for an arbitrary parameter filter. It
uses the existing finite principal value and Mathlib's interval-plus-tail identity.
Two unused local bindings in old proved statements were removed after the
strongest whole-source preflight exposed them; their heads are unchanged.
All three new/refactored complete-source outputs are standard-only; actual
ordinary and compiled validation queued. This adapter is used by the ongoing Ei
Gaussian saddle proof; it introduces no new convention or definition.

The Ei converging-factor exact Gaussian saddle representation is proved and saved.
Principal-value stability under the actual inverse Gamma saddle map, the integrable
change of variables, and vanishing symmetric Gaussian pole cutoffs justify the
identity for every original positive argument and positive integer Gaussian parameter.
The generic cutoff integrability and zero-integral theorems live in
DLMFMathlib.Analysis.Integral.GaussianPrincipalValue over arbitrary RCLike scalars.
All old statements, tags and definition bodies are unchanged. Full ordinary build,
canonical target, complete actual-source check, strongest source preflight omitting
only the unchanged admitted uniform estimate, and all nine exact compiled outputs
passed; all outputs use only standard axioms. Root114 originals removed.

The real beta-to-gamma transition coordinate now has its full strictly decreasing
bijection from (0,1) onto (0,infinity), continuity at every interior point, and
its original off-saddle derivative formula. The two original declarations moved
unchanged in name, head and docstring to BetaRealTransition; BetaGammaSaddle
publicly imports the new leaf. Real logarithmic phase monotonicity and explicit
branchwise intermediate-value constructions fix the full range; Mathlib's
monotone continuity and inverse chain rule give continuity and differentiation.
Full ordinary build, actual strongest newleaf/ordinary parent, target and all7
canonical compiled axiom checks passed. Preservation57 passed with371 original
admissions removed,1825 remaining, and83 relocated public docstrings checked.
Root116 original admissions removed.

The new RealSaddleMap support leaf proves existence of a real analytic phase-matching
map with either compatible nonzero derivative sign at nondegenerate critical points.
The curvature may be negative. It composes the existing normalized quadratic
coordinate and analytic quadratic inverse. Canonical target, strongest actual-source
and exact compiled standard-axiom check passed. The betaZeta central derivative
application is prepared in temporary files while checkpoint12 holds project sources.

Checkpoint 12 passed with 379 original admissions removed and 1,817 remaining:
a fresh 20,222-job full build, all modified targets, 1,244 exact compiled outputs
using only standard axioms, and 164 actual-source checks. Preservation, imports,
file lengths, diff cleanliness and all four audit regression checks passed.
Lean source hashes stayed unchanged throughout validation.

The next source window saved the betaZeta derivative at the removable saddle and
both original Gibbs-limit admissions. BetaRealTransition identifies the chosen
decreasing coordinate with the normalized real analytic saddle map and proves
its derivative is -(1+mu)^(3/2). GibbsLimit proves the exact sine-kernel integral,
the uniform O(1/n) approximation, and the full scaled sine-integral profile.
The generic SineKernelBounds leaf handles complete real normed-space amplitudes,
integrable derivatives, zero frequency, degenerate intervals, and empty ranges.
All old heads, docstrings and definitions are unchanged. The old saddle-derivative
import entry reexports its unchanged declaration. Strongest canonical preflights
and all seven beta and six Gibbs outputs use only standard axioms; actual module
checks are queued. The root effort has removed 119 original admissions.
Preservation audit 58 passed with 391 original admissions removed, 1,805 remaining,
and 95 relocated public docstrings checked. Checkpoint 13 is rebuilding these
frozen sources.

Checkpoint 13 passed with 391 original admissions removed and 1,805 remaining.
The full 20,228-job build, all changed targets, 1,277 exact compiled axiom
outputs, and 167 root actual-source checks passed. Source preservation, import
checks, file lengths, diff cleanliness and all four audit regressions passed;
the Lean sources stayed fixed throughout validation.

The Volterra defining integral now converges absolutely. The stronger helper
allows every real lower endpoint and uses continuity of reciprocal Gamma at
its poles together with an explicit polynomial-exponential tail bound. The
original theorem retains its nonnegative lower-endpoint hypothesis. This was
the root effort's 120th original admission removed.

On resumption, checkpoint 14 passed with 394 original admissions removed and
1,802 remaining. All changed targets, 1,286 exact compiled standard-axiom
outputs, 169 root actual-source checks and the complete integration checks
passed with fixed source hashes. It includes the final saved Bessel-tail and
Euler/higher-pole batches from the previous work period.

The next continued batch proves the Volterra Laplace transform, the Scorer
cubic transition inverse, the three principal simple-turning-point arcs, and
Szegő–Askey q-orthogonality. Checkpoint 15 validates these frozen sources.
The Volterra transform treats its zero Gamma parameter as a measure-zero
exception before applying Fubini, so the original zero lower endpoint is
retained. Its all-order logarithmic asymptotic admission is unchanged.

The final continuation source window saved the Scorer inverse-Jacobian Taylor
identity, both simple-pole parameter limits, and the three introductory
VeryWellPoised identities. SimplePoleParameter is now admission-free. The
Scorer proof includes the coalescing zero parameter through a cubic analytic
inverse; the positive parameter uses the real analytic saddle coordinate.
The q-series proofs reuse the existing coefficient factorization and proved
six-phi-five summation. The unrelated Jackson admission is unchanged.

Exact source checks caught two missing Filter/Topology opens in ScorerTransition
and a missing QSeries open in the q-series prototype. These scope corrections
change no mathematical declaration. Checkpoint 15's source freeze was superseded
by the Scorer repair and final source saves. Checkpoint 16 is queued to validate
the settled sources; no further Lean source edits or new theory are planned
before that validation finishes. The continuation has saved ten original proofs.

Final checkpoint 16 passed with 404 original admissions removed and 1,792
remaining. The fresh full 20,230-job build, all changed targets, preservation
audit and all 1,306 exact compiled outputs passed; the outputs use only
propext, Classical.choice and Quot.sound. All 170 root actual-file checks
passed, including 169 successful checks reused only after matching their final
source hashes. Imports, comparison with the area-pair baseline, file lengths,
diff cleanliness and all four audit regressions passed. Lean source hashes
stayed unchanged throughout this final checkpoint.

The cumulative new two-way area pairs against the committed baseline are:

- AsymptoticApproximations and OrthogonalPolynomials;
- Bessel and OrthogonalPolynomials;
- Gamma and IncompleteGamma;
- Legendre and OrthogonalPolynomials;
- OrthogonalPolynomials and QHypergeometric.

The import survey found no file cycles, missing project modules, foundational
import violations or forbidden lean-codes imports in the DLMF.Basic closure.
The formal Frobenius and Legendre convergence counterexamples remain in their
root-level review packets. Neither original false statement was changed.

All final agent validators passed on the frozen sources: four exact Scorer
outputs, ten exact turning-point/simple-pole outputs, and the cumulative 455
polynomial outputs, including 242 private helpers, use only standard axioms.
Their targeted builds and actual-source checks passed; the admission-free
simple-pole module and the proved q-series source also passed the strongest
warning-as-error checks. The actual UnitCircle and foundational Pochhammer
source checks passed. Volterra's target, actual source, strongest proved-source
check and all four compiled outputs passed. The revised Lean files are saved
in place; no commits or dependency changes were made.

The user approved installation of the conditional repeated-root correction to
`DLMF.AsymptoticApproximations.frobenius_log_solution`. The canonical theorem
keeps its name, DLMF 2.7.E6 tag, all original hypotheses and full conclusion;
it adds only `hdouble : N = 0 → 2 * α₁ + fs 0 - 1 = 0`. For a positive root
difference, the two existing root hypotheses give the Vieta relation. For zero
difference, the added condition supplies the repeated root that the logarithmic
construction needs.

The proof constructs the normalized resonant coefficients, cancels their finite
obstruction, proves convergence on the full coefficient disc, and proves
independence by the Wronskian. General coefficient/majorant results and principal
logarithmic-pair calculus live in the new registered DLMFMathlib modules
`Analysis.ODE.ResonantCoefficients` and `Analysis.Complex.LogarithmicPair`.
The exact approved header change is recorded in FrobeniusLogCorrection.json;
the original counterexample and checked draft remain in FrobeniusLogReview.json.

Installation validation passed: the full 20,234-job build, all four affected
module targets, complete actual Singularities and DLMFMathlib umbrella checks,
strict checks of both new support modules and the corrected Frobenius prefix,
and all 1,329 exact compiled axiom outputs. All outputs use only standard axioms.
The preservation audit accepts exactly the recorded user-approved header change;
imports, file lengths, diff cleanliness and all four audit regressions passed.
There are no additional two-way area pairs. The final source digest matches the
preservation audit. The cumulative count is 405 admissions removed, including
this approved statement correction, with 1,791 remaining. The Legendre convergence
statement is unchanged. No commits, toolchain changes or dependency changes were made.

## Admission-removal run of 2026-11-19

The user committed the previous status and requested another project-wide proof
round with parallel agents. This round uses baseline
`7edc630dca27f090c62d93fa8976b017cd6e92f9`, containing 1,791 admissions.
The saved sources remove 25 original admissions, leaving 1,766. The exact
inventory, source hashes and validation record are in ProofRun20261119.json.

Thirteen removals concern hypergeometric and q-hypergeometric series: the
terminating generalized hypergeometric differential equation, coefficient-recurrence
recognition, the Appell diagonal sum, upper- and lower-parameter derivatives
and absolute convergence of both derivative series, the root-free terminating
Jackson polynomial identity, the limiting Bailey transform under absolute double
summability, and the four principal Gauss connection identities and quotients.
The terminating equation retains possible lower-parameter poles after the finite
cutoff. Parameter differentiation retains terminating other upper parameters.
The Jackson argument includes removable square-root parameters by continuity
of a balanced family. The principal connection identities hold on the full
original cut domains, including resonant parameters in the cleared identities.
Their two parameter-limit admissions remain unchanged.

Four removals concern the resonant Frobenius obstruction and second-order
recurrences. Both directions of the coefficient-equation correspondence share
a scalar-series residual. The obstruction equivalence covers arbitrary analytic
logarithms on the full punctured coefficient disc. The quadratic coefficient
normalization retains the unrestricted constant sum of the limiting coefficients;
the weighted geometric convolution estimate keeps an arbitrary complex power.
Summable coefficient defects give convergence with the original power-tail error
rate. A general polynomial-forcing contraction estimate subsumes the earlier
inverse-natural-number bound. Weighted-energy Grönwall and summable increments
avoid division by possibly vanishing finite-prefix coefficients.

Eight removals concern Euler–Maclaurin. IntegerInterval proves the summation
identity and norm bound for arbitrary complete real normed target spaces with
differentiability only within the closed interval. AbsolutelyContinuous proves
the finite identity, sharp L¹ bound, constant-sign endpoint bound, refined
two-even-derivative bound and improper limiting constant using the original
absolute-continuity and integrability hypotheses. General Bernoulli monotonicity
and integration lemmas live in DLMFMathlib. The existing DLMF Bernoulli inequality
becomes an adapter to the general sharp bound.

The new registered module EulerMaclaurin.StrictRemainder proves strict kernel
signs and scalar first-omitted-term factors. PowerTailRemainder specializes the
exact improper identity to shifted negative real powers. Comparing successive
remainders gives strict `0 < theta < 1`, with every original positive real shift
allowed. The scalar factor lemmas use arbitrary ordered fields. IntegerInterval,
AbsolutelyContinuous, StrictRemainder and PowerTailRemainder are admission-free.
The recurrence file remains below 1,000 lines.

Integration found a duplicate Pochhammer derivative name. The existing
`DLMF.Hypergeometric.hasDerivAt_pochhammer` was moved from LogConnectionTools
to Basic/PochhammerDerivatives with its exact public statement and docstring;
a foundational proof replaces its former theorem-layer proof. LogConnectionTools
publicly imports the canonical home. There is no public rename or duplicate.

The final preservation audit checks 29,092 original public declarations and
passes with no changed theorem statements, hypotheses, DLMF tags or definition
bodies. It records 39 new public helpers and the one canonical relocation. The previously reported Legendre convergence statement remains unchanged;
this round reports no new suspected-false statement.

Checkpoint 1 passed the full 20,234-job build, all changed targets, exact
43-name compiled axiom audit, preservation audit and static checks on frozen
sources. The final six checked proofs and their support are saved. Checkpoint 2 passes
the full 20,238-job build, all changed targets and all 19 actual-source checks.
All 75 exact compiled axiom outputs, including eight new private helpers, use
only propext, Classical.choice and Quot.sound. The original 25 admissions are
closed without changing their assumptions.

The split power-tail proof exposed expensive kernel reduction of a casted zero
inside variable-order within derivatives. Normalizing that cast in the three
Euler–Maclaurin hypotheses and typing the limits reduces compilation to 5.9
seconds, without changing a statement or increasing its existing heartbeat cap.
The actual split-source proof also passes the strongest check.

The import survey and the complete 2,439-module graph report no missing modules,
file cycles, foundational violations or forbidden imports in the Basic closure.
The 41 two-way area pairs are unchanged. All files satisfy the 1,500-line limit,
all changed Lean files satisfy the 100-column limit, and all four preservation
regressions pass. The final Lean source hashes stayed fixed throughout validation.

The two legacy files LogConnectionTools and BernoulliEuler.Inequalities retain
unused-variable diagnostics in unchanged proofs under additional optional strict
lint flags; they pass the package and ordinary actual-source checks. Their changed
proofs are separately strict-checked in the canonical foundational home and exact
Bernoulli adapter. PrincipalConnections and SecondOrderRecurrence suppress only
inherited admission warnings during their additional strict checks. No suppression
was added to library sources. All completed proofs have standard-only compiled
axiom dependencies. No commits, dependency changes or toolchain changes were made.

## Continued parallel proof run, 2026-11-19

The continuation starts at committed baseline
`b6c17135fa6a4f6d7609313b4c3f6ea5218832ac`, with 1,766 direct admissions.
The saved proofs remove 19 original admissions, leaving 1,747. The detailed
inventory and validation record are in `ProofRun20261119Continuation.json`.

The two principal Gauss connection parameter limits are proved on their original
cut domains. Euler-integral parameter continuity in a strict convergence region
descends through the existing contiguous relations. Closed discreteness of the
complex integer lattice permits the nonresonant connection identities in punctured
parameter neighborhoods, including terminating parameters and reciprocal-Gamma
zeros. PrincipalConnections is admission-free. The existing contiguous-c and
upper-parameter-shift theorems move unchanged into Basic/Contiguous, where their
foundational proofs support Basic/ParameterContinuity. Both new foundational
leaves are registered in the area's Basic umbrella.

Four elementary-function admissions are removed. The inverse-hyperbolic Gauss
identity, its generalized-hypergeometric square and the square's natural-order
series follow from the arcsine primitive, Clausen identity and disc-series bridge.
The Lambert coefficient identity identifies its saddle-inverse coefficients with
the canonical Stirling coefficients; the real/complex inverse comparison retains
the exact factorial normalization. The Lambert Series file remains at 1,156 lines,
below the hard 1,500-line limit.

All five CircuitMonodromy admissions are proved: a global normalized lifted
basis, the integer circuit representation, the second-circuit recurrence, and
both nonresonant diagonal and resonant triangular normal forms. BallInitialValue
moves disc initial jets by analytic uniqueness. FrobeniusExistence constructs
normalized analytic scalar factors from the existing coefficient majorants and
resonant recursion. The resonant proof includes repeated roots and either sign
of the integral exponent gap. All original root-sum and nonvanishing assumptions
are preserved. CircuitMonodromy, BallInitialValue and FrobeniusExistence are
admission-free and remain below 1,000 lines.

Eight polynomial-summation admissions are removed. These comprise the Euler and
Boole one-cell formulas, antiperiodic Euler regularity, shifted infinite Boole
summation, finite and infinite local Euler–Maclaurin summation, and finite and
infinite first-omitted-term factors. PolynomialRemainders retains only its
alternating odd-harmonic remainder admission. Its shifted endpoint conventions,
one-sided derivative hypotheses and ordinary convergence assumptions are unchanged.

The new MonotoneDerivativeChain module proves derivative signs, absolute
integrability and zero-jet uniqueness on a ray. Its uniqueness theorem allows any
real normed target space without completeness. StrictRemainder provides finite
and infinite even-kernel identities for complete real normed target spaces.
For the strict scalar factors, only the zeroth chain member is assumed
nonnegative; even jets inherit its sign. The zero-jet case gives a valid factor
of one half, and comparing successive strictly signed remainders gives a factor
strictly between zero and one. The original redundant continuity premises remain
in the existing theorem heads; the new chain lemmas derive continuity from the
within-derivative hypotheses.

All new modules are registered. Existing public theorem heads, hypotheses,
DLMF tags and definition bodies are preserved, as are the two relocated
contiguous-theorem docstrings. No public declaration is renamed. The previously
reported Legendre one-sided convergence statement remains unchanged; this run
found no new suspected-false statement. No commits, dependency changes or
toolchain changes were made.

Final validation passes the ordinary full build (20,250 jobs), all 15 changed
Lean modules and the DLMF, DLMFMathlib and DLMF.Basic entry points. All 15
actual-source checks pass. The compiled axiom audit checks exactly 86 declarations,
including the two new private helpers, and finds only propext, Classical.choice
and Quot.sound. The preservation audit checks 29,131 original public declarations,
records 63 new public helpers and two unchanged canonical relocations, and reports
no issues. Source hashes remain fixed throughout the final validation.

The import survey and the complete 2,445-module graph find no missing modules,
file cycles, foundational violations or forbidden imports in the Basic closure.
All 41 two-way area pairs are unchanged. All files satisfy the 1,500-line limit,
all changed Lean sources satisfy the 100-column limit, and all four preservation
regressions pass. Integration corrections were confined to namespace/notation
visibility and a local binder collision; they changed no mathematical statement.

ArgumentContinuation and LambertW/Series retain optional tactic-unused diagnostics
in unchanged proofs. Both pass the package and ordinary actual-source checks;
the moved contiguous declarations and the complete Lambert theorem also pass
strict canonical module-mode checks. PolynomialRemainders passes the additional
strict source check with only its one retained admission warning suppressed on
the command line. No source-level warning suppression was introduced.

## Further parallel proof run

This pass starts from the previous proof inventory of 1,747 admissions. The prior
19 proof removals were already in the working tree. The preservation check compares
both passes with the committed baseline and counts this pass separately.

The hypergeometric proofs cover four finite summations and transformations
(Chu–Vandermonde, Pfaff–Saalschütz, Whipple and Sheppard), finite Gauss polynomial
reflection, three Wronskians and the quadratic Riemann operator identity. Limits
from regular parameters retain the original finite denominator assumptions.
The Wronskian at infinity is continued on the reciprocal slit disc, and the
operator identity follows from the second derivative chain rule.

The Confluent proofs cover the Kummer and `₀F₁` singularity
classifications, the shifted Frobenius solutions, the `₀F₁` Wronskian, the
logarithmic parabolic cylinder relation and joint analyticity of regularized
Kummer M.

The three pendulum results follow from the sine half-angle substitution, with
an almost everywhere change of integrand at the ordinary turning point. For
modulus one, Lipschitz continuity of cosine gives comparison with the reciprocal
distance to the first singular endpoint. Reflection handles negative amplitudes.

The alternating odd-harmonic error estimate closes the last admission in
PolynomialRemainders. Its two shifted Boole expansions have opposite signed residuals
at consecutive even orders. Comparing their limits bounds the error by the
first omitted Euler-number term. The signed integral proof pairs adjacent cells
using antiperiodicity and a decreasing weight. PolynomialRemainders is now
admission-free.

The positive quartic and finite biquadratic reductions use TauCeti's
algebraic first-kind integral. The quartic substitution is monotone on
`[-1, 1]` and extends to both endpoint values through almost everywhere
integrand equality. Positive linear scaling gives the biquadratic formula
through its ordinary turning point.

The alternating quadratic Bessel sum is proved on its original complex domain.
The proof represents finite alternating sums by complex-rate Gamma integrals,
uses a uniform bound from Gaussian variation, applies the half-shifted Poisson
formula, and evaluates the resulting integrals by the Schläfli formula.
Dominated convergence handles both passages to the limit.
The Gaussian estimates live in the registered AlternatingGaussianPoisson module.

The Tricomi numerator vanishes at all integer lower parameters on the logarithm
cover. Analytic divided differences remove the sine denominator zeros and give
the original parameter limit. The lifted Whittaker statement follows by analytic
composition. The cubic elliptic reduction uses a positive quadratic substitution
and the same algebraic first-kind integral as the quartic and biquadratic results.

This round closes 31 original admissions, leaving 1,716. The complete theorem
inventory and validation are in `ProofRun20261119Further.json`. The ordinary
`lake build` completed 20,256 jobs. The changed-module and entry-module builds
and actual-source checks passed. The compiled axiom audit covers 138
declarations across both working-tree rounds and finds only propext,
Classical.choice and Quot.sound. All 31 original theorem heads, tags and
docstrings agree with the baseline, and the preservation audit finds no
changed assumptions or definition bodies. No new suspected-false statement
was found.

The import survey and complete 2,446-module graph pass. All 41
two-way area pairs are unchanged. The file and line limits and all four
preservation regressions pass. The saved Lean source hashes agree with the
snapshot used for validation.

## Extended parallel proof round (2026-11-19)

This round replaces 62 original admissions, reducing the project total from
1,716 to 1,654. 18 completed declarations carry DLMF tags.
The theorem inventory and exact validation results are in `ProofRun20261119Extended.json`.

The Chapter 19 proofs cover Carlson addition and duplication, third-kind Legendre
addition and complementation, complete second-kind bounds, the Ramanujan perimeter
lower bound, and small-parameter bounds for the symmetric third kind. Chapter 17
now has the Jackson beta and Mellin integrals and the terminating and mixed-base
Heine transformations. The Gamma and orthogonal-polynomial proofs include the
Barnes–Selberg integral, Wilson and continuous dual Hahn orthogonality, and Kummer's
log-Gamma Fourier formula. The Heun proofs give the normalized classification,
the polynomial criterion and accessory determinant, and the two boundary
convergence results. The recurrence proofs supply the fundamental pair,
Pincherle's quotient criterion, and the distinct-modulus factorial asymptotics.
The toroidal proofs establish the metric, the coordinate Laplacian, and the
two radial equations.

The full build passed with 20,276 jobs. The cumulative compiled audit checked
475 declarations and found only `propext`, `Classical.choice`,
and `Quot.sound`. The preservation check found all original theorem heads,
definition bodies, and tags intact. The 62 resolved theorems retain their mathematical
docstrings. The changed-source checks, file and line
limits, and import checks passed across the 2,455-module
graph. The new two-way area pair is Gamma–Zeta, from the Kummer Fourier proof.

### Branch counterexample for the Heun continuation hypothesis

DLMF §31.4 is represented by the predicate `IsHeunEigenvalue01` in
`DLMF/Heun/Basic/Definitions.lean`. It permits any preconnected open set containing
$0$ and $1$, including a tube around a detour that winds around the third
singularity. The following example satisfies that predicate and disproves
`IsHeunEigenvalue01.analyticOn_ball` and `heunFunction01_eq_heunLocal` as currently stated.

Take $A=2$, $q=-5/18$, $\alpha=-1/3$, $\beta=2/3$, and
$\gamma=\delta=1/2$, so $\epsilon=1/3$. Put
$t(z)=(2-3z)/(2-z)$ and $w(z)=(1-z/2)^{1/3}s(t(z))$, where
$4s^3-3s=t$ and the inverse branch at $t=1$ takes the simple root $s=1$.
The germ is analytic at $0$ and $w(0)=1$. Implicit differentiation gives
$(t^2-1)s''+t s'-s/9=0$. The substitution and multiplication give the Heun
coefficients $1/(2z)+1/(2(z-1))+1/(3(z-2))$ and
$(5/18-2z/9)/(z(z-1)(z-2))$, so the normalized germ agrees with `heunLocal`.

The pole of $t$ at $2$ induces a three-cycle on the inverse cubic roots. To
see this, use $\rho^3=z-2$ and $s=h/\rho$, which give
$4h^3-3\rho^2h=4+3\rho^3$. The leading values $h(0)$ are the three cube roots
of unity. One direction of a detour around $2$ carries the branch to the simple
root $-1$ above $t=-1$. For example, take $b=1/4$, $d=3/4$, and an arc
that follows $[0,b]$, the polygon with successive vertices
$b+i, 3+i, 3-i, 5/4-i, 5/4+i/2, d+i/2, d$, and $[d,1]$.
Use the arc or its complex conjugate to get that direction. A sufficiently thin
open tube around the embedded arc avoids $2$. The continued cubic root and
cube-root factor are analytic there, including at both simple endpoints.
This supplies the open set and function for `IsHeunEigenvalue01`.

On $|z|<2$ the normalized cube-root factor is analytic and nonzero. A proposed
extension, divided by this factor, must satisfy the cubic on the whole disk by
analytic uniqueness. On the real segment it follows the root in $(1/2,1)$
and reaches $s=1/2$ at $z=1$. Differentiating the cubic at that point gives
$0=t'(1)=-4$. The analytic extension in the definition of `heunFunction01`
therefore does not exist. It has fallback value $0$ at the origin. The local series has
value $1$ there.

The counterexample was checked independently. The two declarations and their
tags were preserved. A revised hypothesis would need to specify the branch
reached from the Taylor disk near $1$.

## Parallel proof round (2026-11-20)

This round discharged 64 direct admissions across 12 areas, bringing the
count from 1,654 to 1,590. The four tagged results are the repeated Airy
integral (9.10.22), the quadratic and cubic hypergeometric transformations
(16.6.1–2), and the half-weight elliptic expansion (19.19.5).

`ProofRun20261120.json` lists the verified declarations. The ordinary
Lake build passed, and the compiled audit of 159 declarations found only
`propext`, `Classical.choice`, and `Quot.sound`. Statement, tag and import
checks passed. The survey recorded zero new two-way area pairs.

## Carlson principal-branch counterexamples

### Quartic reduction (DLMF 19.29.4)

In `SymmetricReduction.integral_inv_s`, take the endpoints $y=0$ and $x=1$ and
the coefficients $(a_j,b_j)=(j+1,1)$ for Lean indices $j=0,\ldots,4$. Compare with
the rotated coefficients $(i a_j,i b_j)$. For distinct indices among the four
factors the determinants are $j-k$ and $-(j-k)$, respectively. The four factor
segments lie on the strictly positive real or imaginary axis, respectively.
Thus both sets of coefficients satisfy `SymmetricReductionConditions`. The
indices $(0,1,2,3)$ give the required permutation.

Under the rotation each of the four principal square roots acquires the factor
$w=\sqrt{i}$. Since $w^4=-1$, the integral changes sign. The unrotated integral
is strictly positive because its integrand is continuous and strictly positive
on $[0,1]$. Each product in the numerator of $U_{\alpha\beta}$ also acquires
$w^4=-1$, so all three squared $U$ arguments are identical for the two sets of
coefficients. The stated right-hand side is therefore the same in both
instances. This contradicts the universally quantified equality.

### Bartky's quadratic transformation (DLMF 19.22.7)

In `symmetricEllipticRJ_zero_sq_bartky`, take $x=y=1+2i$ and $p=1$.
All three required real parts are positive. Write $Y=x^2=xy=((x+y)/2)^2=-3+4i$.
Then $v_+=-1+2i$, $v_-=2-2i$ and $v_+^2=-3-4i$. The principal square roots
of $Y$, $1$ and $v_+^2$ are $x$, $1$ and $-v_+$, respectively.

The repeated-node partial fraction formula
`symmetricEllipticRJ_self_right_eq_sub_symmetricEllipticRC`, specialized
to a first node of zero, gives

$$
R_J(0,Y,Y,q)=\frac{3}{q-Y}
  \left(\frac{\pi}{2\sqrt{Y}}-\frac{\pi}{2\sqrt{q}}\right).
$$

The arguments $q=1$ and $q=v_+^2$ are both distinct from $Y$ and lie in the slit
plane. Using $R_F(0,Y,Y)=\pi/(2\sqrt{Y})$ from `symmetricEllipticRF_zero_self`,
the left-hand side is $\pi(-3/20-9i/20)$ and the right-hand side is
$\pi(3/5+3i/10)$. Their real parts differ.

Lean checks the quartic contradiction and the Bartky inequality. Both
declarations retain their existing statements and DLMF tags pending
clarification of the branch hypotheses.

## 2026-11-21 code review implementation

The review is recorded in [CodeReview20261121.md](CodeReview20261121.md).
The half-line improper integral predicates now require integrability on each
finite truncation. The half-line principal value also requires integrability up
to each left truncation and a convergent right tail. Airy uses the common
predicate at left endpoint zero. The shared pole-subtraction proof serves Airy,
Scorer, and incomplete Gamma. The regression script proves rejection of the
nonintegrable endpoint pole for both convergence predicates.

The Heun eigenvalue predicate for `|a| > 1` requires continuation of the
normalized Taylor germ throughout its disk up to the next singularity.
`IsHeunEigenvalue01.analyticOn_ball` and `heunFunction01_eq_heunLocal` now
depend only on the standard Lean axioms. Six Carlson statements use
positive-real domains to agree with the principal roots. The finite
quartic formula is a corollary of the proved positive-factor result.
The two half-line reductions, two ratio reductions, and the Bartky
transformation retain their existing admissions.

The Legendre, Bessel, Volterra, and quadratic Riemann pullback statements
have companions with weaker hypotheses. The original signatures are
available as corollaries. The review also moved shared calculus to
`DLMFMathlib` and extracted common proof steps in the Jacobi, Mathieu,
Legendre–Stieltjes and Wigner files. The mixed Jacobi certificates now
reduce to two polynomial identities after grouping the signed shifts.

The Airy, symmetric elliptic, and theta splits retain their public umbrellas.
The negative-axis Pearcey theorem is re-exported through
`DLMF.CoalescingSaddles.Asymptotics`. Public renames are recorded in
[the rename map](reports/RenameMap20261101.tsv).

The source audit found 1,907 DLMF Lean modules and zero new admissions.
There are 178 files above the 1,000-line guideline. The longest has 1,384
lines, and every physical line under `DLMF/` is at most 100 characters.
The import survey found 42 two-way area pairs, unchanged from before the
implementation, with zero import cycles, missing imports or forbidden
foundational imports.

Validation passed with `lake build` (20,686 jobs) and strict Lean source
checks for the changed files. A module-mode check through `import DLMF`
confirmed both Pearcey asymptotics, the split Airy Laplace result, the
renamed Weierstrass sigma family, and the shared integral API. The pole
regression and the axiom checks for the repaired Heun and finite quartic
results, the stronger statements, and the shared calculus certificates
reported only `propext`, `Classical.choice`, and `Quot.sound`.

## 2026-11-21 parallel proof round

The proof round closed 49 existing admissions. Tagged statements and definition
bodies were preserved. The fractional power rule moved to
`Summability/FubiniFractional.lean` with its original name and tag, and
`Summability/Fractional.lean` still re-exports it. The two Fourier table proofs
have their own modules and remain available through the Fourier table import.
The negative-parameter Carlson companion moved to
`EllipticIntegrals/SymmetricConnection.lean` and retains its original namespace
and re-export through `SymmetricThirdKindAsymptotics`.

- Algebraic and analytic methods. Proved the hyperbolic-sine ratio Fourier
  transform (Table 1.14.1, row 7) and the logarithmic ratio Fourier sine
  transform (Table 1.14.3, row 14). The four fractional-integration proofs
  establish the absolute semigroup law, almost-everywhere semigroup law,
  left–right duality, and Abel inversion for locally integrable data.
- Asymptotics and combinatorics. Proved the cube-root Stieltjes expansion
  (2.6.7), the distributional power-kernel identities (2.6.38–39), and
  both complex Stirling exponential generating functions.
- Number theory and differential equations. Proved finiteness and the zero
  count for representations by `x² + 2y²`, Jacobi's four-square coefficient
  formula, and the classification of real Dirichlet characters of odd
  modulus by Jacobi symbols. Also proved integrability for the Jacobi
  second-kind weight and both spherical radial bases.
- Airy, Bessel and diffraction. Proved four specifications and enumeration
  results for complex zeros of Bi and Bi′ in §9.9(i), the negative-argument
  Ai kernel expansion, the normalized Bessel J canonical product, and the
  hyperbolic-umbilic integral and diffraction formulas (36.2.5 and 36.2.11).
- Confluent and parabolic-cylinder functions. Proved four positive-parameter
  cylinder error estimates and the fixed-argument U transition bound.
  Proved the right-half-plane regularized Kummer expansion, three Barnes
  contour estimates, and four Kummer and Tricomi parameter asymptotics.
- Elliptic integrals and theta. Proved the two quartic half-line reductions
  (19.29.6), the near-zero theta–RF identity (20.9.3), Bartky's transformation
  (19.22.7), the positive- and negative-parameter Carlson AGM formulas
  (19.22.12–15), the corresponding Legendre Π formulas (19.8.7, 19.8.9–10), and the
  two complete first-kind comparison inequalities (19.9.2–3).

Validation passed with `lake build` (20,778 jobs) and a module-mode axiom
audit through `import DLMF` for all 49 closures. Each uses only
`propext`, `Classical.choice`, and `Quot.sound`. Direct imports of the
original Fourier, fractional, and Carlson modules still expose the relocated
declarations. The import survey found 42 two-way area pairs as before, with
zero missing imports, file cycles, or foundational import violations.
All 2,488 Lean files pass the 1,500-line limit, and every source line under
`DLMF/` is at most 100 characters.

### Complex Carlson branch checks

Numerical quadrature of the defining principal-root integrals at 45-digit
working precision gives the following discrepancies under the stated
positive-real-part hypotheses. Take `x = 1 - 7i`, `y = 1 - 2i`, and
`z = 1 - 5i`. Use `s = 1` where applicable in 19.22.19–20 and
`p = 2 - 5i` in 19.22.20. For 19.22.4 take `p = 1 - 5i` and `s = -1`.

- 19.22.18, `symmetricEllipticRF_sq_landen`. The left side is approximately
  0.046248 + 0.208007i and the right side 0.558420 + 0.288497i.
- 19.22.19, `symmetricEllipticRD_sq_landen`. The left side is approximately
  −0.190295 + 0.086000i and the right side 1.141378 + 0.739853i.
- 19.22.20, `symmetricEllipticRJ_sq_landen`. The left side is approximately
  −0.176742 + 0.128142i and the right side 1.520287 + 0.872240i.
- 19.22.21, `symmetricEllipticRG_sq_landen`. The left side is approximately
  1.877799 − 9.872560i and the right side −13.710749 − 8.902012i.
- 19.22.4, `symmetricEllipticRJ_zero_sq`. The left side is approximately
  0.486311 − 0.249853i and the right side 1.211294 + 3.375061i.

These numerical checks concern the former Lean statements. The branch
correction below supersedes the five admissions.

The full Barnes
representation still needs contour displacement with a vanishing remainder.
The lower-parameter Tricomi asymptotic needs a shifted Gamma moment
concentration estimate. For the hyperbolic-umbilic sextic formula (36.2.8),
scratch checks verified the horizontal contour shift, transverse Gaussian
integration, and upper-half-plane branch. The sextic boundary estimates and
passage to the ray integral remain open.

## 2026-11-22 Carlson branch corrections

The five principal-branch admissions at 19.22.4 and 19.22.18–21 were
withdrawn from the public API. Each formula has a proved positive-real-input
form, including conjugate transformed pairs and either sign where applicable.
The Landen substitution `t = u(u + xy)/(u + a²)` proves 19.22.20 by partial
fractions. Setting the third node to zero gives 19.22.4, and using the third
node as the pole gives 19.22.19. The first- and third-kind proofs also admit
complex third roots and poles under the explicit hypotheses in
[`SymmetricLanden.lean`](DLMF/EllipticIntegrals/SymmetricLanden.lean).

[`SymmetricLandenContinuation.lean`](DLMF/EllipticIntegrals/SymmetricLandenContinuation.lean)
extends each formula along the affine deformation `w ↦ Re z + w Im z`
from `w = 0` to `w = I`.
The theorem hypotheses require a preconnected parameter set containing both
points on which the original roots have positive real parts and the radical
arguments and transformed squared nodes remain in the slit plane. For
19.22.4 and 19.22.20, the analogous conditions apply to the pole. Cases
beyond these sufficient conditions, including negative-pole principal
values for the transformations, remain open.

For the 19.22.18 example above, parameterize the straight deformation by
`w = t I`. At `t² = 77/108` with `t > 0`, the two radicals in the transformed
third root are `√6 t − (19/√6) I` and `√6 t`. The squared minus node is then
`−361/24`, on the cut. This explains how the endpoint can have admissible
squared nodes even though the deformation leaves the principal branch domain.

The radical definition `quadraticTransformationP` has the same body and is
tagged for 19.22.5 and 19.22.16. It and its sum and product identities
remain available from `SymmetricQuadratic`, along with the two older proved
forms of 19.22.18. The [acquisition ledger](DLMF19Acquisition.md) records each
replacement's scope.

The full build passed with 20,782 jobs. All 11 new results were audited
through `import DLMF.EllipticIntegrals` and use only `propext`,
`Classical.choice`, and `Quot.sound`. The original `SymmetricQuadratic`
import passed its compatibility check. The import survey recorded the same
42 two-way area pairs and no forbidden foundational imports, missing imports,
or file-import cycles. The file and source-line length checks passed.

## 2026-11-22 proof round

The convolution compatibility theorem for `K⁺` (2.6.37) uses compact
truncations before applying ordinary convolution associativity. The proof
replaces each representative by testing it against a smooth convolution
of the other representative with the original test function. The
half-line convolution results (2.6.35–37) now live together and are
re-exported by `FractionalIntegrals`.

The remainder bound (2.6.53) follows from a positive power majorant for the
repeated tails, Euler's second beta integral, and the beta integral for
the fractional kernel. The proof includes terms whose totalized Gamma
denominator vanishes.

The lower-parameter Tricomi asymptotic follows by translating the Laplace
density and comparing its growing power moments with Gamma moments. The
general moment comparison is in `DLMFMathlib`.

The hyperbolic-umbilic sextic formula (36.2.8) follows by shifting the two
cubic contours, integrating the transverse Gaussian, and applying the
principal quadratic substitution. The proof controls both vertical
connecting segments and establishes convergence on the two sextic rays.
The Gaussian reduction and sextic deformation are in separate modules,
re-exported by `OscillatoryRepresentations`.

The root build passed with 20,788 jobs. Lean's axiom audit through
`import DLMF` found only `propext`, `Classical.choice`, and
`Quot.sound` for all four proofs and the moment comparison lemma.
Both original module imports passed their compatibility checks.
The import survey found 42 two-way area pairs, zero added pairs, and zero
foundational import violations, missing imports, or cycles. All 2,493 Lean
files pass the 1,500-line limit. Each changed Lean file passes the
100-character line limit.

The neighboring admissions in the fractional-integral module are the
two general expansions, the worked example identity, and the two Mellin
continuation and convolution identities. In the oscillatory-representation
module, the elliptic umbilic's real integral, diffraction, sextic and Airy
representations and both umbilic axis evaluations remain admitted.

## 2026-11-22 continued proof effort

- The Liouville normal form (1.13.29–31) uses the local derivative of the
  inverse coordinate map and differentiates the transformed flux identity.
  The Hardy–Littlewood theorem (1.15.56–57) uses exponential sampling and
  one-sided polynomial approximations to a cutoff indicator.
- The Mellin transform of the Bessel square (2.5.10) specializes the
  Weber–Schafheitlin product integral to equal orders. The printed form
  also loses its dependency on an admission.
- Lower-parameter hypergeometric confluence (16.8.11) uses a geometric
  majorant on the prescribed angle-dependent domain. Both confluence
  theorems are in `Confluence` and available from `DifferentialEquations`.
  Kummer's formula at −1 covers the regularized value at exceptional
  parameters and the ordinary natural-order sum for `Re b < 1`. The finite
  beta transform integrates monomial moments and polynomial coefficients
  termwise. Its two original regularity assumptions, `hed` and `hreg`,
  are redundant under the per-term endpoint condition and totalization.
- The modified Mathieu integral (28.28(i)) converges absolutely on the
  positive real axis. The proof derives real-axis decay from the Bessel
  series and then transfers it to arbitrary solutions using the Wronskian.
- The periodic and antiperiodic Hill eigenvalue specifications (28.29.16–17)
  use the integrated Wronskian to prove reality of the eigenvalues and
  enumerate the discrete discriminant roots with their multiplicities.
  The fundamental and Floquet solutions now have a separate module,
  re-exported by `Floquet`. Interlacing and eigenvalue asymptotics remain
  admitted.
- The rational Painlevé III form (32.8.15) follows from the polynomial
  identity obtained by clearing denominators. If the numerator and
  denominator have unequal degrees, the fourth-power difference produces
  a unique term of highest degree.
- The Wigner `6j` coordinate proofs establish the alpha and beta label
  identities, integrality and admissibility of the array, and invariance
  under all 144 permutations. The Set I and II `4F3` evaluations remain
  admitted.

Lean refutes the exact remainder-degree assertions in
`painleveIV_rational_form` (32.8.19–21) and `painleveV_rational_form`
(32.8.27). For Painlevé IV, the solution `−2z − 8z/(4z⁴ − 1)` has
parameters `(α, β) = (0, −18)` and remainder beginning at order `z⁻³`.
For Painlevé V, `−1 + 8/(z² + 3)` has parameters
`(α, β, γ, δ) = (9/32, −25/32, 0, −1/2)` and remainder beginning at
order `z⁻²`. Equality on a nonempty open set forces a polynomial identity
after clearing denominators. Degree comparison then fixes the polynomial
part and shows that the exact one-degree gap is impossible in each case.
The round left both tagged statements admitted. The corrected forms are
proved in the follow-up below.

This effort closed 18 direct admissions, eight of them DLMF-tagged.
There are 1,512 direct admissions left under `DLMF/` and `DLMFMathlib/`,
including 714 tagged declarations. The full build passed with 20,800 jobs.
Lean's axiom audit through `import DLMF` found only `propext`,
`Classical.choice`, and `Quot.sound` for the completed proofs and audited
supporting results. The two counterexamples also passed the axiom audit.
The import survey found the same 42 two-way area pairs and no forbidden
foundational imports, missing modules, or cycles. All 2,495 Lean files
meet the file length limit, and the 14 edited Lean files meet the source
line length limit.

## Painlevé IV and V rational-form corrections

The corrected rational forms use `P = 0 ∨ P.natDegree < Q.natDegree`
for the remainder `P/Q`. They retain the original DLMF tags, coprimality,
and the requirement that `Q` be nonzero on the solution domain.

Clearing denominators gives polynomial identities. For Painlevé IV the
degrees of the factors `p + 2Xq` and `3p + 2Xq` give the three possible
slopes and exclude a constant term in the polynomial part. For Painlevé V,
growth faster than linear makes the terms with coefficients `α` and `δ`
successively impossible. Polynomial division then gives the affine part
and the strictly proper remainder. The parameter classifications remain
admitted.

The rational forms for Painlevé III–V share the quotient derivative and
coprime reduction in [`RationalForms.lean`](DLMF/Painleve/RationalForms.lean).
The original `DLMF.Painleve.RationalDLMF` import re-exports them.
