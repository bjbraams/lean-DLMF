# Credits and related upstream work

The project formalizes material from Andrews, Askey and Roy, *Special Functions*
(1999), and the NIST Digital Library of Mathematical Functions, using Mathlib.
Existing module copyright and authorship notices remain authoritative.

## Special function identities and integrals

The zero distribution of the Riemann zeta function uses Mathlib's
`riemannZeta_eq_zero_iff_of_re_nonpos` and `riemannZeta_one_sub`. The zero-modulus
evaluation of Legendre's D uses Mathlib's `integral_sin_sq`, and the elliptic
integral bridges use `Complex.ofReal_cpow`.

The hypergeometric elementary values, Legendre generating function and Darboux
expansion use `TauCeti.mul_cpow_of_re_pos` for the principal powers of factors in
the right half-plane. The Fourier–Bessel subordination proof uses
`TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi`. The Sokhotski–Plemelj argument
uses TauCeti's `MeasureTheory.integral_eq_zero_of_odd` for the symmetric integral.

## Further proof work (2026-12-09)

The residue sum for doubly periodic functions adapts TauCeti's
`PeriodPair.integral_parallelogramPolygon_eq_finsum_residue` at revision
`578ec6f4ee08` to the project's pinned contour and residue APIs. The proof uses
the sum of the four edge winding numbers and cancels integrals on opposite edges.

The cubic saddle coordinates adapt TauCeti's `AnalyticAt.exists_cubic_normal_form`
and its closed disk algebra at revision `578ec6f4ee08`. The joint implicit function
turns the forward normal form into the inverse coordinate used by the DLMF library.

Euler's translated inverse-power series uses the common exterior of the two convergence
disks and radial Abel limits. When the disks touch externally, a removable singularity
argument identifies the two boundary values.

The radial spheroidal integral (DLMF 30.11.12) uses TauCeti's
`analyticAt_integral_smul` to continue the spherical Bessel Poisson integral.
The evaluation then uses the Jacobi Rodrigues formula and the Ferrers expansion at the endpoint.
The radial asymptotic estimates (DLMF 30.11.6) use the terminating Laurent polynomials
for the spherical Hankel functions and bounds on the spheroidal expansion coefficients.
The first-kind radial connection (DLMF 30.11.8) uses TauCeti's
`hasFDerivAt_integral_smul_of_analyticAt` and `Real.Gamma_nat_add_half_eq_factorial`
to normalize the finite Fourier transform of the angular factor.

The positive-axis swallowtail asymptotic (DLMF 36.11.4) uses a contour shift through
the two saddles and the Gaussian integral. The Andrews–Gordon identity applies the
finite and limiting Bailey transformations and Jacobi's triple product, as in
Andrews, Askey and Roy, §12.4.
The Stieltjes transform expansion (DLMF 2.6.27) applies Mellin regularization to
the inverted integration variable and telescopes a finite sequence of Stieltjes kernels.

The generalized hypergeometric finite-zero criteria use Newton interpolation to
factor the exponential generating function of polynomial values and use the
Kummer zero asymptotics of DLMF 13.9.9 for the converse.
The incompleteness of the Coulomb bound states (DLMF §33.14(iv)) uses the local
bound on the normalized states and a Hilbert basis expansion.
The strict Turán criterion uses Mathlib's maximum modulus principle and termwise
differentiation of the integrated power series.
The Laurent-polynomial Dyson identity uses Good's recursion. The positive-exponent
step evaluates the Lagrange basis in the fraction field, and the zero-exponent step
extracts the constant term in the omitted variable.

The spheroidal radial equation and Wronskian (DLMF 30.11.3 and 30.11.7) follow
from normal convergence of the spherical expansion and the leading Hankel amplitudes.
The irregular-infinity existence theorem (DLMF §30.2(i)) uses a Liouville–Green
normalization with an integrable perturbation along the real ray.
The parabolic-cylinder Airy coefficient limits and derivative relation (DLMF 12.10.42,
12.10.44, and 12.10.46) use analytic expansions at the turning point.

The distributional Stieltjes and Mellin expansions (DLMF 2.6.17, 2.6.20, 2.6.28, 2.6.41,
2.6.42, and 2.6.62) use finite kernel subtraction and estimates on the regularized tails.
The swallowtail Stokes curves in DLMF 36.5.6–10 use the algebraic relations for saddle
pairs with equal phase. On the slice `z = 0` (DLMF 36.5.3–4), a vertical
barrier and Descartes’ sign rule identify the saddle pair.

The Anger expansions (DLMF 11.11.8 and 11.11.10) use contour shifts, Gaussian
moments, and Laplace estimates for the endpoints. The hypergeometric basis at
infinity (DLMF 16.8.7) follows by inversion and comparison of the Frobenius
exponents. Favard's theorem constructs the orthogonality measure from finite
Jacobi matrices and passes their moments to a weak limit.

The strict first-kind logarithmic inequalities (DLMF 19.9.15) follow from the
pointwise error of the comparison kernel in Carlson and Gustafson,
*Asymptotic Approximations for Symmetric Elliptic Integrals* (1994), (26).

The two factorial-normalized recurrence growth estimates in Temme, Theorem 13.1,
use a weighted norm in triangular characteristic coordinates. The argument also covers
a repeated characteristic root. Kristensson's power asymptotic uses an explicit corrected
power as a model solution. Summable relative increments give a nonzero limiting ratio.

The real Bessel Debye expansion (DLMF 10.19.3) bounds the flux in a common transformed
differential equation. The elliptic umbilic Stokes curves (DLMF 36.5.11–14) use a
continuous square root along a polynomial path. The Scorer coefficient limits at
coalescence use the jointly analytic cubic coordinates.

The zonal polynomial mean-value integral (DLMF 35.4.7) uses the Cholesky factor of
the Gram matrix and the multiplicativity of leading minors under triangular congruence.
The beta integral (DLMF 35.4.9) uses the same factorization and the weighted matrix
beta integral. The two symmetric matrix products have the same characteristic polynomial.

The hyperbolic umbilic Stokes curves (DLMF 36.5.15–21) follow from eliminating
the critical points and choosing the appropriate square roots along the parameter curves.
The uniform modified Bessel expansion for `I` (DLMF 10.41.3) uses a flux estimate
along the progressive path in the lifted Debye equation.
The derivative expansion (DLMF 10.41.5) uses the same estimate and the recurrence
for the derivative polynomials. The expansions for `K` and its derivative (DLMF 10.41.4
and 10.41.6) match the fixed-order asymptotics at infinity along reversed progressive paths.

The generalized hypergeometric contiguous relation (DLMF §16.3(ii)) uses a reduced-order
inhomogeneous Euler equation for all the contiguous series, including terminating series.
The fractional Riemann–Liouville expansions (DLMF §2.6(v)) transfer the Stieltjes identities
by weak convolution with the fractional kernel.

Ramanujan's congruence modulo 11 (DLMF §27.14(v)) uses the fourth derivative of a theta
addition identity to obtain a double series for the tenth power of Euler's product. The proof
follows Liu, *Addition formulas for Jacobi theta functions, Dedekind's eta function, and
Ramanujan's congruences*, Corollary 1.4 and §§7–8.

The Barnes contours (DLMF §16.5) use finite smooth indentations and a winding-number homotopy
to a clockwise rectangle. The odd modified Mathieu integrals (DLMF 28.28.12–13) use the outgoing
Hankel matching and integration by parts in the weighted odd moment.

The log-Gamma continued fraction (DLMF 5.10.1) uses the even Binet density and its Bernoulli
moments. The orthogonal-polynomial representation identifies the convergents, and weighted
polynomial density gives their convergence at the imaginary spectral parameter.

## General analysis proofs (2026-12-09)

Moment completeness applies TauCeti's `ae_eq_zero_of_forall_moment_eq_zero` to the real and
imaginary parts of the product with the weight. Its integrability estimate uses
`TauCeti.integrable_exp_neg_mul_abs`.

The inverse in Olver's nested exterior sectors uses relative disks about the target point.
TauCeti's Cauchy derivative estimate gives a contraction on each disk, and uniqueness
identifies the resulting function with Mathlib's analytic local inverse.

The straight-line power variation uses TauCeti's rescaled beta integral
`integral_one_add_sq_div_rpow` and the project's interval variation formula.
The progressive variation infimum uses that straight-line bound and Mathlib's smooth transition
functions to join the outward radial leg to the vertical leg.
The steepest-descent contour deformation uses TauCeti's homotopy form of Cauchy's theorem
for each finite rectangle before taking the limit.

Boundary Laplace inversion uses TauCeti's Dini inversion and sinc-kernel formula after
symmetrizing the weighted zero extension. Bounded-variation Poisson summation uses the
project's sampling and cosine-kernel convergence theorems. The shifted and twisted form
uses the unit-spacing result after rescaling and modulation.

Analytic parameter dependence for ODE continuation uses the local parameter-dependent
Dyson propagator built on TauCeti, together with TauCeti's uniqueness of continuation
along paths. The finite-reference Liouville–Green estimate uses the project's progressive
Green kernels and its path variation formula.

## Parallel proof round (2026-12-06)

The Darboux contour and limit formulas (DLMF 2.10.20 and 2.10.23) use TauCeti's simple-pole
factorization, residue of a quotient, and holomorphic primitives on star-convex sets. The limit
uses the library's formalizations of Kristensson's sine and shifted-Gamma bounds.

The proof of the Gaussian quadrature error uses TauCeti's polynomial Hermite interpolation and
finite-set Rolle theorem. The dual Laguerre coefficients use the library's Laguerre fractional
integrals and Kummer differentiation formula. The Lambert W integral representations (DLMF
4.13.15 and 4.13.16) use the library's reciprocal-Gamma integral on Binet's path, with Mathlib's
logarithmic Taylor series, identity theorem, and differentiation under the integral.
The logarithmic Lambert W expansions (DLMF 4.13.10 and 4.13.11) use the library's
Lagrange–Bürmann theorem and the first-kind Stirling series. The principal-branch convergence
proof uses Mathlib's local inverse theorem and compactness on the complex parameter disk.

The Fourier endpoint and stationary-phase arguments use the library's Watson lemma,
Mathlib's integration by parts and the Fourier integral of the exponential. The Jacobi
weighted bound follows Szegő, *Orthogonal Polynomials*, §7.2, and uses the library's Jacobi
orthogonality. The modified Mathieu asymptotic formulas (DLMF 28.20.9–12) combine the
radial Fourier cross-series with the library's Bessel Hankel remainder estimates.

Cauchy's theorem for a Jordan contour uses TauCeti's Carathéodory boundary theorem and
Mathlib's Poisson formula to compare the conformal radial contours with the boundary. The
residue theorem uses TauCeti's Laurent expansion and uniform convergence of the negative
part, including at isolated essential singularities. The Markov–Stieltjes inequalities use
TauCeti's Hermite interpolation and the degree-counting argument in Andrews, Askey and Roy,
Chapter 5.

The Hilbert-transform formulas and principal-value convergence use TauCeti's Fourier
multipliers and weak type bound for the Riesz transform. The proof of almost-everywhere
convergence uses maximal estimates, the Lebesgue differentiation theorem, and Borel–Cantelli.
The sharp Hilbert bound follows Grafakos, *Best Bounds for the Hilbert Transform on
Lᵖ(R)*, using the subharmonic comparison principle in TauCeti and Mathlib's Jensen
inequality. The Cauchy-integral boundary limit uses the same conjugate Poisson convergence.
The proof of Great Picard's theorem uses Robinson's metric and the Ahlfors–Schwarz lemma,
as presented in Barry Simon, *Advanced Complex Analysis*, §12.4.

The Airy perturbation estimates use the Airy Green function, variation of constants, and
error-control integrals of the type developed by Olver. The uniform conical and associated
Legendre expansions use Laplace representations and positive-kernel estimates for Bessel
functions. The Mathieu zero and eigenvalue asymptotics use the rescaled Hermite oscillator,
Sturm comparison, and finite Hermite expansions that control the residual.
The Sips expansion uses the same oscillator approximation along with Hermite
orthogonality and the angular normalization integrals. The Legendre endpoint-basis proof
uses the local Euler primitive and power and logarithmic cases in Olver,
*Asymptotics and Special Functions*, Chapter 5, Theorem 12.1.
The Verblunsky measure uses the finite Bernstein–Szegő approximants described in
Askey–Bateman, Volume 1, §§9.2.1–9.2.2, and TauCeti's uniqueness of the Fourier transform
of a finite measure.

The central binomial series for ζ(4) uses the linear coefficients of the
Leshchiner and Bailey–Borwein–Bradley summation pairs presented by Hessami
Pilehrood and Hessami Pilehrood, *Generating Function Identities for ζ(2n+2),
ζ(2n+3) via the WZ Method*, §§3–4. The cosine and sine transforms of the
modified Mathieu function use its Laplace integral and boundary limits controlled
by the exponential decay of the radial solution.

The Airy delta kernel uses the oscillatory representation of `Ai` and Mathlib's
Schwartz-space Fourier inversion. The endpoint complex Green equation uses
finite-reference solutions and dominated convergence of the error-control integrals.
The spherical Bessel delta kernel uses the recurrences of adjacent orders and the
Riemann–Lebesgue lemma. The Nassrallah–Rahman integral uses the Askey–Wilson
integral and the two-parameter shift equation in Dolan and Osborn, §5,
equations (5.16)–(5.18).

## Parallel proof round (2026-11-13)

The proofs use Mathlib, the pinned TauCeti library and the path dependency lean-codes.
Module documentation credits the specific upstream APIs; no dependency is mirrored here.

The distribution jump support uses Mathlib's compact-support integration by parts and
regular distributions, and TauCeti's `TestFunction.lineDerivOp_one_apply_eq_deriv`.
The principal-value Fourier support uses TauCeti's two-sided exponential integrals and
exponential-product identity, Mathlib's half-line complex exponential integrals and
continuous divided slopes, and the project's Fourier pairing and cutoff APIs.
Poisson summation uses Mathlib's periodization and Fourier coefficient estimates after
proving integrability of the first derivative from the original second-derivative
hypothesis. The bounded-variation Poisson formula uses new summable cell-variation bounds,
normal periodization and endpoint Fourier-kernel convergence. Its even-extension step uses
`MeasureTheory.integral_eq_integral_Ioi_add_neg` from the project and TauCeti's
`MeasureTheory.integrable_comp_abs`. Faà di Bruno uses Mathlib Taylor jets and polynomial composition coefficients.
These are new proofs using upstream APIs.

The Jordan and winding proofs use TauCeti's rectifiable Jordan-curve and absolutely
continuous winding-number theorems. The weighted argument principle uses TauCeti's
null-homologous residue theorem and logarithmic-derivative principal parts. The continuous
phase proof combines Mathlib's exponential covering and unique lifting with TauCeti's
absolutely continuous endpoint-ratio identity. The Fourier-kernel, L¹ integrated-series
and Lebesgue-constant proofs use the project's proved Dirichlet–Jordan theorem and
Mathlib's absolutely continuous integration by parts, periodicity and compactness APIs.
The finite cosine kernel is extracted from the project's existing proof unchanged.

Riemann-theta uniqueness uses Mathlib's unit-torus integration, Haar invariance, Fourier
completeness and analytic identity theorem. TauCeti supplies the unit-torus descent and
compact-parameter analytic integration APIs. The new generic periodic-mean results include
the empty coordinate type and general normed targets.

The symmetric Legendre and RC addition proofs use the project's proved elliptic relation
and lean-codes Carlson functions, including `Carlson.analyticAt_carlsonR_comp`,
`Carlson.TwoVariable.arcsin_eq_mul_carlsonRC`,
`Carlson.TwoVariable.arccos_eq_mul_carlsonRC`, and
`Carlson.TwoVariable.carlsonRC_mul_of_pos`, with TauCeti's slit-plane complex-power APIs.
The elliptic Mellin calculations use the directly imported lean-codes Dirichlet and
Carlson beta integrals. The spherical formulas use lean-codes Dirichlet aggregation and
Mathlib change of variables. The E nome series uses the project's theta bridges and new
foundational theta derivatives. The nome asymptotics use proved theta series, sparse-series
remainder bounds and the project's modulus identities. The full complex logarithmic K/E expansions reuse the project's
resonant hypergeometric connection formula, digamma values and analytic continuation; the
RG expansion follows through the proved E representation and homogeneity. The third-kind
logarithmic asymptotics use the project's regularized RJ endpoint estimate, including its
principal-value branch.
No Carlson or Dirichlet proof body
is copied into DLMF.

The Appell proofs use normal convergence, coefficient rearrangement and analytic
continuation. The unit-argument 3F2 analyticity proof uses TauCeti's several-variable
Osgood theorem. The Thomae beta step directly imports lean-codes
`Carlson.TwoVariable.betaIntegral_mul_threeFTwo`. Whipple then uses the project's proved
Dixon formula and Thomae transformation, Mathlib's Gamma duplication, reciprocal-Gamma
analyticity and countable-complement connectedness. Watson follows from Thomae and
Whipple with the same Gamma and identity-principle APIs. The continued-fraction proof uses
the project's proved Gauss continued fraction and hypergeometric representations. The
bilateral 4ψ4 proof uses the project's proved 6ψ6 theorem and new parameter continuity,
including terminating upper parameters. The even bilateral 2ψ2 sum uses the project's
first 2ψ2 transformation and Ramanujan 1ψ1 sum, even/odd integer reindexing, and analytic
continuation of denominator-cleared sums. These proofs copy no external proof bodies.

The Euler congruence proof uses Mathlib's Euler polynomials, integer congruences and Euler's
totient theorem. Polynomial discrete integration and extrapolation use Mathlib's Bernoulli
polynomials and finite-difference APIs. The Hankel determinant proofs use Mathlib linear
algebra with new mixed-moment determinant identities and the project's orthogonal
polynomials. The Hilbert determinant calculation imports lean-codes'
`Polynomial.integral_shiftedLegendre_sq` and shifted-Jacobi orthogonality; the Euler
calculation uses the project's secant moments and Meixner–Pollaczek orthogonality, with
TauCeti's `MeasureTheory.integrable_comp_abs` for the whole-line extension.
The Bernoulli congruences use Mathlib's von Staudt–Clausen theorem, p-adic norms, power
sums, factorial multiplicity bounds and finite-field identities, with new denominator and
regularization estimates. The Bernoulli–Stirling congruences modulo prime squares and
cubes use Mathlib's formal-power-series differentiation, Stirling generating functions,
Newton identities and Faulhaber estimates. No external proof bodies are copied or adapted. They retain the
original prime-power, zero-index and negative-integer cases.


## Proofs with updated dependencies (2026-11-12–13)

The approved parallelogram-area proof uses Mathlib's norm determinant and Gram matrix
identities with TauCeti's Euclidean Hausdorff linear-image formula. The approved quartic
cosine-transform proof uses partial fractions and the project's proved quadratic cosine
transform; its complex sector keeps both quadratic parameters in the right half-plane.

The lattice-path proofs use Mathlib's Dyck-word and binary-tree equivalence and TauCeti's
ballot and noncrossing-partition enumerators. The Narayana polynomial recurrence adapts
a proof from `TauCeti.Combinatorics.NoncrossingPartition.Narayana`; its copyright notice
is retained in `DLMF/Combinatorics/LatticePaths/Narayana.lean`. The multiset inversion and
major-index proofs use finite-word recurrences and the project's q-factorial identities,
with continuity extending the formulas to every complex parameter.

The second-order calculus support adapts Yury G. Kudryashov's Mathlib mean-value proof
`sub_isBigO_norm_rpow_add_one_of_fderiv` and TauCeti's
`isBigO_sub_taylor_two_of_hasFDerivAt`. Their copyright and authorship notices are retained
in `DLMFMathlib/Analysis/Calculus/SecondDerivativeTest.lean`. The multivariable Taylor
proof uses Mathlib's integral remainder, while the Hessian tests and coordinate
Laplacians use the Fréchet derivative and symmetry APIs. The polar identity is generalized
to any pair of vectors and supplies the harmonic-function formula.

The theta Gauss reciprocity proof combines Mathlib's theta functional equation with
TauCeti's integer-sum splitting, theta bounds and complex-power rules. Its residue-class
argument adapts `TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum`, retaining the
contributor notice in `DLMF/Theta/GaussReciprocity.lean`. Jacobi identities
reuse the project's addition formulas, entire theta numerators, epsilon quasiperiods
and Weierstrass bridges. The four theta logarithmic series use convergent lattice
logarithms, the sigma product and Landen duplication. The Pearcey asymptotic uses its
proved Bessel evaluation and
the project's Bessel asymptotics.

The Airy Bi and Scorer Hi/Gi formulas use the project's Airy connections, Bessel Mellin
transform, Gamma multiplication and Mellin–Parseval theorem. The new generic support
proves asymmetric principal-value cutoffs, quadratic Cauchy boundary limits and Mellin
transforms of quadratic kernels. TauCeti's Gamma norm and vertical integrability estimates
supply vertical integrability of the Bessel K Mellin transform. Existing branch choices,
normalizations and principal-value conventions are preserved.

The Stirling asymptotics use finite combinatorial recurrences, collision bounds, harmonic
sum estimates and elementary exponential estimates. Descartes parity uses Mathlib's
coefficient sign-variation API, polynomial factorization and real polynomial growth.

The self-adjoint spectral proof uses TauCeti's shift lower bounds and surjectivity API.
Its density argument in `DLMFMathlib/Analysis/InnerProductSpace/LinearPMap/Spectrum.lean`
adapts TauCeti's `IsSelfAdjoint.denseRange_smul_sub_of_norm_le`; the contributor notice
is retained. Surface reparametrization uses Mathlib's Jacobian substitution, and Stokes
uses Mathlib exterior-derivative naturality and TauCeti's Green theorem for absolutely
continuous boundaries. Fourier table proofs use the project's Gamma/Fresnel limits and
hyperbolic-secant integral, together with TauCeti's power-weighted sine integral. The
quadratic-phase argument completes the square and retains ordinary improper limits.

The Euler-number series uses Mathlib's Poisson summation and scalar power-series uniqueness,
the project's hyperbolic-secant integral, and TauCeti's
`Summable.hasSum_lambert` from `TauCeti.Analysis.SpecificLimits.Normed`. The cosine basis
uses `TauCeti.chebyshevCosineHilbertBasis` with the endpoint measure bridge. The sine
basis uses TauCeti's normalized sine orthogonality and L¹ sine completeness, applied to
real and imaginary parts. The complex exponential basis uses
`TauCeti.fourierCoeffOn_fourier` and
`MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero`, with Mathlib's
Fourier coefficient normalization.

The Hill determinant theorem uses TauCeti's finite-compression coefficient and Hadamard
APIs. Its finite principal-minor identity adapts TauCeti's reversed characteristic-polynomial
evaluation scaffold; the notice is retained in
`DLMFMathlib/Analysis/Matrix/InfiniteDeterminant.lean`. The archimedean summability bound
and convergence along finite truncations are proved from the matrix-entry norm sum.

The logarithmic Mellin kernel uses TauCeti's `integrable_exp_neg_mul_abs` and
`integral_exp_neg_mul_abs` from `TauCeti.MeasureTheory.Integral.Exp.Decay`, and
`hasSum_cotTerm_two_mul` from
`TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries`. The sine-over-variable
transform uses the project's entire cosine-integral primitive and its asymptotic limit.
The logarithmic cosine transforms use radial quadratic-resolvent integration and
Mathlib's absolute Fubini theorem, with separate principal logarithms for complex parameters.
The Abel arctangent transform uses integration by parts and dominated convergence for
bounded antiderivatives with integrable derivative, retaining the Abel limit in its
original statement.

The Hilbert cutoff identity uses Mathlib's Young inequality, `Lᵖ` norm-power integrability,
and translation/reflection invariance of Lebesgue integration. Its tail-integrability and
symmetric-cutoff support is stated over an arbitrary `RCLike` scalar field.

Distributional sequence convergence uses Mathlib's Banach–Steinhaus and Ascoli APIs.
The test-function barrelledness proof combines TauCeti's
`ContDiffMapSupportedIn.instBaireSpace` and its complete Fréchet fixed-support spaces
with Mathlib's native final locally convex test-function topology. The reusable convergence
criterion is stated for barrelled domains and polynormable targets over a nontrivially
normed field. No upstream proof body is copied in these two developments.

Stieltjes integration by parts restricts the measure to a finite horizon and uses
TauCeti's `VectorMeasure.integral_deriv_smul_apply_Iic_eq_neg_integral`, with Mathlib's
`VectorMeasure.integral_toSignedMeasure` bridge. The argument retains jump atoms and
uses no bound at infinity. The distribution pairing and density corollaries use Mathlib's
regular-distribution and with-density integral APIs. Contributor notices are retained in
`DLMFMathlib/Analysis/Distribution/Stieltjes.lean`.

## Chapters 20–36 proofs (2026-11-12)

The Jacobi four-point identities reuse the project's proved addition formulas and
entire theta numerators, together with Mathlib's analytic identity theorem. The
Wigner product and triple-integral formulas use the project's Gegenbauer linearization,
zero-projection factorial formula and Legendre orthogonality, with Mathlib's Jacobian
change of variables.

Matrix Laplace inversion uses Mathlib's vector-valued Fourier inversion and Haar-measure
scaling. TauCeti supplies the Euclidean structure, trace pairing and volume comparison for
symmetric matrices. The radian-frequency inversion and complex matrix-trace adapters
are general results in `DLMFMathlib`; the cone extension and damping argument are local.

The Mathieu orthogonality and differential-equation proofs use the project's canonical
finite cosine/sine polynomial choices, including their zero fallback. Mathlib supplies
trigonometric differentiation, periodic interval integrals and odd-function integration.
The Bernoulli bound uses the project's proved sine Fourier series and positivity, together
with Mathlib's zeta-value, trigonometric and summable-tail APIs.

The Pearcey evaluation uses the project's parabolic-cylinder Laplace integral, canonical
Kummer normalization, Kummer transformation and Bessel–Kummer bridge. Mathlib supplies
half-line substitutions, Gamma identities and complex-power rules. All completed proofs
and their transitive dependencies use standard axioms only. No external proof body was
copied.

## Further Chapters 13–15 proofs (2026-11-11)

The Kummer transition proofs use the project's Tricomi Laplace integral, analytic saddle
inverse, contiguous recurrence and reciprocal-Gamma identities. Its Gaussian support uses
Mathlib's Taylor and real-axis power APIs, the project's Watson-sector Gamma integral,
and the existing asymptotic-expansion API. The reflected Euler saddle and Gamma-ratio normalization also use the project's proved
Kummer Euler integral, Stirling estimates and contiguous M recurrence. The complete
estimates and parameter descents are local proofs.

Dougall's series uses the project's Ferrers fractional integral, proved Legendre series,
Temme bounds and secant partial fractions, with Mathlib's dominated series integration.
The exterior Q addition theorem uses the project's Ferrers addition coefficients,
Q boundary connection and Fourier reconstruction. Its continuation uses Mathlib's
analytic identity theorem and continuity of interval integrals. The finite-dimensional
parameter integral adapter extends the project's existing holomorphic-integral API.

The Legendre uniform approximation uses the project's modified-Bessel asymptotics,
I–K Wronskian, positive-axis integral representations and quantitative Liouville–Green
comparison theorem. The transformed equation and recessive normalization use the proved
Legendre equation and regularized Gauss continuation. Mathlib supplies calculus,
improper-integral estimates and the exponential remainder bound. No external proof body
was copied.

## Chapters 13–15 proofs and support (2026-11-11)

The Kummer joint-parameter expansion uses the project's Pochhammer series and Binet
integral, with Mathlib's exponential remainder and summability APIs. The Ferrers Barnes
integral uses the project's quadratic transformation and boundary Gauss series, Mathlib's
Beta identities and dominated termwise integration. The triple integral uses the project's
Legendre recurrences, mixed P–Q pairing and polynomial orthogonality, together with
Mathlib's parity and change-of-variables results.

The conical Stieltjes formula uses the project's Pfaff transformation, Gauss summation,
Gamma reflection and holomorphic Stieltjes-transform API, together with Mathlib's analytic
uniqueness and integration results. The retained Bessel comparison support uses the
project's K integral, I–K Wronskian and Liouville–Green comparison theorem. The endpoint
Legendre coefficient sum uses the project's proved secant partial fractions. General
ODE uniqueness and hyperbolic-integral support use Mathlib's calculus and improper-integral
APIs. No external proof body was copied.

## Airy and Bessel proofs (2026-11-10)

The Airy Stieltjes formula reuses the project's Tricomi self-Stieltjes formula and its
Airy–Kummer bridge, with Mathlib's half-line change-of-variables results. The nonreal Bi
zero-sector proofs use Mathlib's interval fundamental theorem of calculus and positivity
of integrals with the project's proved Airy differential equation and initial values.

The Ai fourth-power integral uses the project's Mellin Parseval theorem, Gamma reflection,
and vertical Gamma bounds. Its real hyperbolic integral uses Mathlib's
`Frullani.integral_Ioi_eq` and the project's proved hyperbolic-secant transform.

The generalized Airy results use Mathlib's Gamma duplication formula, the project's
Kummer–Bessel identities, and its sector form of Watson's lemma. The Scorer Mellin–Barnes
proof uses the project's cubic-contour rotation and Mellin Parseval theorem, together with
Mathlib's Gamma integral and change-of-variables results. The cubic Laplace support is
proved as general complex analysis in `DLMFMathlib`. No external proof body was copied.

## Incomplete-Gamma Laguerre series (2026-11-10)

The proof of DLMF 8.7.6 reuses the project's proved complex-order Bessel–Gaussian transform,
Bessel large-argument expansion, and Tricomi Laplace integral. Absolute convergence follows
from Mathlib's dominated-convergence theorem for series and elementary exponential-series
majorants. The fractional substitution uses Mathlib's one-dimensional Jacobian theorem.
The generating-series proof extends the project's existing Laguerre double-series argument
to the polynomial continuation, retaining the quotient theorem as a corollary. The
exceptional-parameter Kummer bridge uses the project's proved entire reciprocal-Gamma
recurrence. No external proof body was copied.

## Chapters 6–8 and 12 proofs (2026-11-10)

The parabolic-cylinder zero proof uses Mathlib's Sturm comparison and Rolle theorems with
the project's proved differential equation and positive-axis asymptotics. Parameter zeros
of the Tricomi incomplete Gamma use the project's convergent partial-fraction series and
Mathlib's intermediate-value and monotone-series comparison theorems.

The incomplete-Beta Mellin–Barnes proof uses Mathlib's Fourier Parseval theorem, the
project's Gamma transform, and its regularized Kummer integral. The indented Gamma formula
uses Mathlib's dominated-convergence and analytic-uniqueness theorems with the project's
proved Stieltjes integral. Its signed Cauchy boundary and principal-value holomorphy proofs
are local developments; no external proof body was copied.

The inverse-erfc estimates combine the project's Gaussian remainder bounds with TauCeti's
inverse-error-function identities. The first uniform-Gamma coefficient series uses
Mathlib's analytic divided-difference and Taylor APIs and the project's proved analytic
inverse saddle coordinate. The decreasing-exponential integral substitution is an adapter
to Mathlib's one-dimensional change-of-variables theorem. The real-axis iterated-derivative
bridge is moved from the project's Stieltjes-transform development without changing its proof.

The positive-order uniform incomplete-Beta expansion combines Mathlib's Cauchy derivative
bound, its Taylor remainder theorem, and elementary Gamma-moment estimates. The exact
endpoint integral is obtained from the one-dimensional exponential substitution. The new
moment and kernel bounds are local proofs and do not use the admitted uniform expansion.

The three source-check counterexamples use the project's canonical definitions and proved
recurrences, Mathlib's harmonic-series divergence and uniqueness of sums, and exact Beta
integral comparisons. They do not rely on the statements being checked.

## Asymptotic roadmap proofs (2026-11-09)

The exterior Lagrange coefficient formula extends the project's formal Bürmann extraction
and its McMahon inversion theorem. The real and complex inverse-branch statements retain
the project's definitions of the DLMF reversion coefficients.

The complex power and logarithm rules use Mathlib's binomial series,
`hasFPowerSeriesAt_clog_one_add` and the project's proved analytic-composition theorem.
The logarithmic Watson theorem uses Mathlib's `mellin_hasDerivAt_of_isBigO_rpow` and the
project's Gamma moments and vector-valued Laplace remainder bound. The general-kernel
complex-exponent theorem extends the project's real-exponent Watson kernel proof and
uses Mathlib's Mellin dilation formula. No external proof body was copied.

The uniform Gamma strip bounds extend the project's proved Gamma-product bounds and
recurrence, rather than assuming a Stirling approximation. The complex Cahen–Mellin
formula uses Mathlib's `mellinInv_mellin_eq`, the project's vertical Gamma bound and its
holomorphic Fourier–Laplace integral and strip identity theorem.

Termwise integration uses Mathlib's power-tail integral and the project's leading-term
integral comparison. Termwise differentiation applies the project's proved Ritt bound
to each remainder; closed-sector Borel–Ritt existence restricts its open-sector theorem.

The explicit oscillatory Mellin tail uses a rectangle contour rotated from the real
ray to the vertical ray from one, followed by Mathlib's dominated differentiation and
analytic uniqueness for the finite continued transforms.
Explicit nonoscillatory continuations reuse the project's remainder-transform lemmas.
Meromorphic uniqueness uses Mathlib's connected-domain theorem for meromorphic orders;
the finite-continuation residue computations use Tau Ceti's residue additivity.
The residue adapters combine the project's vertical shift and contour iteration with
Tau Ceti's classical residue theorem for circles and its simple-pole residue formula.
Inverse Laplace asymptotics use the project's proved inversion theorem, Mathlib's
complex Gamma moment and rectangle Cauchy theorem. The general exponent-sequence inverse
uses Mathlib's Japanese-bracket integrability theorem for every power order greater than
one, then integration by parts. The exact small-parameter residue identity uses the
project's proved low-tail shift and finite-subtraction Mellin continuation, together
with Tau Ceti's residue theorem. The uniform Fourier convergence criterion follows one
integration by parts and Mathlib's absolute-tail convergence theorem. The `sin(t)/t`
counterexample uses exponential polynomial amplitudes for every derivative, and the
divergence of the absolute cosine tail follows from the cosine-square identity and
the logarithmic integral.

The logarithmic ray transform uses the project's rectangle-based rotation theorem and
general complex-exponent Watson theorem. The small-parameter Laplace proof combines
Mathlib's Taylor remainder bound with the project's proved noninteger exponential-integral
series and uniqueness of holomorphic Mellin regular parts.

## Special-function proof round (2026-11-06)

The first two-psi-two transformation combines the project's proved bilateral Gaussian
transformations, double-series transposition and continuity at a zero lower parameter.
Bailey's six-psi-six summation follows the semi-finite method used in the existing
`BaileyBilateral` development. It reuses the proved Rogers six-phi-five sum (17.7.15),
finite q-product reversal, integer q-Pochhammer shifts and bilateral term reflection.
The denominator-cleared unilateral sum is continued in its central parameter before
applying the complex identity theorem. Mathlib supplies holomorphic sums and identity
theorems; the project's parametric holomorphy API supplies locally dominated sums.
No external proof body was copied or adapted.

The Lerch logarithmic expansions (25.14.3_1 and 25.14.3_2) use the project's proved
Hermite formula, Hurwitz Hermite representation, incomplete Gamma and regularized Kummer
identities, digamma recurrence and parameter shifts. Mathlib supplies analytic Taylor
series, holomorphic primitives, dominated convergence and the analytic identity theorem.
The order-one normalization uses the existing Binet digamma integral. The polylogarithm
specialization preserves the principal logarithm boundary as `-log z`; its counterexample
to the literal inverse-log formulation uses only proved results and uniqueness of sums.

The symmetric elliptic endpoint estimates use the project's Carlson integral bridges,
parameter-change formula for the principal value, and first-kind logarithmic bounds.
Mathlib supplies Bochner change of variables, square-root inequalities and asymptotic
comparison. Subtracting singular leading kernels leaves uniformly controlled remainders.
The pair-root substitution and regularization estimates are general real integral
results, factored into `DLMFMathlib`.

## Continued special-function proof round (2026-11-05)

The terminating q-Whipple sum and bilateral transformations use the project's proved
finite Watson identity, q-product reversal and Mathlib's dominated convergence and
continuity APIs. Finite product polynomial avoidance retains exceptional shifted lower
parameters. The Gaussian bilateral formula uses a convergent two-sided limit of the
terminating transformation; the two-psi-two symmetry uses joint annular continuity.

The q-Clausen identity follows George Gasper, “q-Extensions of Clausen's Formula and of
the Inequalities Used by de Branges…,” *SIAM Journal on Mathematical Analysis* 20 (1989), 1019–1034,
[doi:10.1137/0520068](https://doi.org/10.1137/0520068).
The finite recurrences and their rational telescoping certificates are proved directly;
Laurent polynomial continuation supplies the other terminating parameter choices.

The polylogarithm inversion formula uses the Mathlib contributors' Hurwitz functional
identity and the project's principal-branch derivative API. Negative integer orders are
handled explicitly. Lerch's Barnes integral uses Mathlib's Gamma reflection formula,
Mellin inversion, Bochner Fubini and analytic identity theorems. The Gamma-product Barnes
kernel is shared with the existing hypergeometric representation through a thin adapter.
Lerch's Hermite formula combines the project's Gamma–Laplace and Bose–Einstein integrals,
Mathlib's analytic identity theorem and dominated convergence on the unit circle.

The symmetric elliptic endpoint estimates use the project's Carlson integral bridges
and Mathlib's real integral, square-root and asymptotic APIs. Subtracting the singular
leading kernel leaves an integrable remainder. Exact square-root shift integrals and a
zero-mass logarithmic comparison kernel provide the endpoint bounds. The general
Fourier-strip, power-decay, trigonometric and real-kernel estimates are factored into
`DLMFMathlib`; the special-function modules retain their existing public statements.

## Special-function proof round (2026-11-05)

The cancelled terminating q-Dixon identity follows Victor J. W. Guo,
“Elementary proofs of some q-identities of Jackson and Andrews–Jain,”
*Discrete Mathematics* 295 (2005), 63–74, §2 (Lemma 2.1 and Theorem 1.1),
[doi:10.1016/j.disc.2005.03.001](https://doi.org/10.1016/j.disc.2005.03.001).
The proof first establishes a denominator-free polynomial identity, retaining all removable
zeros, and then uses the original finite regularity hypotheses to recover the q-series.
Fine's first transformation uses the project's contiguous relation, finite telescoping and
Mathlib's dominated-convergence theorem for series. The nonterminating Sears transformations
use the project's finite Sears identities and a uniform limit of moving q-factorials.

The finite quadratic q-summations follow X. Wang and W. Chu,
“Approach of q-Derivative Operators to Terminating q-Series Formulae,”
*Communications in Mathematics* 26 (2018), 99–111, §§3–4,
[doi:10.2478/cm-2018-0007](https://doi.org/10.2478/cm-2018-0007).
The polynomial q-difference annihilator is factored into a reusable finite-difference API.

Joint analyticity of the complex Hurwitz zeta function uses the project's Euler–Maclaurin
uniform convergence, its Osgood lemma and the TauCeti contributors'
`DifferentiableOn.analyticOnNhd_of_finiteDimensional` from
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`. Mixed derivatives use Mathlib's symmetry of
the second Fréchet derivative through the project's `BivariateCalculus` API. The derivative
integral uses Mathlib's fundamental theorem of calculus with endpoint limits and the
Bernoulli-polynomial derivative formula. The digamma moments use Mathlib's analytic identity
theorem to extend Lerch's real formula and a finite Appell-family telescoping identity.
The sector asymptotics use the Euler–Maclaurin increment formula on the principal slit plane,
a product majorant for translated powers, compact uniformity in the order and Mathlib's
Cauchy derivative estimate. The two finite-tail derivatives use the simple-root derivative
of the Pochhammer polynomial at a negative integer.

The Legendre principal-value bridge uses Mathlib's change of variables and the project's
asymmetric-excision API. Exact level-set endpoints identify the logarithmic correction,
whose limit is zero when the two exclusion distances have ratio tending to one.

## Special-function proof round (2026-11-04)

Hermite's Hurwitz-zeta integral and the Riemann-zeta arctangent integrals use the
Mathlib contributors' `cot_series_rep'`, Gamma Laplace integral, Bochner Fubini theorem,
and analytic identity theorem. The cotangent partial fractions and real Laplace
transforms are factored from the project's existing Binet development into
`DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.BoseEinstein`; the Gamma API retains
thin adapters with its existing names and statements.

The hyperbolic-secant Fourier transform uses Mathlib's
`Complex.Gamma_mul_Gamma_one_sub` and `Complex.betaIntegral_eq_Gamma_mul_div`.
`DLMFMathlib.Analysis.SpecialFunctions.Gamma.BetaHalfLine` factors the project's
complex half-line beta change of variables and uses the Tau Ceti contributors'
`TauCeti.integrableOn_rpow_mul_one_add_rpow_iff` for absolute convergence.
The existing DLMF 5.12.3 declaration is an adapter to that shared result.

The Lambert coefficients use the project's proved inverse series for the incomplete
Gamma uniform expansion. The elementary continued fractions use the project's
Legendre minimal-solution recurrence, the Tau Ceti contributors' `TauCeti.vitali_of_tendsto`,
and the analytic identity theorem.
The q-to-classical limit uses Mathlib's dominated-convergence theorem for series,
with a uniform geometric majorant derived from the successive-term ratio.

## `ToMathlib` layer, now `DLMFMathlib` (2026-10-15)

`ToMathlib/Analysis/Integral/Laplace.lean` comes from the companion project `lean-codes`
(an unmodified copy until 2026-10-25; since then imported from the `LeanCodes` dependency). The Euler polynomials build on the Mathlib
contributors' `Polynomial.bernoulli` API and follow its recursive style; Euler–Maclaurin uses
`bernoulliFun` and its derivative from `Mathlib.NumberTheory.ZetaValues`, and both summation
formulas use Mathlib's interval integration by parts. Watson's lemma uses the Gamma integral
`Real.integral_rpow_mul_exp_neg_mul_Ioi` and `isLittleO_rpow_exp_pos_mul_atTop`. The proof
routes follow Temme, *Special Functions*, §§1.1–1.2 and Theorem 2.4.

## Carlson's theorem from lean-codes (2026-10-16)

`ToMathlib/Analysis/Complex/Carlson.lean` comes from the companion project `lean-codes` (an
unmodified copy until 2026-10-25; since then imported from the `LeanCodes` dependency). Its proof of Carlson's theorem follows Titchmarsh,
*The Theory of Functions*, §5.81, and rests on Mathlib's Phragmén–Lindelöf principle
(`PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay`) and removable
singularities.

## Gamma pass from Temme (2026-10-15)

The proof routes for the Binet formulas, Prym's and the Cauchy–Saalschütz
representations, and Stirling's series with remainder follow N. M. Temme,
*Special Functions: An Introduction to the Classical Functions of Mathematical
Physics* (Wiley, 1996), §§3.2, 3.4 and 3.6. The `coth` partial fractions use the
Mathlib contributors' `cot_series_rep'` in
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent`; the zeta values use
`hasSum_zeta_nat` in `Mathlib.NumberTheory.ZetaValues`; Stirling's constant uses the
project's `tendsto_Gamma_nat_div_stirlingGamma`, built on Mathlib's `Stirling`.
No upstream theorem is admitted or copied.

## Legendre and Chebyshev pass from Temme (2026-10-15)

The proof routes follow Temme, *Special Functions*, §§6.8–6.9. The Chebyshev convergence theorem
uses Mathlib's `has_pointwise_sum_fourier_series_of_summable` and `fourierCoeff_eq_intervalIntegral`
(`Mathlib.Analysis.Fourier.AddCircle`), the Chebyshev measure and
`integral_measureT_eq_integral_cos` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev`),
and the coefficient decay uses `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. The
Laplace–Heine formula uses `integral_gaussian_complex_Ioi` and
`Complex.tendsto_one_add_pow_exp_of_tendsto`. Example 6.3 uses the project's
`chebyshevT_generating_function`.

## Orthogonal-polynomial integrals and complex-sector asymptotics (2026-10-15)

The ray rotation in `DLMFMathlib/Analysis/Complex/RotateRay.lean` applies the Mathlib contributors'
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` in logarithmic coordinates. The sector
form of Watson's lemma follows Temme, *Special Functions*, §2.4. Its Gamma integral starts from
Mathlib's `Complex.Gamma_eq_integral` and extends by `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`.
The Gegenbauer Laplace integral uses the project's `DLMF.Gamma.beta_sin_cos` for its
normalization. The Legendre exponential generating function exchanges sum and integral with
Mathlib's `intervalIntegral.hasSum_integral_of_dominated_convergence` and identifies `J₀` through
the project's `hasFPowerSeriesOnBall_regularized0F1`.

## Duverney pass (2026-10-16)

Targets and proof routes follow D. Duverney, *An Introduction to Hypergeometric Functions*
(Birkhäuser, 2024). Upstream reuse:

* Mathlib:
  * Abel's limit theorem (`Real.tendsto_tsum_powerSeries_nhdsWithin_lt`) and
    `Antitone.tendsto_alternating_series_of_tendsto_zero`.
  * Zeta and Hurwitz: `riemannZeta_two_mul_nat`, `hasSum_hurwitzZeta_of_one_lt_re`,
    `HurwitzZeta.expZeta`.
  * `cot_series_rep'`, `hasSum_one_div_nat_pow_mul_sin`, and the Bernoulli-polynomial API.
  * `Real.goldenRatio`, and `NNReal.agm` with its lemmas.
  * The regularized `ₚF_q` series API (`regularizedHGFun`, `ofScalars_series_injective`).
  * Tannery's theorem (`tendsto_tsum_of_dominated_convergence`).
  * Integration: `intervalIntegral.hasSum_integral_of_dominated_convergence`,
    `integral_tsum_of_summable_integral_norm`, `integral_image_eq_integral_abs_deriv_smul`.
  * Derivatives and series: `Complex.hasSum_deriv_of_summable_norm`,
    `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `Finset.sum_antidiagonal_choose_succ_mul`.
* Project: Polygamma, Digamma and `deriv_recip_Gamma_neg_nat`; the `₂F₁` contiguous, Euler and
  quadratic transformations; `q_binomial_theorem` and `heine_transformation`; the Jacobi/AGM API;
  and the Bessel order-continuity and Wronskian lemmas.
* The `linear_combination` multipliers for the Jacobi addition formulas and Clausen's formula were
  found with sympy Gröbner reduction.

## Gap pass, Temme Chapters 8, 9, 11, 12 (2026-10-16)

Legendre: Neumann's integral uses Mathlib's `HasDerivAt.clog_real` and the project's
`legendre_orthogonality` and `legendrePolynomialP_recurrence`. The integer Wronskian uses
`IsOpen.is_const_of_deriv_eq_zero`. Bessel zeros (Sturm comparison after Watson §15.6) use
`strictMonoOn_of_deriv_pos`, `IsClosed.csInf_mem` and `intermediate_value_Icc'`. The continued fraction for
`Γ(a,x)` uses Mathlib's `GenContFract` recurrences (`nums_recurrence`, `dens_recurrence`) and
`MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul`. The elliptic additions use Mathlib's
`NNReal.agm` lemmas, `tsum_mul_tsum_of_summable_norm` and `Equiv.tsum_eq` for the theta doubling
identities, and `HasDerivAt.arctan`.

## Separation of the wave equation (2026-10-16)

The coordinate systems and separated equations follow Temme, *Special Functions*, Chapter 10.
The Cartesian computations use the project's regularized `₀F₁` contiguous relation and derivative
lemmas from `DLMF/Bessel/Basic.lean`. The Fourier–Bessel normalization uses Mathlib's
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` and `squeeze_zero_norm'`. The hypergeometric
form of the incomplete Beta function uses the project's Euler integral
`ordinaryHypergeometric_eq_integral` and Mathlib's `intervalIntegral.integral_comp_mul_left`.

## Legendre, statistical and elliptic functions from Temme (2026-10-16)

The proof routes follow N. M. Temme, *Special Functions* (Wiley, 1996), Chapters 8, 11 and 12,
and the DLMF, Chapters 8, 14, 19, 20 and 22. The Legendre functions are built on the project's
cut-plane continuation `regularizedGaussHypergeometric` and its contiguous relations, Gauss's second summation and
quadratic transformations, Pfaff's transformation, and Mathlib's `binomialSeries` /
`ordinaryHypergeometric` API. The statistical functions bridge to and reuse TauCeti's
`regularizedGamma`, `lowerIncompleteGamma_eq_integral`, `regularizedIncompleteBeta` and
`sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta`, and Mathlib's `Complex.betaIntegral` API,
`integral_cpow` and `MeasureTheory.integral_tsum_of_summable_integral_norm`. The elliptic functions
use Mathlib's `NNReal.agm` and `agmSequences` lemmas, `jacobiTheta₂` with its functional equation,
change of variables `integral_image_eq_integral_abs_deriv_smul`, differentiation under the integral
sign, `HasDerivAt.of_local_left_inverse` and `StrictMono.orderIsoOfSurjective`.

## Bessel pass from Temme (2026-10-16)

The proof routes follow N. M. Temme, *Special Functions* (Wiley, 1996), Chapter 9, and the
DLMF, Chapter 10. The project uses Weiyi Wang's `Complex.besselJ`
(`Mathlib.Analysis.SpecialFunctions.Bessel`) as its `J_ν`, with its parity, analyticity,
integer-order analyticity and value at `0`; entireness of the core series uses the Mathlib
contributors' `analyticAt_regularizedHGFun_zero`. The integer-order limits use Mathlib's `dslope`
and the project's parameter-continuity lemmas from `DLMF/Confluent/BasicProperties.lean`. Bessel's
integral uses `intervalIntegral.hasSum_integral_of_dominated_convergence`,
`integral_exp_mul_complex` and `intervalIntegral.integral_comp_sub_left`. The `K_ν` integral uses
`MeasureTheory.integral_comp_mul_left_Ioi` and `integral_add_left_eq_self`. Hankel's expansions
rest on the project's sector Watson lemma and Tricomi expansion. The zero theorems use
`intermediate_value_Icc'` and Rolle's theorem `exists_hasDerivAt_eq_zero`, and Lommel's integral
uses `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` and
`IntervalIntegrable.mono_fun'` with `intervalIntegral.intervalIntegrable_rpow'`.

## Mellin–Barnes and loop integrals (2026-10-16)

The Mellin–Barnes integrals rest on the Mathlib contributors' Mellin inversion theorem
`mellinInv_mellin_eq` (`Mathlib.Analysis.MellinInversion`), Mathlib's Gamma integral
(`Complex.GammaIntegral`, `Complex.Gamma_eq_integral`), Fubini (`integral_integral_swap`,
`Integrable.mul_prod`), differentiation under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and the Cauchy estimate
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`. The vertical bounds for `Γ` use the project's
product formula DLMF 5.8.3 and modulus formulas 5.4.3–5.4.4. The generalized hypergeometric
equation is stated for the Mathlib contributors' `Complex.regularizedHGFun`
(`Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`). The loop integral uses
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` in logarithmic coordinates.

## Connection formula 13.2.41 (2026-10-16)

The proof uses the Mathlib contributors' reflection formula `Complex.Gamma_mul_Gamma_one_sub`,
`Complex.differentiable_one_div_Gamma` for continuity of `1/Γ`, and `Complex.continuousAt_arg`.
It also uses the project's continuity of `𝐌` and `U` in their parameters.

## Confluent pass from Temme (2026-10-15)

The proof routes for the asymptotic expansions of the confluent functions and their special
cases follow N. M. Temme, *Special Functions* (Wiley, 1996), §§7.1–7.3. The binomial series
uses Mathlib's `Complex.one_add_cpow_hasFPowerSeriesAt_zero` and
`HasFPowerSeriesAt.isBigO_sub_partialSum_pow`. The regularized contiguous relations are the
project's existing ones in `DLMF.Confluent.Continuation`. The incomplete Gamma bridge reuses
TauCeti's `TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma`
(`TauCeti.Analysis.SpecialFunctions.IncompleteGamma`), and `Si(x) → π/2` is TauCeti's
`TauCeti.Contour.tendsto_integral_sinc_atTop`
(`TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`). Euler's constant enters
`E₁` through the project's `DLMF.Gamma.eulerMascheroni_eq_integral_recip_one_add`.

## Further local proofs (2026-10-08)

The Whittaker M denominator-pole limit and the `q`-Gegenbauer classical limit
reuse the project's proved regularized Kummer continuity/pole formulas and finite
`q`-Pochhammer and Gegenbauer coefficient identities. The two Laguerre fractional
integrals reuse its Kummer parameter integral, Laguerre addition, and moments.
Their adapters use the Mathlib contributors' Gamma/Pochhammer relation in
`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`, affine interval substitution,
and measure-preserving translation. No new upstream theorem is admitted or copied;
the compiled axiom audit verifies all four proofs and their two supporting lemmas.

## Next priority proofs (2026-10-08)

The Rodrigues proofs reuse the project's weighted Jacobi and Laguerre derivative
identities and the Mathlib contributors' iterated derivative and scalar-restriction
APIs in `Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`. Legendre norms reuse local
Jacobi orthogonality and Legendre recurrence. The unweighted Laguerre convolution
uses local Laguerre derivative identities and Mathlib's interval integration by parts.
The Jacobi fractional integral reuses the proved regularized Gauss fractional integral;
the power moment helper scales Mathlib's Beta integral.

The regularized Kummer Laplace self-transform uses Mathlib's
`hasSum_integral_of_summable_integral_norm`, the project's regularized Gauss
summability and binomial series, and its proved complex Gamma moments. The closed
Whittaker M transform reuses that self-transform with Mathlib's principal-logarithm
API. Tricomi kernel convergence uses Mathlib's Gamma integrability and a finite
binomial majorant; its shifted-parameter case reuses local Kummer transformation and
Gamma moments. The compiled audit checks all seven completed admissions and five
supporting lemmas without admitted dependencies.

## Open priority continuation (2026-10-08)

The weighted Laguerre convolution uses the Mathlib contributors' Beta integral,
Gamma/Pochhammer relation, polynomial coefficient formulas for `(X + 1)^n`, and
additive-homomorphism finite-sum API. Jacobi norms use the project's weighted
Jacobi derivative with Mathlib's endpoint power continuity and interval FTC;
Gegenbauer orthogonality then uses the proved symmetric Jacobi family and
Mathlib's Gamma duplication formula. The underlying upstream modules are
`Mathlib.Analysis.SpecialFunctions.Gamma.Beta`,
`Mathlib.Algebra.Polynomial.Coeff`, `Mathlib.Algebra.Polynomial.Monic`, and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`.

The general Kummer transform in its absolute series region uses Mathlib's
summable-integral-norm exchange and the project's regularized Gauss summability,
cut-plane comparison, and complex Gamma moments. The finite shifted Tricomi
Laplace family uses the project's proved shifted Tricomi sum with Mathlib's
binomial expansion and Gamma integrability. The existing Kummer self-transform
and Tricomi shift-one proofs now specialize these broader lemmas. No new upstream
admission is used; the compiled audit checks all three closed admissions, their
supporting lemmas, and the refactored special cases.

## Full half-plane Kummer transform (2026-10-08)

The Kummer ray bound uses the Mathlib contributors' reciprocal Gamma recurrence
in `Mathlib.Analysis.SpecialFunctions.Gamma.Beta`, interval-integral norm bounds,
and FTC. Parameter lowering extends the project's proved Euler representation
to arbitrary complex parameters. Finite Gamma majorants justify holomorphic
Laplace dependence using `hasDerivAt_integral_of_dominated_loc_of_deriv_le` from
`Mathlib.Analysis.Calculus.ParametricIntegral`. Analytic uniqueness extends the
project's series-region transform to the full half-plane, retaining the Gauss
cut-plane continuation and singular denominator parameters.

Tricomi integral parameter continuity uses Mathlib's `continuousAt_of_dominated`
from `Mathlib.MeasureTheory.Integral.Bochner.Basic`, the proved kernel
integrability, and the project's continued `U` parameter continuity. This also
provides a proved reduction of the general representation to noninteger second
parameters; that initial identification remains open. The compiled audit checks
the completed Kummer transform and all eight new public supporting proofs without
any dependency on admitted results. No new TauCeti result is adopted in this pass.

## Tricomi and Whittaker Laplace representations (2026-10-08)

The Gauss confluence proof uses the Mathlib contributors' dominated convergence
theorem for series. Tricomi's integral limit uses their real Bernoulli inequality
from `Mathlib.Analysis.Convex.SpecificFunctions.Basic`, complex exponential
approximation, and dominated convergence for integrals. Its majorant is integrable
by the **Tau Ceti contributors'**
`integrableOn_rpow_mul_one_add_rpow` in
[TauCeti.Analysis.SpecialFunctions.Beta](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Beta.lean).
The affected module header and point of use also credit this reuse.

The connection limit reuses the project's proved Gauss connection formula and
Gamma-ratio asymptotic. Mathlib's dominated differentiation and analytic
uniqueness extend the argument region; the project's proved parameter continuity
then supplies integer second parameters. Whittaker W uses Mathlib's affine
integral substitution and principal complex powers. The compiled axiom audit
checks both completed representations, the public supporting lemmas, the shifted
special cases, and the Gauss, Gamma, and TauCeti foundations without admitted
dependencies.

## Tricomi Mellin transform (2026-10-08)

The proof reuses the project's proved Tricomi Laplace representation and complex
Gamma and Beta integrals. Absolute convergence uses the Mathlib contributors'
`Real.integral_rpow_mul_exp_neg_mul_Ioi` and Gamma integrability, together with
the **Tau Ceti contributors'** `integrableOn_rpow_mul_one_add_rpow` from
[TauCeti.Analysis.SpecialFunctions.Beta](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Beta.lean).
Mathlib's `integrable_prod_iff'` and `integral_integral_swap` in
`Mathlib.MeasureTheory.Integral.Prod` justify the integral exchange. The affected
module header and helper docstring credit the reuse. The compiled axiom audit
checks the transform, its new absolute-integrability theorem, and all three
special-function integral foundations without admitted dependencies.

## TauCeti

TauCeti is available as a dependency, pinned since 2026-10-26 at revision
`a049b4264d2cf4dbf4720796f844a3a3764914a5` (jointly with lean-codes, lean-CA, lean-LCS and
lean-SCV, which share the package checkout). Older entries cite the revision they used. The source headers of the modules below
credit **The Tau Ceti contributors**, under the Apache 2.0 license.

The [reuse review and implementation](TauCetiReview.md) records six adopted uses.
Three existing proofs now call TauCeti, new bridges connect the real restrictions
of the complex error functions, and three admissions (two Hermite Fourier
identities and compact-support Parseval) have been replaced by checked proofs.
The affected module headers also credit the imported work.

- [Hermite orthogonality](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Hermite/Orthogonality.lean):
  `integral_hermite_mul_hermite_mul_gaussian`, now used for the project's
  probabilists’ Hermite orthogonality proof.
- [Polynomial Gaussian integrability](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Probability/Distributions/Gaussian/PolynomialMemLp.lean):
  `integrable_eval_mul_exp_neg_sq`, now used for the matching project helper.
- [Beta integrals](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Beta.lean):
  `integral_rpow_mul_one_sub_rpow`, now used for the project's real beta integral.
- [Error function](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Erf.lean):
  the real `erf` and `erfc` APIs, identified with the project's complex functions on real inputs.
- [Hermite Fourier transform](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/SpecialFunctions/Hermite/Function/Fourier/Basic.lean):
  `fourier_twoPiHermiteFunction` supplies the upstream eigenfunction theorem for
  the now-proved `hermitePolynomialH_fourier_eigenfunction` and `hermite_fourier_eigenfunction`.
  Local adapters account for the Fourier phase, dilation and polynomial normalization.
- [Polynomial completeness](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/InnerProductSpace/PolynomialCompleteness.lean)
  and [weighted orthogonal bases](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/Analysis/InnerProductSpace/WeightedOrthogonalBasis.lean):
  the completeness and basis construction used to prove
  `orthogonal_polynomials_parseval` and `compact_support_L2_expansion`, followed
  by Mathlib’s Hilbert-basis Parseval and expansion identities.

- [Hermite parity](https://github.com/TauCetiProject/TauCeti/blob/a780c7ad6beb23f60a17351a492d177878020ad5/TauCeti/RingTheory/Polynomial/Hermite/Derivative.lean):
  `Polynomial.hermite_aeval_neg`, and the Gaussian integrability
  `integrable_aeval_mul_gaussian` from the Hermite orthogonality module above. Both are
  used for the now-proved `hermite_even_cosine_transform` and `hermite_odd_sine_transform`
  in [Integrals.lean](DLMF/OrthogonalPolynomials/Integrals.lean). The product cosine
  and sine transforms reuse these single-polynomial transforms and Gaussian
  integrability. The Hermite convolution uses the polynomial Gaussian integrability
  adaptation listed above.

Related real incomplete-gamma, Dirichlet and multivariate-Gamma developments are
not replacements for the project's general complex statements. Adoption should retain
attribution in the affected module headers and at the point of use.

## Dirichlet simplex integrals ported from lean-codes (2026-10-16)

The Dirichlet simplex integrals were first ported from the companion project `lean-codes`
(same author) into `DLMF/Gamma/Simplex/`. Since lean-codes became a Lake dependency
(2026-10-25) the ports have been removed (2026-10-28) and the project imports the lean-codes
modules `StdSimplexMeasure/*`, `Pochhammer/*` and `Dirichlet/Beta/Complex/*` directly.
DLMF 5.14.1–5.14.2 (`dirichlet_simplex`,
`dirichlet_simplex_full`) are derived from `mvBetaIntegralOne_eq_mvBeta` and
`mvBetaIntegral_eq_mvBeta`. The Glaisher–Kinkelin closed form 5.17.7 differentiates the Mathlib
contributors' `riemannZeta_one_sub` and uses `Complex.hasDerivAt_Gamma_nat`
(`Mathlib.NumberTheory.Harmonic.GammaDeriv`).

## Beals–Wong additions (2026-10-18)

Beals and Wong, *Special Functions and Orthogonal Polynomials*, second edition
(Cambridge, 2016), supplies the mathematical targets: the indexed Hermite and
Jacobi zero estimates in §§5.3 and 5.5, discrete Rodrigues and addition formulas
in §§6.2–6.5, and Bessel transforms in §9.8. The supplied PDF's filename says
2015; its copyright page gives 2016 as the publication year.

[DiscreteAddition.lean](DLMF/OrthogonalPolynomials/DiscreteAddition.lean) uses
the Mathlib contributors' formal exponential series and the existing local
Chu–Vandermonde and terminating-sum APIs.
[DiscreteRodrigues.lean](DLMF/OrthogonalPolynomials/DiscreteRodrigues.lean) uses
Mathlib's `fwdDiff` and the local Charlier difference equation. The indexed
zero proofs reuse the local Sturm comparison, Hermite–Laguerre identities,
and classical root enumerations, with Mathlib's trigonometric calculus.
[IntegralTransforms.lean](DLMF/Bessel/IntegralTransforms.lean) reuses the
proved local regularized Kummer integral, full Kummer Laplace transform,
and Bessel–Kummer identity; Mathlib's change-of-variables and complex-power
APIs handle the Gaussian substitution and scaling. The module headers and
proofs identify these sources of reuse.


The refinement batch uses the same Beals–Wong source for strict Jacobi angle
bounds and the Meixner, Krawtchouk, and Hahn Rodrigues formulas. The Jacobi proof
reuses the existing local Sturm comparison theorem. The discrete proofs use the
Mathlib contributors' binomial expansion of iterated `fwdDiff`, factorial identities,
and the local terminating-sum and Hahn difference APIs. The complex Gaussian
transform adapts the regularized `₀F₁` summation argument using the existing complex
Gamma integral. The new [LaplaceTransform.lean](DLMF/Bessel/LaplaceTransform.lean)
uses the proved Kummer Laplace theorem, the local quadratic Gauss transformation
and regularized contiguous relations, and Mathlib's analytic identity principle.
The parameter-lowering argument retains exceptional orders without cancellation
of singular Gamma factors.

## Painlevé II (2026-10-18)

Beals and Wong, second edition, Chapter 15, supplies the Painlevé II
normalization, pole analysis, rational and Airy constructions, Bäcklund
transformations, compatible linear system, energy identity, and quotient
equations formalized in [DLMF/Painleve.lean](DLMF/Painleve.lean). The Airy scale
corrects the substitution on page 407: it must satisfy `k³ = -1/2`.

The local real existence and uniqueness proofs reuse the Mathlib contributors'
Picard–Lindelöf, continuously differentiable vector-field existence, and locally
Lipschitz ODE uniqueness results in `Mathlib.Analysis.ODE.ExistUnique`.
The pole analysis uses Mathlib's `Meromorphic.Order`, including derivative
orders and analytic factorization. The rational construction uses Mathlib's
polynomial evaluation, differentiation, and root APIs. The Airy construction
reuses the proved local [Airy API](DLMF/Airy/Basic.lean), with Mathlib's analytic
and meromorphic calculus. The Lax derivative uses Mathlib's matrix normed-space
and product-derivative APIs. The new proofs do not adopt any TauCeti Painlevé
removability theorem, which concerns a different subject.


## First admission-priority batch (2026-10-18)

The Laguerre and Hermite Mehler–Heine limits reuse the local regularized confluent
large-parameter limit, Gamma-ratio asymptotics, and regularized Bessel/trigonometric
identities. The Laguerre–Bessel integral reuses the local regularized Bessel integral
and Kummer transformation. Its uniform bound uses the proved Hermite-product cosine
transform and Laguerre connection coefficients, with the Tau Ceti contributors’
Gaussian polynomial integrability theorem.

The moment determinant identities in
[GeneralIdentities.lean](DLMF/OrthogonalPolynomials/GeneralIdentities.lean) use the
Mathlib contributors’ `Matrix.det_updateCol_sum` and the Tau Ceti contributors’
`Matrix.det_eq_mul_det_submatrix_castSucc_of_col` from
`TauCeti.LinearAlgebra.Matrix.CornerMinor`, together with the local orthogonal
polynomial basis and integral APIs. The disk-polynomial polar identity uses the
local finite Jacobi sum and reflection formula and Mathlib’s factorial and
Pochhammer identities.

The ball Poisson representation in
[Theorems.lean](DLMF/SphericalHarmonics/Theorems.lean) uses the Tau Ceti contributors’
`Analysis.PDE.PoissonIntegral.Ball` and `Analysis.InnerProductSpace.Laplacian.Comparison`.
The continuous extension argument is adapted from their unit-ball Dirichlet proof;
the final identification uses their Dirichlet uniqueness theorem. The `SU(2)`
double cover uses their `LinearAlgebra.CliffordAlgebra.Spin.Real.Three`,
`Spin.Real.Basic`, and
`LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares`, including
`realSpinThreeEquivSpecialUnitary`, positive-definite Spin surjectivity,
`mem_ker_spinToSpecialOrthogonal_iff`, and the matrix coordinate equivalence.

The Whittaker transform corrections retain the DLMF 13.23 source formulas while
expressing regularized Whittaker `M` through Mathlib’s regularized confluent
hypergeometric function, rather than division of a totalized ordinary series at a
Gamma pole. The regularization bridge is proved; the five corrected transforms
remain admitted.


## Finite identities and connection coefficients (2026-10-18)

The finite Kummer–Bessel expansions in
[Relations.lean](DLMF/Confluent/Relations.lean) follow DLMF 13.6.11₁–13.6.11₂.
The proofs use the existing local regularized Kummer contiguous relations and
entire dependence on the parameters, together with the Mathlib contributors’
reciprocal-Gamma recurrence, Pascal/binomial identities and complex identity
principle. Expressing the finite sum through regularized `₀F₁` permits the Kummer
transformation without changing a principal-power branch at a negated argument.

The Kummer and Whittaker product identities in
[ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean), DLMF 13.12.1 and
13.25.1, use the existing local derivative and contiguous APIs. Mathlib’s theorem
that an entire function with zero derivative is constant supplies the final
Kummer identity; the Whittaker formula follows by the existing Kummer
transformation and principal-power calculus.

The Jacobi connection formula is AAR Lemma 7.1.1. The Gegenbauer monomial,
connection and linearization formulas follow DLMF 18.18.17, 18.18.16 and 18.18.22.
Their implementations in [Topics.lean](DLMF/OrthogonalPolynomials/Topics.lean) and
[Series.lean](DLMF/OrthogonalPolynomials/Series.lean) use the local finite Jacobi
and Gegenbauer series, Gegenbauer recurrence and Pochhammer convolution, with
Mathlib’s finite-sum, binomial, factorial and polynomial APIs. The finite
Pochhammer inversion is proved by telescoping, with a separate regular head
term so that the Jacobi case `α + β = -1` remains included. The linearization
proof verifies the interior and endpoint coefficient recurrences and then uses
induction on the smaller polynomial degree.


## Six generating-function, integral and orthogonality proofs (2026-10-19)

The adjacent Jacobi generating function follows DLMF 18.12.3_5. The Laguerre
product Laplace transform is DLMF 18.17.34_5; the Jacobi and Laguerre double
Laplace integrals are 18.10.3 and 18.10.6. Finite Bessel-polynomial and Morse
orthogonality are DLMF 18.34.5_5 and 18.34.7_3, in the normalizations already
acquired in the project.

The new proofs use the Mathlib contributors' Gamma/Pochhammer and Gaussian
moment results, finite polynomial induction, shifted summation, and real
change-of-variables APIs. In particular, `integral_comp_rpow_Ioi` and its
integrability counterpart justify reciprocal moments, the one-dimensional
Jacobian theorem handles the square-substituted Beta moments, and
`integral_comp_exp` transports Bessel orthogonality to the Morse functions.
These uses are identified in the changed module headers and at their points of
use. The proofs also reuse the project's proved Jacobi parameter-raising and
binomial formulas, Gegenbauer generating function and angular Laplace
representation, Laguerre multiplication formula and orthogonality, and finite
Pochhammer Vandermonde identity. No new TauCeti source was copied or adapted in
this batch.


## Jacobi endpoint limit and multivariate orthogonality (2026-10-19)

Jacobi Mehler–Heine in [Limits.lean](DLMF/OrthogonalPolynomials/Limits.lean)
follows DLMF 18.11.5. The proof uses the Mathlib contributors' Tannery theorem
(`tendsto_tsum_of_dominated_convergence`), descending-factorial bound
(`Nat.descFactorial_le_pow`) and continuous sinc function. The project's proved
Gamma-ratio limit and regularized Bessel series give the normalization. A new
terminating-series bound handles both numerator parameters varying with degree.

Disk and triangle orthogonality in
[Multivariate.lean](DLMF/OrthogonalPolynomials/Multivariate.lean) follow DLMF
18.37.2 and 18.37.8. Their proofs use Mathlib's polar-coordinate integral formula,
Jacobian change-of-variables formulas, separated-product integral formula and
complex exponential integral. These are applied to the project's proved disk
polar representation and one-variable Jacobi orthogonality. No TauCeti source
was copied or adapted in this batch.


## Hahn/Wilson generating functions and Legendre identities (2026-10-19)

The continuous Hahn, Wilson and continuous dual Hahn generating functions follow
DLMF 18.23.6, 18.26.18 and 18.26.19. Their coefficient proofs use the project's
proved Chu–Vandermonde, Euler convolution and Pfaff–Saalschütz identities.
[FiniteConvolution.lean](DLMF/Hypergeometric/FiniteConvolution.lean) supplies the
finite `3F2` and balanced `4F3` transformations. Mathlib's absolutely summable
Cauchy-product API, `hasSum_sum_range_mul_of_summable_norm`, then identifies the
convergent series. The previously exposed OP convolution helper is retained as
an adapter to the earlier shared helper.

Legendre addition and its product and singular integrals are DLMF 18.18.9,
18.17.6 and 18.17.44. The new
[addition kernel](DLMF/OrthogonalPolynomials/LegendreAddition.lean) uses the local
Jacobi derivative/ladder identities and the Mathlib contributors' analytic
identity principle, derivative, finite-sum and trigonometric APIs. The product
integral integrates the resulting finite cosine sum using Mathlib's
`integral_cos_mul_complex`. The
[singular-integral proof](DLMF/OrthogonalPolynomials/LegendreSingular.lean) uses
Mathlib's `dslope` continuity and interval-integral congruence and fundamental
theorem of calculus APIs to justify the split at the diagonal. No TauCeti
source was copied or adapted in this batch.


## Confluent additions, boundary Mellin transforms and Mehler (2026-10-19)

The eight first-parameter Kummer and Whittaker addition formulas in
[ProductsAddition.lean](DLMF/Confluent/ProductsAddition.lean) follow DLMF 13.13.3,
13.13.5, 13.13.9, 13.13.11, 13.26.3, 13.26.6, 13.26.9 and 13.26.12.
[MobiusTaylor.lean](DLMF/Confluent/MobiusTaylor.lean) uses Mathlib's
`Complex.taylorSeries_eq_on_ball'`, local differentiation of equal functions,
and principal complex-power calculus with the project's proved contiguous
relations. The zero-preserving coefficient recurrence avoids dividing by
numerator parameters.

The Mellin transforms in [Integrals.lean](DLMF/Confluent/Integrals.lean) follow
DLMF 13.10.5 and 13.23.3. The new
[regularized boundary summation](DLMF/Hypergeometric/Boundary.lean) uses the
project's proved Gauss summation and reciprocal Gamma recurrence. The Gamma-moment
majorant reuses the local proved Gamma-ratio asymptotics and Mathlib's summable
integral-norm theorem, real Gamma integral and finite-prefix series API.

[Mehler.lean](DLMF/OrthogonalPolynomials/Mehler.lean), DLMF 18.18.28, uses the
Mathlib contributors' complex Taylor theorem, analyticity of derivatives and
uniqueness of formal multilinear series. The Hermite polynomial recurrence
identifies the coefficients. Existing scalar-series helpers were extracted from
`Series` into [ScalarSeries.lean](DLMF/OrthogonalPolynomials/ScalarSeries.lean)
without changing their statements or proofs.

The natural-shift Gamma-ratio estimate in
[RatioBounds.lean](DLMF/Gamma/RatioBounds.lean) uses Mathlib's Gamma recurrence,
complex norm-square and real-power APIs and the project's finite Pochhammer
recurrence. It does not use the admitted general ratio inequality. No TauCeti
source was copied or adapted in this batch.


## Tricomi Laplace transforms and continuous Hahn orthogonality (2026-10-19)

The Tricomi and Whittaker transforms in
[Integrals.lean](DLMF/Confluent/Integrals.lean) follow DLMF 13.10.7 and 13.23.4.
[EulerHalfLine.lean](DLMF/Hypergeometric/EulerHalfLine.lean) uses the Mathlib
contributors' `integral_image_eq_integral_abs_deriv_smul` and
`integrableOn_image_iff_integrableOn_abs_deriv_smul` to transfer the project's
continued Euler Gauss integral to the positive half-line. The double integral in
[TricomiLaplace.lean](DLMF/Confluent/TricomiLaplace.lean) uses Mathlib's Fubini and
integrability-of-iterated-integrals APIs, the Gamma integral and principal-power
calculus. The local proved Tricomi and regularized Gauss contiguous relations
extend both the transform and its integrability to unrestricted first parameter.
The existing continued Pfaff transformation supplies the stated argument.

Continuous Hahn orthogonality in [Hahn.lean](DLMF/OrthogonalPolynomials/Hahn.lean)
follows DLMF 18.19.4. [HahnMoments.lean](DLMF/OrthogonalPolynomials/HahnMoments.lean)
uses the project's proved Barnes four-Gamma lemma, vertical Gamma bound,
Pfaff–Saalschutz theorem and finite Pochhammer reflection/Vandermonde formulas.
Mathlib's finite-sum integral and absolute-integrability APIs justify every
exchange. No TauCeti source was copied or adapted in this batch.


## Integer-parameter Tricomi expansion and logarithmic remainders (2026-10-19)

The integer-denominator expansion and the small-argument estimates at second
parameters one, two and zero in
[BasicProperties.lean](DLMF/Confluent/BasicProperties.lean) follow DLMF 13.2.9,
13.2.19, 13.2.17 and 13.2.21. The existing parameter-limit definition and
Kummer transformation retain the principal complex branches.

[ParameterDerivatives.lean](DLMF/Confluent/ParameterDerivatives.lean) adapts the
project's proved Gauss parameter-differentiation argument in
[ConnectionFormulas.lean](DLMF/Hypergeometric/ConnectionFormulas.lean), using the
confluent majorant from [Regularized.lean](DLMF/Confluent/Regularized.lean).
It reuses Mathlib's `hasSum_deriv_of_summable_norm` and the local proved
reciprocal-Gamma and Pochhammer derivative formulas, including reciprocal-Gamma
zeros. [LogSeries.lean](DLMF/Confluent/LogSeries.lean) uses Mathlib's scalar
formal power series, convergence radius and analyticity APIs. The remainder
proofs use Mathlib's derivative-to-Big-O and complex logarithm norm estimates;
exceptional first parameters use the project's exact polynomial formulas.
No TauCeti source was copied or adapted in this batch.


## Airy theory acquisition and first proofs (2026-10-19)

The new [Airy modules](DLMF/Airy.lean) acquire NIST DLMF
[§9.2](https://dlmf.nist.gov/9.2) and
[§§9.4–9.14](https://dlmf.nist.gov/9.4), including the Scorer, Swanson–Headley,
Olver, Smirnov, Reid and incomplete-function conventions cited there.
[AiryAcquisition.md](AiryAcquisition.md) maps every numbered equation and
records the qualification of Reid's positive-parameter ray integrals.
The many admitted statements are source acquisitions, not completed proofs.

The first 36 proofs extend the project's proved Airy series, initial-value,
Wronskian and rotation theory. They use the Mathlib contributors' complex
calculus, derivative-of-quotient, Gamma reflection, finite Pochhammer,
regularized ₀F₁ differentiability, finite sum and algebra APIs. The general
solution uses the project's proved uniqueness theorem; product Wronskians and
antiderivatives reduce to its Airy ODE and initial Wronskian. No TauCeti source
was copied or adapted in this batch.


## DLMF Chapters 6–8 acquisition (2026-10-19)

The source of the expanded [exponential integrals](DLMF/ExpIntegrals.lean),
[error/Dawson/Fresnel functions](DLMF/ErrorFunctions.lean) and
[incomplete Gamma and related functions](DLMF/IncompleteGamma.lean) is NIST DLMF
[Chapter 6](https://dlmf.nist.gov/6), [Chapter 7](https://dlmf.nist.gov/7) and
[Chapter 8](https://dlmf.nist.gov/8), version 1.2.8. Graphs and application notes
are excluded. [DLMF678Acquisition.md](DLMF678Acquisition.md) records individual
equations, named normalizations, source qualifications and the proved
continued-fraction counterexample. Most acquired theorems remain admitted.

[MathlibCoverage.lean](DLMF/Core/MathlibCoverage.lean) points to the Mathlib
contributors' complete Beta/Gamma identity, partial Gamma integral and
recurrence, and Gaussian integrals. No local duplicate of the complete Beta
identity is added. The continued-fraction helper calls Mathlib's
`GenContFract.nextConts`, adding termination and argument conventions.

The first 19 proofs reuse Mathlib's Gamma/power, square-root, polynomial and
finite-sum APIs, the project's proved incomplete Beta symmetry and power
specialization, and its existing E1/U definitions and bridge. The inverse
erf/erfc proofs reuse TauCeti's `Real.erfInv` and `Real.erf_erfInv`, via the
existing complex-to-real erf bridge. These root `Real` declarations are in
TauCeti's source, not Mathlib. No TauCeti proof source was copied or adapted.


## DLMF Chapters 11, 12 and 14 acquisition (2026-10-19)

The expanded [Struve](DLMF/Struve.lean), [parabolic-cylinder](DLMF/ParabolicCylinder.lean)
and [Legendre](DLMF/Legendre.lean) theory follows NIST DLMF version 1.2.8:
[Chapter 11](https://dlmf.nist.gov/11), R. B. Paris;
[Chapter 12](https://dlmf.nist.gov/12), N. M. Temme;
and [Chapter 14](https://dlmf.nist.gov/14), T. M. Dunster.
Graphs and application notes are excluded. The
[acquisition ledger](DLMF111214Acquisition.md) records equations, prose,
normalizations, domain restrictions and two formally checked source discrepancies.
Most acquired theorems remain admitted.

The Mathlib contributors supply `Complex.besselJ`, Gamma and digamma, inverse
hyperbolic functions, Chebyshev and probabilists' Hermite polynomials, complex
calculus, analytic uniqueness, ordered convergence and finite-sum APIs.
DLMF 14.7.13 points to `Polynomial.factorial_mul_shiftedLegendre_eq` with the
existing local normalization bridge; the Gamma ratio in 12.14.22 points to
`Complex.Gamma_add_nat_div_Gamma_eq`. Neither upstream result is reproved here.

The 25 first proofs extend the project's already proved cylinder, error-function,
hypergeometric continuation and polynomial theory. The existing cylinder core's
TauCeti Hermite derivative dependency is retained. No TauCeti proof source was
copied or adapted in this batch. The two counterexample files use accepted proofs
without reliance on the newly admitted statements.


## DLMF seven-track proof batch (2026-10-19)

The [100 admission removals](REVIEW.md#seven-track-admission-removal-2026-10-19)
reuse the proved project Kummer/Tricomi, continued Gauss, incomplete Gamma/Beta,
parabolic-cylinder and orthogonal-polynomial APIs. The complete statement sources
remain the DLMF Chapter 6–8 and 11/12/14 acquisition ledgers cited above.

The Mathlib contributors supply complex primitive existence
`Differentiable.isExactOn_univ`, interval FTC
`intervalIntegral.integral_eq_sub_of_hasDerivAt`, real exponential-series
summability `Real.summable_pow_div_factorial`, and locally uniform holomorphic
convergence `differentiableOn_tsum_of_summable_norm`. These are the inputs to the
new Mathlib-only segment-primitive and sparse-factorial-series adapters.
Mathlib's `Complex.regularizedHGFun`,
`Complex.radius_regularizedHGFunSeries_eq_top` and
`Complex.analyticAt_regularizedHGFun_of_card_le` supply the Struve and small-Lommel
argument theory; Gamma identities and reciprocal-Gamma differentiability retain
exceptional parameters. The E1–Ein proof uses the project's previously proved
termwise regularized Kummer parameter derivative and integer-parameter Tricomi
connection numerator. The existing cylinder core retains its TauCeti Hermite
calculus dependency. No TauCeti proof source was copied or adapted in this batch,
and no exact DLMF result already covered by Mathlib was reproved locally.


## DLMF four-priority proof follow-up (2026-10-20)

The [69 admission removals](REVIEW.md#four-priority-admission-removal-2026-10-20)
reuse the project's proved regularized Gauss, Kummer/Tricomi, cylinder, Gamma,
Beta and Hermite APIs. The DLMF equation sources remain those recorded in the
Chapter 6–8 and 11/12/14 acquisition ledgers.

The Mathlib contributors supply complex analytic uniqueness and the implication
from complex differentiability to analyticity, `Complex.differentiableOn_dslope`,
the two one-sided principal-log limits on the negative real axis, interval FTC,
reciprocal-Gamma recurrence and the factorial/binomial and series-reindexing APIs.
The two general entire-function adapters added to SegmentPrimitive import Mathlib
only. Their uses preserve the original totalized integral values at the origin.

TauCeti's `continuous_regularizedIncompleteBeta`, through the existing project
normalization bridge in `DLMF.Statistical.IncompleteBeta`, supplies the incomplete-
Beta endpoint limit. The existing cylinder/Hermite and Tricomi integral cores
retain their previously documented TauCeti dependencies. No TauCeti source was
copied or adapted, and no exact DLMF result already in Mathlib was reproved here.


## Struve and Lommel forcing batch (2026-10-20)

The [15 admission removals](REVIEW.md#struve-and-lommel-forcing-2026-10-20)
use the DLMF statements and normalizations already recorded in the acquisition
ledgers. Mathlib's `Complex.regularizedHGFun` and its power-series radius and
analyticity theorems supply the underlying entire series. Reciprocal-Gamma
recurrence and the project's proved generalized coefficient recurrence give the
exact inhomogeneous second-order equation, without cancelling Gamma factors at
exceptional orders.

The ordinary solution formulas reuse
`DLMF.Bessel.eq_besselJ_besselY_of_ode`, whose accepted proof includes integer orders.
Mathlib's analytic and iterated-derivative calculus supplies linearity and local
congruence of the Bessel operator; the existing principal-power derivative fixes
the branch in the quadratic substitution. The Fresnel norm proofs use the
project's real/complex bridges and Mathlib's complex norm and real trigonometric
identities. No dependency was added, no TauCeti source was copied or adapted, and
no exact DLMF theorem already proved in Mathlib was reproved here.


## Four-track identity batch (2026-10-20)

The [58 admission removals](REVIEW.md#four-track-identity-proofs-2026-10-20)
use the DLMF statements and normalizations already acquired in this project.
The regularized Struve and Fresnel reductions use Mathlib's
`Complex.regularizedHGFun`, its coefficient definition, convergence radius and
power-series APIs, together with Gamma recurrence and the existing Bessel and
hypergeometric cores. The I/K basis theorem adapts the project's proved J/Y
Abel/Wronskian argument to the already proved modified Bessel Wronskian.

Mathlib's `Complex.hasSum_taylorSeries_of_entire` supplies the repeated-erfc
Taylor sum. The coefficient evaluation uses the project's proved
`parabolicCylinderU_iterated_deriv_10` and `parabolicCylinderU_zero`; it does not cancel a Gamma factor at
an exceptional parameter. The Fresnel primitive adapter uses
`Complex.hasSum_cos`, `Complex.hasSum_sin`,
`intervalIntegral.hasSum_integral_of_dominated_convergence`,
`intervalIntegral.integral_ofReal` and `integral_pow`. The logarithmic Gamma
half-order continuation uses the real fundamental theorem of calculus through
the existing straight-segment primitive adapter, and the proved complex erf
and Kummer identities. The Dawson transfer reuses the project's
`Real.dawsonF_eq_kummerM` through its established real/complex normalization
bridge and Mathlib's entire-function uniqueness theorem.

The associated-P/Ferrers-P recurrences reuse the project's regularized Gauss
contiguous relations; the Olver-Q equation uses their proved differential
equation and Mathlib's analytic chain and product rules. No dependency was
added, no TauCeti source was copied or adapted, and no exact DLMF theorem already
proved in Mathlib was reproved here. All 58 completed statements and 34 new
proved helpers were checked for absence of admitted dependencies.


## Finite Struve sums and Ferrers foundations (2026-10-20)

The [11 admission removals](REVIEW.md#finite-struve-sums-and-ferrers-foundations-2026-10-20)
retain the acquired DLMF normalizations and branch conventions. The finite
Struve identities reuse the project's Bessel and Struve derivative ladders,
Mathlib's factorial recurrences, finite-sum differentiation and complex powers.
The P order recurrences reuse proved regularized Gauss contiguous identities.

The regularized quadratic connection reuses the project's proved ordinary
quadratic formula and
`DLMF.Hypergeometric.analyticOnNhd_regularizedGaussHypergeometricFun_comp`, with the proved
`Complex.eq_of_differentiable_of_eqOn_pos_reals` adapter. Mathlib's
`Complex.differentiable_one_div_Gamma`, `Complex.Gamma_mul_Gamma_one_sub` and
positive-real logarithm identities supply the normalization and exceptional
parameter extension. The Ferrers-Q equation reuses the proved regularized
Gauss equation and Mathlib's complex derivative rules and real restrictions.

The lower-Gamma parameter proof uses the project's
`analyticAt_regularizedConfluent_comp` and Mathlib's reciprocal-Gamma
analyticity. Logarithmic monodromy uses
`Complex.exp_int_mul_two_pi_mul_I`. The lower trigonometric bridge uses the
proved `tricomiIncompleteGamma_hasSum_alternating`, the previously established factorial
decay bound and Mathlib's `HasSum.even_add_odd`.

No dependency was added and no TauCeti source was copied or adapted. Existing
Mathlib theorems are used through normalization adapters rather than restated
as newly acquired project results. All 11 completed statements and 16 new
proved helpers were checked for absence of admitted dependencies.

## Project-wide tier-A proof batch (2026-10-20)

These proofs use the project's own proved cores together with Mathlib's integral,
calculus, series, polynomial and complex-power APIs. They use the following pinned
TauCeti theorems by name, through imports; no TauCeti source was copied or adapted:

- `TauCeti.regularizedIncompleteBeta` and its `_def_of_mem_Icc`, `_symm`,
  `_eq_one_of_one_le` and `continuous_regularizedIncompleteBeta` lemmas, together with
  `TauCeti.integral_rpow_mul_one_sub_rpow` and
  `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow`. These give the incomplete-Beta
  quadratic substitution (8.17.22) and the related limits.
- `TauCeti.lowerIncompleteGamma` and `TauCeti.continuous_lowerIncompleteGamma`, for the
  zero limit of the upper-Gamma power bounds.
- `TauCeti.Real.erfc`, `erfc_def`, `hasDerivAt_erfc`, `tendsto_erf_atTop` and
  `tendsto_erfc_atTop`, for the Mills-ratio and horizontal erfc integrals.

The general interval-integral differentiation rule used for the Anger and Weber
functions is a short local proof from Mathlib's
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`. It does not
reuse the Selberg module's parametric-integral lemma.

## Shared-helper round (2026-10-20)

`DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean` is new project work built from
Mathlib's one-variable Cauchy integral formula and its dominated-convergence and
`fderiv` APIs. It includes a continuous form of Osgood's lemma. No code was copied from
other projects. The joint parameter holomorphy of the continued Gauss function, the
Struve Poisson integrals and the remaining helpers of this round reuse the project's
proved cores together with Mathlib. No new TauCeti theorem was adopted beyond those
listed for the tier-A batch.

## Blocker round (2026-10-20)

The new files `DLMF/Bessel/KIntegralRep.lean`, `YIntegralRep.lean`, `YSchlafli.lean`,
`Schlafli.lean`, `ProductIntegral.lean`, `NeumannSeries.lean`,
`DLMFMathlib/Analysis/ODE/PowerSeriesUniqueness.lean` and
`DLMFMathlib/Analysis/Asymptotics/WatsonRotated.lean` are new project work built on Mathlib
and the project's existing cores. No code was copied from other projects. From TauCeti,
`TauCeti.Contour.tendsto_integral_sinc_atTop` (the Dirichlet integral, from
`TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`) is used in the proof of
`struveH_integral_one_div_sq`. The WZ certificates for the two terminating identities in
`NeumannSeries.lean` were found with sympy; the identities themselves are proved in Lean.

## DLMF 13.11.3 (2026-10-21)

The branch-free form `regularizedHGFun_eq_besselExpansion` and the corrected Bessel form
`regularizedHGFun_besselJ_series` in `DLMF/Confluent/Series.lean` are original work. They use
Mathlib's formal power series derivative (`PowerSeries.derivative`) and
`PowerSeries.exp_mul_exp_eq_exp_add`, and the project's Neumann-series coefficient bounds
(`exists_norm_regularized0F1Coeff_le`, `exists_norm_recip_Gamma_add_nat_le`,
`norm_pochhammer_le_factorial_mul_exp`). The telescoping certificate was found by hand after a sympy
ansatz.

## Reciprocal-Gamma strengthening (2026-10-21)

`DLMF/Gamma/RecipGammaDeriv.lean`, `DLMF/Hypergeometric/LogConnectionsRecipGamma.lean` and the
`_recipGamma` theorems in the Confluent and Legendre files are original project work. They use
Mathlib's `differentiable_one_div_Gamma`, `one_div_Gamma_eq_self_mul_one_div_Gamma_add_one`,
`Complex.digamma` and `iteratedDeriv`. No code was copied from other projects.

## Infrastructure round (2026-10-21)

The new files `DLMFMathlib/Analysis/Asymptotics/AsymptoticInversion.lean`,
`DLMFMathlib/Analysis/Integral/Improper.lean`, the five `ToMathlib/Analysis/ODE/LiouvilleGreen*.lean`
files, `DLMF/ParabolicCylinder/SectorAsymptotics.lean`, `DLMF/ParabolicCylinder/UniformLG.lean`,
`DLMF/Legendre/IntegralTools.lean` and the scripts `scripts/DumpDLMF.lean` and
`scripts/dlmf_ledgers.py` are original project work. No code was copied from other projects.
The mathematical sources are F. W. J. Olver, *Asymptotics and Special Functions*, Chapters 6,
10 and 11 (Liouville–Green error bounds), and DLMF §§11.5, 11.7, 12.9, 12.10, 14.6, 14.12 and
14.17. They use Mathlib's formal substitution and compositional inverse of power series
(`PowerSeries.subst`, `PowerSeries.substInvOfIsUnit`), `HasFPowerSeriesAt`, interval and
improper integrals, and the `@[dlmf]` cross-reference attribute
(`Mathlib/Tactic/CrossRefAttribute.lean`, by Damiano Testa), whose environment extension the
dump script reads. The rotated-contour results reuse the project's
`DLMFMathlib/Analysis/Asymptotics/WatsonRotated.lean`.

## Upstream pointers (2026-10-21)

The `dlmf_upstream` pointers record, without reproving them, results of Mathlib (172 pointers,
among them the Gamma, Beta, digamma, Bernoulli, zeta, Hurwitz zeta, Chebyshev, Hermite,
hypergeometric-series, AGM and Jacobi theta developments) and of TauCeti (6 pointers: real
`erf`/`erfc`, the regularized incomplete Gamma and Beta functions, and the Beta integral in
`TauCeti/Analysis/SpecialFunctions`). Ownership of those results stays with their libraries.

## Round 6 (2026-10-21)

The new files `DLMFMathlib/Analysis/ODE/LiouvilleGreenFinite.lean`,
`DLMFMathlib/Analysis/Complex/StarPrimitive.lean`, `DLMF/Confluent/KummerDecay.lean`,
`DLMF/IncompleteGamma/RealIntegrals.lean`, `DLMF/Legendre/BoundaryAsymptotics.lean`,
`DLMF/ParabolicCylinder/UniformLG2.lean` and `DLMF/Struve/AsymptoticTools.lean`, and the proofs
added in this round, are original project work. No code was copied from other projects. The
mathematical sources are DLMF Chapters 6, 8, 9, 11–15, F. W. J. Olver, *Asymptotics and Special
Functions* (Liouville–Green theory from a finite endpoint), and N. M. Temme, *Asymptotic
Methods for Integrals*. The proofs build on Mathlib's interval and improper integration, Cauchy
integral and identity-theorem APIs, and on the project's earlier ToMathlib layers (Watson's lemma on
rotated rays, parametric holomorphy, asymptotic power series).

## Round 7 (2026-10-21)

The new ToMathlib files `Analysis/Complex/ZeroLocalization.lean`,
`Topology/Order/ZeroEnumeration.lean`, `Analysis/ContinuedFraction/Convergence.lean`,
`Analysis/Asymptotics/StationaryPhase.lean` and `Analysis/Complex/BarnesResidue.lean`, the new DLMF
tool files and the proofs of this round are original project work, with these uses of other
work:

- The Rouché theorem, argument principle and zero-count tools of TauCeti
  (`TauCeti.Analysis.Complex.Conformal`, `TauCeti.Analysis.Complex.ZeroCount`) are used in
  `DLMF/ErrorFunctions/ZeroTools.lean`; the helper `DLMF.Confluent.ErfZeros.count_eq_single` there is adapted from a
  private TauCeti lemma (`count_eq_single`), as credited in the module header.
- The primitive argument in `DLMFMathlib/Analysis/Complex/BarnesResidue.lean` follows the approach
  of TauCeti's Perron formula development (`TauCeti/.../Perron/Basic`), as noted in its docstring.
- The continued-fraction theory builds on Mathlib's generalized continued fractions
  (`Mathlib/Algebra/ContinuedFractions`).

The mathematical sources are DLMF Chapters 6–9 and 11–15, the classical Pincherle theorem on
continued fractions and minimal solutions, and F. W. J. Olver, *Asymptotics and Special
Functions*.

## Round 8 (2026-10-21)

The new ToMathlib files `Analysis/Calculus/DoubleZeroSqrt.lean`,
`Analysis/Complex/MellinBarnesSeries.lean`, `Analysis/Integral/PrincipalValue.lean`,
`Analysis/ODE/SturmCount.lean` and `Analysis/ODE/SturmDeformation.lean`, the new DLMF tool files
`Airy/ErrorBoundTools.lean`, `Bessel/SphericalSeriesTools.lean` and
`SphericalHarmonics/AdditionTools.lean`, and the proofs of this round are original project work,
with these uses of other work:

- `harmonicHomogeneous_orthogonal` (`DLMF/SphericalHarmonics/Basic.lean`) uses TauCeti's polar
  decomposition `TauCeti.integral_eq_integral_Ioi_integral_toSphere`
  (`TauCeti.MeasureTheory.Constructions.HaarToSphere`); its private helper `hhOrth_eval_smul` is
  adapted from TauCeti's `MvPolynomial.IsHomogeneous.eval₂_const_mul`
  (`TauCeti/RingTheory/MvPolynomial/Homogeneous.lean`), as credited in the module header and the
  docstring. It also uses Mathlib's line-derivative integration by parts and Euler identity for
  homogeneous polynomials.
- `MellinBarnesSeries.lean` builds on the project's `BarnesResidue.lean` (round 7).
- `SturmCount.lean` builds on the project's `SturmComparison.lean` (Beals–Wong, Theorems 3.3.3,
  3.3.4 and 3.3.6).

The mathematical sources are DLMF Chapters 6–14 and 18, F. W. J. Olver, *Asymptotics and Special
Functions*, and G. E. Andrews, R. Askey and R. Roy, *Special Functions* (§9.8 for the Gegenbauer
addition theorem).

## Round 9 (2026-10-22)

The new ToMathlib files `Analysis/Asymptotics/StieltjesRemainder.lean` and
`Analysis/Calculus/InverseSeries.lean`, the new DLMF files `Airy/StieltjesForm.lean`,
`Bessel/KMellin.lean`, `Bessel/SphericalProductTools.lean`, `Gamma/ShiftedLineBounds.lean`,
`Legendre/ZeroTools.lean` and `SphericalHarmonics/ZonalTools.lean`, and the proofs of this round are
original project work, with these uses of other work:

- `SphericalHarmonics/ZonalTools.lean` uses TauCeti's Poisson integral on the ball
  (`TauCeti.Analysis.Complex.PoissonIntegral.Ball`, `poissonKernelBall_reproduces`) and its Laplacian
  API (`laplacian_eq_sum_fderiv_fderiv_apply`).
- The Mellin inversion step for 7.7.13–14 uses Mathlib's `mellinInv_mellin_eq`; Stirling-type
  inputs use Mathlib's `Real.GammaSeq_tendsto_Gamma` and the project's Binet integral.

The mathematical sources are DLMF Chapters 6–12, 14 and 18, F. W. J. Olver, *Asymptotics and
Special Functions*, G. Nemes (2017) on the Airy error bounds (as cited in DLMF 9.7(iv)), and
G. E. Andrews, R. Askey and R. Roy, *Special Functions* (§§9.6–9.7 for the addition theorem and
Funk–Hecke).

## Round 10 (2026-10-22)

The new ToMathlib file `Analysis/Complex/LagrangeBurmann.lean`, the new DLMF files
`Confluent/ZeroTools.lean`, `Legendre/ZeroCounts.lean`, `Legendre/AdditionTools.lean`,
`Hypergeometric/AppellF4.lean` and `SphericalHarmonics/BesselAddition.lean`, and the proofs of this
round are original project work. They use Mathlib's Cauchy integral formula for derivatives,
circle integrals and `HasFPowerSeriesOnBall.exchange_radius`, Mathlib's maximum modulus principle
(for the Hurwitz-type step in the Saff–Varga argument), and Carlson's theorem from
`ToMathlib/Analysis/Complex/Carlson.lean` (maintained in `../lean-codes`).

The mathematical sources are DLMF Chapters 9, 10, 13, 14, 16 and 18, G. E. Andrews, R. Askey and
R. Roy, *Special Functions* (§4.16, Saff–Varga parabolic regions; §9.6), W. N. Bailey's product
formula for Appell's F4, and L. Brafman's generating function for Jacobi polynomials.

## Round 11 (2026-10-22)

The new ToMathlib file `Analysis/SpecificLimits/Pincherle.lean`, the new DLMF files
`Core/ZeroCounting.lean`, `ErrorFunctions/ZeroClassification.lean`,
`ExpIntegrals/TransformTools.lean`, `IncompleteGamma/BoundTools.lean`,
`Legendre/QAdditionTools.lean`, `Legendre/FourierTools.lean` and `Struve/BarnesTools.lean`, and the
proofs of this round are original project work. They use TauCeti's Rouché theorem
(`TauCeti.Analysis.Complex.Conformal.Rouche`) and its incomplete-gamma API
(`TauCeti.Analysis.SpecialFunctions.IncompleteGamma`: `lowerIncompleteGamma`,
`regularizedGamma`), and Mathlib's Abel limit theorem, Stirling-type Gamma bounds and dominated
convergence.

The mathematical sources are DLMF Chapters 6, 7, 8, 11, 13 and 14; H. Alzer's bounds for the
incomplete gamma function (DLMF 8.10.11); Pincherle's theorem on minimal solutions and continued
fractions; and Tannery's theorem.

## Round 12 (2026-10-22)

The new ToMathlib file `Analysis/Asymptotics/LaplaceSaddle.lean`, the new DLMF files
`Hypergeometric/SpecialValueTools.lean` and `OrthogonalPolynomials/InequalityTools.lean`, and the
proofs of this round are original project work. They use Mathlib's Stirling formula, change of
variables and dominated convergence, and the project's Watson lemma, inverse-series and
Barnes-lemma results.

The mathematical sources are DLMF Chapters 8, 9, 13, 14, 15 and 18; L. Lorch's inequality for
ultraspherical polynomials (18.14.7); Kershaw-type Gamma-ratio bounds; the cubic transformations
and special values of Gessel–Stanton and Karlsson cited by DLMF §15.4; Erdélyi's product
integral (15.6.9); and N. M. Temme, *Special Functions* (Laplace and saddle-point methods for
§8.11).

## Round 13 (2026-10-22)

The new DLMF files `Airy/SquareTools.lean`, `Hypergeometric/CubicTools.lean`,
`ParabolicCylinder/ContourTools.lean` and `Struve/LargeOrderTools.lean`, and the proofs of this
round are original project work. They use Mathlib's Gronwall inequality, Cauchy's theorem for
rectangles, circle integrals, the Beta integral and dominated differentiation, TauCeti's real
error function, and the project's Watson lemma, saddle substitution and Barnes residue results.

The mathematical sources are DLMF Chapters 8, 9, 11, 12, 13, 14 and 15; Goursat's cubic
transformations of the hypergeometric function; and the representation of Ai² as an integral of Ai
(Reid; DLMF §9.11 context).

## Duplication review (2026-10-22)

The shared scalar-series helpers in `DLMFMathlib/Analysis/Complex/ScalarSeries.lean` consolidate
the existing project proofs using the Mathlib contributors'
`FormalMultilinearSeries.ofScalars_series_injective`,
`HasFPowerSeriesAt.eq_formalMultilinearSeries`, and
`hasSum_sum_range_mul_of_summable_norm`. The regularized Gauss boundary limit now combines
the project's `hasSum_regularizedGauss_one` with Mathlib's
`Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`.

Both spherical-harmonic scaling helpers now import and apply the Tau Ceti contributors'
`MvPolynomial.IsHomogeneous.eval₂_const_mul` directly, from
`TauCeti.RingTheory.MvPolynomial.Homogeneous`, instead of repeating its proof.
The Poisson reproduction theorem reuses `zonal_poisson`, whose original Tau Ceti attribution
is retained. Gamma and Selberg integral holomorphy reuse the existing general
`Complex.differentiableOn_integral_of_locally_dominated` in `ToMathlib`.

## Parallel proof and reuse round (2026-10-24)

The lower incomplete-Gamma multiplication formula uses Mathlib's
`Complex.hasSum_taylorSeries_of_entire` and the project's existing regularized
confluent-hypergeometric derivatives. The associated Legendre degree derivative
reuses the existing regularized Gauss parameter-derivative series, generalized
from a real argument to its complex convergence disk.

The Stieltjes–Wigert orthogonality proof uses the Tau Ceti contributors'
`TauCeti.Probability.Distributions.LogNormal.Basic`, specifically
`integrable_pow_logNormalMeasure`, `integral_pow_logNormalMeasure`, and
`logNormalMeasure_eq_withDensity`, together with the project's finite q-binomial
identity. The little-q-Jacobi proof reuses the project's `QOrthogonalityTools`
moment and finite-sum lemmas. The q-Hahn proof reuses `DiscreteOrtho` finite
self-adjointness after proving the coefficient recurrence and Pearson balance.

The Goodwin–Staton proof reuses the project's Faddeeva Cauchy integral and
exponential-integral horizontal representation. Its passage to the positive
real axis uses Mathlib's dominated convergence theorem.

The incomplete-Gamma local inverse uses Mathlib's analytic inverse-function
theorem (`Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic`). Its global
inverse-series convergence uses `Complex.hasSum_taylorSeries_on_ball`; this last
result and the printed inverse-series coefficients still depend on the admitted
global inverse specification.

`DLMFMathlib/Analysis/ODE/SymmetricSquare.lean` generalizes the existing Airy
product calculation using Mathlib's derivative rules. It is original project
work and has no dependency on special-function modules.

The Meixner–Pollaczek moment proof reuses the project's two-Gamma Mellin–Barnes
integral and holomorphy estimates, the reverse Pochhammer basis from
`OrthogonalPolynomials/HahnMoments.lean`, and terminating Chu–Vandermonde. The
parabolic-cylinder product proof uses Mathlib's change-of-variables theorem for
the beta-integral initial value, the project's Gamma duplication/reflection formulas,
and the shared third-order uniqueness argument.

## Priority proof implementation (2026-10-24)

The global incomplete-Gamma inverse uses the Tau Ceti contributors'
`IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage` from
`TauCeti.Topology.Covering.Proper`, with Mathlib's covering-space lifting theorem
in `Mathlib.Topology.Homotopy.Lifting` and contractibility of convex sets. This
closes the global inverse specification left open in the preceding round and
removes the inherited admissions from the Alpha-series convergence and printed
coefficients.

The shared complex Chebyshev-series module generalizes the project's previous
real proof using Mathlib's Fourier reconstruction and rectangular contour
integral. Compact cylinder expansions and the real Chebyshev API reuse it.
The shared parameterized Taylor-coefficient module extracts the existing
hypergeometric coefficient proof and uses Mathlib's circle-integral Cauchy
formula and differentiation under an interval integral.

Whipple's terminating transformation follows from the project's proved Watson
q-transformation by a finite `q → 1` limit. The Askey–Wilson difference equation
uses the existing q-Pochhammer finite basis. Fixed-argument incomplete-Beta
asymptotics reuse the regularized hypergeometric coefficient and Gamma APIs.
Inverse-erf's convergent series reuses the existing TauCeti real inverse and
Mathlib's analytic inverse/Taylor theory. The real Bi′ bound uses the proved
Airy differential equation, Gamma initial values, and a polynomial envelope.

## DLMF Chapters 4, 16 and 17 acquisition and Elementary proofs (2026-10-24)

The new chapter modules follow the NIST DLMF, version 1.2.8. Their acquisition
ledgers record exact formulas, analytical prose, exclusions, parameter domains,
branch conventions and source corrections. Existing project results retain their
original proofs and now carry the additional DLMF references where appropriate.

The Elementary catalog points directly to Mathlib's complex logarithm, exponential,
power, trigonometric and hyperbolic APIs, inverse-function calculus, exact values,
series, products and integrals. It also adopts the Tau Ceti contributors' inverse
hyperbolic and orthogonality APIs from `Analysis.SpecialFunctions.Artanh`,
`Analysis.SpecialFunctions.Hyperbolic` and
`Analysis.SpecialFunctions.Trigonometric.Orthogonality`. The new proofs use those
APIs and Mathlib's interval fundamental theorem, argument bounds and derivative
uniqueness; they preserve the acquired theorem statements. The exact positive-root
Bessel correspondence reuses the project's proved half-integer Bessel formula.

Generalized hypergeometric functions reuse Mathlib's regularized series and radii,
the Tau Ceti contributors' regularized contiguous identity, and the project's
classical identities. Their continuation interfaces use the Tau Ceti contributors'
`Analysis.Complex.Conformal.Continuation.Basic`. Residue expressions use
`TauCeti.Analysis.Contour.Residue.Basic`, authored by Chris Birkbeck, retaining
its AINTLIB attribution. Meijer contour and logarithmic-sheet statements are new
acquisitions, with their proof obligations explicit.

The q-hypergeometric development reuses the project's q-Pochhammer, q-binomial,
Heine, q-Gamma, Jackson calculus and Bailey APIs. Checked upstream coverage also
uses Mathlib's complex Dedekind-eta transformation and ordinary binomial theorem.
Analytic continuation uses TauCeti's path-continuation API directly. The corrected
Karlsson and bibasic sums are checked against Gasper–Rahman's *Basic Hypergeometric
Series*, Eq 1.9.7, and Gasper's 1995 q-series lectures, Eq 4.1.23; exact rational
counterexamples to the printed DLMF versions are proved in Lean. The constant-term
correction in 17.14.E3 follows by expanding its displayed Jacobi numerator.

`DLMFMathlib/Analysis/ODE/Singularities.lean` and
`DLMFMathlib/Analysis/Complex/SeparatingContour.lean` supply general predicates using
Mathlib only. They have no admissions and no special-function dependency.

## Second parallel Chapter 4/16/17 proof round (2026-10-24)

The 92 Elementary proofs reuse Mathlib's principal logarithm and power calculus,
trig/hyperbolic inverse identities, exact values, limits and exponential estimates.
The ODE formulas use Mathlib's constancy theorem for zero derivatives on connected
open sets and ordinary derivative/product rules. Hyperbolic branch calculus reuses
the project's now-proved principal inverse-sine API through rotation, preserving
all cut and sign conditions.

The Chapter 16 coefficient and radius proofs use Moritz Doll's
`Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric` and Mathlib's Gamma,
polynomial and scalar-series APIs. Private finite-product normalization/ratio
lemmas are adapted with their 2026 Moritz Doll copyright and explicit attribution
in the module header and at use; the positive-degree divergence extension is local
work. The 0F1 adapter directly applies the Tau Ceti contributors' regularized
contiguous identity. The guarded principal-function definition has an explicit
old-definition equivalence under the retained continuation-existence admission.

The 28 q-series proofs reuse the project's QSeries shifted-factorial, Gaussian,
q-binomial and Jackson APIs and Mathlib's product limits and ratio-test series
convergence. The new generic qPhi summability proof preserves DLMF's integer phase
and its full convergence domains. No copied TauCeti proof or new axiom is introduced.

## Third parallel Chapter 4/16/17 proof round (2026-10-24)

`DLMFMathlib/Analysis/SpecialFunctions/Complex/LogBoundary.lean` adapts Michael
Stoll's 2023 Mathlib integral-remainder proof of `Complex.norm_log_sub_logTaylor_le`.
A compact-path inverse bound replaces its open-disk geometric bound. The source
retains his copyright and authorship. The six DLMF adapters use natural partial
sums, finite odd-term grouping and Mathlib's principal exponential-strip identities.

The complex binomial adapter directly reuses Mathlib's
`Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`, generalized binomial and
Pochhammer-polynomial APIs. Logarithm-sheet derivatives use
`iteratedDeriv_succ_log`; full complex-power derivatives use local derivative
congruence on the slit plane. The elementary limits, inequalities, primitives and
improper integral reuse Mathlib's power/log asymptotics, exponential remainder,
derivative rules and improper fundamental theorem. Complete trig/hyperbolic fibers
use Mathlib's sine/cosine equality and period APIs. Branch-set corrections use
explicit logarithm lifts and paired sinh/cosh identities, with no parameter loss.

Chapter 16 finite inversions reuse the proved local `pochhammer_one_sub_sub_mul` and
`pochhammer_ne_zero_of_le`, plus Mathlib's
`Nat.descFactorial_eq_factorial_mul_choose`. The integer-index Gamma bridge
extends `Complex.Gamma_add_nat_div_Gamma_eq`, handling shifted poles explicitly.
Odd Dixon follows from finite inversion; normalized bilateral Dougall reuses the
proved local `dougall_bilateral` and Mathlib's Gamma reflection formula without
strengthening lower-parameter exclusions. The raising operator uses Mathlib's
`iteratedDeriv_fun_mul`, `iteratedDeriv_fun_id` and analytic germ APIs. Nominal
order uses `Polynomial.natDegree_multiset_prod_of_monic` and `monic_X_add_C`,
including empty parameter multisets. No external proof body was copied.

The qPhi power-series/Taylor API directly uses Mathlib's
`FormalMultilinearSeries.ofScalars`, `le_radius_of_tendsto`, scalar-series
uniqueness and change-of-origin analyticity. Moving the proved `zero_phi_zero`
adapter from BasicSummations into Basic preserves its declaration and 17.5.E1
tag while avoiding an import cycle. The q-elementary expansions reuse the proved
Heine/Euler q-series, `HasSum.even_add_odd` and injective subsequences; explicit
q=0 cases preserve all original domains.

The Gaussian bridges reuse the proved QSeries finite q-binomial formula, local
q-Pochhammer reversal, the exact integer triangular identity and Mathlib's integer
power laws. No nonzero upper Pochhammer factor is canceled. Product continuation
applies analytic composition/division to the proved entire q-Pochhammer product,
then uses the pure Tau Ceti contributors' `ContinuesInside` germ adapter. Series
values are identified with the product on the convergent disk/germ only. No
TauCeti proof source was copied, and no new axiom or dependency was introduced.

## Fourth parallel Chapter 4/16/17 proof round (2026-10-24)

Hyperbolic real antiderivatives and derivatives use TauCeti's
`TauCeti.Analysis.SpecialFunctions.Artanh` (`Real.hasDerivAt_artanh`). The scaled
Dirichlet integral uses TauCeti's `TauCeti.Contour.tendsto_integral_sin_mul_div_atTop`
(`TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`). The two Chapter 16
Barnes residue theorems use `TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul`.
Appell double-series analyticity uses `TauCeti.Analysis.Complex.CauchyIntegralPolydisc`,
and `appell_continuation_unique` adapts the one-variable TauCeti arguments
`IsAnalyticContinuationAlong.eventuallyEq` and `eventually_eventuallyEq_iff_of_analyticAt`
to two variables, with inline attribution.

Within the project, the Lambert W Maclaurin series reuse the Lagrange–Bürmann theorem of
`DLMFMathlib/Analysis/Complex/LagrangeBurmann.lean` (`lagB_hasSum_iteratedDeriv`,
`lagB_hasSum_of_differentiableOn`). The new `DLMFMathlib/Analysis/Complex/TrigSeriesExtension.lean`
adapts the coefficient-uniqueness argument of the local `scalarSeries_unique_ball`.
The 0F1 product formula uses Chu–Vandermonde; the logarithm integrals
`integral_log_div_one_sub/add` reuse the local `DLMF.Polylog.Real.dilog_one` and
`dilog_neg_one`. Chapter 17 summations reuse the project's QSeries Heine transformation
and the Bailey-lemma API (`DLMF.Bailey.bailey_relation`, `watsonR`,
`bailey_limit_relation`); two private limit helpers in `BaileyPairs.lean` copy private
helpers of `DLMF/QSeries/Bailey.lean`. No other external proof body was copied.

## Chapters 20–23 acquisition (2026-10-25)

The theta chapter builds on Mathlib's `jacobiTheta₂` and `jacobiTheta` APIs
(`Mathlib/NumberTheory/ModularForms/JacobiTheta/*`: quasi-periodicity, parity,
differentiability, the functional equation) and the project's Jacobi triple product
(`DLMF/QSeries`). The Riemann theta chapter uses Mathlib's `Matrix.PosDef`, `Matrix.J`
and `Matrix.symplecticGroup`. The Weierstrass chapter is stated on Mathlib's `PeriodPair`
with its `weierstrassP`, `derivWeierstrassP`, `G`, `g₂`, `g₃` and differential equation
(`Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`), and the modular-function
section uses Mathlib's `ModularForm.eta` and `ModularForm.discriminant`. No external proof
body was copied.

## lean-codes as a Lake dependency (2026-10-25)

With the user's approval, the companion project lean-codes (Bastiaan J Braams; package
`LeanCodes`, path `../lean-codes`) is a Lake dependency. Its two former mirrors
(`ToMathlib/Analysis/Integral/Laplace.lean`, `ToMathlib/Analysis/Complex/Carlson.lean`) are
imported from it, and the Chapter 19 acquisition builds on its Carlson library: the
R-function, `carlsonRF`, `carlsonRG`, `carlsonRC`, Legendre-form bridges, duplication,
Landen/AGM, quartic reduction and asymptotics, formalized from B. C. Carlson, *Special
Functions of Applied Mathematics* (1977). Its proofs are used through imports, not copied.

## Proof round 1 for Chapters 19–23 (2026-10-25)

Chapter 19 proofs reuse the lean-codes Carlson library (Bastiaan J Braams, after B. C. Carlson)
through imports: `Carlson.hasSum_agmA_zero`, `Carlson.carlsonRE_eq_agm`,
`Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm` (AGM forms of E and K), `Carlson.R.Homogeneity`,
`Carlson.R.BinomialSeries` and `Carlson.RPolynomial.Generating` (19.19.2),
`Carlson.Elliptic.ReductionTables`, `Carlson.TwoVariable.GaussHypergeometric`,
`Carlson.TwoVariable.R.ElementaryValues` and the Landen modules. Chapter 23 uses Mathlib's
`PeriodPair.derivWeierstrassP_sq`, the Dedekind eta API and the level-one graded ring for the
discriminant; Chapter 20 uses Mathlib's `logDeriv_tprod_eq_tsum`, the Eisenstein-series summability
lemmas (`EisensteinSeries.summable_one_div_norm_rpow`, `r_mul_max_le`) and
`hasSum_mellin_pi_mul`; the Chapter 22 real bridges use `Mathlib.Analysis.ODE.ExistUnique`. The
polynomial certificates in the p = 3 cyclic identities of `DLMF/JacobiElliptic/Cyclic.lean` were
computed with the Singular computer-algebra system and are checked by Lean's `linear_combination`.
No external proof body was copied.

## Chapters 24–27 acquisition and proof round 1 (2026-10-25)

The Chapter 24–27 areas build on Mathlib's Bernoulli, zeta, L-series, arithmetic-function,
character, combinatorics and partition libraries (recorded with `dlmf_upstream` pointers); the
proofs use, among others, Mathlib's `Bernoulli.vonStaudt_clausen` (24.10.1), `LSeries_iteratedDeriv`,
`hasSum_mellin`, the Hurwitz-zeta functional equations, `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`
(the Catalan generating function), `DomMulAct.stabilizer_card` (multiset permutations) and Korselt's
criterion `Nat.IsCarmichael`. From the companion project lean-codes (Bastiaan J Braams),
`Pochhammer.PochhammerTransform` (`coeff_ascPochhammer`) is imported in
`DLMF/BernoulliEuler/RelatedNumbers.lean` (24.15.8) and `DLMF/Combinatorics/MathlibCoverage.lean`.
From TauCeti, `TauCeti.Combinatorics.Enumerative.Partition.Conjugate` (conjugate partitions) is
imported in `DLMF/Combinatorics/RestrictedPartitions.lean` (26.9). The coefficients of the
generating-function certificates for 24.14.8–10 were found with sympy and are checked by Lean's
`linear_combination`. No external proof body was copied.

## Proof round 2 for Chapters 24–27 (2026-10-25)

The round-2 proofs use, among others, Mathlib's `Equiv.Perm.decomposeFin'` (the Eulerian insertion
recurrence 26.14.8), `Ring.descPochhammer_smeval_add` (Vandermonde for falling factorials, 26.8.19),
the pentagonal number theorem in `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`
(26.10.7, 27.14.6), the harmonic-number bounds of `Mathlib.NumberTheory.Harmonic.Bounds` and the
zeta values of `Mathlib.NumberTheory.ZetaValues` (27.11.4, 27.11.6–7), the trigonometric series of
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Series` (24.11.5–6) and the binomial series of
`Mathlib.Analysis.Analytic.Binomial` (24.16.5–7). No external proof body was copied.

## Proof round 3 for Chapters 24–27 (2026-10-26)

From TauCeti, `TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant`
(`TauCeti.diagramSchurPoly_mul_alternant`, the Jacobi bialternant formula) is imported in
`DLMF/Combinatorics/PlanePartitions.lean` for MacMahon's box formula (26.12.4, 26.12.21), and
`TauCeti.GroupTheory.Perm.SwapFactors` (`Equiv.Perm.isLeast_card_sub_orbitCount`) in
`DLMF/Combinatorics/Permutations.lean` for the minimal transposition factorization (§26.13). The
round also uses Mathlib's `Chebyshev.psi_le_const_mul_self` (Mertens 27.11.8, 27.11.10), Euler's
sine product `EulerSineProd` (25.8.8), `Complex.hasSum_taylorSeries_on_ball` and the Tannery theorem
(25.2.4, 24.16.9), and `DifferentiableOn.isExactOn_ball` (the logarithm in 24.16.9). The
Rogers–Ramanujan partition identities 26.10.13–14 are derived from the project's own
`DLMF.Bailey.rogers_ramanujan_first` and `rogers_ramanujan_second`. No external proof body was copied.

## Ramanujan's τ and the prime number theorem (2026-10-26)

Ramanujan's τ (DLMF/NumberTheory/Partitions.lean, with the general Hecke recursion helpers in
DLMF/NumberTheory/HeckeOperators.lean): multiplicativity (§27.14(vi)), 27.14.19 and the congruence
τ(n) ≡ σ₁₁(n) (mod 691) (27.14.20) use TauCeti's
`TauCeti.ModularForms.LevelOne.DiscriminantEigenform`
(`TauCeti.ModularForm.discriminant_qExpansion_coeff_mul`,
`TauCeti.ModularForm.discriminant_qExpansion_coeff_prime_pow_add_two`) and Mathlib's
`CuspForm.exists_smul_discriminant_of_weight_eq_twelve` (E₁₂ − E₆² = cΔ, from
`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula`),
`ModularFormClass.qExpansion_coeff_unique`, `ModularForm.discriminant_qExpansion_coeff_one`,
`EisensteinSeries.E_qExpansion_coeff`, `ModularForm.qExpansion_pow`, `qExpansion_smul` and
`qExpansion_sub`.

The prime number theorem (DLMFMathlib/NumberTheory/PrimeNumberTheorem.lean; 27.2.3, 27.2.4,
27.12.1 and primes in arithmetic progressions, §27.11) specializes TauCeti's prime ideal theorem
and natural-density Chebotarev theorem to ℚ:
`TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem`
(`TauCeti.primeIdealTheorem`, `TauCeti.primeCount_univ_isEquivalent_div_log`,
`TauCeti.primeCount_eq_card`, `TauCeti.primeTheta_apply`, `TauCeti.primesLE`,
`TauCeti.mem_normLE`, `Rat.HeightOneSpectrum.absNorm_asIdeal`,
`Rat.HeightOneSpectrum.exists_absNorm_eq`) and
`TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent`
(`NumberField.Chebotarev.tendsto_primeCount_primesCongruent`), with Mathlib's
`Rat.HeightOneSpectrum.primesEquiv`, `natGenerator`, `prime_natGenerator` and
`Chebyshev.isBigO_psi_sub_theta_sqrt` (ψ(x) ~ x from θ(x) ~ x). No external proof body was copied.
The Möbius limits 27.11.13–27.11.14 (DLMF/NumberTheory/Asymptotics/MoebiusSums.lean) are derived
from `Chebyshev.psi_isEquivalent` there by Landau's elementary arguments.

## DLMF Chapters 1–2 admission proofs (2026-10-28)

The integral mean-value theorems in `DLMF.AlgebraicAnalytic.Calculus.OneVariable`
use Mathlib’s `exists_eq_const_mul_intervalIntegral_of_nonneg` and
`exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn`. The logarithmic-derivative
limit in `DLMF.AlgebraicAnalytic.Complex.Functions` uses
`TendstoLocallyUniformlyOn.deriv` and `logDeriv_fun_prod`.

The elementary Laplace-transform entries use the project’s complex Gamma integral and
Mathlib’s factorial values of `Complex.Gamma`. Analyticity uses the project’s
`Complex.differentiableOn_integral_Ioi_of_locally_dominated`; differentiation under the
integral uses Mathlib’s `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. The root
asymptotics in DLMF §2.2 use Mathlib’s `Asymptotics.IsEquivalent.rpow` and
`Real.isLittleO_log_id_atTop`.

The exponential Fourier cosine and sine entries specialize the proved Laplace entries in
`DLMF.AlgebraicAnalytic.Transforms.LaplaceTable`. The Mellin transform of `1/(1+x)`
specializes `DLMF.Gamma.mellin_one_add_cpow_neg` and Mathlib’s
`Complex.Gamma_mul_Gamma_one_sub`.

The Laplace transform of a derivative uses Mathlib’s improper-integral fundamental theorem
`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`. Higher derivatives follow by induction;
the periodic and antiperiodic rules use Mathlib’s
`intervalIntegral.integral_interval_add_Ioi` and translation invariance.

The holomorphy of improper parameter integrals uses the project’s
`Complex.differentiableOn_intervalIntegral_of_locally_dominated` and Mathlib’s
`TendstoLocallyUniformlyOn.differentiableOn`. The uniform integral M-test uses
`MeasureTheory.tendsto_integral_Ioi_zero` and
`intervalIntegral.integral_interval_add_Ioi`.

The general differentiation-under-the-integral API in
`DLMFMathlib.Analysis.Complex.ParametricHolomorphy` now exposes the Fréchet derivative and
commutes every complex derivative with integration, using Mathlib’s
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`. The finite-interval parameter
theorem in DLMF §1.10 uses this API. The Liouville, Schwarzian and product-solution
identities in DLMF §1.13 use Mathlib’s chain rules and `iteratedDeriv_fun_mul`. The Laplace
convolution theorem uses `MeasureTheory.integral_convolution`.

`DLMFMathlib.Analysis.MellinConvolution` adapts the logarithmic change of variables in
Mathlib’s `mellinInv_mellin_eq`, reuses `mellin_eq_fourier`, and applies
`MeasureTheory.integral_convolution` and `Integrable.integrable_convolution`. Both DLMF
Mellin-convolution conventions reuse this common proof; the reciprocal convention uses
Mathlib’s `MellinConvergent.comp_rpow`, `MellinConvergent.cpow_smul` and `mellin_comp_inv`.

## DLMF Chapters 1–2 follow-up proofs (2026-10-29)

The real Cauchy–Schwarz equality criterion in
`DLMFMathlib.Analysis.InnerProductSpace.CauchySchwarz` specializes Mathlib's
`norm_inner_eq_norm_tfae`. Its integral adapter uses `MeasureTheory.L2.inner_def`.
Integral Minkowski uses `MeasureTheory.eLpNorm_add_le`; strict integral
arithmetic–geometric mean uses `StrictConvexOn.ae_eq_const_or_map_average_lt`
with `strictConvexOn_exp`. The spectral identities reuse `HilbertBasis.hasSum_repr`,
the unitary-equivalence API and Mathlib's `L²` integral and norm formulas.

The Cauchy–Riemann converse uses Mathlib's
`differentiableAt_complex_iff_differentiableAt_real`. The contour-series theorem
uses pinned TauCeti's piecewise-`C¹` curve integrability API together with Mathlib's
`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`.

The exact Fourier transform of the two-sided exponential specializes
`TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs` from
`TauCeti.Analysis.Fourier.ExpNegAbs`. The improper sine-transform entry specializes
`TauCeti.Contour.tendsto_integral_sin_mul_div_atTop` from
`TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`.
The pinned TauCeti revision is `a049b4264d2cf4dbf4720796f844a3a3764914a5`.
The interval-indicator entries use Mathlib's exact elementary trigonometric integrals.

The new Mathlib-only `DLMFMathlib.Analysis.Asymptotics.IntegralComparison` integrates
little-o error bounds and reuses Mathlib's improper power integrals and power/logarithm
limits. Haar decay uses Mathlib's Riemann–Lebesgue theorem through the project's
Fourier-normalization adapter, and
`TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto`. The Mellin coefficient
identity differentiates the existing Gamma-product definition using Mathlib's
`Complex.differentiableAt_Gamma`, `Complex.Gamma_ne_zero` and `Complex.digamma_def`.


## DLMF Chapters 1–2, items 1–6 (2026-10-29)

The Fourier `L²` bridge in `DLMFMathlib.Analysis.Fourier.L2Compatibility` tests against
Schwartz functions and uses Mathlib's `Lp.fourier_toTemperedDistribution_eq`,
`ae_eq_of_integral_contDiff_smul_eq`, `VectorFourier.integral_bilin_fourierIntegral_eq_flip`
and `Lp.inner_fourier_eq`. The DLMF normalization and even/odd extensions give the project
pairings and convolution inversion. The half-line support module extends the indicator
and reflection APIs of Mathlib's `MemLp` theory.

Mellin and Stieltjes holomorphy reuse the project's locally dominated holomorphic-integral
API. Slit-plane domination specializes
`TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add` from
`TauCeti.Analysis.Complex.SlitPlane`. Weighted exponential integrability uses
`TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi` from
`TauCeti.MeasureTheory.Integral.Exp.Decay` and
`TauCeti.MeasureTheory.integrable_comp_abs` from
`TauCeti.MeasureTheory.Integral.Bochner.Basic`. The pinned TauCeti revision remains
`a049b4264d2cf4dbf4720796f844a3a3764914a5`.

The Gaussian entries use Mathlib's `fourierIntegral_gaussian`,
`integrable_cexp_neg_mul_sq`, `integrable_mul_cexp_neg_mul_sq` and the improper fundamental
theorem of calculus. Principal-power normalization reuses the existing local
`Complex.mul_ofReal_cpow_of_ne_zero`. Logarithmic Mellin entries reuse the logarithmic
coordinate adapter and the proved Laplace moments.

Repeated integration by parts uses Mathlib's
`intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt`. The Laplace remainder
then reuses `DLMF.AlgebraicAnalytic.laplaceTransform_iteratedDeriv` and
`norm_laplaceTransform_le`; exponential bounds for primitives use Mathlib's fundamental
theorem of calculus. Sector geometry uses compactness and metric thickenings, followed by
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` for the Ritt estimates.

The harmonic-number results reuse the existing Gamma Binet and digamma proofs. Their
partial-fraction remainder and its sign are exposed for reuse, without copying the
Gamma expansion. Power-sum estimates use Mathlib's integral-comparison and p-series APIs;
the oscillatory recurrence uses the project's existing summation-by-parts identity.

## Chapter 1–2 Fourier, Mellin and logarithmic Watson proofs (2026-10-29)

The Fourier-series pairings use Mathlib's `HilbertBasis.hasSum_inner_mul_inner`, Fourier
basis representation and interval-to-circle adapters. Smooth coefficient decay uses
Mathlib's `fourierCoeffOn_of_hasDerivAt` and TauCeti's `Function.Periodic.deriv` from
`TauCeti.Analysis.Calculus.PeriodicDeriv`. The complex Gaussian Poisson identity adapts
Mathlib's `Complex.tsum_exp_neg_quadratic` and Gaussian decay estimates.

Almost-everywhere Fourier inversion is proved by testing against smooth compactly supported
functions, using Mathlib's `ae_eq_of_integral_contDiff_smul_eq`, Schwartz inversion and
`VectorFourier.integral_bilin_fourierIntegral_eq_flip`. The Mellin pairings retain the
weighted `L¹` hypotheses via Mathlib's logarithmic-coordinate identity `mellin_eq_fourier`.
The logarithmic Watson proof uses Mathlib's Mellin differentiation criterion and
`Real.hasDerivAt_Gamma_of_pos` together with the project's existing Watson remainder bound.

The complex Frullani integral uses Mathlib's interval fundamental theorem of calculus,
Fubini theorem and complex exponential integral. Its Laplace-table applications reuse
TauCeti's `div_mem_slitPlane_of_re_pos` from `TauCeti.Analysis.Complex.SlitPlane`.
The fractional-kernel integrability criterion is transported from TauCeti's
`integrableOn_rpow_mul_one_sub_rpow_iff` in `TauCeti.Analysis.SpecialFunctions.Beta`.
Upstream proofs are imported directly; the new proof round introduces no copied upstream
proof or additional axiom.

## Chapter 1–2 kernel, power-sum and Laplace-ray proofs (2026-10-29)

The general-kernel Watson proof uses Mathlib's `integral_comp_rpow_Ioi_of_pos` and
`integrableOn_Ioi_comp_rpow_iff` for a positive power substitution, Mellin convergence
criteria and real-power asymptotics. It extends the project's proved Laplace remainder
estimate to stretched exponentials, then controls the original kernel by domination.

The power-sum expansion reuses the proved `DLMF.Zeta.riemannZeta_eq_eulerMaclaurin` and
the boundedness of periodic Bernoulli polynomials. Its coefficient adapters use Mathlib's
`Ring.choose_neg`, `Ring.choose_smul_choose`, Pochhammer evaluation identities and
`Complex.ofReal_choose`. A duplicate local real-to-complex binomial adapter was removed
in favor of that last upstream lemma. No admitted Hurwitz-zeta asymptotic is used.

The horizontal Laplace-ray formula uses Mathlib's `integrable_prod_iff`,
`integral_integral_swap`, `integral_exp_mul_complex_Ioi` and `integral_exp_mul_Ioi`.
Mathlib's Mellin convergence criterion proves integrability of the exponentially weighted
quotient from the existing endpoint limit and exponential-growth hypotheses.
No upstream proofs are copied and no new axiom is introduced.

## Later-chapter identities and series (2026-10-29)

The full-domain q-Gauss proof interpolates the already proved terminating q-Chu values
and applies Mathlib's `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.
The new geometric Newton-series module uses Mathlib's geometric-series estimates,
`Real.add_one_le_exp`, and locally dominated holomorphic-series API. The coefficientwise
classical limits use Mathlib's derivative of complex powers and finite-product limits.
The root-of-unity factorial identity evaluates Mathlib's `X_pow_sub_C_eq_prod` and uses
`Complex.isPrimitiveRoot_exp`; no polynomial factorization is reproved here.

The Whittaker–Buchholz proof reuses the existing regularized hypergeometric and Bessel
series, then uses Mathlib's locally uniform derivative convergence and analytic Taylor
uniqueness. The Lommel parameter limit combines the existing entire regularized-₁F₂
numerator with Mathlib's analytic divided differences and finite-shift Gamma recurrence;
vanishing on both polar hyperplanes supplies the double-pole cancellation.
The Carlson RC duplication formula specializes the existing RF duplication
formulas. The Weierstrass Fourier and sigma-product proofs reuse the proved local theta
logarithmic derivatives and products; differentiating the Fourier series uses Mathlib's
`Complex.hasSum_deriv_of_summable_norm` and the existing compact-uniform theta bounds.

The Narayana generating function uses Mathlib's Vandermonde identity and the project's
proved Catalan series transform. The Bernoulli Mellin–Barnes representation uses
lean-codes' `Complex.integral_vertical_eq_of_tail_bound` from
`ToMathlib.Analysis.MellinBarnes` and `Complex.abs_sin_mul_cosh_le_norm_sin_pi` from
`ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`, together with the already proved
Bernoulli moments of the hyperbolic secant kernel. Shared proofs are imported directly.

## Dougall, Lommel and Weierstrass proofs (2026-10-29)

The finite Dougall `₅F₄` proof reuses `DLMF.QHypergeometric.qbR4_six_rational`, Bailey's
proved polynomial unit-factor identity, and the existing q→1 finite-product limit lemmas.
The finite `₇F₆` proof reuses the project's proved Whipple and Saalschütz identities,
then applies Mathlib's continuity and limit uniqueness for removable parameter values.

The Lommel ODE reuses the preceding pole-cancellation/parameter-limit proof and
`DLMF.Confluent.continuousOn_dslope_param`. Joint regularized-hypergeometric continuity
uses lean-codes' `Complex.exists_uniform_norm_inv_Gamma_add_nat` from
`ToMathlib.Analysis.SpecialFunctions.GammaShiftBounds`; argument derivative limits use
Mathlib's locally uniform holomorphic convergence API. The general topological limit
lemmas are kept in a Mathlib-only support module. The Weierstrass cosecant series reuses
the local theta third-derivative identity and the existing half-period theta formula.
Upstream and shared results are imported directly; no dependency source is copied or edited.

## Analytic, elementary, elliptic and q-calculus proofs (2026-10-30)

The reversed finite and integral Minkowski inequalities use Mathlib's concavity of real powers,
power subadditivity, measurability and integral comparison. The winding-number adapter uses
TauCeti's absolutely continuous contour integrality and integral formula. The harmonic maximum
principles use TauCeti's strong maximum principle and subharmonic boundary comparison, imported
from their specific modules. The extended Möbius inverse reuses the existing finite inverse.

The hyperbolic bounds use Mathlib's derivative monotonicity, divided slopes, sine chord bound
and `Real.sin_arctan_strictMono`. The sine/cosh product proofs were moved, without duplication,
to `DLMFMathlib.Analysis.Complex.TrigonometricProducts`; their existing project interfaces are
wrappers, and the cosine product follows by rotation. These proofs use Mathlib's Euler sine
product and infinite-product convergence APIs. The cosecant-square partial fractions use
Mathlib's cotangent derivative, Eisenstein-series lattice summability and dominated convergence;
the hyperbolic version follows by rotation.

The symmetric elliptic proofs reuse existing permutation identities and lean-codes'
`Carlson.TwoVariable.carlsonRC_sq_eq` and `carlsonRC_mul_of_pos`. The Jacobi half-argument proof
uses the proved doubling and Glaisher identities. The real logarithmic dn integral uses
quarter-period reflection; the amplitude limit uses the proved sn modulus limit, real bridges,
the complete elliptic integral limit and the Gudermannian identity.
The RF–AGM bounds combine the existing RF–AGM identity with Mathlib's
`NNReal.agmSequences_fst_le_agm`, `agm_le_agmSequences_snd`, `min_le_agm`, `agm_le_max`
and `agm_pos`.

The q-Leibniz and origin derivative proofs use Mathlib's analytic divided differences,
`HasFPowerSeriesAt.dslope_fslope`, power-series composition and coefficient uniqueness. The
general q→1 derivative limit uses Mathlib's Taylor remainder estimate and finite-sum limit
rules, together with the project's finite-difference formula. The primitive-series lemma used
for the logarithmic cosine expansion likewise reuses Taylor coefficient uniqueness.
The normalized logarithmic cosh expansion uses the same primitive lemma and the proved
Bernoulli tanh series.
The negative q-product modular identity uses Mathlib's
`ModularForm.eta_comp_eq_csqrt_I_inv` from
`Mathlib.NumberTheory.ModularForms.Discriminant`, with q-product splitting and the principal
square-root value on the positive imaginary axis.

## Series, Carlson bounds and multivariate transformations (2026-10-30)

Termwise differentiation of scalar power series reuses Mathlib's formal multilinear series,
Cauchy–Taylor expansion, iterated derivatives and factorial–Pochhammer identity, together
with the existing local Taylor coefficient uniqueness lemma. The conditional Cauchy product
identity uses Mathlib's complex Abel limit theorem and the absolutely convergent Cauchy
product formula inside the unit disk. The real/imaginary binomial decomposition specializes
Mathlib's binomial theorem after splitting the finite sum by parity.

The normalized log-sinhc and log-tanhc series integrate the already proved Bernoulli
logarithmic derivatives with the shared primitive-series lemma. The log-cosh proof now uses
the same odd-series adapter. The tanh Frullani integral uses Mathlib's Frullani theorem,
real mean-value estimates and exponential integrability, with the existing complex tanh
derivative and TauCeti's real hyperbolic continuity.

The Carlson inequalities and negative-integer polynomial specialization import lean-codes'
proved `Carlson.Mean.StrictOrder`, mean inequalities, capacity estimates, Euler transform
and `regCarlsonR_natCast` interfaces directly. Existing symmetric-integral permutation and
normalization identities supply the bridges; no shared source is copied or edited.

The generalized hypergeometric asymptotic coefficient recurrence uses continuity of finite
products and sums and Mathlib's `Filter.Tendsto.limUnder_eq` on the distinct-parameter locus.
The Hurwitz zeta parameter Taylor expansion reuses the proved parameter holomorphy and
first derivative, Mathlib's iterated derivative rules and
`Complex.hasSum_taylorSeries_on_ball`. The Appell transformations apply the already proved
Gauss Pfaff transformation to each fiber, using the existing double-series conventions.
The arctangent boundary and exterior series reuse the local proved logarithmic odd-series
identities, retaining conditional convergence on the unit circle and the principal-branch
correction according to the sign of the real part.

## Power-series operations, logarithmic branches and Appell criteria (2026-10-30)

The reciprocal, logarithm and principal-power coefficient expansions use Mathlib's analytic
inversion, complex logarithm and power derivatives, and Cauchy–Taylor coefficients. Finite
coefficient convolutions identify the existing recursive definitions. The shared scalar-series
adapter replaces repeated convergence-radius arguments in coefficient uniqueness and termwise
differentiation. General derivative adapters remain in `DLMFMathlib` with Mathlib-only imports.

The logarithmic sine and tangent quotient series combine the existing Bernoulli cotangent
and tangent expansions with principal-branch estimates. The sine argument estimate uses
Mathlib's strict sine concavity and TauCeti's real hyperbolic tangent inequality; the tangent
quotient has positive real part on its strip. The cosh-square integral specializes the
already proved `DLMF.Gamma.integral_exp_div_cosh_rpow`, with Mathlib's Gamma recurrence and
reflection formulas handling the exact value and its exceptional zero parameter.

The elliptic amplitude derivatives reuse the existing path differentiation and symmetric
integral bridges, retaining boundary amplitudes and exceptional modulus values. The Appell
nonseparability witnesses use a general obstruction from the first four bivariate Taylor
coefficients. Explicit differentiation of dominated sums reuses the proved parametric
integral differentiation theorem and Mathlib's counting-measure integral APIs.
The sharper Horn G3 Gamma-pair bound uses the existing Gamma-shift estimates and weighted
binomial/factorial inequalities. Geometric bidisc domination then proves convergence at the
exact rational witness `x = y = 1/8` for the original nonintegral parameters.

## Inequalities, hyperbolic integrals, Appell PDEs and Jacobi epsilon (2026-10-30)

Cauchy's coefficient circle-integral formula reuses the shared scalar-series adapter and
Mathlib's `DifferentiableOn.hasFPowerSeriesOnBall` with Cauchy coefficients. Schwarz's
equality case uses Mathlib's affine characterization via divided slopes, including the
slope at the center. The finite Hölder converse uses a normalized dual vector and Mathlib's
conjugate-exponent and real-power identities. Power-mean bounds use positive weighted sums;
order comparison and equality use strict Jensen and lean-codes' proved
`Real.strictConvexOn_rpow_of_neg` from `ToMathlib.Analysis.Convex.NegativePower`. The shared
result is imported directly; the redundant local copy found during the audit was removed.

The two hyperbolic integrals reuse the proved Gamma digamma integral, series, reflection and
coth formulas. The exponential-sine/sinh proof also uses Mathlib's exponential Laplace
integral, sine bound and p-series summability to justify interchanging the sum and integral.
No new special-function integral is assumed to establish the norm bounds.

All four Appell PDE declarations use the shared mixed-series framework. Cauchy's estimate
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` supplies normal convergence
of derivative families; falling-factorial derivative formulas identify their terms.
Mathlib's `HasSum` operations and `Function.Injective.tsum_eq` convert coefficient recurrences
into differential equations. The generic support uses Mathlib only, and existing function
symmetry proofs now reuse coefficient symmetry lemmas.

The Jacobi amplitude expansion uses the proved real ODE derivatives and Mathlib's Taylor
remainder theorem. The epsilon integrals regularize `sn(x)/x` by divided slopes; evenness,
analytic derivatives and the AE fundamental theorem of calculus remove the singularity at
zero. Existing squared identities give the ds/cs corollaries from the ns identity.

## Hölder–Minkowski equality, inverse series, Horn PDEs and elliptic bounds (2026-10-30)

The finite and integral Hölder equality cases use Mathlib’s
`Real.young_inequality_eq_iff_of_nonneg` after normalizing the two power masses. The
Minkowski equality cases use strict convexity for `p > 1` and strict concavity for
`0 < p < 1`, together with finite-sum equality and
`MeasureTheory.integral_eq_iff_of_ae_le`. Zero vectors, almost-everywhere zero functions,
and arbitrary real proportionality constants are included. These normalization and
equality adapters are original project proofs.

The mixed Stieltjes formula combines Mathlib’s `integral_add_measure`,
`integral_finsetSum_measure`, restriction of Dirac measures, and the integral identity
for `withDensity`. A missing pair of parentheses in its former statement incorrectly
put the finite atomic contribution inside the Lebesgue integral. The corrected formula
matches its existing docstring; the round report includes a standard-axiom Lean
counterexample to the former transcription.

Euler’s arctangent series uses Mathlib’s integer Beta integral, dominated convergence,
and the existing principal-arctangent derivative and branch lemmas. The transformed
arctanh series follows by rotation and an explicit principal-logarithm identity. The
arcsine series uses lean-codes’
`ToMathlib.Algebra.Polynomial.PochhammerIdentities.ascPochhammer_eval_double` and
`Complex.hasSum_ascPochhammer_mul_pow_div_factorial` from `Pochhammer.BinomialSeries`.
The latter imports the proved pinned TauCeti binomial-series result. Absolute
summability at the boundary reuses the project’s proved
`DLMF.Hypergeometric.ordinaryHypergeometric_summable_of_mem_sphere` and
`pochhammer_three_halves_eq`; Mathlib’s `continuousOn_tsum` and `EqOn.of_subset_closure`
extend the identity to the closed unit disk. The even-series primitive adapter and
principal-branch continuity lemma are original adapters to Mathlib’s APIs. The arccosine
series on its shifted closed disk follows from the half-angle identity and the proved
arcsine series. The real cut segment is handled using the existing lower-bank limit
and principal square-root convention, without changing the stated domain.

The Horn G2/G3 PDE proofs reuse the existing bivariate normal-convergence and
coefficient-recurrence framework. Mathlib’s `Complex.Gamma_add_one` gives the Gamma
coefficient recurrences. Analytic coordinate derivatives and equality of mixed
partials use Mathlib’s Fréchet derivative APIs,
`ContDiffAt.isSymmSndFDerivAt`, `IsSymmSndFDerivAt.eq`, and `HasDerivAt.prodMk`.
Joint analyticity retains the existing project bridge to pinned TauCeti’s finite-
dimensional analyticity theorem; no upstream proof is copied.

The complete third-kind divergence limits use Mathlib’s integral comparison and
real-power asymptotics and the existing Jacobi complete-first-kind divergence.
The sharp incomplete-first-kind bounds import lean-codes’
`Carlson.Real.incEllIntFk_eq` from `Carlson.Elliptic.Standard`,
`Carlson.carlsonRF_capacity_lower_bound` from `Carlson.Elliptic.CapacityBound`, and
`Carlson.carlsonRReal_bounds_between_neg_sum_zero` from `Carlson.Mean.Bounds`.
The RF–RC inequalities use an original pointwise strict arithmetic/geometric mean
comparison and lean-codes’ `integral_lt_integral_of_ae_lt` from
`ToMathlib.Analysis.Integral.StrictMono`. The RG bounds at a zero argument use
`Carlson.carlsonRE_eq_compEllIntEk` from `Carlson.Elliptic.LegendreStandard` and
existing local exact values and complete-second-kind bounds. All shared results are
imported directly; their implementations and dependency pins are unchanged.

## L'Hôpital, hyperbolic inverse series, Carlson principal values and Appell reductions (2026-10-30)

The unbounded-denominator form of L'Hôpital's rule is an original project proof using
Mathlib's `exists_ratio_deriv_eq_ratio_slope`. Bounds on affine increments and fixed
anchors on either side of the puncture handle denominators tending to infinity in
absolute value, without assuming a limit for the numerator. The generic result is in
`DLMFMathlib.Analysis.Calculus.LHopitalInfinity`.

The principal square-root scaling adapter uses Mathlib's `Complex.sqrt_eq_real_add_ite`
and `Real.sqrt_mul`. It replaces repeated scaling arguments and supports the arcsinh
rotation and the near-one arccosh half-angle expansion. These proofs reuse the project's
proved closed-disk arcsine series and existing logarithm/cut-bank identities; the full
original boundary and principal-branch conventions are retained.

The negative-real Carlson RC principal value is computed from an explicit real
square-root/logarithm primitive. Mathlib's FTC and improper-integral APIs justify each
excised integral and the endpoint at infinity, including the original `x = 0` case.
Cancellation in the exact symmetric truncation proves the PV limit; the same formula
gives the two-sided RC divergence. The computation is original project work and adds
no new TauCeti dependency.

The four Appell germ reductions import lean-codes' `Carlson.TwoVariable.AppellF1`,
`Carlson.R.Homogeneity`, `Carlson.Elliptic.ReductionRelations`, and
`Carlson.TwoVariable.RPolynomial.Hypergeometric`. The key shared results are
`regCarlsonR_eq_regularizedAppellF1`, `regCarlsonR_mul_of_re_pos`,
`regCarlsonR_comp_equiv`, `numerator_pair_div_factorial`, and
`carlsonRPolynomialNumerator₂_eq_hypergeometric`. Existing local Gauss fiber sums and the
Euler transformation are reused. The germ and branch adapters and total-degree grouping
are original project proofs; shared results are imported directly without source copies
or dependency changes.

## Foundational `Basic` layer (2026-10-30)

The foundation reorganization relocates existing declarations without changing their
mathematical definitions, public names or namespaces. It adds the `DLMF.Basic` entry
point and separates foundational data from substantive theorem developments. Where
moving a definition exposes an indirect dependency, theorem clients import the
appropriate theorem module explicitly. The existing project normalizations and
complex-branch conventions are retained.

The private Mathieu adapter `dif_pos'` duplicated Lean's `dite_eq_left`; its three
uses now call that existing result directly. No upstream proof is copied, and no
new dependency or mathematical result is introduced by this reorganization.

## Review corrections and shared APIs (2026-10-30)

The review cleanup uses Mathlib's `Complex.sin_int_mul_pi` and `riemannZeta_four`
directly, and uses lean-codes' `Complex.ofReal_cpow_eq_exp` in place of local copies.
The exponential-decay integrability result is imported directly from
`TauCeti.MeasureTheory.Integral.Exp.Decay` (`TauCeti.integrable_exp_neg_mul_abs`).
No upstream proof is copied and no dependency pin is changed.

The primitive adapters derive continuity from Mathlib's `Differentiable.deriv`.
Norm summability of complex series follows from Mathlib's `Summable.norm`; the
`PowerSeries.HasSumAt` API uses the existing absolutely convergent Cauchy-product
results. The corrected symmetric-R expansion combines the project's existing Taylor
series with its Carlson homogeneity bridge, preserving the principal-branch condition.

Shared Wronskians, weighted differential operators and periodic Bernoulli/Euler
functions consolidate existing project constructions. The Jacobi shift compositions
and the finite-support Mathieu residual lemmas organize the existing exact proofs;
the special-function normalizations and trial-vector coefficients are retained.

## Fourier, special-function and integration proofs (2026-10-30, round g)

The distribution and Schwartz-space Fourier proofs specialize Mathlib's inverse Fourier
transform identities and explicitly account for the DLMF normalization. The iterated
line-derivative API in `DLMFMathlib.Analysis.Distribution.IteratedLineDeriv` adapts the
proved TauCeti test-function derivative commutation argument, with arbitrary real normed
source and target spaces. Polynomial differential operators use shared evaluation,
intertwining and pairing lemmas; the sign-distribution derivative uses Mathlib's improper
fundamental theorem of calculus. Differentiation of an improper parameter integral uses
Mathlib's dominated differentiation and uniform derivative-limit theorems. Integration
over normal planar and spatial domains uses Mathlib's Fubini theorem and measure-preserving
coordinate permutations; a single compact-region lemma treats coincident graph bounds.
The discriminant product formula reuses `TauCeti.discr_C_mul` and Mathlib's
`Polynomial.discr_prod_X_sub_C`.

The symmetric elliptic integral proofs use the proved `lean-codes` APIs
`Dirichlet.Average.TwoNode`, `Dirichlet.Average.Merge`, `Carlson.R.SlitDeriv`,
`Carlson.R.IntegralExercises`, `Carlson.Elliptic.Asymptotic`, `Carlson.Mean.Real`,
`Carlson.Elliptic.Applications`, and `Carlson.TwoVariable.R.ElementaryValues`.
The lemniscatic formulas first use a real quadratic substitution, then Carlson's
separate-variable identity principle on the right half-planes. Elliptic duplication and
addition formulas reuse the canonical node derivative and the first-kind identities,
with separate checks at zero arguments. The ellipse perimeter proof retains degenerate
and negative semiaxes. The general cosine-squared integral substitution is isolated in
`DLMFMathlib.MeasureTheory.Integral.Trigonometric`.

The q-series proofs reuse the proved local q-binomial, q-Gauss and terminating q-Chu
summations. The q-Laguerre orthogonality proof derives its own integrable moments from
q-product bounds and a scaling recurrence. The Jackson limit uses uniform continuity and
exact geometric partitions of the integration interval, with both orientations retained.
Matrix Laplace-transform analyticity uses the local dominated holomorphy API and the
proved TauCeti matrix square-root and finite-dimensional complex analyticity results.
The unit-argument contiguous hypergeometric recurrences use exact coefficient telescopes
and the existing Gamma-ratio asymptotics; their endpoint normalization does not assume
existence of hypergeometric analytic continuation.

The Hermite oscillator equation and Hilbert basis adopt
`TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator` and
`TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis` after an explicit
normalization equality. The square-root branch obstruction uses Mathlib's constancy of a
continuous map from a connected space into a discrete finite set. The Stokes transition
limit uses Mathlib's exponential Taylor remainder. The corrected Struve relative bound
uses the proved regularized series, Gamma recurrence and Mathlib's exponential series;
strictness comes from the quadratic coefficient. The terminating Lommel formula extends
the proved degree recurrence through removable parameter singularities using the existing
parameter-limit API. The exact value of the second zeta derivative at zero follows from
the proved reflection equation, regular part at one and digamma/polygamma values.

The multiple-series formula for `k! ζ(k+1)` combines Mathlib's positive logarithmic series,
finite products of sums, and one-dimensional Jacobian theorem. Its logarithmic involution
transforms the already proved Mellin integral for zeta. The small-first-variable elliptic
asymptotics use the proved duplication formulas in the coordinate `sqrt x` and Mathlib's
analytic Taylor remainder; their common node derivative, root product and first-kind
parametrization are shared helpers. The Poisson-kernel tail bound uses exact domination by
an integrable rational kernel.
The final even-zeta summation uses the proved Bernoulli-cotangent representation of ζ(3),
reflection and cotangent duplication for a quadratic moment, and dominated integration
of the existing generating series. That moment is isolated in `DLMF.Zeta.CotangentMoments`.

## Proof round 3 of 2026-11-02

The series for the Bernoulli numbers (DLMF 24.8.6–24.8.8, `DLMF/BernoulliEuler/Series.lean`)
rest on Mathlib's level-one Eisenstein series: the modular transformation
`E_k(-1/τ) = τ^k E_k(τ)` and the `q`-expansion `EisensteinSeries.q_expansion_bernoulli` from
`Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion`. Jacobi's Lambert series for
`θ₃⁴` (`DLMF/NumberTheory/ThetaFourthPowerLambert.lean`, the analytic input for the
four-square formula of §27.13(iv)) uses Mathlib's divisor-sum rearrangement
`Mathlib.NumberTheory.TsumDivisorsAntidiagonal`.

## Proof round 4 of 2026-11-02

The integrals over the triangle in
`DLMF/GeneralizedHypergeometric/Appell/TriangleDirichlet.lean` rest on the complex Dirichlet
beta integral of lean-codes (`Dirichlet.Beta.Complex.Integral`). The integral representations
24.7.7–24.7.10 (`DLMF/BernoulliEuler/IntegralKernels.lean`) use Mathlib's Fourier series
`hasSum_one_div_nat_pow_mul_cos` and `hasSum_one_div_nat_pow_mul_sin`. The derivative formula
25.11.23 (`DLMF/Zeta/Hurwitz/ValuesAndDerivatives.lean`) uses Mathlib's `hurwitzZetaOdd_one_sub`
and `ZMod.LFunction` API together with the project's `DLMF.Gamma.polygamma_eq_hurwitzZeta`. No
external proof body was copied.

## Proof round 5 of 2026-11-02

Gauss's transformation 19.8.18–19.8.19 (`incEllInt_gauss`,
`DLMF/EllipticIntegrals/Quadratic.lean`) rests on the Landen transformations
`Carlson.carlsonRF_landen` and `Carlson.carlsonRG_landen` of lean-codes. The Abel means of Fourier
integrals in `DLMF/AlgebraicAnalytic/Summability/Integrals.lean` use TauCeti's
`TauCeti.Analysis.Fourier.ExpNegAbs`. No external proof body was copied.

## Proof round 6 of 2026-11-03

The quintuple product 17.8.3 (`DLMF/QHypergeometric/QuintupleProduct.lean`) takes its four base
cases from Mathlib's pentagonal number theorem (`Mathlib.Combinatorics.Enumerative.Pentagonal`).
The `L¹` approximate identity in `DLMFMathlib/MeasureTheory/Integral/ApproximateIdentity.lean`
uses TauCeti's `TauCeti.MeasureTheory.Function.Lp.Translation`. The real form of 20.9.3
(`symmetricEllipticRF_jacobiTheta`) uses the Carlson `R_F` of lean-codes. Apéry's series 25.6.9 follows
the telescoping argument of A. van der Poorten, *A proof that Euler missed*, Math. Intelligencer
1 (1979); Perron's and Pincherle's theorems in
`DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean` follow the classical proofs. No
external proof body was copied.

## Proof round 7 of 2026-11-03

The variation formula 1.4.34 (`eVariationOn_eq_integral_norm_deriv`) uses TauCeti's metric
derivative (`TauCeti.MeasureTheory.Function.MetricDerivative.Variation`). The convergence of the
incomplete-Beta continued fraction 8.17.22 uses Perron's and Pincherle's theorems from the
previous round. The 3j and 6j recursions and the Heun kernel identities were found with sympy and
checked by `ring`. The bound 14.15.1 uses `isBigO_gaussHypergeometricCoeff` of the Carlson development of
lean-codes, and 17.7.23 uses Mathlib's Lagrange interpolation (`Lagrange.coeff_eq_sum`). No
external proof body was copied.


## Olver asymptotic proof development

The singular-endpoint Liouville–Green proofs in
`DLMF/AsymptoticApproximations/ODE/LiouvilleGreen.lean` follow F. W. J. Olver,
*Asymptotics and Special Functions*, corrected 1997 edition, Chapter 6, §§2–3,
pp.193–200, and the Volterra estimates in §10, pp.218–220. The general interval
modules under `DLMFMathlib/Analysis/ODE/` implement factorial Picard bounds,
Wronskian uniqueness and dominant-solution normalization. They reuse Mathlib's
calculus and interval-integral API and the project's proved halfline Volterra pattern.

The singular Darboux proofs and the Legendre comparison follow Olver, Chapter 8,
§§9–10, pp.310–313. Their boundary-limit argument uses Mathlib's dominated convergence
and Riemann–Lebesgue theorem, with new integrable chord majorants and exact Laurent
coefficient identities. Principal-power normalization of the Legendre factors uses
`TauCeti.ofReal_mul_cpow`; the error in replacing the Gamma quotient by its leading
power uses the project's proved shifted Stirling expansion.

The Laplace coefficient development follows the change of variable and series reversion
in Olver, Chapter 3, §§7–8, pp.81–87. The general binomial and ramified-power-series
modules preserve the possibility of nonconvergent asymptotic series. Formal
Lagrange–Bürmann extraction uses Mathlib's power-series substitution and differentiation
APIs. No external Lean proof body was copied.

The book-acquisition integration reuses TauCeti’s
`Complex.mul_norm_add_le_norm_add_ofReal` for the slit-plane translation
estimate; the local adapter retains its original hypotheses.

The AAR acquisition reuses pinned TauCeti's `SU2.symPower` and its irreducibility/
classification theorems, the harmonic-polynomial decomposition and sphere APIs,
and Mathlib's `MulChar`, Gauss/Jacobi sums, partitions, Laurent polynomials and
formal power series. The proved least-common-multiple growth adapter uses the
existing `Chebyshev.psi_isEquivalent` prime-number-theorem adapter and Mathlib's
`psi_eq_log_lcmUpto`. New source-target admissions do not supply upstream proofs.

The book-acquisition noncentral chi-square bridge directly imports
`TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq`;
`DLMF.Statistical.Real.cdf_noncentralChiSquaredMeasure_eq_marcumP` reuses
that theorem without copying its proof. Normal, gamma and chi-square
distribution coverage is recorded directly against the upstream APIs.

The Jacobi-sum magnitude proof in
`DLMFMathlib/NumberTheory/JacobiSum/Norm.lean` adopts pinned TauCeti's
`TauCeti.norm_gaussSum` together with Mathlib's
`jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`; no upstream proof body is copied.
The AAR Dirichlet-boundary audit reuses TauCeti's proved
`DirichletCharacter.tendsto_sum_Icc_div_LFunction_one`, preserving its ordered
cutoff limit. Chebyshev minimax and equality coverage reuse Mathlib's
`Polynomial.Chebyshev.leadingCoeff_le_of_forall_abs_le_one` and
`coeff_eq_iff_of_forall_abs_le_one` directly. The finite Vandermonde recurrence,
positive diagonal kernel, squared-norm product, q-polynomial initial values and
uniform Fejér approximation are local proved adapters to their canonical APIs.

The elliptic-book additions surveyed in `BookAcquisition-Elliptic.md` draw on the nine
elliptic-function references in `References/`, particularly Lang Chapter 1 §5 and
Chapter 2, Chandrasekharan Chapter IV §3, Lawden §§8.9 and 8.11, and Koecher–Krieg
Chapter I §§5–7. The lattice-specific multiplier, divisor and prescribed-residue proofs
are local; the multiplier-ring definition itself is TauCeti's `AddSubgroup.multiplierRing`,
used directly.
The lattice-curve maps, division-point count and scalar-automorphism classification
reuse pinned TauCeti's `PeriodPair.weierstrassPointEquiv`, explicit
`torsionEquivCoordinates`, lattice classification and invariant homogeneity formulas.
The zeta bridge uses uniqueness of Mathlib/TauCeti lattice sums and reuses TauCeti's
additive `quasiPeriod` API. No upstream proof body is copied.

The theta-book additions in `BookAcquisition-Theta.md` draw on Igusa's *Theta Functions*,
Mumford's *Tata Lectures on Theta I–II*, and Beals–Wong's *Explorations in Complex
Functions* and *More Explorations in Complex Functions*. The PDFs are read from the
sibling CKMA reference collection. The theta section spaces and higher-order functions
follow Mumford I, Chapter II, Definition 1.2 and Proposition 1.3; the characteristic
counts follow Mumford I, Chapter II, §3 and Igusa, Chapter V, §6.
Joint entire analyticity directly reuses pinned TauCeti's
`ContinuousOn.analyticOnNhd_of_differentiableAt_update` from
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`, combined with the project's existing
convergence and coordinate derivative API. The addition identities use the project's
proved characteristic addition formula. Genus-one meromorphy uses Mathlib's local
meromorphic quotient API. No upstream proof body is copied.

The exponential-tail stability proofs use Mathlib's exponential-series summability,
`NormedSpace.expSeries_div_hasSum_exp` and the ordered-tail limit API. Their Gamma
interpretation uses the project's proved finite formula for the regularized Gamma
function. The exponential-integral remainder proofs use the project's proved
generalized-exponential-integral expansion, positivity and first-omitted-term bounds;
the converging-factor coefficient equations use the finite polynomial resolvent.
The Gamma ratio characterization uses Mathlib's `Real.GammaSeq_tendsto_Gamma`.
The digamma residue proof combines TauCeti's
`Complex.hasDerivAt_inv_Gamma_neg_nat` with Mathlib's
`AnalyticAt.tendsto_mul_logDeriv_simple_zero`.
The polynomial resolvent proofs use Mathlib's iterated derivatives, telescoping sums
and degree decrease. The partial-fraction numerator proofs use Mathlib's
`Finset.prod_erase_mul`, `Polynomial.coeff_prod_of_natDegree_le` and
`Polynomial.prod_X_sub_C_coeff_card_pred`, retaining the original ring hypotheses.
The joint theta proofs use Mathlib's Gaussian majorants, uniform series convergence
and `hasFDerivAt_jacobiTheta₂`, together with pinned TauCeti's
`DifferentiableOn.analyticOnNhd_of_finiteDimensional`. Termwise differentiation for
the heat equation uses the project's proved locally dominated holomorphic-series API.

The canonical Gaussian-weight proofs identify the weights from the project's proved
Gaussian quadrature theorem with Lagrange integrals. They reuse Mathlib's Lagrange
basis and polynomial integration APIs and the project's orthogonal-basis coordinate,
Christoffel–Darboux and squared-norm identities. Explicit recurrence coefficients use
the same proved multiplication-by-X coordinate API.
Cornu-curve geometry uses the project's canonical Fresnel derivatives, Mathlib's
Euclidean norm and trigonometric identities. Strict erfc bounds reuse the existing
Stieltjes integral proof, strengthened by strict positivity of that integral;
asymptotic-term divergence uses Mathlib's Pochhammer and growth APIs.
The Euler transformations use the polynomial Laplace integrability helper in
`DLMFMathlib.Analysis.Integral.PolynomialExponential`, proved by polynomial induction
from pinned TauCeti's `integrableOn_pow_mul_exp_neg_mul_Ioi`. Its factorial coefficients
use TauCeti's exact monomial Laplace moments. The Gibbs peak proof uses the exact
trigonometric derivative and Mathlib's monotonicity criteria.
The Heun termination and accessory criteria are algebraic consequences of the
project's proved coefficient recurrence. Creative telescoping uses Mathlib's
finite-support sums, reindexing by integer translation, and integer-interval telescope;
the infinite-support result retains the specified ordered limits. No external proof
body is copied in these additions.

The Euler-equation proofs use Mathlib's principal complex power/logarithm derivatives,
analytic differentiation, and the chain rule for arbitrary analytic logarithm branches.
The continuant determinant recurrence adapts the last-row and last-column expansions in
Mathlib's private `CartanMatrix.extendPath_det` and `CartanMatrix.extendPath_minor`
proofs in `Mathlib.LinearAlgebra.Matrix.Cartan.Basic`; the adaptation allows arbitrary
complex diagonal and subdiagonal coefficients. Recurrence uniqueness uses Cramer's
formulas and two-step induction. Miller convergence and its certified relative-error
bound use Mathlib's ordered partial-sum limits, filter algebra and norm inequalities.
Laguerre continuation uses the project's proved classical Laguerre identities and
parameter-analyticity API, with Mathlib's finite-sum and iterated-derivative calculus.
Mathieu second-solution normalization limits use the project's proved joint fundamental
solution and eigenvalue continuity, and Mathlib's continuity of parameter-dependent
interval integrals. No external proof bodies are copied for these analytic additions.

The analytic fundamental-pair theorem combines the project's proved `ODE.eqOn_of_ode`
with Cramer's formulas; Euler solution bases reuse the proved power/logarithm equations
and Wronskians. Finite Fuchsian pole proofs use Mathlib's analytic finite sums,
quotient germs and filter algebra. Turning-point normalization uses Mathlib real-power
integrals; the local Liouville amplitude uses a principal power of a normalized analytic
germ near one, selecting either prescribed square-root branch.
Laguerre Rodrigues uses Mathlib's Leibniz formula, iterated complex-power derivatives,
Pochhammer identities and factorial identities. Jacobi-to-Laguerre convergence uses
finite binomial sums, the project's normalized Pochhammer limit and Mathlib's holomorphic
locally uniform derivative convergence. Jacobi endpoint and reflection identities use
finite-sum isolation and reversal, including exceptional complex parameters.
Euler coefficient composition uses Mathlib's `Finset.sum_choose_succ_mul`; its difference
formula uses `fwdDiff_iter_eq_sum_shift`. Aitken estimates combine an exact difference
quotient with the original asymptotic remainders and bounded inverse coefficients.
Power-majorant integrability uses Mathlib's
`LocallyIntegrableOn.integrableOn_of_isBigO_atTop` and its real-power integrability API;
the little-oh tail estimate integrates the uniform bound with the exact real-power tail
integral. No external proof bodies are copied in these additions.

The logarithmic Bessel bridges use Mathlib's `Complex.log_mul_ofReal`,
`cpow_def_of_ne_zero` and `exp_log`, retaining the defining integer-order second-kind
limits pointwise. First-kind rotation and monodromy use exact exponential identities;
coefficient recurrences use the project's Pochhammer API. Argument monotonicity uses
proved Bessel derivatives and positivity with Mathlib's real restriction and derivative
sign criteria. The half-order magnitude identity uses the proved half-integer J/Y formulas.
Continued Jacobi identities use parameter analyticity of finite polynomial sums, the
project's proved classical identities and exact Pochhammer cancellation. Rodrigues uses
Mathlib's iterated Leibniz, complex-power and real-restriction calculus with positive bases.
The Mobius-Euler identities use Mathlib quotient/exponential chain rules and the proved
analytic fundamental-pair theorem, preserving the supplied logarithm branch.
Primitive comparison extends the project's continuous comparison proof to functions
integrable on each finite interval. It uses Mathlib's interval-integral norm estimate,
adjacent-interval splitting and exact real-power/inverse integrals. The former continuous
little-oh comparison now follows from the general interval-integrable theorem. No external
proof bodies are copied in these additions.


The lifted-cylinder analyticity and Poisson integral proofs import
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`. They reuse
`ContinuousOn.analyticOnNhd_of_differentiableAt_update` (Osgood),
`TauCeti.analyticAt_circleIntegral` for joint divided slopes, and
`TauCeti.analyticAt_integral_smul` for the compact weighted integral. The sine-quotient
completion combines those results with Mathlib's divided slopes and exact sine derivatives.
The lifted recurrences and equations use the project's proved principal-branch calculus,
analytic continuation and these joint completions. Integer half-turn continuation uses
Mathlib's integer-indexed Chebyshev identities and density. K order monotonicity uses the
project's proved real integral with Mathlib's hyperbolic cosine inequalities.

The Jacobi circle formula uses `TauCeti.iteratedDeriv_comp_mul_left` from
`TauCeti.Analysis.Calculus.Deriv.Second`. General-contour Schlafli uses the proved iterated
Cauchy formula in `TauCeti.Analysis.Contour.Cauchy.HomologyFormula` and winding outside the
filled hull from `TauCeti.Analysis.Contour.Winding.UnboundedComponent`. Generating
coefficients use the project's proved Jacobi series and finite polynomial continuation.
The Jacobi multiplication matrix follows from the proved recurrence and orthogonality.
Chebyshev uniform convergence uses Mathlib's summable uniform majorant criterion, and
Charlier's generating series uses Mathlib's binomial series and Cauchy products.

The Euler and Fuchsian infinity proofs use Mathlib's inverse derivative, analytic germs,
filter limits and Liouville theorem. Primitive asymptotics reuse the project's existing
power-tail integration estimates. Euler transformation uses Mathlib's antidiagonal
summation equivalence, geometric binomial sums and absolutely summable double-series
rearrangement. The convergent inverse-power helper uses Mathlib's geometric tail and
`HasSum.norm_le_of_bounded`; the finite-point counterexample adds the project's flat
exponential to the geometric rational expansion. These additions import upstream results;
no external proof bodies or library files are copied.


The Bessel convergence proofs use Mathlib's Weierstrass majorant criteria,
`tendstoUniformlyOn_tsum` and `tendstoUniformly_tsum_nat`, the compact-tube lemma
`IsCompact.eventually_forall_of_forall_eventually`, and symmetric finite-cutoff convergence.
The factorial majorant reuses the project's proved regularized 0F1 norm bound. Uniform
nonvanishing combines its joint continuity with the project's proved existence and
monotonicity of the first J zero. No new Bessel dependency is copied or mirrored.

The interior bounded-variation cosine-kernel result reuses the project's proved one-sided
Dirichlet-Jordan kernel theorem and Mathlib's BV composition and interval-integral APIs.
Chebyshev convergence follows by the cosine substitution and exact Fourier coefficient
normalization. Complex Legendre Laplace uses integration by parts and the Legendre
recurrence; its growth bound uses the exponential convex combination. The unrestricted
circle formula combines the proved normalized Jacobi coefficient identity with Mathlib's
analytic identity theorem and Cauchy derivative formula. Complementary Mehler reflects
the project's proved Dirichlet-Mehler formula using polynomial parity.

The Fuchsian classification imports `TauCeti.Contour.eqOn_sum_div_sub_of_tendsto` from
`TauCeti.Analysis.Contour.PolarPart.PartialFraction`. Its simple-pole identification is
applied after analytic divided-slope removal of double poles. Entire representatives,
coefficient decay and ordinary infinity use Mathlib's analytic germs, meromorphic orders,
removable singularities, inversion limits and Liouville theorem. Papperitz's rational
identity is proved algebraically from the infinity moment conditions.

Compatible-scale products reuse the project's proved formal power-series multiplication
and Mathlib's antidiagonal coefficient formula. Elementary Laplace remainders import
`TauCeti.integral_Ioi_exp_neg_mul_mul_cos` from
`TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower`, and the natural-power Gamma
moments from `TauCeti.MeasureTheory.Integral.Exp.Decay`. They reuse the project's finite
Stieltjes identity; strict bounds follow from positive integrals, and factorial divergence
from Mathlib's exponential-series coefficient decay. Quantitative inverse error uses
Mathlib's intermediate-value theorem, real-power continuity and equivalent quotients.
The explicit asymptotic counterexamples use the proved flat-exponential comparison,
Mathlib's logarithmic sequence limits and exact trigonometric and exponential identities.
These results import upstream APIs; no external proof bodies are copied.

The general Laplace majorants use Mathlib's exact real-power Gamma integral, integrability
of real powers times a decaying exponential, and Bochner-integral norm comparison. The
local result splits the integration domain and keeps its actual absolute tail. The phase-gap
result transfers the assumed baseline integrability by a bounded measurable exponential
multiplier, without additional measurability or completeness assumptions.


The normalized Bessel Poisson-cosine representation and weighted-ray analyticity use
`TauCeti.analyticAt_integral_smul` from
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`. Weighted-ray differentiation also uses
`TauCeti.hasFDerivAt_integral_smul_of_analyticAt` from that module. The Bessel tail bound
uses Mathlib exponential-tail estimates and the project's regularized hypergeometric
series. The sharp complex bound combines the proved Poisson formula with Mathlib's
`Complex.norm_cos_le_exp_abs_im`; the half-order endpoint uses the exact cosine formula.
Dini-zero reality and orthogonality reuse the project's proved Sturm and Lommel identities.

The analytic turning-point coordinates use Mathlib's power integrals, analytic divided
slopes and inverse-function theorem, together with the weighted primitive API. All complex
powers are applied to germs normalized at one. The inverse helper uses Mathlib's local
injectivity for a nonzero strict derivative. No branch or normalization is changed.

The Legendre square-integrable extension uses Mathlib's `MemLp.integrable_mul`,
`MemLp.star`, `MemLp.of_bound` and square-integrability API. Finite-set Bessel inequalities
use `summable_of_sum_le` and `Real.tsum_le_of_sum_le`. Polynomial spanning uses
`Polynomial.Sequence.span_degreeLE` and
`Submodule.mem_span_image_finset_iff_exists_fun'`, with the project's proved Legendre/Jacobi
polynomial bridges and orthogonality. General projection optimality uses the existing
orthogonal-polynomial finite expansion and positive squared norms.

Factorial-power series use Mathlib's ratio criterion, locally uniform majorant criterion
and scalar formal multilinear series. The cubic McMahon coefficient uses the project's
proved formal reversion specification and Mathlib's truncated coefficient algebra.
Improper Laplace uniqueness uses Mathlib's fundamental theorem with countably many
exceptional points. Right-half-plane convergence uses its exact exponential integrability,
interval-integral limit and derivative APIs; extended-real infima handle both abscissae.
These developments import upstream APIs; no external proof bodies or library files are copied.


The code-review cleanup replaces local proof bodies by the following pinned upstream APIs.
Each adoption is credited in its module documentation; no external proof bodies are copied.

- `TauCeti.ofReal_add_mem_slitPlane` from `TauCeti.Analysis.Complex.SlitPlane`, used in `DLMF/AsymptoticApproximations/Distributional/Stieltjes.lean`.
- `Complex.norm_exp_I_mul_ofReal` from `Mathlib.Analysis.Complex.Trigonometric`, used in `DLMF/AsymptoticApproximations/Sums/LegendreDarboux.lean`.
- `TauCeti.integral_pow_mul_exp_neg_mul_Ioi` from `TauCeti.MeasureTheory.Integral.Exp.Decay`, used in `DLMF/BernoulliEuler/IntegralKernels.lean`.
- `TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi` from `TauCeti.MeasureTheory.Integral.Exp.Decay`, used in `DLMF/BernoulliEuler/IntegralKernels.lean`.
- `Nat.Partition.card_parts_le` from `TauCeti.Combinatorics.Enumerative.Partition.Basic`, used in `DLMF/Combinatorics/Basic/Partitions.lean`.
- `Real.sqrt_one_sub_tanh_sq` from `TauCeti.Analysis.SpecialFunctions.Hyperbolic`, used in `DLMF/Elementary/Basic/Gudermannian.lean`.
- `Complex.slitPlane_arg_ne_pi` from `Mathlib.Analysis.SpecialFunctions.Complex.Arg`, used in `DLMF/Elementary/Basic/LambertWConstruction.lean`.
- `Complex.sq_sqrt` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/Elementary/Basic/Trigonometric.lean`.
- `Real.tendsto_tanh_atTop` from `TauCeti.Analysis.SpecialFunctions.Hyperbolic`, used in `DLMF/Elementary/Hyperbolic/Integrals.lean`.
- `Complex.sqrt_im_nonneg` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/Elementary/Hyperbolic/InverseBranches.lean`.
- `Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/Elementary/Hyperbolic/InverseBranches.lean`.
- `Complex.sq_sqrt` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/Elementary/Hyperbolic/InverseBranches.lean`.
- `TauCeti.one_sub_mul_sin_sq_pos` from `TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds`, used in `DLMF/Elliptic/Basic/Integrals.lean`.
- `TauCeti.ofReal_mul_mem_slitPlane` from `TauCeti.Analysis.Complex.SlitPlane`, used in `DLMF/EllipticIntegrals/SpecialCases.lean`.
- `Complex.norm_Gamma_le_Gamma_re` from `TauCeti.Analysis.SpecialFunctions.Gamma.Vertical`, used in `DLMF/Gamma/Integrals/BarnesAndRamanujan.lean`.
- `TauCeti.ofReal_prod_cpow` from `TauCeti.Analysis.SpecialFunctions.Pow.Complex`, used in `DLMF/Gamma/Multidimensional/SelbergLimits.lean`.
- `Complex.verticalIntegrable_Gamma` from `TauCeti.Analysis.SpecialFunctions.Gamma.Vertical`, used in `DLMF/Gamma/VerticalStrips.lean`.
- `Complex.cot_neg` from `TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent`, used in `DLMF/JacobiElliptic/EisensteinCotSeries.lean`.
- `TauCeti.integral_cexp_intCast_mul_mul_I` from `TauCeti.Analysis.SpecialFunctions.Integrals.Basic`, used in `DLMF/Legendre/AdditionTools.lean`.
- `Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/Mathieu/Properties/Floquet.lean`.
- `Real.sum_log_eq_log_factorial` from `Mathlib.Analysis.SpecialFunctions.Log.Sum`, used in `DLMF/NumberTheory/Asymptotics/PrimeAndComplexSums.lean`.
- `Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one` from `Mathlib.Analysis.SpecialFunctions.Gamma.Beta`, used in `DLMF/OrthogonalPolynomials/SzegoAskeyOrthogonality.lean`.
- `TauCeti.integrable_eval_of_forall_integrable_pow` from `TauCeti.MeasureTheory.Function.PolynomialMemLp`, used in `DLMF/Painleve/FreudWeight.lean`.
- `Complex.sq_sqrt` from `TauCeti.Analysis.Complex.Sqrt`, used in `DLMF/QHypergeometric/VeryWellPoisedSums.lean`.
- `Real.one_le_sqrt_one_add_sq` from `TauCeti.Analysis.SpecialFunctions.Sqrt`, used in `DLMF/Struve/Asymptotics/InnerExpansions.lean`.
- `PeriodPair.hasDerivAt_weierstrassP` from `TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`, used in `DLMF/Weierstrass/Addition.lean`.
- `PeriodPair.hasDerivAt_derivWeierstrassP` from `TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`, used in `DLMF/Weierstrass/Addition.lean`.
- `PeriodPair.ω₁_ne_zero` from `TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair`, used in `DLMF/Weierstrass/Basic/Periods.lean`.
- `PeriodPair.deriv_derivWeierstrassP` from `TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`, used in `DLMF/Weierstrass/DifferentialEquations.lean`.
- `PeriodPair.exists_g₂_g₃_eq` from `TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification`, used in `DLMF/Weierstrass/EllipticFunctionsAndInvariants.lean`.
- `PeriodPair.hasDerivAt_derivWeierstrassP` from `TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`, used in `DLMF/Weierstrass/Integrals.lean`.
- `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi` from `TauCeti.MeasureTheory.Integral.RpowLaplace`, used in `DLMF/Zeta/Basic/LerchContinuation.lean`.

The general interval-integrability bridge uses Mathlib `Integrable.ofReal` over an arbitrary measure and `RCLike` target. Finite-rank order statistics and continuous simple-zero enumeration are consolidated from the project's existing Mathieu support into the general library.


The review cleanup also uses TauCeti's public `Complex.sqrt_re_pos_iff`,
`Complex.sqrt_im_nonneg`, `Complex.sqrt_re_nonneg` and `Complex.sq_sqrt` directly in the
inverse-hyperbolic branch proofs and the general complex square-root API. The canonical
polynomial derivative is TauCeti's `Polynomial.iteratedDeriv`. The common Wronskian is the
project's existing `ODE.wronskian`; its deprecated aliases retain the special-function names.

The general shrinking-segment integral, complex trigonometric-kernel bounds, cosine-square
chain rule and lattice-continuity modules adapt existing project arguments using Mathlib's
interval-integral, differentiability, compactness and lattice APIs. Their module headers
identify the main supporting results. The cyclic algebraic certificates and the simple-zero
enumeration argument are reorganizations of existing project proofs, with their scalar or
target spaces generalized where the proofs permit it.

The inverse-hyperbolic branch proofs reuse the existing general
`Complex.log_sq_of_re_pos` from `DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog`.
Its proof and declaration remain in that canonical module.


## Long proof run begun 2026-11-16

The analytic ODE zero-uniqueness and Wronskian separation modules use Mathlib's analytic
power-series uniqueness, formal derivatives, and Rolle's theorem. Positive Bessel-zero
enumeration imports TauCeti's `AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`
from `TauCeti.Analysis.Analytic.IsolatedZeros`, and
`TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le` and
`TauCeti.tendsto_comp_atTop_of_finite_setOf_le` from
`TauCeti.Order.Northcott.Enumeration`.

The smooth weighted-ray primitive proofs adapt
`TauCeti.contDiffOn_integral_smul_of_contDiffOn` and
`TauCeti.hasFDerivAt_integral_smul_of_contDiffOn` from
`TauCeti.Analysis.Calculus.ParametricIntegral` to a compact parameter subtype. The second-derivative,
Schwarzian, and real turning-point calculations use Mathlib's Leibniz and scalar/vector
chain rules. The general periodic-Bernoulli endpoint calculus adapts TauCeti's
`Int.hasDerivWithinAt_fract_sq_sub_fract` to arbitrary Bernoulli polynomials and glues matching
endpoint derivatives; its module header identifies the source.

The Legendre coefficient proof uses Mathlib's interval integration by parts and polynomial
endpoint divisibility, together with `Polynomial.iteratedDeriv` from
`TauCeti.Analysis.Calculus.Deriv.Polynomial`. The Legendre coefficient uniqueness argument
imports `ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp` from
`TauCeti.Probability.Moments.VanishingMoments`. Uniform summation and integration use
Mathlib's `tendstoUniformlyOn_tsum_nat` and
`intervalIntegral.hasSum_integral_of_dominated_convergence`. The Rogers identities use the
project's proved q-binomial theorem and Mathlib's summable Cauchy products and formal-series
rescaling. The spherical Bessel normalization bridge was developed jointly with the
Legendre plane-wave proof and placed in the canonical Bessel foundational module.

The incomplete-gamma majorants use Mathlib's `integral_comp_mul_left_Ioi` and
`integrableOn_rpow_mul_exp_neg_mul_rpow`, together with the project's proved real
incomplete-gamma integral representations. The shifted error-function tail rescales the
proved incomplete-gamma Laplace integral. The empty hypergeometric specialization reuses
Mathlib's `Complex.regularizedHGFun_zero_zero`; the binomial, logarithm and arctangent
identities use the proved principal continuations and Mathlib's analytic identity theorem.
The arctangent analytic bridge retains Mathlib's principal-logarithm definition.

The formal Stirling identities use Mathlib's `PowerSeries.exp`, `derivative_subst`,
`derivative.ext`, and `derivative_invOf`, with an invertible integrating factor. The formal
logarithm and reciprocal coefficient recurrences use Mathlib's substitution homomorphism,
`derivative_log_mul_one_add_X`, and `PowerSeries.mul_inv_cancel`. The reciprocal q-gamma
proofs combine the project's entire infinite product with Mathlib's complex-power calculus,
`tprod_of_exists_eq_zero`, and `Complex.exp_eq_one_iff`.

Prym's normal convergence uses Mathlib's `tendstoUniformlyOn_tsum_nat_eventually` and
`Real.summable_pow_div_factorial`. The small Hankel-arc estimate uses Mathlib's interval
integral norm bound, complex exponential norms, and continuity of positive real powers at
zero. The bounded-vector power-kernel theorem imports
`TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex` and Mathlib's half-line power integrability;
it is applied to the Stieltjes remainder with the project's canonical periodic Bernoulli
function. These adopted upstream proofs are included in the axiom audits.

The Binet logarithm bridge uses `TauCeti.eqOn_logGamma` from
`TauCeti.Analysis.SpecialFunctions.Gamma.Log`. Matching the normalization at `2` identifies
the holomorphic branch without replacing it by the principal logarithm of a Gamma value.

The positive-real zero-count stability module imports TauCeti's Hurwitz counting theorem
and analytic isolated-zero finiteness. Its multiplicity-to-cardinality support argument
adapts the private `count_eq_ncard` proof in
`TauCeti.Analysis.Complex.Conformal.LocalDegree`; the source copyright and module credit
retain the Tau Ceti contributors. Evenness turns centered-disc counts into positive-real
counts without discarding multiplicities.

The fixed-radius Hankel formula combines the project's proved all-parameter upper-incomplete-
gamma jump with Mathlib's interval fundamental theorem of calculus. A primitive on the
logarithmic plane retains the complete monodromy at integer parameters. The Stieltjes
first-omitted-term bound uses the positive partial fractions of the existing Binet kernel;
Mathlib's positive-integral criterion makes the alternating sign strict.

The shifted-power decay proof extends the norm-growth argument of
`Complex.tendsto_ofReal_add_cpow_neg` in
`TauCeti.Analysis.SpecialFunctions.Pow.Complex` to arbitrary complex exponents with negative
real part. Mathlib's argument bound controls the angular factor; its improper fundamental
theorem of calculus evaluates the shifted-power integral. The periodic Bernoulli absolute
bound uses Mathlib's `hasSum_one_div_nat_pow_mul_cos` and `HasSum.norm_le_of_bounded`.

The analytic simple-pole coordinates import `AnalyticAt.intervalIntegral_comp` from
`TauCeti.Analysis.Analytic.IntervalIntegral` and the normalized analytic square-root API
`TauCeti.sqrtNearOne`, `analyticAt_sqrtNearOne` and `eventually_mul_self_sqrtNearOne` from
`TauCeti.Analysis.Normed.Algebra.SquareRoot`. Mathlib supplies parametric differentiation
and the fundamental theorem of calculus for the resulting square-ray moment.

The complex Liouville–Green data construction imports the global root theorem from
`TauCeti.Analysis.Complex.BranchLogRoot`, the filled-hull consequence of simple connectivity
from `TauCeti.Analysis.Complex.Conformal.SimplyConnected`, and
`TauCeti.Contour.isExactOn_of_filledHull_subset` from its contour primitive API. Prescribing
the fourth-root value fixes the amplitude branch, while `with_val_at` normalizes both
analytic primitives at the chosen base point.

The inverse-power coefficient bridge uses Mathlib's normalized little-o limit
`IsLittleO.tendsto_inv_smul_nhds_zero`. Exponentiation reuses the existing asymptotic
analytic-composition API with Mathlib's `NormedSpace.expSeries` and formal `PowerSeries.exp`.
The full real scaled-Gamma series keeps the principal-power normalization through Binet's
identity. The complex Binet bridge uses Mathlib's positive-real multiplication and principal
inverse rules for the logarithm.

The series-integrability adapter uses Mathlib's `enorm_tsum_le_tsum_enorm` and
`lintegral_tsum`; it imposes neither completeness of the normed additive target nor
sigma-finiteness of the measure. The bounded-exponential adapter uses Mathlib's dominated
convergence theorem for series and its scalar exponential series.

The polynomial-power quotient derivative in
`DLMFMathlib/Analysis/Calculus/PolynomialQuotient.lean` refines pinned TauCeti’s
`Polynomial.hasDerivAt_eval_div_eval` at a polynomial power denominator. It retains
an arbitrary nontrivially normed scalar field and supplies the numerator used for
the forced modified-Bessel coefficient pole bounds.

The full-disk complex-order Bernoulli generating function reuses the normalized
`bernoulliGenFunLog` and Mathlib’s primitive, Taylor-series and Cauchy-product APIs.
The branch product estimate now directly uses pinned TauCeti’s
`TauCeti.mul_mem_slitPlane_of_re_pos`, replacing the corresponding lean-codes invocation
and its broad elliptic-addition import. Existing branches and definitions are preserved.
The polynomial-parameter and monicity proofs use Mathlib’s coefficient API and
`Polynomial.IsMonicOfDegree`, via the semiring coefficient-reversal lemmas in
`DLMFMathlib/Algebra/Polynomial/CoefficientReversal.lean`.

The modified-Bessel particular-equation proof uses pinned TauCeti’s
`deriv_deriv_comp_mul_left` from `TauCeti.Analysis.Calculus.Deriv.Second`.
The order-monotonicity endpoint calculation uses
`Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero` from
`TauCeti.Analysis.SpecialFunctions.BesselI`. The reduction-of-order construction in
`DLMFMathlib/Analysis/ODE/ReductionOfOrder.lean` also reuses TauCeti’s
`IsSimplyConnected.filledHull_subset` and `Contour.isExactOn_of_filledHull_subset`
for holomorphic primitives on the original simply connected domain.

The resonant Laurent primitive in
`DLMFMathlib/Analysis/Complex/ResonantPrimitive.lean` reuses
`TauCeti.Contour.residue_div_sub_pow_of_analyticAt` from the pinned
`TauCeti.Analysis.Contour.Residue.Basic`, alongside Mathlib’s analytic Taylor remainder
and the proved weighted-ray primitive. The parameter-polynomial exponential derivative
in `DLMFMathlib/Analysis/Complex/ExponentialParameter.lean` extracts the product/chain-rule
argument into an analytic-germ API for arbitrary complex parameters.

Complex-order Bernoulli reflection uses pinned TauCeti’s
`TauCeti.eqOn_of_eqOn_exp_comp` for uniqueness of normalized holomorphic logarithms,
then Mathlib’s uniqueness of scalar power-series coefficients. The scalar real-analytic
complexification adapter applies TauCeti’s `AnalyticOnNhd.exists_complexification` to
real and imaginary components; the analytic weighted primitive and simple-pole coefficient
existence preserve their original analytic regularity.

The continued quadratic Gauss values in
`DLMF/Hypergeometric/Elementary/ContinuedQuadraticValues.lean` use pinned TauCeti’s
`Complex.sqrt_re_pos_iff` from `TauCeti.Analysis.Complex.Sqrt` to control the principal
square-root branch on the full Gauss cut plane. Parameter continuity through reciprocal
Gamma extends the regularized identities to exceptional lower parameters.
The angular Sonine integral in `DLMF/Bessel/BookIntegralTransforms.lean` uses pinned
TauCeti’s `TauCeti.ofReal_mul_cpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex` for a nonnegative real scalar times
an arbitrary complex base. The common-parameter cancellation and regularized beta integral
live in the hypergeometric API and preserve exceptional lower parameters.

The complex Malmsten integral combines the proved exponential digamma integral with
Mathlib’s Bochner Fubini theorem and interval fundamental theorem of calculus.
TauCeti’s `analyticOnNhd_logGamma`, `deriv_logGamma` and positive-real normalization
fix the analytic logarithmic Gamma branch. The generic complex exponential difference
bounds use Mathlib’s convex mean-value inequality and replace the duplicated private
Gamma-ratio estimate.

The Liouville–Green logarithmic coefficient proofs use pinned TauCeti’s
`PowerSeries.coeff_subst_eq_sum_range` from its formal substitution API, together with
`PowerSeries.logDeriv_mul` and `PowerSeries.logDeriv_def` from its logarithmic series API.
The generic coefficient-analyticity adapters in
`DLMFMathlib/Analysis/Analytic/PowerSeriesCoefficients.lean` use finite coefficient
formulas and require neither completeness nor convergence of a formal series.

Binet’s complex arctangent formula reuses the proved real Binet formula and the
normalized analytic Binet remainder. The new arctangent-transform API uses Mathlib’s
principal-logarithm chain rule, mean-value inequality and dominated parameter
differentiation, with the existing quadratic Cauchy denominator bound. It works for
an arbitrary real-line measure and assumes only an integrable first moment of the
complex density.

The local uniform Gamma products use pinned TauCeti’s
`Complex.hasProdLocallyUniformlyOn_weierstrassFactorOne` from
`TauCeti.Analysis.Complex.CanonicalProduct.Convergence`, with negative reciprocal-integer
slopes. Its compact convergence theorem includes the product zeros. The original finite
Weierstrass–Euler identity and Mathlib’s harmonic-number limit give local uniform Euler
approximation off the Gamma poles. The foundational factor majorant now directly uses
`Complex.norm_weierstrassFactorOne_sub_one_le` from TauCeti’s
`CanonicalProduct.ElementaryFactor`, removing the duplicated private estimate.

The continuous-ODE integrating factor in
`DLMFMathlib/Analysis/ODE/ScalarLinear.lean` adapts pinned TauCeti’s
`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` from
`TauCeti.Analysis.ODE.ScalarLinear`. The extension permits coefficients in a commutative
real Banach algebra and a bounded target module without target completeness. The
continuous second-order Abel, basis and reduction-of-order proofs use this shared API.

The trigonometric lattice convergence proofs reuse Mathlib’s
`multipliableUniformlyOn_euler_sin_prod_on_compact`, finite-product logarithmic derivative
and cotangent expansion APIs. Mathlib’s locally uniform derivative theorem and inversion
away from zero give the shared logarithmic-derivative convergence adapter. Differentiating
the paired cotangent series gives the reciprocal-square lattice identity. The uniform
reciprocal-power tail estimate uses Mathlib’s cofinite-series M-test and
`EisensteinSeries.linear_right_summable`, including bounded sets containing totalized poles.

The Picard-iteration convergence API in
`DLMFMathlib/Analysis/ODE/PicardIteration.lean` adapts Mathlib’s
`ODE.FunSpace.dist_iterate_next_apply_le` factorial argument to continuous fixed curves
on compact time intervals. Its convergence theorem assumes the fixed curve explicitly
and imposes no completeness assumption on the real normed target. The continuous
second-order IVP construction supplies the complete-space existence step separately.

The complex logarithmic Binet remainder uses the already proved real logarithmic Binet
identity, TauCeti’s normalized analytic Gamma branch, and the existing holomorphic
quadratic Cauchy transform. The logarithmic Bose-kernel integrability proof applies
Mathlib’s logarithmic power series and exponential integral to the shared absolutely
summable-series integrability theorem. The Cauchy resolvent integrability API applies
Mathlib’s bounded scalar multiplication to arbitrary complex normed targets and measures,
without target completeness; the existing Cauchy holomorphy proof reuses this API.

The global sine comparisons use the existing exponential upper bound, a reverse-triangle
exponential lower bound, and Mathlib’s compact positive-minimum theorem on a fundamental
strip. Integer periodicity preserves the separation from the zero lattice. The primed
comparison theorems allow every positive separation radius and retain the original
source-range statements as corollaries. Imaginary-part triangle inequalities transport
the constants to translated sine arguments.

The explicit rank-one comparison pair uses pinned TauCeti’s
`TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp` from `Analysis.Complex.BranchLogRoot`
and `TauCeti.one_add_div_mem_slitPlane` from `Analysis.Complex.SlitPlane` to differentiate
the normalized analytic square root and logarithm. Its Wronskian and common comparison
equation retain the prescribed branches and coefficients.

The continuous cumulative-density moment formulas in
`DLMFMathlib/Analysis/Integral/CumulativeMoments.lean` reuse pinned TauCeti’s
absolutely continuous substitution theorem and
`MeasureTheory.Integrable.continuous_integral_Iic`. They permit signed integrable real
densities, both interval orientations, and measurable truncated domains.

The normalized Debye endpoint limits reuse pinned TauCeti’s
`Complex.ofReal_mul_cpow` to transport the prescribed complex powers under positive
real scaling. The associated square-root limits follow Mathlib’s real and complex
square-root APIs with their original branches.

The global weighted logarithm bound uses Mathlib’s convex mean-value estimate on
positive real half-lines and on segments in the complex slit plane. Relative norm
perturbations are handled in arbitrary seminormed additive commutative groups,
including the zero-seminorm case. Separating large and bounded imaginary parts controls
the real part of the weighted principal-logarithm difference even across the cut.

The global Gamma magnitude comparisons use pinned TauCeti’s
`TauCeti.abs_log_norm_Gamma_sub_stirling_le` on the closed right half-plane. Mathlib’s
Gamma recurrence and reflection formula transport this bound to the left half-plane;
the imaginary-part-weighted argument jump handles both banks of the principal cut.
The shared global sine and weighted logarithm bounds then give translated and ratio
comparisons without changing their original hypotheses or normalizations.

The complex-sector quadratic Laplace leading term uses Mathlib’s Gaussian integral,
dominated convergence, and pinned TauCeti’s `Complex.ofReal_mul_cpow` for positive real
rescaling of the prescribed principal complex square root.

The tangent-number differential recurrence uses Mathlib’s
`hasFPowerSeriesAt_iff`, scalar power-series uniqueness, and `iteratedDeriv_fun_mul`.
This identifies the canonical rational coefficients with the derivatives of tangent,
without changing their definition, and supplies their natural-valuedness and odd-index
positivity. The elementary Bernoulli comparison uses Mathlib’s `hasSum_zeta_nat` and
`hasSum_zeta_two`; the Euler comparison extends the proved strict interior estimate
by Mathlib’s continuous inequality-on-closure theorem and polynomial reflection.

The uniform vertical-strip Gamma asymptotic reuses the proved Stieltjes bound on Binet’s
remainder and Mathlib’s arcsine derivative, little-o calculus, and product-filter
criterion for uniform convergence to a constant. The bounded-real-part limit works
along an arbitrary index filter, with no convergent real-part assumption. Mathlib’s
Gamma conjugation gives the negative imaginary direction. The former long fixed-real-part
proof is replaced by a corollary of the bounded-parameter theorem.

The real Gamma saddle coordinate uses Mathlib’s exponential derivative, quadratic
exponential lower bound, continuous piecewise-function theorem and intermediate-value
surjectivity. Exponential coordinates give a continuous strictly increasing map of the
whole real line with limits at both infinities; its unique positive-coordinate inverse
therefore satisfies the original epsilon-choice specification.

Joint parameter/base analyticity of the infinite shifted factorial uses pinned TauCeti’s
`ContinuousOn.analyticOnNhd_of_differentiableAt_update` from
`Analysis.Complex.CauchyIntegralPolydisc`, after geometric bounds give joint continuity.
The full complex-base Askey–Wilson beta integral uses that joint API and
`TauCeti.analyticAt_integral_smul` for compact parameter integration. Mathlib’s identity
principle extends the positive-real-base evaluation to every complex base in the unit
disk, including zero. The positive-base evaluation itself follows from the proved
Askey–Wilson orthogonality and continuous q-Hermite degree-zero norm, without an admitted
beta evaluation.

The Gamma saddle coordinate’s divided-slope signed-root germ is the existing
`DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi`; its definition is reused directly.
The analytic inverse follows `DoubleZeroSqrt.exists_analytic_inverse`, based on Mathlib’s
analytic inverse function theorem, and global monotonicity identifies that local branch
with the canonical epsilon-selected inverse. Mathlib’s
`IsPreconnected.sign_eq_of_continuousOn` fixes the real bank of the normalized analytic
eta factor. The Gaussian saddle formula uses Mathlib’s Gamma integral with positive
rate and its monotone one-dimensional Jacobian integrability and substitution theorems.

The full positive-ray q-gamma logarithmic convexity proof uses pinned TauCeti’s
`TauCeti.convexOn_of_tendsto` from `Analysis.Convex.Function.Topology`. The finite
logarithmic factors are concave by the existing q-gamma API; Mathlib’s real logarithm
continuity passes their limits to the canonical complex q-gamma values. Positivity
follows from finite real products and the proved reciprocal zero lattice.

The strict q-gamma comparison above two uses the existing strictly concave
logarithmic-factor differences and TauCeti’s convex pointwise-limit theorem. Removing
the first factor before taking the limit retains a strict convexity gap. Mathlib’s
strict secant-slope inequality and the proved base-one limit give both comparisons.

The q-Bohr–Mollerup characterization uses a Mathlib-only convex unit-step recurrence
uniqueness theorem. Mathlib’s secant-slope inequalities bound the difference on a unit
interval by discrete second differences; these tend to zero for the logarithmic
q-number increments. The common recurrence extends the equality to every positive
real argument, without adding continuity or growth assumptions.

The q-gamma multiplication formula uses Mathlib’s `Nat.divModEquiv`, equivalence
reindexing of infinite products, and the fiberwise product theorem to split the
infinite shifted factorial into any positive number of residue classes. This works
with zero factors. Reciprocal q-gamma products and principal complex-power laws for
positive real bases then prove the full formula, including totalized pole parameters;
only nonzero normalization constants are canceled.

The full Barnes-kernel convergence proofs reuse the proved Gamma strip bounds.
Mathlib’s finite-product norm bounds and complex-power norm formula give the exact
exponential tail rate for arbitrary parameter real parts. On a finite central curve,
`TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv` and Mathlib’s
`IntervalIntegrable.continuousOn_mul` give absolute integrability from pole avoidance.
No admitted existence or contour-evaluation theorem is used.

The incomplete-Gamma tail bound uses Mathlib's `integral_comp_exp_Ioi`,
`Real.add_one_le_exp`, and the explicit exponential half-line integral. This proves
the bound uniformly for real shape parameters of either sign. The exact density
scaling reuses Mathlib's Gamma recurrence and the proved Binet formula.

The normalized analytic saddle-map proofs use Mathlib's
`AnalyticAt.exists_eventuallyEq_sum_add_pow_mul`, complex principal-power analyticity,
`AnalyticAt.analyticAt_localInverse`, and the analytic identity principle. The
quadratic-factor and equal-square-root germ lemmas retain general complete
characteristic-zero nontrivially normed fields. Existing saddle-map definitions,
choice representatives and theorem statements are preserved.

The removable saddle-amplitude proof reuses
`TauCeti.Contour.logDeriv_eventuallyEq_principalPart` and
`TauCeti.Contour.analyticAt_logDeriv_of_analyticAt` from
`TauCeti.Analysis.Contour.Argument.Principle`. The general
`MeromorphicAt.analyticAt_logDeriv_sub_principalPart_filled` adapter permits any
integer meromorphic order and fills the puncture by its actual limit. Mathlib's
analytic-order compatibility identifies the simple zero of the normalized inverse.

The generalized Airy continuation uses pinned
`TauCeti.Analysis.Complex.RealIdentity` and its
`AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq` identity principle, composed with the
proved lifted Bessel K asymptotics.

The vertical bilateral Laplace inversion adapter uses Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq` and the real dilation formula for
Bochner integrals, with all `2π` normalization factors explicit. The incomplete-Gamma
application reuses `TauCeti.continuous_regularizedGamma`, its global range bounds and
clamped zero values, alongside the existing DLMF8.14.1 Laplace transform.

The characteristic-free finite moment recurrence uses Mathlib's
`Finset.sum_choose_succ_mul`, `Nat.add_one_mul_choose_eq`, and the descending
Pochhammer recurrence. The support lemmas retain arbitrary semirings for the weighted
transform identities and arbitrary commutative rings for the centered recurrence.
The upper-gamma contour shift reuses `Complex.BarnesResidue.vertical_shift` and the
general horizontal-decay estimate; no admitted contour existence theorem is used.

The central divided-difference formula uses Mathlib's
`HasFPowerSeriesAt.dslope_fslope` and factorial derivative formula, without a
characteristic or complete-base-field restriction. The Ei identities reuse the
existing logarithmic-plane half-turn continuation, Mathlib's formal substitution
constant-coefficient theorem and the proved derivative of the real exponential
integral. Analytic divided differences remove the saddle pole using the actual
Gamma inverse's exact second derivative.

The Ei remainder principal value reuses the proved
`upperIncompleteGamma_indented_integral_ofReal`,
`upperIncompleteGammaOnLog_add_one` and `upperGammaIndentPV_converges` APIs.
Mathlib's exponential multiplication and Gamma factorial formulas evaluate the
upper-bank signs; all symmetric excision limits and separate tails are retained.

The Ei polynomial-coefficient proof uses Mathlib's `PowerSeries.map_subst`,
`PowerSeries.map_exp` and polynomial evaluation homomorphisms. The exponential
parameter induction uses analytic differentiation and finite polynomial sums over
complete nontrivially normed fields; the existing complex API is its corollary.
All-order central divided differences use Mathlib's shifted analytic series and
factorial derivative formula with no division by factorials in the generic theorem.

The finite quadratic proof reuses the proved DLMF15.8 transformations, Mathlib's
analytic identity principle, the density of complements of countable sets and
continuity of finite polynomial quotients. No global lower-parameter exclusion
is imposed on the retained finite sum. The E1 rotated integral uses the proved
Stieltjes formula, `integral_comp_mul_left_Ioi'` and
`Complex.norm_mul_exp_arg_mul_I`; all branches and exceptional indices are retained.

The Gamma saddle coefficient identification uses the proved analytic-minimum
Laplace expansion, Mathlib's Gaussian integral and half-integer Gamma recurrence,
and uniqueness of asymptotic coefficients. The reciprocal convolution uses the
existing sector Gamma expansions and Mathlib's power-series multiplication.
Generic Gaussian transport uses Mathlib analytic divided differences and iterated
derivative linearity; the normalization needs characteristic zero only where
factorial division is used.

The all-order incomplete-Gamma coefficient proof uses Mathlib's normalized local
inverse theorem, ContinuousLinearMap.iteratedFDeriv_comp_left, restriction of
holomorphic derivatives to the real axis, and full-ball Taylor summation. Analytic
Gaussian transport and the proved reciprocal Stirling convolution supply every
central cancellation. Mathlib's ordinary rational normalization checks the six
exact printed coefficients from the same all-order recurrence.

The exact Beta endpoint bounds use Mathlib's
Real.integral_rpow_mul_exp_neg_mul_Ioi, positive set-integral monotonicity and
taylor_mean_remainder_lagrange_iteratedDeriv. The already proved Beta endpoint
Laplace identity and the Gamma ratio limit retain the exact derivative-bound
constant and both endpoints of the uniform argument interval.

The incomplete-Beta minimality proofs combine the proved DLMF8.18.1 fixed-argument
remainder and DLMF5.11.12 Gamma ratio with Mathlib's IsBigO.trans_tendsto,
IsEquivalent limit characterization, affine-quotient limits and real exponential
power decay. The existing positive-domain Beta bridge preserves the integral API.

The infinite-tail principal-value adapter reuses the existing asymmetric finite
principal value and Mathlib's intervalIntegral.integral_interval_add_Ioi'.
Local integrability is recovered from the integrable regular part and continuous
singular part off the pole; no countable-generation or extra continuity assumption
is imposed on the parameter filter or original kernel.

The Ei Gaussian representation uses TauCeti's
`integrableOn_pow_mul_exp_neg_mul_Ioi` from
`TauCeti.MeasureTheory.Integral.Exp.Decay` for the polynomial exponential tails.
Mathlib's monotone change-of-variables theorem, Gaussian integrability and improper
interval-integral convergence combine with the project's proved asymmetric
principal-value stability and Hilbert reflection identity. The generic Gaussian
pole cutoff lemmas cover both real and complex scalars through `RCLike`.

The real beta-to-gamma coordinate proof reuses the project's proved positive-domain
phase specification and branchwise logarithmic monotonicity. Mathlib's
`intermediate_value_Icc`, `intermediate_value_Icc'`,
`StrictMonoOn.continuousAt_of_image_mem_nhds` and `HasDerivAt.of_comp_left`
supply the full positive range, continuity and off-saddle derivative.

Real analytic saddle-phase matching composes the proved normalized real quadratic
coordinate and analytic quadratic inverse. Mathlib's analytic composition and
scalar chain rule retain the prescribed derivative, including its negative branch.

The removable beta-to-gamma saddle uses Mathlib's slope limit characterization
of the derivative and the proved monotonicity of the two logarithmic phases to
select the decreasing real analytic germ. Normalized real quadratic coordinates
retain both curvatures and the prescribed negative derivative.

The Gibbs proofs use Mathlib's finite `Real.sin_mul_sum_cos`, cosine integral,
interval rescaling and scalar/vector integration by parts. The existing analytic
sinc API and analytic divided differences remove the sine-kernel pole. The
frequency-weighted vector bound needs only a continuous amplitude, its interior
derivative and integrability of that derivative; no derivative continuity is
imposed in that generic theorem. The original square-wave definition and every
original statement remain unchanged.

The Volterra convergence proof uses TauCeti's `Real.continuous_inv_Gamma`
from `TauCeti.Analysis.SpecialFunctions.Gamma.Basic` and
`integrableOn_pow_mul_exp_neg_mul_Ioi` from
`TauCeti.MeasureTheory.Integral.Exp.Decay`. The Laplace transform uses
TauCeti's `Real.measurable_Gamma`, Mathlib's Gamma integral, exponential
integrability and product-integral Fubini theorem. The parameter zero is
handled almost everywhere rather than cancelling its totalized Gamma value.

The simple-turning-point trajectory proof uses
`Mathlib.RingTheory.RootsOfUnity.Complex`, including
`Complex.isPrimitiveRoot_exp` and `IsPrimitiveRoot.eq_pow_of_pow_eq_one`,
and Mathlib's local inverse theorem. The three cube-root rays are classified
including their common origin before they are transported through the
analytic turning-point coordinate.

The Szegő–Askey q-orthogonality proof reuses the proved local q-Pfaff–Saalschütz
sum, Ramanujan bilateral summation and convergence, and analytic q-products.
Mathlib's Fourier/AddCircle API, compact parameter-dependent integral
continuity, and periodic and conjugate integration transport those identities
to the original angular orthogonality statement, including its zero parameter.

The Scorer inverse-Jacobian series uses Mathlib's analytic Taylor factorization,
local inverse theorem and within-derivative API at the coalescing endpoint;
the positive saddle uses the proved real analytic phase-matching theorem.
The simple-pole parameter limits use Mathlib's Taylor convergence and analytic
composition together with the proved quadratic Frobenius coefficient majorant.
They establish analyticity of the actual coefficient sum directly.

The resonant Frobenius construction uses Mathlib's scalar power-series Cauchy
product, termwise analytic differentiation, geometric summability and principal
complex power/logarithm differentiation. The generic normalized coefficient
recursion and its forcing estimates extend the proved local Frobenius majorant
API. The logarithmic-pair residual and Wronskian independence lemmas use
Mathlib's differentiation of eventual equalities and analytic continuity at
the singular center.

## Admission-removal run of 2026-11-19

The hypergeometric proofs reuse the proved local Jackson and limiting Bailey
transforms, ordinary Gauss-series convergence, and the antidiagonal summation
argument from the local Euler integral development. Parameter differentiation
uses Mathlib's `Complex.hasSum_deriv_of_summable_norm`, polynomial rising-factorial
calculus, and the local rising-factorial and reciprocal-Gamma norm bounds.
The digamma derivative of the Pochhammer symbol has one canonical foundational
home, with the established statement and name preserved.

The Frobenius obstruction equivalence reuses the local normalized resonant
recursion and majorants. Mathlib's analytic identity principle, scalar
power-series products and differentiation identify the converse coefficient
equation; the local coefficient-uniqueness API supplies the coefficients.
The recurrence estimates use Mathlib's complex-power derivative and polynomial
continuity, together with a generic scaled-norm contraction argument.

The Euler–Maclaurin proofs use Mathlib's within-derivative calculus, interval
integration by parts, absolutely continuous fundamental theorem, Bernoulli
polynomial API, and improper-integral convergence. Bernoulli sign and concavity
arguments provide the sharp remainder bounds. Mathlib's right-derivative
mean-value bound makes periodic Bernoulli primitives Lipschitz, including the
quadratic primitive at integer endpoints. The Banach-valued formula is proved
from a finite continuous derivative chain on closed intervals. These are new
proofs using the cited APIs; no additional external proof was copied.

The principal Gauss connection proofs use Mathlib's analytic identity principle
and star-convex slit-plane geometry, together with the proved local Gauss and
Pfaff transformations. The inverse formula is first identified on negative-real
arguments, where Mathlib's positive-real complex-power multiplication fixes the
principal branches, and then continued to the full slit domain.

Convergence under summable recurrence defects uses `discrete_gronwall` from
`Mathlib.Analysis.ODE.DiscreteGronwall`, `cauchySeq_of_summable_dist` and
`dist_le_tsum_dist_of_tendsto` from Mathlib's infinite-sum API, and
`AntitoneOn.tsum_comp_add_le_integral` with `integral_Ioi_rpow_of_lt` for the
explicit tail estimate. The general polynomial-forcing contraction estimate
subsumes the inverse-natural-number estimate.

The strict power-tail envelope specializes the completed improper
Euler–Maclaurin identity. Mathlib's shifted-power summability, derivatives and
improper integrals give the analytic adapters. Strict Bernoulli concavity and
integral positivity give the alternating signs, and comparing successive exact
remainders produces the strict omitted-term factor. The scalar factor lemmas
are stated over ordered fields; no additional external proof was copied.

## Continued proof run of 2026-11-19

The principal Gauss parameter limits use Mathlib's closed discrete complex integer
lattice, parametric interval-integral continuity, and continuity of complex powers
with positive real exponent. The local Euler-integral identity and contiguous
relations extend parameter continuity to the principal cut plane. The two
contiguous relations retain one canonical foundational home.

The inverse-hyperbolic proofs combine the proved Gauss arcsine identity with
Mathlib's real inverse-hyperbolic derivative, uniqueness of primitives, the local
Clausen square identity, and the generalized hypergeometric disc-series bridge.
The Lambert coefficient identity compares the existing real Gamma saddle inverse
with the complex incomplete-Gamma uniform inverse. The local iterated-derivative
restriction adapter and canonical Stirling-coefficient identities fix the
normalization.

The circuit-monodromy proofs use the existing proved analytic ODE solver on discs,
analytic jet uniqueness, Cramer formulas, Mathlib's matrix inverse API and the
Cayley–Hamilton theorem for two-by-two matrices. The Frobenius factors use the
local coefficient majorants, scalar-series residuals and resonant recursion.
The logarithmic exponential-cover calculation includes the repeated-root
normalization. Local Wronskians and constant jet comparisons give the circuit
conjugacies without using admitted analytic-continuation statements.

The polynomial summation proofs reuse Mathlib's interval integration by parts,
within-derivative calculus and improper-integral convergence. The existing
`Polynomial.euler_eq_bernoulli` identity and antiperiodic integer-shift API give
Euler-kernel regularity. The shifted Boole formula uses absolutely continuous
kernel primitives and bounded-kernel integrability. Strict Euler–Maclaurin
envelopes use the proved even Bernoulli kernel signs, Mathlib's mean-value
monotonicity criteria and improper fundamental theorem. The kernel identities
allow arbitrary complete real normed target spaces. These are new proofs using
the listed APIs; no additional external proof was copied.

## Further proof run

The finite hypergeometric proofs reuse the local Chu–Vandermonde and
Pfaff–Saalschütz sums, cleared Whipple and Sheppard transforms, and Gauss
polynomial reflection. Finite sums and punctured parameter neighborhoods
allow regular finite denominators even when an untruncated series has a
parameter pole. The Wronskians use the local hypergeometric differential
equation, Mathlib's Gamma recurrence and reflection, and the analytic
identity principle. The quadratic Riemann transformation uses Mathlib's
chain rule for two derivatives.

The Confluent proofs use the local series derivatives and contiguous
parameters, polynomial coefficient bounds for singularities, and Mathlib's
Gamma identities for the Wronskian. The joint analyticity argument uses
TauCeti's Osgood theorem for continuous functions that are separately
holomorphic.

The pendulum integrals use Mathlib's monotone change of variables and
TauCeti's definition of Legendre's complete integral. The modulus-one
divergence uses Mathlib's cosine Lipschitz bound and the nonintegrability
of the reciprocal at zero. The odd-harmonic estimate uses the local shifted
Boole formula, the Euler polynomial representation by Bernoulli polynomials
and the signed Bernoulli monotonicity theorem. Pairing consecutive unit cells
reduces the signed integral to differences of decreasing weights.

The algebraic elliptic reductions use TauCeti's
`legendreF_eq_integral_algebraic` and Mathlib's monotone substitution and
linear scaling. The positive quartic change of variables is applied almost
everywhere to allow the endpoint values `x = ±1`.

The alternating quadratic Bessel sum uses Mathlib's complex Gaussian Poisson
formula, dominated convergence and exponential substitution, along with
TauCeti's positive-real scaling rule for complex powers. The local
complex-rate Gamma and Schläfli integrals give the two series kernels.

The Tricomi proofs use the local holomorphic divided difference to remove
the zeros of the sine denominator at integer parameters. Analytic composition
then gives the lifted Whittaker result.

## Parallel proof round (2026-11-19)

The elliptic proofs use TauCeti's `MeasureTheory.IntegrableOn.hasDerivAt_integral_Ioi`
and its algebraic Legendre $F$ integral. The complete second-kind and symmetric
complement formulas use lean-codes' `Carlson.carlsonRE_eq_compEllIntEk` and
`Carlson.carlsonRF_add_carlsonRF_zero`. Mathlib supplies real power means, log
series, and the Jacobian change of variables for the Duverney reductions. The
third-kind proofs differentiate the Carlson kernels and transfer the result through
the project's Legendre and Jacobi identities.

The Jackson beta and Heine formulas use the project's q-binomial and
q-Chu–Vandermonde identities and Mathlib's analytic identity theorem. The
q-logarithm uses Mathlib's logarithmic derivative of a product, dominated
convergence for series, and the principal logarithm series. The Mellin strip
extension uses Mathlib differentiability of the Mellin transform,
TauCeti's `ofReal_pow_cpow`, and the project's Euler beta integral on a half-line.
The finite transformation-group proof uses the cleared Sheppard and Whipple
identities with Mathlib permutation induction. The Riemann proofs reuse the
project's operator covariance and ball initial-value solver.

The Barnes–Selberg integral uses complex Gamma reflection, duplication and
nonvanishing from Mathlib, and `TauCeti.integral_one_div_cosh_sq` and
`TauCeti.integrable_one_div_cosh_sq` for the four half-parameter base
evaluation. The Wilson and continuous dual Hahn proofs use that integral
and the project's terminating Pfaff–Saalschütz and Chu–Vandermonde identities.
The confluent limits and Kummer Fourier proof use Mathlib's dominated
convergence and differentiability of locally uniform limits.

The toroidal geometry uses Mathlib's Fréchet and directional derivative APIs,
symmetry of the second derivative, the inverse function theorem, and the
orthonormal-basis formula for the Laplacian. The radial equations use the
project's associated Legendre ODE. The Heun classification uses the project's
finite and reciprocal partial fractions, which in turn use TauCeti's simple-pole
identification. The polynomial determinant uses the project's continuant
recurrence. The recurrence limits and the Raabe comparison use Mathlib's
compactness, scalar series radius, and power series summability APIs.

## Parallel proof round (2026-11-20)

The Gauss–Riemann solution-space bijection uses the project's change-of-variable
and gauge calculations with Mathlib's complex-power derivatives. The two
translated Euler integrals use the project's continued Euler representation and
Mathlib's Jacobian change of variables. The quadratic and cubic `3F2` proofs use
terminating Pfaff–Saalschütz, Pochhammer duplication, and Mathlib's
`HasSum.prod_fiberwise` and `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd`.
The q-product and Jackson proofs use Mathlib's analytic order, dominated
summation, and slope criterion alongside the project's q-product and
q-calculus identities.

The arithmetic–geometric mean proofs use TauCeti's
`TauCeti.Real.hasSum_legendreEc_agm` and
`TauCeti.Real.pi_eq_four_mul_agm_sq_div_one_sub_tsum`. The elliptic
connection formula uses `PowerSeries.coeff_subst_eq_sum_range` from TauCeti
to compare the two binomial series. The ellipsoid volume
calculation applies Mathlib's `MeasureTheory.volume_sum_rpow_lt_one` and
`Measure.addHaar_image_linearMap`. The Weber flux and connection formulas use
Mathlib's Gamma reflection and conjugate-derivative rules. The repeated Airy
integrals use Mathlib's dominated differentiation and half-line
fundamental theorem of calculus, together with the project's Airy sector
estimates and Mellin transform. The sharper moment estimate uses TauCeti's
`integral_pow_mul_exp_neg_mul_Ioi`.

The real alternating Hurwitz series uses Mathlib's Abel limit theorem and
alternating-series bounds, together with the project's Lerch continuation
and integral. The integer-order polylogarithm representation compares
the project's unit-disk series using Mathlib's Pochhammer factorial
identity. Toroidal separation uses Mathlib's Fréchet chain rule and real
square-root derivative. The Heun coefficient limits use Mathlib's
characterization of locally uniform convergence and the project's
differential-equation change-of-variable theorem.

The proof of joint polylogarithm holomorphy uses
`TauCeti.Polylog.exists_le_norm_one_sub_ofReal_mul` for the Mellin kernel,
`DifferentiableOn.analyticOnNhd_of_finiteDimensional` from TauCeti, and the
project's derivative recurrence and logarithmic expansion. Conjugation uses
Mathlib's `AnalyticAt.star_star` and the project's identity theorem on the
cut plane. The inverse polytangent recursion uses the divided slope and
Mathlib's interval fundamental theorem of calculus.

## DLMF review implementation (2026-11-21)

The even-function derivative lemma uses TauCeti’s `deriv_neg_eq_neg_of_eventually_even`
from `TauCeti.Analysis.Calculus.Deriv.Parity`. The iterated derivative of a product with
the identity uses Mathlib’s `iteratedDeriv_mul` and `iteratedDeriv_id` in
`Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`.

The Mathieu reindexing uses Mathlib’s `Equiv.intEquivNatSumNat`. The shared
improper-integral helpers use Mathlib’s interval-integrability and half-line
convergence theorems.

## Parallel proof round (2026-11-21)

The Fourier logarithmic ratio uses Mathlib's interval calculus and the project's
sine integral and its Dirichlet limit from TauCeti. The hyperbolic-sine ratio uses
the project's digamma integral and Mathlib's `Complex.digamma_one_sub`. The
fractional semigroup and Abel inversion use Mathlib's beta integral, Fubini theorem,
and `LocallyIntegrable.ae_hasDerivAt_integral`. The Stieltjes and distributional
power expansions reuse Mathlib's binomial series, beta moments, and integration by
parts. The complex Stirling series use Mathlib's analytic identity theorem and
exponential series.

The odd-modulus character classification combines
`MulChar.isQuadratic_iff_forall_im_eq_zero`,
`DirichletCharacter.prod_changeLevel_localFactor`, and
`MulChar.IsQuadratic.apply_intCast_eq_legendreSym` from TauCeti.
The four-square formula extracts coefficients from the project's theta identity.
The separated spherical modes use the project's Euler and Bessel equations and
Wronskians.

The Airy zero ordering uses TauCeti's
`AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`. The hyperbolic-umbilic
proof combines Airy contour rotation with Mathlib's Grönwall and Fubini estimates.
The Bessel canonical product applies TauCeti's
`OrderLE.eq_mul_cexp_logDeriv_mul_divisorProductOne` and the associated
summability result. The Barnes bounds use TauCeti's
`exists_abs_log_norm_Gamma_vertical_sub_le`. The Kummer parameter estimates
use the project's Gamma ratio asymptotic and real Pochhammer series.

The near-zero theta identity uses TauCeti's `AnalyticAt.carlsonRF`. The elliptic
AGM and Bartky proofs use the project's Carlson connection formulas, the real AGM
iteration, and the imported Carlson integral APIs. The complete first-kind
bounds combine coefficient comparison with Mathlib’s rational bounds on π
and log 2.

## Carlson branch corrections (2026-11-22)

The third-kind proof uses the substitution from Zill and Carlson,
*Symmetric Elliptic Integrals of the Third Kind*, §5, pp. 206–208, and
`Carlson.landenSub` from lean-codes. The positive-real second-kind proof
uses `Carlson.regCarlsonR_landen_of_cpow`. The complex extensions use
`Carlson.analyticAt_carlsonR_comp` and Mathlib's analytic identity theorem.

## Proof round (2026-11-22)

The distributional convolution proof uses Mathlib's `convolution_assoc'`
and `HasCompactSupport.hasDerivAt_convolution_right`. The fractional
remainder bound uses TauCeti's `integrableOn_rpow_mul_one_add_rpow`
and `integral_rpow_mul_one_add_rpow`. The Tricomi proof uses the project's
Laplace representation and Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi`.

The hyperbolic-umbilic reduction uses Mathlib's `integral_cexp_quadratic`
and measure-preserving changes of variables. The sextic deformation uses
the project's `Complex.starPrim_hasDerivAt` and Mathlib's interval-integral
convergence theorems.

## Continued proof effort (2026-11-22)

The Liouville normal form uses Mathlib's
`HasStrictDerivAt.to_local_left_inverse`. The Hardy–Littlewood proof uses
TauCeti's `exists_polynomial_le_indicator`, `exists_polynomial_ge_indicator`,
exponential limit `Real.tendsto_exp_mul_sub_one_div`, and interval integration
of polynomials. The Bessel Mellin transform specializes the project's
`integral_besselJ_mul_besselJ_cpow`.

The lower-parameter confluence proof uses Mathlib's dominated convergence for
series. Kummer's formula uses the project's quadratic transformation and Gauss
summation with Mathlib's Abel limit theorem. The finite beta transforms use the
beta integral, Gamma recurrence, and Mathlib's finite-sum interval integral.

The modified Mathieu argument uses the project's Bessel series bounds and
Wronskian formulas. The Hill eigenvalue enumeration builds on the project's
Floquet theory and Sturm spectrum enumeration and uses Mathlib's interval
fundamental theorem of calculus. The Painlevé III proof uses Mathlib's
polynomial root and degree lemmas and `extract_gcd`. The Wigner coordinate
argument uses the project's extended Racah sum and Mathlib's finite sum and
product reindexing.

The corrected Painlevé IV and V rational forms use
`Polynomial.hasDerivAt_eval_div_pow` from `DLMFMathlib`, which refines
TauCeti's polynomial quotient rule. The affine decomposition for Painlevé V
uses Mathlib's `Polynomial.degree_add_div` and `Polynomial.degree_mod_lt`.

## Special-function proofs (2026-12-01)

The coalescing-endpoint and cosine-phase bounds use TauCeti's Bleistein remainder
theorem. The cosine-phase proof follows Olver, *Asymptotics and Special
Functions*, Chapter 9, §10, and bounds the inverse-Jacobian derivatives across
the closed physical interval. The moments combine Mathlib's beta integral with
the project's parabolic cylinder integral. The Faxén series uses Mathlib's
termwise integration and Gamma integral.

The q-Dyson proof follows Károlyi and Nagy, arXiv:1211.6484, with Mathlib's
combinatorial Nullstellensatz and polynomial specialization. The inverse Laplace
proof uses Mathlib's Gamma integral and the project's hypergeometric coefficients
and Laplace transform. Meijer G integrability uses the project's Gamma ratio
estimates and TauCeti's vertical Gamma bounds. The Nørlund expansion uses
Mathlib's Cauchy Taylor series and the project's terminating hypergeometric sums.

The incomplete gamma Fourier expansion uses TauCeti's compact-parameter
holomorphic integration and Mathlib's circle Fourier expansion. The fixed-ratio
expansions use the project's logarithmic-coordinate change and Watson remainder
bound. The logarithmic Tricomi estimate uses the project's sectorial Laplace
representation. The Whittaker estimate follows by the proved Tricomi relation.

The theta natural boundary uses the project's modular transformation and lattice
zero formulas, with Gaussian series estimates and Mathlib's analytic identity theorem.
The Jacobi modulus expansions use the project's logarithmic complete integral,
Mathlib's normally convergent holomorphic series, and Jacobi's imaginary
transformation. The compact-uniform Heun ratio proof uses Mathlib's compactness
and the project's Jacobi generating function and Joukowski inverse estimates.

The Wilson and continuous dual Hahn imaginary-step equations use the paired
Pochhammer basis and Mathlib's finite sums. The coefficient identities follow
from the Pochhammer recurrences and telescope across the terminating series.

The theta Laplace transforms use the project's modular transformations,
Schläfli integral, and Tricomi identity, plus Mathlib's dominated convergence
and geometric summation.

The polylogarithm series on the closed disk uses Mathlib's Dirichlet test
and Abel limit theorem. The inverse polytangent and the quarter-period values
use even and odd reindexing. The integral representations use the project's
Mellin formula and Mathlib's change of variables, and the golden-ratio value
uses the project's Landen identity.

Spheroidal eigenvalue analyticity uses joint analyticity of Frobenius series
and the analytic implicit function theorem. Green's identity proves simplicity
of the endpoint zeros, and Sturm deformation preserves the spectral index.
The Liouville simplex formulas use repeated insertion of the beta integral and
Mathlib's change of variables for scaled simplexes.

The Morita gamma proofs use finite unit groups at odd prime powers and
Mathlib's p-adic topology. The second Erdélyi transform uses the product-beta
integral and a terminating Vandermonde convolution.

The cotangent moments follow Duverney's finite polylogarithm primitive.
Mathlib's endpoint form of the fundamental theorem of calculus handles the
order-one logarithm at zero. The Apéry integral uses the hyperbolic substitution
and the project's golden-ratio dilogarithm and trilogarithm values.

The Bessel zero expansions invert the large-argument phase and calibrate
the positive-zero index using the Bessel interlacing theorems.

The spheroidal eigenvalue derivative bounds use a two-parameter Green
identity, and the first perturbation coefficient follows from Gegenbauer
orthogonality and the three-term recurrence.

Peter E. Falloon, Paul C. Abbott and Jingbo B. Wang, *Theory and computation of
spheroidal wavefunctions*, J. Phys. A 36 (2003), 5477–5495, supply the finite
tridiagonal construction (§3.1.2, equation (32), p. 5484), the degree perturbation
of the vanished second-kind recurrence coefficient (§2.2, equations (12)–(13),
p. 5480), and first-kind radial parity (equation (C.29), p. 5492).
The matrix uses the recurrence of DLMF 30.8.3–30.8.4, as in §30.16(i).
In the paper's printed diagonal coefficient in equation (5), p. 5479, the
denominator has factors `2s+3` and `2s+5` for `s = ν+2k`. DLMF 30.8.3 has
`2s-1` and `2s+3`. At `m = n = k = 0` and `γ² = 1`, the respective values
are `2/15` and `-2/3`, of which `-2/3` agrees with the constant coefficient
in the Legendre expansion of `-(1-x²)P₀(x)`.

The von Mises formulas follow Temme, Special Functions, section 11.5.
The Fourier expansion integrates the Bessel cosine series. The Gaussian
expansion uses the arcsine substitution, the binomial series and the
incomplete gamma integral. A comparison of the binomial tail with the
full series and the large-argument Bessel estimate give uniform error bounds.
The nonterminating Dougall sum follows by taking a controlled limit of the
terminating Dougall evaluation.

The spheroidal zero count is calibrated at zero parameter using Gegenbauer
orthogonality and continued along the simple eigenvalue branch. The Bessel Y
zero family uses the smooth enumeration of positive roots and Nicholson's
integral for the order comparison of the phases.

The three-term McMahon specializations use parity in the Lagrange reversion
of the phase series to eliminate the fourth correction coefficient.

Kummer's 24 transformed solutions use the second-order chain rule and the
six fractional-linear identities for the coefficients of Gauss's equation.

The rational-weight Jacobi fractional integrals use the finite binomial form
of the Jacobi polynomial. A Möbius substitution reduces each summand to a
scaled beta integral, and reflection yields the left-endpoint version.

The radial heat series uses the Bessel canonical product and Wronskian
to produce Gaussian majorants. Cauchy estimates on complex slices give
locally uniform derivative convergence and justify the heat equation.

The Gegenbauer fractional angular integral uses the binomial expansion
of Laplace's integral and its beta moments. Analytic continuation gives
negative Gegenbauer parameters, and the cosine form of Chebyshev T gives zero.
The hypergeometric finite-group computations enumerate images of the
generators and use kernel-checked cardinality and conjugacy calculations.

The BBP integral uses Duverney's logarithmic moments. The exponential
substitution gives the Gamma integral, and dominated convergence with a
geometric majorant sums the full complex-coefficient BBP family.

The indexed Heun Stieltjes equilibrium uses the compact maximum of a
repulsive product and the maximal coordinate displacement for uniqueness.

The terminating transformation group's normal subgroups follow from
the conjugacy classes and Lagrange divisibility. The Heun Stieltjes count
identifies all polynomial solutions with ordered root-count distributions.

The fixed-index large-order Bessel zero expansion uses a two-term Airy
transition estimate and Hurwitz zero counting.

The Lambert W Puiseux series uses the proved incomplete-gamma saddle inverse
on a strip and glues the inverse branches across the imaginary axis. The
Lambert equation gives the Taylor convolution and identifies its coefficients.

The balanced generalized hypergeometric continuation follows from the Euler
derivative system and TauCeti's holomorphic disc initial-value theorem.
The Stieltjes product norm uses integrability at the singular endpoints and
strict positivity away from the finite polynomial zero set.

The Paris Gamma coefficients use the upper and lower Gamma integrals
and a compensated Gaussian moment limit. Stieltjes orthogonality uses
the Green identity and a Vandermonde determinant of interval moments.

The fixed-gap partition formulas reuse the staircase bijection, with
coefficientwise recurrences for the formal denominator identity and
absolute summation for the length-marked series. The ordered-triangle
series comes from two successive gaps and the excess in the triangle
inequality, which give three independent geometric sums.

The continued hypergeometric function is jointly analytic in the
parameters by locally uniform series bounds and the holomorphic disc
propagator. Stieltjes completeness follows from the symmetric polynomial
spans, Stone–Weierstrass, and uniqueness from continuous test functions.

The bounded-multiplicity partition product follows from the formal
product for finite sets of parts and an absolutely dominated limit.
The analytic Durfee-square identity is the limit of the q-Gauss sum.
The joint parameter-analyticity result also covers the principal upper
boundary value through the endpoint of an upper-half-plane continuation.

The Weber complex-zero estimate uses the rotated connection equation,
two-term sector estimates and Cauchy and Banach localization in the
quadratic coordinate.

The formal length-marked partition identities specialize Mathlib's
partition generating product and stabilize its finite coefficients.
The gap-two coefficients follow by formal inversion of the fixed-gap
denominator identity. The complex Van Vleck bound follows from joint
eigenrelations and the dimension of the symmetric polynomial span.

The two largest-part generating functions track the largest part through
the staircase bijection. Removing one maximal part reduces the shifted
rows to the boxed-partition Gaussian binomial sum. The hypergeometric
Frobenius basis at zero uses the Euler-jet Vandermonde determinant and
uniqueness for the differential equation.

The two uniform incomplete-Gamma expressions on the diagonal follow
from the logged saddle integral, the Stirling series, and cancellation
of its even coefficients against reciprocal Stirling.

The formal Durfee-square identity uses the coefficientwise limit of finite
partition denominators and uniqueness of the analytic Durfee coefficients.
The Mathieu characteristic branches extend holomorphically near the real
axis by joint Picard iteration and the simple real characteristic roots.

The diagonal-hook bijection decomposes a symmetric Young diagram into its
hooks and reconstructs it from the decreasing odd hook lengths.
The Gauss endpoint partial sums use binomial and harmonic model sums and
bounds on the accumulated coefficient errors.

Lamé product completeness uses elliptic coordinate changes, the
symmetric polynomial span and Stone–Weierstrass. Finite well-poised
hypergeometric formulas extend across canceled central parameters by
punctured affine perturbations and specialization.

The Lamé all-type completeness folds the rectangle using the eight
reflection signs. The incomplete-Gamma real parameter zeros follow
from strict convexity of a rescaled Laplace integral. The Bell estimate
for the inaccurate logarithmic substitute follows from a positive
quadratic saddle gap.

The nonterminating Dougall sum uses affine perturbation and a uniform
summable bound at canceled parameters. The Gauss regular-singular
classification removes finite poles and applies Liouville’s theorem to
the reweighted coefficients. The six Kummer prefactor seeds agree with
permutation solutions up to constant phases in each half-plane.

The conjugate incomplete-Gamma parameter zeros follow from an analytic
quadratic normal form at the double zero. The spheroidal perturbation
coefficients follow from the ultraspherical mode recursion and divided
differences.

The sharp Bell coefficient estimate uses Fourier extraction on the
exact saddle circle, Taylor expansion of the phase and an integrable
Gaussian error majorant. Combining it with the logarithmic Stirling
estimate gives the Bell number asymptotic.

The Meijer G beta convolution uses Fubini and the complex beta
integral under the stated certificate. The Beukers quotient bound
uses two square identities after substituting `u = √(xy)`.

The Marcum transition moments use a power majorant, rescaling of the
incomplete-Gamma integral, its parameter recurrence and the half-order
error-function formula. The Bessel coefficient recursion follows from
the Hankel coefficient recursion.

The Meijer G logarithmic derivative differentiates the fixed contour
and uses the Gamma recurrence under a shift preserving that contour.
The negative incomplete-Gamma central expansion uses the reflection
identity and the diagonal limit. The beta–Gamma Hankel moments follow
from Binet’s path recurrence and symmetry.

The Marcum tail estimates restrict the sectorial Bessel expansion to
the positive real axis and integrate its bounded remainder. The
leading term uses the half-order Gamma moment and the positive square
root of the scaled damping parameter.

The Thomae group acts on five affine coordinates. The cube rotations
act faithfully on the four body diagonals, with the finite
enumeration verified by Lean’s kernel. The fourth spheroidal
coefficient uses the two next neighbors in the ultraspherical mode
recursion.

The symmetric incomplete-beta leading coefficient follows from an
endpoint change of variables, dominated convergence and the Binet
normalization.

The cube parameter argument takes one of the six anharmonic values by
permuting the three opposite-face sums.

The Schläfli tail integrability proofs compare the ray integrands
to the complex power obtained by factoring out the real ray variable
from the three logarithms.

The Marcum lower integral follows by splitting the full Bessel density,
whose mass is one by the Poisson mixture. The Gauss Barnes residue uses
the reciprocal Gamma function at its simple zero. The coalescent
connection formula differentiates the sine-cleared identity.

The general incomplete-beta leading coefficient compares the beta
and Gamma endpoint integrals at their shared exponential rate.

The Gauss Barnes residue series uses Euler reflection and the
infinity connection formula on the exterior sector.

The spheroidal large-degree estimate projects the Sturm–Liouville
equation onto the ultraspherical basis and cancels the leading
contributions of the two neighboring modes.

The Legendre ellipse proofs follow Olver, Chapter 12, Exercise 13.2.
The contour coefficient uses Fubini with the Neumann integral and
Cauchy's formula. Integrating Heine's kernel estimate gives uniform
convergence on the smaller ellipse.

Barnes contour existence uses a vertical line off the pole lattices,
then inserts small positively oriented circles connected by straight
stems traversed in both directions. The stationary parametrizations
make the concatenated contour smooth.

The Papperitz solution with local logarithms uses the logarithmic
derivative of its analytic gauge to reduce the equation to the
Gauss equation, as in Rao and Lakshminarayanan (3.14)–(3.18).

The central incomplete-beta limits use the odd part of the density
in a quadratic saddle coordinate and dominated Gaussian rescaling.
The diagonal incomplete-Gamma expansion and Binet scaling identify
the general beta transition coefficient.

The collapsed Schläfli integral of Kristensson, Theorem 6.2, follows
from the linear Gauss representation and Euler's integral. The
principal powers in the reflected affine substitution agree on the
complex slit by analytic continuation from the positive real ray.

Meijer G contour existence attaches stationary-to-affine tails to
a smooth Barnes deformation. The signed rectangle index and the
compact correction give the eventual Cauchy index for each contour
kind.

Spheroidal L² completeness starts with polynomial density at zero
coupling. A mixed-coupling Green identity shows that the normalized
mode isometry differs from the identity by a Hilbert–Schmidt operator.
Fredholm surjectivity then gives the expansion.

The Marcum fixed-ratio Bessel tails follow by differentiating the
Poisson series and the lower density integral. The noncentral
chi-squared Chernoff bound fixes the limit on each ray, and continuity
gives the diagonal limits. See Temme, Special Functions, §11.4.

The Gauss Barnes tail estimates use Kristensson's vertical-strip
Gamma bounds (Lemmas 5.4–5.5) with the exact angular gap and
polynomial exponent. One integrable bound on each compact subset
gives locally uniform convergence of the truncations.

The two factorial triple series use the Pochhammer factorial
identities on their exact index support, with vanishing terms
off that support. See Rao and Lakshminarayanan, §7.3.

The noninteger Mathieu Fourier coefficients use the local analytic
characteristic branch and a geometric bound from the adjacent-mode
recurrence. The Gamma recurrence gives the exact factorial factors.

For the mixed Legendre representation of Kristensson, Example 6.1,
a logarithmic change of variable gives the real hyperbolic integral.
Shifting a strip contour below the branch point and taking its
conjugate gives the cosine integral and exponential tail. Holomorphy
of the shifted principal-power integrals gives the complex form.

The Mathieu characteristic value through order six uses the first
three adjacent-mode resolvents in the central Floquet recurrence.

The finite spin identities use the two diagonal ladder products.
Irreducibility follows by isolating one coordinate with the
diagonal spin operator and reaching the rest with the ladders.

The Struve product integral uses Fourier inversion for the
convolution of the odd Poisson weights. The order recurrence and
integration by parts extend the formula to its convergence domain.

The Gauss Barnes residues on the right follow by comparing the
rectangular closure and compact correction with small circles around
the right-hand integer poles. Euler reflection and the Gamma ratio
bounds control the half-integer closing lines.

For the normalized Mathieu function the distant modes contribute a
geometric remainder. The bilinear normalization determines the
quadratic correction to the central coefficient.

The Gauss Barnes representation first sums the right residues in
the unit disk. Holomorphy of the finite integrals and locally uniform
convergence give the identity on the full slit. See Kristensson,
Theorem 5.4, and Olver, Chapter 8, §6.

The Barnes binomial integral uses the Gauss contour representation
with a repeated upper parameter, leaving the binomial series after
Gamma cancellation. See Kristensson, Corollary 5.3, and AAR §2.4.

The Hill eigenfunction enumeration places each counting index in its
eigenvalue block. Initial-value uniqueness bounds its dimension by
two, Gram–Schmidt selects an orthonormal frame, and the full-period
Green identity gives orthogonality across eigenvalues.

Wigner 3j orthogonality follows by reindexing the Racah sum into a
binomial Hahn form. Discrete summation by parts gives its factorial
norm, and the resulting square matrix gives orthogonality in both
index sets.

Watson's theta product and the unit shift in τ relate the rhombic
real root to the rectangular middle root at twice the imaginary
half-period. Rectangular monotonicity then gives the rhombic result.

For the Freud weight, differentiating a fixed moment inserts minus
ξ². Evaluating the Hankel determinant derivative in an orthogonal
basis gives the differential recurrence for the squared recurrence
coefficients. The string equation then gives Painlevé IV.

The Meijer G contour comparison closes the admissible contours on a
common line. The closed cycles have equal winding numbers and the
Gamma bounds make the added segments tend to zero in each overlap.

The symmetric incomplete-beta coefficients follow Temme, Chapters 10
and 11. The Mellin–Barnes deformation and the shifted Gaussian pole
integral give the Taylor coefficients of the saddle remainder at
every order, including at the centre.

The Hill eigenfunction expansion uses the compact symmetric shifted
inverse on the circle. Its Sobolev eigenvectors match the classical
Hill eigenvalue blocks. The inverse into H² transfers the expansion
to uniform convergence, which yields absolute convergence at each point.

The Meijer G shift and inversion transform the contour and its winding
certificate together with the kernel. Contour independence then gives
the identities for the selected contour.

The canonical operator commutators use the product rule and the Lie
brackets of the coordinate rotation fields. Antisymmetry of the
orientation tensor cancels the paired terms in the Casimir commutator.
The Cartesian orbital formula in spherical coordinates uses the
trigonometric radius identity and Euler's formula.

Analyticity of the symmetric incomplete-beta coefficients uses the
analytic saddle inverse and the logarithmic derivative of its divided
difference. This makes the pole-subtracted amplitude jointly analytic
through the saddle.

The Cartesian orbital eigenvalue proofs differentiate the normalized
transverse and axial coordinates along the rotation fields. Their
quadratic contractions reduce the Casimir to the differentiated
Legendre equation.

Barnes' first lemma follows from the Mellin evaluation on a straight
line. Equality of separating contours and a unit-shift recurrence
extend it to the full contour formulation. See Kristensson, Lemma 5.6,
and Andrews, Askey and Roy, §2.4.

The Marcum saddle data follow Temme, (11.81)–(11.83). Conjugation of the
analytic saddle inverse gives coefficient parity, and the divided
difference handles the removable pole. Strict convexity gives pole
uniqueness. The order recurrence and the Poisson mixture give the
zero-order limit.

For the solid harmonics, the Casimir identity gives the Cartesian
Hessian trace after subtracting the first and second radial
derivatives determined by homogeneity.

The Clebsch–Gordan matrix uses the projection orthogonality of the
Wigner 3j symbols. The coupled degrees exhaust the product dimension,
so the column orthogonality also gives row orthogonality.

The cooled-cylinder solution converges to its initial data in the
radial mean-square norm. The compact symmetric radial inverse gives
the Fourier–Bessel eigenbasis, and dominated convergence handles the
heat multipliers. See Temme, §10.3.1.

The Clebsch–Gordan intertwining proof separates the Racah kernel from
its factorial normalization. The reciprocal-factorial shift gives a
telescoping raising identity. Adjointness gives lowering, and magnetic
selection gives the diagonal component.

For noninteger Mathieu order, Ince's uniqueness and the separated
divided differences give local injectivity of the discriminant at a
band edge. The two reflected continuations then give discontinuity at
nonzero integer order.

Meijer G parameter continuity holds on one smooth contour that stays
admissible under small parameter changes. Uniform Gamma bounds for the
affine tails and a compact bound in the middle give dominated convergence.

An irreducible Hermitian spin triple has a highest-weight vector by
finite spectral theory. The ladder norm recurrence forces the last
nonzero weight and gives the normalized spin entries. The invariant
ladder span is the whole space.

The Mathieu characteristic-root enumeration encloses the Fourier
modes and preserves multiplicities on separating circles by Rouché’s
theorem. The normal characteristic paths exhaust that count.

The two finite hypergeometric forms of the Wigner 6j symbol follow by
anchoring Racah’s sum at an extremal triangular or quadrilateral sum.
Reciprocal factorials and Pochhammer factors agree through the terms
that vanish after an earlier termination. See Rao and Lakshminarayanan,
§§6.2–6.5.

The uniform symmetric incomplete-beta expansion uses Temme’s Gaussian
coordinate on the entire real line. Bounds on the analytic endpoint
inverse control the repeated integration-by-parts remainders uniformly,
and uniqueness identifies all the asymptotic coefficients.

The local Meijer G residue expansions use small circles around clusters of
Gamma poles and finite Cauchy closures. Continuity of the circle integrals
identifies the limiting coefficients when the enclosed poles coalesce.

The hypergeometric representations of Meijer G specialize the residue
expansion to a single bottom pole family. Analytic continuation gives
the identity on the principal slit, and contour reflection gives its dual.

The strip Fourier expansion in Mathieu functions uses the exponential
weight of the strip boundaries. The normalized columns approach the
coordinate vectors in weighted ℓ¹, so compact perturbation and
bilinear period-integral duality give completeness.

Meijer G duplication follows from Legendre’s Gamma duplication formula
on the halved contour. The pole separation and winding data transport
under the same affine transformation.

The Meijer G differential equation follows by differentiating the logarithmic
contour integral, applying the Gamma recurrences, and shifting the contour with
the parameters.

The Wigner 6j orthogonality proof uses the three-term recurrence, including
the zero-spin endpoint. Dougall’s terminating 5F4 sum normalizes the column
with a saturated triangle, and the row and column identities transport the
normalization. The zero-spin column yields the weighted sum in 34.5.18.

The Meijer G fundamental frame combines the distinct residue exponents
in a Vandermonde limit at the origin. Uniqueness for the associated
first-order system propagates invertibility to the full half-plane.

The beta-to-gamma continuation follows Temme, (11.47)–(11.53).
Monotone phase levels parametrize the lower contour, and reflection
and local holomorphic inverses give a connected continuation.
The amplitude extends across the saddle after cancellation of its pole.

Hill eigenvalue interlacing starts from the periodic and antiperiodic
Fourier multiplicities of zero potential. Variational comparison
gives continuity along real scaling, and the two discriminant levels
prevent the periodic and antiperiodic eigenvalues from crossing.

The beta-to-gamma contour remainder is absolutely integrable because
the inverse phase grows at both Hankel ends. Its amplitude is bounded
by constant and linear Binet moments after the saddle pole is removed.

The Weierstrass integral representations pair opposite lattice points
and split the remaining representatives into two wedges with half-weight
diagonals. Their Laplace transforms sum geometrically, and the cubic
vanishing of the integrands gives summable integral norms.

The inverse Weierstrass integral lifts the path using the local inverse
and the prescribed continuous square root. A periodic cutoff and
separation of the lattice force the lift to converge to a single pole.

The resonant Meijer G frame is obtained from generic affine
perturbations. Normalized combinations satisfy a shared holomorphic
initial-value problem, whose propagator series converges locally
uniformly as the parameters coalesce.

The terminating Meijer limit uses parameter analyticity in the
convergent cases. Shifting the contour extracts a finite residue sum
for divergent parameter counts, and the reciprocal Gamma factor
eliminates the remaining integral.

The radial heat series recovers the datum pointwise at a continuity
point. A negative-part energy identity proves kernel positivity,
and a smooth quadratic cutoff gives the spatial localization bound.
See Temme, §10.3.1.

The general incomplete-beta coefficients are analytic across the
transition for each fixed positive shape ratio. The beta and Gamma
densities share a weight, and repeated integration by parts gives
analytic coefficient germs identified by uniqueness.

The rational representation of elliptic functions follows Temme,
Exercise 12.6. A polynomial in ℘ clears the poles off the lattice.
Subtracting powers of ℘ then cancels the even principal part. Dividing
the odd part by ℘′ reduces it to the same argument.

Barnes’ second lemma on a vertical line follows from two beta integrals
and Fubini, then the two-Gamma Barnes Mellin identity and the endpoint
Gauss beta evaluation. See Andrews, Askey and Roy, Theorem 2.4.3.

The corrected Weierstrass sigma multiplication constant follows by multiplying the Jacobi
product over the nonzero division grid. Root-of-unity factorization and multisection telescope
the variable products, while the two finite moments determine the exponential and phase.

Barnes’ second lemma for a pole-separating deformation follows from contour translation and
the polynomial Gamma recurrence, followed by the vertical-line evaluation. The Kummer Barnes
contour closes to the right by a factorial majorant on the outer segments, giving its
regularized hypergeometric residue series throughout the left half-plane.

Mathieu’s periodic strip expansions use the signed Fourier localization bounds with parity
to obtain a compact perturbation of the free cosine and sine bases. Period integrals identify
the dual coefficients for analytic periodic data, and the five trigonometric cases specialize
the common uniform convergence result.

Ramanujan’s quarter fourth-power sum (Rao–Lakshminarayanan 9.4) specializes the
nonterminating Dougall sum and simplifies the Gamma factors by duplication.

Ramanujan’s conditionally convergent half-cubed sum (Rao–Lakshminarayanan 9.3) uses an
alternating bound in natural order, Abel’s theorem, Clausen’s square formula, Gauss
contiguity, Kummer’s boundary values and Gamma duplication.

The three Marcum vertical-line formulas use integration by parts for the central Gamma
CDF and bilateral Laplace inversion. Poisson summation extends the right-line formula
with a factorial majorant, and a shift across s = 1 gives the complementary Q formula.

The Weierstrass sigma power series and its entire invariant form use the formal heat
equation derived from the Laurent recursion and scaled Weierstrass differential
equations. After division by the factorial, the DLMF coefficient recurrence gives
an exponential majorant. The zeta expansion and sigma’s logarithmic derivative
identify the Taylor series, and analyticity gives the equality on the whole plane.

The Askey–Gasper positivity proof uses the Askey–Gasper and Ekhad expansion into
Clausen squares, with a terminating Dougall sum for the coefficient comparison.
The last square supplies a strict lower bound extending to α = −1.

The two Lamé-to-Mathieu limits follow by scaling to a fixed interval, continuity of
the indexed simple Sturm roots, and comparison of the normalization integrals.

The Mathieu zero exclusion in the central strip uses the imaginary Lagrange flux.
It is strictly monotone along a ray to an off-axis candidate zero and vanishes at
both endpoints.

The exact beta–Gamma remainder contour follows Temme (11.50)–(11.58). Vertical
inversion contours are compared through primitives of the continued integrands.
A local deformation through the saddle handles coincidence with the pole. Taylor
subtraction and absolute integrability yield the finite remainder norm bound.

The Riemann theta product identities use the cosets of the rotated integer lattice
and finite character orthogonality. The surviving character sum counts the independent
row classes, and zero characteristics give the ordinary theta formula.

The 0F1 Barnes representation and its locally uniform convergence follow Kristensson,
Chapter 7, Theorem 7.3. Uniform Gamma bounds on strips justify successive right shifts
across the natural-number poles, followed by factorial decay of the shifted integrals.

Ramanujan’s fifth-power evaluation follows Rao and Lakshminarayanan (9.5). Finite
Whipple transformations, a binomial-convolution bound for the limiting series,
and Dixon’s sum with Gamma duplication give the identity.

The four Mathieu trace sums use the orthogonal Fourier overlaps of the periodic
expansions. A finite tridiagonal trace comparison controls the boundary term by
the spectral gap, and cancellation between adjacent Fourier coefficients gives
absolute convergence.

The Kampé de Fériet Euler transformation follows Rao and Lakshminarayanan
(7.110)–(7.112). A bounded rising-factorial ratio proves absolute convergence,
and Thomae’s transformation identifies the inner sums.

Riemann theta inversion uses TauCeti’s multidimensional Poisson summation and
Fourier change of variables. The positive-definite Gaussian gives the identity
on imaginary data, and the holomorphic identity theorem extends it within Siegel
space. A two-by-two determinant calculation justifies the principal branch in
genus at most two.

The Airy cubic-product integrals use a Gaussian average of Ai, bilateral Laplace
transforms, a shifted Airy contour and Gamma moments. The oscillatory left-tail
expansion justifies the ordinary improper integrals and passage from Abel damping.

The repeated-parameter hypergeometric digamma evaluation follows Rao and
Lakshminarayanan (9.32). Finite rising-factorial partial fractions reduce it
to Gauss’s sum and its derivative, and analytic continuation extends the result.

Watson’s theta expansion (DLMF 20.8.1) uses a half-period translation to a
Gaussian-weighted cosecant series. Jacobi’s derivative formula matches the
residues. Reflection makes the divided difference removable, and elliptic
Liouville forces the difference to vanish.

Temme’s lower-degree Legendre expansion follows from the inhomogeneous
differential equation for the polynomial part of Q. The derivative recurrence
gives the forcing in the Legendre basis. Comparison of highest coefficients
gives uniqueness below degree n.

Heun’s off-diagonal Pochhammer orthogonality uses continuation of the endpoint
Frobenius germs and logarithmic lifts on the four arcs. The weighted Wronskian
is a primitive with zero net change around the contour.

The Airy-square Bessel integral (DLMF 9.11.3) starts from two oscillatory Airy
integrals on squares. An integration-by-parts estimate permits the ellipse
cutoff, where polar coordinates and the Bessel Jacobi–Anger integral apply.

For double Heun polynomial orthogonality the same contour Wronskian gives
the off-diagonal determinant. In the coincident-equation case, a
finite-dimensional weighted derivative gives a nonzero relation between
the two contour moments.

The Volterra logarithmic expansion follows Olver, Chapter 8, §11.
The fixed-radius Hankel Gamma identity gives a logarithmic quotient.
Contour deformation extracts the exponential term, and the finite
geometric expansion gives the remainder bound.

For Olver’s first-kind Schläfli loop, a circle in the right half-plane surrounds
the two principal square roots. Squaring maps the loop into the slit plane.
A homotopy computes its winding, and the exponential covering supplies the
normalized logarithms.

Olver’s second-kind Schläfli contour uses two elliptical lobes joined at a
real base point. Deformation to circles gives opposite orientations, while
rectangle bounds on the traces and their filled hulls keep the branch factors
in the required slit planes.

Olver’s principal complex Legendre normal equation follows from the
associated Legendre differential equation under the cosh substitution.
The square-root weight cancels the first derivative, with the branch
conditions checked throughout the stated strip.

The AAR unit-argument three-over-two connections use beta averages of the
Gauss connection formula and parameter continuation. Gauss summation gives
the balanced specialization after the common parameter cancels.

The Legendre second-kind degree ratio uses the toroidal Gauss representation.
A uniform bound on the simultaneous Pochhammer shifts permits Tannery's
theorem, and the Gamma recurrence computes the prefactor ratio.

Elliott’s identity follows from the adjacent-parameter derivative identities
and Gauss’s endpoint evaluation, with continuation in the regularized
parameters.

The Airy phase remainder in DLMF §9.8(iv) uses Nicholson’s integral as
a Stieltjes representation and complete Bernstein reciprocity. The
positive measure gives the all-orders remainder inequalities.

The Legendre Casoratian gives a forward contraction for the normalized
ratio of first- and second-kind solutions. It yields the first-kind degree
ratio and the vanishing second-kind to first-kind quotient.

For the derivative Airy phase, the tail of the Nicholson density represents
the derivative modulus as a complete Bernstein function. Its reciprocal
is Stieltjes and gives the sign and first-omitted-term bound.

Mathieu’s two Bessel-kernel integral equations use the kernel differential
identity and the moving endpoint, where the edge derivatives agree. The
Wronskian fixes the normalization of the second solution.

The Appell F₄ resonance limit follows by regularizing both lower
parameters. Gamma reflection exposes the sine denominator, and a shift of
the double-series indices cancels the numerator at its integral zeros.

The Legendre large-order ratios in Temme §13.3 follow from Whipple’s
transformation for the second kind and the Pfaff transformation for the
first kind. A forward contraction gives the vanishing quotient.

The two rectangular Carlitz sums use terminating Chu–Vandermonde and
Saalschütz convolutions, following Rao and Lakshminarayanan §7.10.

The AAR exponential character classification uses the differential
equation of a translated character. An integral of the continuous
character supplies its differentiability for the positive-ray case.
The AAR exponential ratio inequality follows by factoring a ratio of
hyperbolic sines and using monotonicity of the scaled hyperbolic cotangent.

The Heun Jacobi recurrence equivalence follows from complex Jacobi
orthogonality and the tridiagonal Heun action. The Gauss equation and
locally uniform derivative convergence show that the finite-truncation
boundary terms vanish.

Duverney’s integer sine polynomial is the imaginary part of the binomial
expansion of the odd power of the unit complex exponential. Its extreme
coefficients give the degree and the derivative at zero.

Hardy’s Ramanujan class satisfies Carlson’s growth bounds on the right
half-plane. The analytic identity principle extends uniqueness to the
entire stated domain.

The reciprocal-exponential half-line integral is a Gaussian after a
square substitution and a reciprocal symmetry.

The incomplete-gamma median expansion in DLMF 8.12.22 uses the odd
half-line saddle moments and analytic inversion of the local mass.
The cubic local-density expansion identifies the printed offsets.

Rao and Lakshminarayanan’s terminating Kampé de Fériet transformation
uses finite support in one index and a reversed terminating
hypergeometric convolution on each summation fiber.

The shared-lower-parameter Kampé de Fériet reduction uses a finite
convolution, falling-factorial moments, and Gauss summation.
