# Second Lean review of DLMF at 7c949a24

This review follows `CODE_REVIEW_20261212.md`, whose findings were implemented in 7c949a24, and
does not repeat them. All 2,471 files in `DLMF/` were scanned mechanically. Five read-only
reviewers sampled about 100 files across every area for the judgement criteria. Every upstream
match below was located by grep in the pinned Mathlib or TauCeti sources; the main items were
re-checked against the source. No Lean file was changed. Paths are relative to `DLMF/`.

## 0. What passes

- Every file is a `module` and has a module docstring. No line exceeds 100 characters, and no
  file exceeds 1,500 lines. The import survey reports no new two-way pairs, cycles, unreachable
  modules or foundational violations. No foundational file contains `sorry`.
- Formal docstrings: the scan found one public declaration without an immediately preceding
  docstring (`Hypergeometric/RiemannQuadratic.lean:91`). It is a false positive: a `--` comment
  sits between the docstring and the declaration. Move that comment into the docstring.
- No definition names contain underscores. Apart from the two sanctioned dot-notation lemmas
  (`DifferentiableOn.regularizedGaussHypergeometric` and
  `DirichletCharacter.isDirichletCharacterFn`), every declaration lives in `DLMF.<Area>`.

## 1. File organization

1. **Top-level files without a directory.**
   - `Bailey.lean` and `BaileyLemma.lean` re-export `QSeries.BaileyIdentities` and
     `QSeries.BaileyLemma`. They have no `DLMF/Bailey/` directory, and
     `Combinatorics/PartitionIdentities/RogersRamanujan.lean:14` and
     `Hypergeometric/Identities/Whipple.lean:12` import them. Point those importers at the
     `QSeries` modules and delete both files, or keep them one round as deprecated shims.
   - `Partitions.lean` holds real declarations (`partitionFunction`, which is central:
     DLMF 26.9 and 27.14) in the non-area namespace `DLMF.Partitions`, outside the `DLMF.Basic`
     closure. Five Combinatorics and NumberTheory modules import it. Move it to
     `Combinatorics/Basic/Partitions.lean`. Its 15-line proof of `p(0) = 1` is
     `Fintype.card_unique` via Mathlib's `Nat.Partition.UniquePartitionZero`.
2. **Empty directories.** `DLMF/Review/` and `DLMF/Tactic/` are empty and untracked; remove them.
3. **Umbrellas importing outside their own directory.**
   - `Gamma.lean:60` imports lean-codes' `ToMathlib.Algebra.Polynomial.PochhammerIdentities`.
   - `IncompleteGamma.lean:19` imports `DLMF.Core.MathlibCoverage`.
   - `GeneralizedHypergeometric.lean:48–51` imports three Hypergeometric modules and a Mathlib
     module.
   - `AsymptoticApproximations.lean:15–50` imports six `DLMFMathlib` modules and two Gamma
     modules.

   The rule "`DLMF/foo.lean` imports `DLMF/foo/`" asks that these imports move to the leaf
   modules that use them, or to `DLMFMathlib.lean` and `DLMF.lean`.
4. **`DLMF/Basic.lean`.** Eight of its 74 imports are already re-exported by an area's
   `Basic.lean`: `Airy.Basic.{Connections,Maclaurin,ModulusPhase,Scorer}`,
   `Gamma.Basic.{BarnesG,ScaledGamma}`, `Heun.Basic.Equation` and
   `WignerSymbols.Basic.TriangleConditions`. Import only the area `Basic` umbrellas. That leaves
   the nested `Basic` files of AlgebraicAnalytic, AsymptoticApproximations, Coulomb/Energy,
   Mathieu/Hill and similar areas.
5. **Areas without a top-level `Basic`.** AlgebraicAnalytic and AsymptoticApproximations have
   per-section `Basic` files (DLMF §§1.x and 2.x), which is reasonable. WaveEquation has no DLMF
   chapter and no foundational content, which is acceptable.

## 2. Foundational layer: misplaced and duplicate content

**Two canonical homes, or upstream copies (AGENTS pattern 1 or "one canonical home").**
- σ_ℓ(η) carries the tag 33.2.E10 three times: `Coulomb/Basic/Functions.lean:98`
  (`coulombSigma`, principal branch), `Coulomb/Basic/AuxiliaryData.lean:85` (`phaseShift`,
  DLMF's continuous branch) and `Coulomb/RhoEtaEquation.lean:437`. Keep one tagged definition and
  describe the other as a variant.
- `Airy/Framework.lean:84–114` defines `airyBesselJOnLog`, `airyBesselKOnLog`,
  `airyBesselYOnLog` and a Hankel pair, duplicating `DLMF.Bessel.*OnLog`. The K and Y copies take
  a junk value at integer order. Use the Bessel definitions.
- The principal value on `(0, ∞)` is defined three ways: `Airy/Framework.lean:68`,
  `EllipticIntegrals/Basic/Symmetric.lean:82` and `Core/Basic.lean:162`. `improperAtBot`
  (`Airy/Framework.lean:51`) belongs in `Core/Basic.lean` next to `HasIntegralAtBot`.
- Several local definitions duplicate upstream ones:
  - `Gamma/Basic/Digamma.lean:59`: `Real.digamma` is TauCeti's `Real.digamma = logDeriv Gamma`
    (TauCeti `Analysis/SpecialFunctions/Gamma/Real.lean:56`), and TauCeti already has
    `digamma_one`, `digamma_apply_add_one` and `digamma_apply_add_nat`.
    `Gamma/Basic/RealDigamma.lean` restates three TauCeti lemmas and has no users.
  - `Weierstrass/Basic/Functions.lean:53`: `weierstrassZeta` is TauCeti's
    `PeriodPair.weierstrassZeta`. `MathlibCoverage` already records the match as exact.
  - `IncompleteGamma/Basic/TauCetiBridge.lean:33–54`: `tricomiIncompleteGamma`,
    `regularizedGamma` and `regularizedIncompleteGammaQ` equal the TauCeti functions by `rfl`.
  - `SphericalHarmonics/Basic.lean:62`: `laplacianEuclidean` is TauCeti's
    `MvPolynomial.laplacian`, and `IsHarmonicHomogeneous` is membership in `harmonicSubmodule`.

  Per AGENTS.md, adopt the upstream definition and keep each local name as a deprecated alias
  for one round. This changes definition bodies, so it needs your approval.
- `Coulomb/Basic/Functions.lean:44`: `coulombF`, `coulombG`, `coulombH±` and `coulombθ` live in
  `DLMF.Confluent`, but Coulomb is not one of the directories that `DLMF.Confluent` spans. Move
  them to `DLMF.Coulomb`. The real Legendre integrals in `DLMF.Elliptic.Real`
  (`Elliptic/Basic/Integrals.lean:61–126`) belong in `DLMF.EllipticIntegrals.Real`.

**Theorem-layer data in Basic.** AGENTS.md assigns expansion coefficients and asymptotics to the
theorem layer.
- `Lame/Basic/RecurrenceData.lean:202–250`: `lameTau0` through `lameTau4`.
- `Spheroidal/Basic/EquationAndSpectralData.lean:422–560`: the large-γ eigenvalue coefficients.
- `Coulomb/Basic/AuxiliaryData.lean:100–260`: the coefficients of §§33.6, 33.9, 33.11 and 33.12.
- `AsymptoticApproximations/Integrals/Basic.lean:93–163`: `laplaceCoeff`, `stationaryPhaseP` and
  the Bleistein data.
- `ParabolicCylinder/Basic/Functions.lean`: `parabolicCylinderMoment`.
- `NumberTheory/Basic/Functions.lean:129,136`: the prime number theorem. It also pulls
  `DLMFMathlib.NumberTheory.PrimeNumberTheorem` into the foundation.

**Foundational API sitting in the theorem layer.**
- Legendre:
  - the associated Legendre ODE for `P^μ_ν` and `Q^μ_ν`
    (`Legendre/Associated/ConjugationAndValues.lean:227,362,526`);
  - the Wronskians 14.2.3–14.2.7 (`Associated/Wronskians.lean:322–394`);
  - the conical ODE and Wronskian (`Conical.lean:82,223`);
  - `legendrePolyR` (`IntegerTheory.lean:86`).
- Error functions: the symmetries 7.4.1–7.4.6, which have one-line proofs
  (`ErrorFunctions/Relations.lean:68–110`).
- Confluent:
  - The Wronskians 13.2.33–34 and `conj_kummerU` sit in `Confluent/BasicProperties/`, which is
    theorem layer despite its name.
  - `Wronskians.lean:11` imports lean-codes' Carlson module only for
    `exp(ix) − exp(−ix) = 2i sin x`. Use Mathlib's `Complex.two_sin`.
- Parabolic cylinder: `W(a, x)` (`pcfW`, `ParabolicCylinder/Weber/Solutions.lean:85`).
- Elliptic integrals: `completeEllipticK_neg` and `completeEllipticE_neg`, and the holomorphy
  theorem (`EllipticIntegrals/LegendreDefinitions.lean:151,156,200`). The file name suggests
  definitions, but the file contains none.
- Lamé: there is no `Basic/Properties`. The values at k = 0 are in `Lame/SpecialCases.lean`
  (through `import all`) and the equivalences of the equation forms are in
  `DifferentialEquations.lean`.
- Missing API:
  - `Real.continuous_airyAi`, which is re-derived in at least five places
    (`Airy/SquareTools.lean:284`, `Zeros/RealAndAi.lean:426`, two `AiryEnvelope*` files);
  - `differentiable_barnesG`;
  - `differentiableAt_digamma` in Basic;
  - complex bridges `lowerIncompleteGamma`/`upperIncompleteGamma` ↔ TauCeti
    `Complex.lowerIncompleteGamma`/`upperIncompleteGamma`;
  - `Real.logIntegralLi` ↔ TauCeti `Real.logIntegral`;
  - the spherical Bessel functions `y_n`, `h_n^{(2)}` and `k_n` (no `dlmf 10.47` tag exists
    anywhere).

## 3. Proofs and lemmas that Mathlib or TauCeti already provides

| Local | Upstream |
|---|---|
| `Lame/Coexistence.lean:166` `SineSeries.mul_le_one_of_le_one` | `mul_le_one₀` |
| `OrthogonalPolynomials/UnitCircle.lean:78` `norm_sq_eq_mul_star` | `Complex.mul_conj'` |
| `Spheroidal/Basic/Equation.lean:79` `hasDerivAt_re_comp_ofReal` | `HasDerivAt.real_of_complex` |
| `Hypergeometric/Basic/Pochhammer.lean:105` `pochhammer_add` | `ascPochhammer_mul` |
| `Hypergeometric/Basic/Pochhammer.lean:166` `pochhammer_neg_nat_eq_zero` | `ascPochhammer_eval_neg_natCast_of_lt` |
| `QSeries/Basic/PochhammerProperties.lean:94,105,187,205` | TauCeti `tprod_one_sub_pow_mul_ne_zero`, `…_eq`, `norm_pow_lt_one`, `multipliable_one_sub_pow_mul` |
| `Legendre/SimplePole/CoefficientData.lean:59` `sqrt_sq_eq` | TauCeti `Complex.sq_sqrt` |
| `Legendre/Basic/Properties.lean:362` `recip_mem_slitPlane'` | `Complex.inv_mem_slitPlane` (DLMFMathlib) |
| `Legendre/IntegerTheory.lean:107` | `Polynomial.eval_ofReal_map_algebraMap` (DLMFMathlib) |
| `QHypergeometric/SearsTransformation.lean:125` `eq_of_eventually_punctured` | `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE` |
| `Bessel/Basic/RegularizedSeries.lean:58,118,157` | Mathlib/TauCeti `regularizedHGFun…` lemmas (`…_zero_singleton_eq_mul_add_mul`, `summable_pow_mul_regularizedHGFunCoeff_zero`, `regularizedHGFunCoeff_zero_singleton`) |
| `Airy/Basic/Properties.lean:72,114` `reg0F1_*` | the same Mathlib lemmas |
| `EllipticIntegrals/LegendreDefinitions.lean:190–194` | `Real.isFiniteMeasure_restrict_Ioc` |
| `ParabolicCylinder/Basic/Wronskians.lean:158` | `pi_mul_inv_Gamma_mul_inv_Gamma_one_sub` (DLMFMathlib) |
| `ErrorFunctions/Basic/Properties.lean:149,165`, `Relations.lean:88` (Dawson) | TauCeti `hasDerivAt_dawson`, `differentiable_dawson`, `dawson_neg` |
| `Zeta/IntegerArguments/FunctionValues.lean:803,831,919` | `Finset.sum_range_sub`, `Nat.factorial_mul_factorial_dvd_factorial_add`, `abs_sub` |
| `Elementary/Basic/InverseHyperbolic.lean:263` `Hyperbolic.sqrt_ofReal` | `Complex.sqrt_of_nonneg` |
| `BernoulliEuler/Basic/Polynomials.lean:193` | `Polynomial.derivative_euler_succ` |
| `ErrorFunctions/AnalyticProperties.lean:331` `re_pos_of_abs_arg_lt` | `Complex.abs_arg_lt_pi_div_two_iff` |
| `Struve/Basic/AngerWeber.lean:61` | `intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv` |
| `WaveEquation/Helmholtz.lean:115,183` Cartesian Laplacians | Mathlib `Δ` (`InnerProductSpace/Laplacian.lean`) |
| `Core/Basic.lean:384` `oddProduct` | needs a bridge to `Nat.doubleFactorial` |

**Copies inside the project.**
- `Γ(s+n) = (s)ₙ Γ(s)` appears four times: `Hypergeometric/Basic/Pochhammer.lean:91`, private in
  `GeneralizedHypergeometric/KampeDeFeriet.lean:188`, `Bessel/NeumannSeries.lean:424` and
  `GeneralizedHypergeometric/MeijerGResidues.lean:315`. The Basic version also assumes
  `0 < re α` where "α not a nonpositive integer" suffices.
- Shifted p-series summability is proved three times: `Polylog/Basic/Series.lean:57`,
  `Zeta/IntegerArguments/FunctionValues.lean:1045` and `Gamma/Basic/Definitions.lean:94`.
- `pochhammer_half` is proved twice: `OrthogonalPolynomials/Basic/Classical.lean:304` and
  `ErrorFunctions/BoundsAsymptotics/GaussianRemainders.lean:333`.
- The bounds `|sn|, |cn| ≤ 1` are proved twice: `Lame/Coexistence.lean:140,146` and
  `JacobiElliptic/Integrals.lean:108`.
- The `linearODEReciprocalRaw` computation is proved twice: `Mathieu/Basic/Properties.lean:142`
  and `Heun/Basic/Equation.lean:176`.
- `eleven_dvd_card_partition` (`NumberTheory/PartitionDissections.lean:1487`) is a third name
  for Ramanujan's congruence mod 11.
- `Hypergeometric/Basic/CutPlane.lean:527` is a weaker copy of
  `SpecialValues.lean:47 regularizedGaussHypergeometric_zero`. The `hc` at `:522` is
  unnecessary (checked in Lean).

## 4. Generality and hypotheses

- Pochhammer and q-Pochhammer identities are stated only over ℂ: `pochhammer_add_eq_sum`,
  `pochhammer_reflect`, `qPochhammer_invert_base` and `qPochhammer_reverse`. State them for
  `ascPochhammer R` over a commutative ring and keep ℂ corollaries.
- `AlgebraicAnalytic/Summability/Basic.lean:67–141`: `HasAbelSum`, `HasCesaroSum` and
  `seriesPartialSum` are fixed to ℂ; generalize to a normed space.
  `Core/Basic.lean:69–136`: `HasIntegralAt*` is fixed to `ℝ → ℂ`.
- `Combinatorics/Stirling/RecurrencesAndIdentities.lean:619–652`: Newton's forward-difference
  formula is buried in a proof and stated over ℂ. Extract it for `K[X]` with `CharZero K`.
- `SphericalHarmonics/ZonalTools.lean:759,764` are fixed to `Fin 3`.
- Hypotheses:
  - `OrthogonalPolynomials/Basic/Classical.lean:502`: `-1 < re α` can be weakened to
    `α + 1 ∉ -ℕ` (needs a primed form).
  - `Mathieu/Basic/Properties.lean:61,101`: the `HasDerivAt` hypotheses quantify over every ζ,
    but only one point is used.
  - `AlgebraicAnalytic/ODE/SturmLiouville.lean:80`: `liouville_normal_form` has an unused `_hq`
    and no primed version.
- `set_option linter.unusedVariables false` appears 13 times (plus two `unusedSimpArgs` and two `unusedTactic` suppressions) (for example
  `RiemannTheta/Products.lean:61,81` and `WignerSymbols/OrbitalModes.lean:75,525`), which the
  shared rules forbid. Use an underscore name with a source comment instead.

## 5. Naming

- **Equation numbers in names.** 169 declarations in 32 files, mostly Legendre, for example:
  - `associatedQ_recurrence_7` (14.10.E7)
  - `legendre_singular_15` (14.8.E15)
  - `regularizedIncompleteBeta_contiguous_15` (8.17.E15)
  - `ferrers_wronskian_5`
  - `sum_reorder₁₇`

  The worst files are `Legendre/AssociatedRecurrences.lean`,
  `Legendre/SpecialValues/IntegerDegrees.lean`, `Legendre/Connections.lean`,
  `Legendre/Singularities.lean` and `IncompleteGamma/Beta.lean` (11–16 each). Rename them by
  their mathematical content and record the renames in the rename map.
- **Abbreviated prefixes.**
  - `pcf…`: 66 public definitions and about 90 more declarations, including public `pcfW_aux_*`.
  - `zonal_…`: generic lemmas in `SphericalHarmonics/ZonalTools.lean`.
  - `bernBasic_`, `trigBasic_`, `hyperBasic_`: Elementary and BernoulliEuler Basic.
  - Others: `qShiftBasic_*`, `watson_alg8`, `reg0F1_*`, `cf_equation_of_minimal` (spell out
    "continued fraction"), `divisorCountK`, `residueSetPM`, `setGeTwo`, `rootsIn`,
    `legendrePolyR`.
  - Airy: `AiSquare.{bound,ibp,decomp,…}` in `Airy/SquareTools.lean`.
- **`Aux`/`aux`.** 162 names. `expIntAuxF/GOnLog` and `genTrigAuxF` are DLMF's named auxiliary
  functions f, g. The concept is legitimate, so spell them out (`sinIntegralAuxiliaryFOnLog`).
  `expIntAuxCoeff`, `betaAuxF`, `ratioThree_isBigO_aux` and the `_aux` lemmas in
  `Legendre/OrderMinimality.lean` and `EllipticIntegrals/*` are helpers that need real names.
  Rename the files `Hypergeometric/BarnesAux.lean` and `SphericalHarmonics/FourierBesselAux.lean`.
- **Conclusion-first violations.**
  - `faddeevaW_entire` → `differentiable_faddeevaW`
  - `fresnelC_hasSum` → `hasSum_fresnelC`
  - `sinIntegral_odd` → `sinIntegral_neg`
  - `arcsinh_analytic` and five siblings → `analyticOnNhd_arcsinh` and so on
  - `lambertW_principal_analytic`
  - `generalizedHypergeometric_hasSum_disk`
  - `qPochhammer_order_hasProd`
  - `moments_identity`
  - `Airy/ModulusPhase` style `*_continuous`
- **Other naming problems.**
  - Generic lemmas carry an area prefix, for example `legendre_sin_add_one_mul_pi`.
  - `Elliptic/Basic/Theta.lean:75`: `pi_ne_zero'` clashes with the primed "stronger than DLMF"
    convention.
  - Conjunction lemmas should be split: `Real.voigt_symmetry`, `fresnel_neg`, and the
    holomorphy statement at `LegendreDefinitions.lean:200`.
  - `Polylog/Basic/Series.lean:81,99`: `polylogSeries_one` (order 1) and
    `polylogSeries_one_eq_zeta` (argument 1) are ambiguous.

## 6. Generic lemmas in area files (move to `DLMFMathlib`)

- Power-series multisection (`sect`, `eq_sum_sect`, `sect_mul_expand`, `hasProd_expand`, …)
  at `NumberTheory/PartitionDissections.lean:228–405`. Moving it also relieves this 1,499-line
  file.
- Ritt's theorem and the Borel–Ritt construction (`AsymptoticApproximations/Basics/OrderSymbols.lean:230–790`).
- Pincherle's criterion (`Spheroidal/Eigenvalues.lean:138`), which belongs in `DLMF.Core`.
- `ExpDecay` and its API (`Airy/SquareTools.lean:116–237`).
- Positive-definite coercivity (`RiemannTheta/Basic/Convergence.lean:94`).
- Appell-sequence lemmas (`BernoulliEuler/Basic/Polynomials.lean:127–190`).
- `ascPochhammer_eval_nonneg` and `ascPochhammer_eval_mono` (`QSeries/Basic/PochhammerProperties.lean:180,191`,
  `Hypergeometric/Basic/GaussSeries.lean`).
- ODE and derivative helpers in `Heun/Basic/Equation.lean:108–168` and
  `Mathieu/Basic/Properties.lean:123,371,377`.
- Slit-plane and complex helpers in `Legendre/Basic/Properties.lean:265,272,380`,
  `Legendre/HarmonicsTools.lean:78`, `ErrorFunctions/ZeroClassification.lean:209,316` and
  `ParabolicCylinder/Basic/WeberEquation.lean:189`.

## 7. Proof structure and repetition

- **Repeated specifications.** The eight-part Ince specification is written out 16 times
  (`Mathieu/Hill/InceReflection.lean:821,863,1038,1214`, `InceLimits.lean:538,1036`, …).
  Package it as a structure `IsInceCosSpec` / `IsInceSinSpec`.
- **Repeated blocks.**
  - `Struve/Asymptotics/TurningPointEstimates.lean:153/570` (~37 lines)
  - `Coulomb/Energy/Connection.lean:210/308` (~25 lines) and `761/850`
  - `ParabolicCylinder/Basic/Wronskians.lean:167/208` (~25 lines)
  - `Mathieu/Basic/Properties.lean:590/610` (~20 lines)
  - `QSeries/Basic/PochhammerProperties.lean:97/108/207`
  - `PartitionDissections.lean`: the mod 5 and mod 7 blocks; parametrize by the modulus.
- **Generated certificates.** Most of the 87,000 operators without spaces sit in machine-written
  `linear_combination` coefficients, for example `JacobiElliptic/Cyclic/QuarterPeriodAndThreePoint.lean:245`
  and `TripleProducts.lean`. Those proofs are unreadable and fragile. Prefer intermediate
  `have`s over a single certificate, or at least generate spaced output. Hand-written files
  without operator spacing include `Legendre/AssociatedRecurrences.lean` (`z-1 ∈ slitPlane`), 19
  QHypergeometric files and `Elementary/Basic/InverseHyperbolic.lean`.
- **Heartbeats.** There are 128 `maxHeartbeats` overrides in 90 files. Fifteen use
  `maxHeartbeats 0`, which means no limit, mainly in `Theta/PowerSeries/*`, `JacobiElliptic/*`
  and `Weierstrass/Series/LogarithmicSigma.lean`, some file-wide. Remove the unlimited ones
  first.
- **`show`/`change`.** About 4,900 standalone `show` lines and 3,900 `change` lines. The shared
  rules discourage restating goals. Fix this opportunistically when touching a proof.
- The earlier inventory still lists 2,681 proofs over 50 lines. Two examples from this round:
  `BernoulliEuler/Series.lean:641` (151 lines at 800,000 heartbeats) and the 1,499-line
  `PartitionDissections.lean`.

## 8. Documentation

- **Internal identifiers.** 26 internal ledger IDs (`TEM-09-xx`, `TEM-10-07`) in docstrings, for
  example `Bessel/Basic/Definitions.lean:145`. Cite Temme by section and equation.
- **Process wording and templates.**
  - "Proved: at k = 0 …" in `Lame/SpecialCases.lean:548–600`.
  - "Helper lemma for X" docstrings (12 in OrthogonalPolynomials).
  - Docstrings that restate the Lean term (`OrthogonalPolynomials/Basic/Classical.lean:489–580`).
  - Template docstrings in `ExpIntegrals/Basic/Functions.lean` that give no branch, domain or
    totalized value (`Ei 0`, `li 1`, the cut).
- **Inaccurate text.**
  - `Spheroidal/Basic/EquationAndSpectralData.lean:37` mentions nonexistent `Alt` variants.
  - `ErrorFunctions/Basic/Properties.lean:21` lists `erf_zero`, which lives in Confluent.
  - `AlgebraicAnalytic/Calculus/Basic.lean:264` cites a wrong name (`laplacian_eq_div_grad`).
  - `GeneralizedHypergeometric/Basic/ParametersAndSeries.lean:45`: typo "(DLMF16.1)".
  - `Gamma/Basic/Definitions.lean` contains only the Weierstrass product term.
  - `Legendre/Basic/Functions.lean:40,52` should state the totalized value off the domain.

## Implementation (2026-12-12)

The findings above were implemented on 2026-12-12, partly in commit a598bd8b and partly in
the working tree after it. Compared with 7c949a24, 687 files changed: 36 added, 5 deleted,
4 renamed. The rename map `reports/RenameMap20261101.tsv` gained 944 lines. Every renamed,
moved or deleted public declaration and module is recorded there.

### Done

- **Organization.**
  - `DLMF/Bailey.lean`, `DLMF/BaileyLemma.lean` and `DLMF/Partitions.lean` are removed.
  - The partition function now lives in `NumberTheory/Basic/Partitions.lean`.
  - The empty `Review/` and `Tactic/` directories are removed.
  - Area umbrellas no longer import foreign modules, and `DLMF/Basic.lean` drops redundant
    imports.
  - The Bailey files use `DLMF.QSeries.Bailey`.
  - The Coulomb functions use `DLMF.Coulomb`.
- **Foundational layer.**
  - Moved out of `Basic`, to the theorem layer:
    - the prime number theorem pair (now in `NumberTheory/Primes.lean`);
    - the Spheroidal, Coulomb and asymptotic-integral expansion coefficients (to new
      `ExpansionCoefficients` files);
    - the Lamé τ data.
  - Moved into `Basic`:
    - the associated and conical Legendre equations and the Legendre polynomial;
    - W(a,x) (`ParabolicCylinder/Basic/Weber.lean`);
    - the erf, Fresnel and Voigt symmetries;
    - the complex digamma differentiability;
    - continuity of the real Airy functions;
    - the Lamé k = 0 case.
  - New in `Basic`:
    - the spherical Bessel functions y_n, h_n⁽²⁾ and k_n;
    - differentiability of Barnes G;
    - TauCeti bridges for the incomplete Gamma functions and li.
  - `Gamma/Basic/Definitions.lean` is renamed `WeierstrassProduct.lean`.
- **Upstream adoption.**
  - `Real.digamma` (TauCeti) replaces the local real digamma.
  - `PeriodPair.weierstrassZeta` replaces the local `weierstrassZeta`.
  - `MvPolynomial.laplacian`/`harmonicSubmodule` replace the local Laplacian.
  - The old names remain as deprecated aliases for one cleanup round.
  - About 25 duplicates of Mathlib or TauCeti lemmas are deleted, as are the duplicate
    copies of Γ(s+n) = (s)ₙΓ(s), the Airy copies of the Bessel log-plane functions and the
    local principal value (now in `Core`).
- **DLMFMathlib.** 25 new modules collect generic lemmas that had lived in areas, for
  example Appell sequences, power-series multisection, Newton's forward difference,
  `Polynomial.rootCountIoo` and the parametric interval-integral derivative.
- **Names.**
  - About 700 declarations renamed:
    - 165 names that encoded equation numbers;
    - every `pcf…` name, now `parabolicCylinder…`;
    - 101 `Aux` names;
    - the misc and conclusion-first cases.
  - Two files renamed: `BarnesAux` → `BarnesIntegral` and `FourierBesselAux` →
    `PolarAndGaussianSubordination`.
- **Generality and hypotheses.**
  - Generalized beyond ℂ:
    - Pochhammer identities (to commutative rings);
    - q-Pochhammer identities (to fields);
    - Abel and Cesàro summation (to normed spaces);
    - Appell and multisection lemmas.
  - Zonal integrability now holds in any dimension.
  - `liouville_normal_form'` drops a continuity hypothesis.
  - Redundant hypotheses were dropped in several untagged helpers.
- **Proof hygiene.**
  - Every `set_option linter.* false` and every `maxHeartbeats 0` in `DLMF/` and
    `DLMFMathlib/` is gone. Unused hypotheses of faithfully stated theorems carry a `_`
    prefix, and 15 unlimited heartbeat budgets became 4,000,000.
  - The three unlimited budgets in `DLMFMathlib` were not needed at all.
  - The Euler-number series proof now builds at default heartbeats.
  - Repeated blocks became lemmas or structures, for example the Ince specification
    (`IsInceCosSpec`/`IsInceSinSpec`) and shared lemmas in Struve, Coulomb, ParabolicCylinder
    and the mod-5/7 congruences.
- **Documentation.**
  - Internal ledger IDs were removed from docstrings.
  - Template and process docstrings were rewritten (ExpIntegrals, Lamé, OrthogonalPolynomials).
  - The inaccurate texts listed in §8 were corrected.

### Not done

- **Too large:**
  - the `linear_combination` spacing in `SymmetricReductionIdentities` (the file would exceed
    1,500 lines).
- **Blocked by import layering.** These would need a foundational file to import a
  theorem-layer module:
  - Pincherle's criterion into `Core` (it depends on Legendre continued fractions);
  - the Ferrers Wronskians;
  - the confluent Wronskians;
  - 13.2.33–34 and `conj_kummerU`;
  - the Lamé equation-form equivalences;
  - `analyticAt_gauss_neg_nat`;
  - the generic Spheroidal eigenvalue lemmas.
- **Blocked upstream.**
  - Adopting the TauCeti incomplete Gamma definitions: TauCeti does not expose the
    definition bodies, and the local `tricomiIncompleteGamma` has 211 uses.
  - The Laplacian bridge to Mathlib's `Δ`: Mathlib lacks a line-derivative API.
- **Deferred:**
  - the public `ExpDecay` API;
  - moving Ritt/Borel–Ritt and the ₀F̃₁ calculus;
  - lowering the 4,000,000 heartbeat limits;
  - a primed generalization of `hasSum_signedStirlingFirst_fwdDiff`.

### Follow-up (2026-12-13)

- The real Legendre integrals in the parameter (`completeEllipticKOfParameter`, …,
  `incompleteEllipticPiOfParameter`) and their theory moved from `DLMF.Elliptic.Real` to
  `DLMF.EllipticIntegrals.Real`; the helpers of the same files (`piIntegrand`, `agmIntegral`,
  `legendre_relation`, …) moved to `DLMF.EllipticIntegrals`. The files stay in `DLMF/Elliptic/`,
  because moving them under `EllipticIntegrals/` would create a new two-way area pair. The real
  Jacobi functions and theta constants stay in `DLMF.Elliptic.Real`.
- `completeEllipticKOfParameter_pos` moved down to `DLMF.Elliptic.Basic.Amplitude`.
- The untagged duplicate `DLMF.Elliptic.ellipsePerimeter` was deleted; its two lemmas are restated
  for the DLMF 19.9(i) definition in `DLMF.EllipticIntegrals.Inequalities`.
- The duplicate bridge `DLMF.JacobiElliptic.Real.incompleteEllipticFOfParameter_sq_eq_legendreF`
  was deleted in favor of the foundational one.
- Four name clashes with TauCeti in `DLMFMathlib` were resolved by using TauCeti's lemmas.

### Second follow-up (2026-12-13)

- `ZonalTools`: the three-dimensional zonal theorems are now corollaries at `n = 3` of the
  general-dimension development in `ZonalDimension`; shared helpers moved to the new module
  `SphericalHarmonics/ZonalBasics.lean`. `ZonalTools.lean` went from 879 to 206 lines, and the
  duplicated three-dimensional helpers were deleted. Renames are in the rename map.
- Long proofs: proofs of more than 100 lines went from 607 to 508, proofs of more than 150 lines
  from 99 to 4. The new module `AsymptoticApproximations/Distributional/StieltjesRemainderMellin`
  keeps `Regularization.lean` under 1,500 lines. Still long: `heun_integral_typeII'` (206 lines;
  needs a structure for the weighted kernel integral first), `norm7` in `PartitionDissections`
  (177; a machine-generated `linear_combination` certificate), `funk_hecke_dimension` (159) and
  `mellin_eq_stieltjesRemainder_of_between` (154).
- `show`/`change`: every standalone `show`/`change` line outside the files edited in this round
  was test-removed and the file recompiled; the 1,045 lines (of 3,309 candidates) whose removal
  changed no error, warning or info message were deleted. The remaining lines are needed for
  elaboration or were not tested because the file changed during the round.
