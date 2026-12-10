# Code review of lean-DLMF, 2026-11-28

Scope: `DLMF/` and `DLMFMathlib/` at Git `1585f72`, 2,479 files, about 882,000 lines, 36,154
declarations, about 1,510 direct admissions. The detailed part reviews `part1.md`–`part16.md`
are in `/ufs/braams/TauCetiRoadmap/scratch_dlmf/code-review/`, with the partition `parts.txt`,
the brief `brief.md`, the mechanical scan `work/scan.tsv` and per-part checks in `work/part<k>/`.
Each part read all admitted statements of its files and tested the computable ones numerically
(mpmath) or in Lean against the current oleans.

## 1. Statements that need the owner's decision (false, vacuous or tautological)

All are admitted and tagged, so a change needs approval (AGENTS.md). Marked [checked] where the
coordinator recomputed the counterexample independently.

1. `DLMF/Weierstrass/SpecialLattices/Geometry.lean:915` `rhombic_e_one_monotone` (23.5(iv)):
   false. For `rhombic 1 b`, b = 0.4 → 0.1 raises Im e₃ (−4.00 → −0.19) but lowers e₁
   (−1.377 → −41.12) [checked: theta formulas and a direct lattice sum]. The Lean lattice
   (ω₁ real, ω₃ = a/2 + ib) is not DLMF's rhombic parametrization (ω₃ = ω̄₁). (5-H1)
2. `DLMF/Heun/Hypergeometric.lean:828, :840` `hasSum_heunHyp_typeI`, `…typeI'` (31.11.1): false at
   α = 0 (resp. β = 0): all P_j^5 with j ≥ 1 vanish, so the sum is 1, while the local Heun side
   is not [checked by reading the definitions]. Fix: the `M_j ≠ 0` hypothesis of the
   continued-fraction theorem plus nonresonance at ∞. (8-H1)
3. `DLMF/Heun/Hypergeometric.lean:903` `hasSum_heunHyp_typeII` (31.11.14): false at γ + δ = 1
   (the sum is constant; example where Hf = 1 − z/2). (8-H2)
4. `DLMF/QHypergeometric/BasicSummations/Heine/ContiguousAndIntegralRelations.lean:781`
   `heine_mellin_barnes` (17.6.29): false for non-real q (q = i/2: the integrand grows like a
   Gaussian, so the integral is the junk 0). Fix: 0 < q < 1. (9-H1)
5. `DLMF/AsymptoticApproximations/Integrals/Faxen.lean:71` `faxenIntegral_third_third` (Olver
   Ch. 9 §4): constant 3^{1/3} should be 3^{2/3} [checked at y = 0 by hand]. (12-H1)
6. `DLMF/AlgebraicAnalytic/Distributions/DiracDelta.lean:786` `tendsto_sphericalHarmonic_kernel`
   (1.17.25): vacuous; smoothness on all of ℝ³ of a function of p/‖p‖ forces it constant. Fix:
   smoothness on p ≠ 0 or on the sphere. (12-H2)
7. `DLMF/Combinatorics/PartitionFormalRefinements.lean:42`
   `hasSum_partitionCountExactGapLargest_zero` (AAR 11.4.3): false for m ≥ 1 (z = 0: 0 vs 1);
   the value is z q^m/(zq;q)_m [checked from the definition]. (16-H1)
8. `DLMF/ParabolicCylinder/AsymptoticsZeros.lean:881` `pcfZeroTau`, hence
   `parabolicCylinderU_complex_zero_strings` (12.11.1): real part (2s + ½ − a)π should be
   (2s − ½ + a)π (residuals 10⁻⁵–10⁻⁹ with the change). Check the printed 12.11.2 first. (16-H2)
9. `DLMF/MatrixArgument/Bessel.lean:253` `hasIntegralOn_matrixBesselA_mul_matrixBesselB`
   (35.5.7): false for Re ν₁ ≤ −1 (not integrable at 0); DLMF has the same gap. Fix: −1 < Re ν₁,
   flagged as a missing DLMF condition. (15-H1)
10. `DLMF/Legendre/EndpointPair.lean:288` `isNumericallySatisfactoryPair_associatedP_olverQ`:
    true by definition (V := span{f, g}); nothing ties V to the Legendre equation. (4-H1)
11. `DLMF/OrthogonalPolynomials/JacobiFractionalTransforms.lean:33, :51` (AAR Thm 6.7.2(c),(d),
    p. 314): false, an extra β (resp. α) in both (1 ± x) exponents; n = 0, α = 0.3, β = 0.5,
    μ = 0.7, x = 0.2 gives 0.57619 vs 0.53319, and without it both sides agree [checked]. (3-H2)

**Heun follow-up, 2026-12-09.** The Type I hypothesis `M_j ≠ 0` still permits the
checked counterexample at `λ = μ = 1` when using the uncanceled quotients. The two Type I
expansions now use the canceled formulas for `L₀` and `K₁`, retaining the equal-parameter case.
The Type II expansion now evaluates the Jacobi polynomial at `z = 0`, as in
DLMF §31.11(iv). The corrected value restores the expansion for the checked example `1 + z`.
The general expansions remain admitted. See the [§31.11 checks](DLMF31Acquisition.md#endpoint-and-recurrence-checks)
and the [DLMF errata report](reports/DLMFErrata.tex).

Tagged statements weaker or different from DLMF without the required flag: 13.9.16 zeros of U in a
(stops at O(n^{−1/2})) and 13.9.13 (only positive zeros) (6-H1, 6-H2); 15.12.5 real-only (10-H1);
18.14.25–26 Jacobi forms add −1 < α (3-H3); 6.13.2 Ci/si zeros claim more than DLMF, unprimed
(16-H3); `logGammaContFractCoeff` tagged 5.10.E1 but truncated to seven coefficients (11-H1);
`kummerM` silently truncates at non-positive integer c (6-H3, docstring). Nearly vacuous:
33.10.7–8 (error exceeds main term; 13-H1). Suspected, not refuted: a branch gap in the Heun
continued-fraction limit (8-H3).

No false statement was found in parts 1, 2, 4, 6, 7, 10, 11, 13, 14. The foundational `Basic`
layer is admission-free and correctly layered in every part (axiom sweeps and
`import_survey.py`).

## 2. Duplication of Mathlib and TauCeti (the largest structural theme)

TauCeti has grown since most areas were written; many local definitions lack the bridge or
`dlmf_upstream` pointer AGENTS.md requires. High-value items:

- Name clashes that break joint import (high): `Asymptotics.IsAsymptoticScale`,
  `HasAsymptoticExpansion` in `DLMFMathlib/Analysis/Asymptotics/AsymptoticExpansion.lean` (29
  importers) and `Multiset.exists_map_univ_eq` (`Combinatorics/Surjections.lean:205`). (2-S1)
- Identical theorems: Gauss multiplication (`Gamma/Multiplication.lean`, types equal by `rfl`;
  11-P1); `Real.digamma` (definitional; 11-P2); `chu_vandermonde`, Euler integral, Gauss ODE
  (10-P1); `Complex.besselJ` API (13-P1); Mertens' theorems, 430 private lines (15).
- Definitions with no bridge: TauCeti Airy Ai/Bi and 9.11.4 (7-P1); Jacobi am/sn/cn/dn (14-D1,
  docstrings claim TauCeti has none); Carlson R and Legendre elliptic integrals, AGM, Landen
  (5-P2; `SymmetricCoverage.lean` claims TauCeti has none); Weierstrass ζ and the ℘ addition
  theorem (5); incomplete Gamma, regularized and Tricomi forms, Dawson (6-P1, 11-P2); harmonic
  polynomials and the Laplacian (4-G1); polylog (15); Dedekind sum (5-P1, 15-P1).
- Admitted statements with a short upstream or in-library proof: `eta_smul` and `eta_transform`
  (TauCeti `eta_smul_of_c_pos`); two critical-point normal forms and the improper parameter
  integral (1-P1); the Rogers–Ramanujan bilateral sums, divisor Lambert series (9-P1); the
  partition product (Mathlib `hasProd_genFun`, 16); Coulomb `natCast` bridges (13-S2); about 15
  elementary DLMFMathlib admissions (1-P3).
- Internal duplicates: three copies of Sturm comparison (Legendre, Confluent, DLMFMathlib; 4-P1);
  `QSeries` vs `QHypergeometric` (eleven tags proved twice; 9-S3); Statistical vs IncompleteGamma
  (two incomplete Beta definitions with one tag; 7-P3, 11-S1); four parallel Jacobi/Laguerre/
  Hermite representations (3-P1); Gram–Schmidt in Painlevé (14-S2); `airyBesselJOnLog` (7-P2);
  `angerDebyePoly` = `Debye.polynomialU` (13-P3); Joukowski vs lean-codes ellipse geometry
  (1-P2); duplicate admissions (AAR 7.5.1 twice, Ramanujan mod 11 twice, 3F2 two-term twice).

## 3. Library-wide conventions

- Docstrings: roughly 1,500 template docstrings ("Identity under the stated parameter and domain
  assumptions: `…`", "Estimate under …") that restate the Lean term, some truncated, many on
  tagged theorems (parts 3, 5, 6, 9, 11, 13, 14, 16 and others); stale "admitted"/"(proved)"
  notes (5, 4, 10); provenance-only Olver docstrings (12).
- Defining lemmas: most public definitions have none (e.g. 159/178 in part 6, 296/322 in part 8,
  272/324 in part 9, 252/280 in part 4); `kummerM_def`, `erf_def`, `qPhi_def`, `airyAi_def` do not
  exist.
- `@[expose] public section`: 151 sections in the scan, 211 files in DLMFMathlib alone by part
  2's count (62 in part 1's directories).
- Imports: foundational files publicly import unrelated Mathlib tactic modules (`Echelon`,
  `Inclusion`, `NormNum.LegendreSymbol`, `Zsqrtd`…; parts 1, 4, 8, 14), so all of `DLMF.Basic`
  depends on them; nearly all imports are `public`; 145 unused cross-area imports in part 10
  alone, two creating two-way area pairs; the DLMFMathlib umbrella is 1,466 lines.
- Names: abbreviated prefixes (`pcf…` 286, `expInt…` 130, `gen…` 101, `legCon_`, `incEllInt_`,
  `airyLap…`, `jacPoly`), equation-numbered names (`struve_special_5`, 128 in Legendre, 51 in
  part 16), single letters.
- Namespaces: Chapter 33 in `DLMF.Confluent`; `DLMF.Coulomb.Real` meaning real ℓ; declarations
  in `DLMF.Theta` from NumberTheory; a top-level `LiouvilleGreen` namespace (183 declarations);
  root-level `euler`; FLT admitted in the root namespace and unused.
- `ContDiffOn ℝ ⊤` means analytic at this pin, so the simple-pole coefficient sequences and the
  Olver Ch. 12 real-variable theorems demand analytic data while their docstrings say smooth
  (1-H2, 12).
- Size: 185 files over 1,000 lines (none over 1,500); about 1,100 declarations span more than 80
  lines, the longest 394 lines (`LegendreStieltjes`).

## 4. Earlier review (2026-11-21)

Fixed since: the improper-integral convergence predicates, the Carlson rotation counterexamples,
the false Mathieu uniqueness theorems, the Heun continuation defect, most removable binders
(through primed companions), several splits and renames. Still open: the long files and proofs,
the repeated fragments, the exact-upstream wrappers. Refuted throughout: its capitalized
`Gamma_…`, `I_…`, `Lp_add_…` naming candidates, which follow Mathlib style.

## 5. Suggested order of work

1. Owner decisions on the eleven statements of §1 and the unflagged weaker forms.
2. The two TauCeti name clashes (they block importing TauCeti's asymptotics).
3. Bridges or replacements for the upstream definitions of §2, and the admissions upstream
   closes.
4. A mechanical sweep: tactic imports in foundational files, blanket `@[expose]`, template
   docstrings, defining lemmas.
5. Internal duplicates and area placement (Chapter 8, Chapter 33, q-series, Sturm comparison).
6. Names, long files and proofs.

## 6. Proof run, 2026-12-04/05

Scope: sorry removal by parallel agents, base `99d02d7`, waves 1–53 at `52911e9`…`f3b0c35` plus
the name-clash fix `1a48605`. Per-declaration results are in `ProofRun20261204.json`; package
reports, triage and scratch proofs are in `/ufs/braams/TauCetiRoadmap/scratch_dlmf/proofrun/`.
No statement was changed. Of the 1,033 admissions at the base, 401 are no longer admitted: 358
are proved with only `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`), and 43 are
proved from other admitted declarations. The largest gains are in `DLMFMathlib/Analysis` (120),
Coulomb, orthogonal polynomials and Selberg (23–24 each), Chapter 2, spherical harmonics, the
Wigner symbols (the 6j/9j/recoupling cluster, 34.3.20 and Gaunt's integral now complete), Mathieu
(the Ince specifications of §28.31(ii) and their consequences), and Chapter 16. Sixteen helper
modules were added to keep files under 1500 lines; each proves `_aux` or `_of_…` theorems for
existing targets.

Owner decisions raised by the run (details in `proofrun/DECISIONS.md`):

1. `coulombEnergyH` at ε = 0 is a junk `limUnder` value and blocks every h-statement at ε = 0;
   33.20.E8 is likely false at ε = −1/m².
2. `mathieu_sips` (28.8.3–28.8.7) is false at fixed λ ≠ 0 (an O(λ¹²) error that does not decay);
   correct at fixed ξ.
3. Painlevé: `painleveIV_hermiteAsymptotics` (32.11.32) is false at n = 0, with the same formula in
   DLMF (candidate erratum); `painleveIV_noPoles`, `painleveV_exists_algebraic` false, two more
   suspected.
4. Spectral theory: `exists_selfAdjoint_extension_iff` and `rank_l2SolutionSpace_left` false
   (corrected variant proved for the first); `IsEigenfunctionTransform.ae_eq_integral` needs a
   measurability hypothesis.
5. `generalizedHypergeometric_finite_zeros_iff` is partly conjectural; `reductionIntegral_reduction`
   is tautological; `laplace_expansion_residues` likely needs `−c < p`.
6. Splits and relocations: `Ince.lean` (1499 lines) needs a split; five relocations would close
   admissions already proved in scratch (29.3.5, `lameCF_A0_terminating`, the Askey–Wilson limit,
   `siegel_inequality`, the spheroidal `CoeffPrime` pair).
7. About 60 unused hypotheses in proved statements, kept pending approval to delete.

## 7. Owner-approved statement changes, 2026-12-05

The owner approved every recommendation of §6 (`proofrun/DECISIONS.md`); package reports are in
`proofrun/R1-…`–`R11-…/report.md`. Status after the change: 624 admissions remain of the 1,033 at
the base of §6; of the 409 resolved, 366 are proved with standard axioms only and 43 from other
admissions.

1. `coulombEnergyH` takes the limit from the right at exceptional ε; 33.20.E1 is proved. The
   statements it blocked at ε = 0 check numerically and stay admitted; 33.20.E8 is not false.
2. `mathieu_sips` is stated with ξ fixed in a bounded set, error on the Ĉ/Ŝ scale. `Ince.lean` is
   split into `InceSeries`, `IncePolynomials` and `ParaboloidalWave`.
3. Painlevé: 32.11.32 carries the factor 1/(1 − h/h*) and is stated for u with w = u² (DLMF
   prints the formula without the factor); `painleveIV_noPoles`/`_oscillating` hold for
   −1 < ν ≤ 0 and −1 < ν < 0; `painleveV_exists_algebraic` has the degrees of the second family
   swapped and excludes a finite set of μ (at n = 2, μ = ±1 no solution of the printed degrees
   exists); the PIV and PVI rational-solution statements exclude degenerate parameters.
4. Spectral theory: `exists_selfAdjoint_extension_iff` (isometric deficiency subspaces) and
   `IsEigenfunctionTransform.ae_eq_integral` (σ-finite ν, null frontier, joint integrability) are
   proved; `l2SolutionSpace` extends solutions by zero off S.
5. `generalizedHypergeometric_finite_zeros_iff` assumes p ≤ 1, with the converse for every p in
   `…_of_perm`; `laplace_expansion_residues` assumes −c < p and is proved; the Euler transform
   statement is true (argument in `proofrun/R6-MiscA/report.md`), unchanged.
6. `reductionIntegral_reduction` is restated with S, c, P, Q independent of the interval
   (admitted). `irrational_riemannZeta_three` is proved.
7. Relocations closed 29.3.5, `lameCF_A0_terminating` (`Lame/Coexistence.lean`), the Askey–Wilson
   limit (`QFamilies/WilsonIntegralLimit.lean`), `siegel_inequality` and the spheroidal
   `CoeffPrime` pair. Other moves: `ThreeJLadder.lean`, 19.18.2 to `SymmetricNodeDerivatives`,
   `DeterminantIdentities.lean`, `GeneralizedConfluence.lean`, `Regularization.lean`.
8. Redundant hypotheses: formalization artifacts deleted; hypotheses stated by the source kept,
   with primed stronger companions (AGENTS.md).
