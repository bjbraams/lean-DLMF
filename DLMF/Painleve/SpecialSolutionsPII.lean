/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Airy
public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Whittaker
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.Painleve.Basic.Solutions
public import DLMF.Painleve.Basic.Equations
public import DLMF.Bessel.Basic.Definitions
import DLMF.Painleve.RationalDLMF
import DLMF.Painleve.RationalPII
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.ParabolicCylinder.Basic.Wronskians
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import DLMF.Painleve.Basic.Transformations
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Special function solutions of Painlevé II–IV (DLMF §32.10(ii)–(iv))

Riccati and Airy solutions of `PII`, Bessel solutions of `PIII`, and parabolic cylinder,
Hermite and error-function solutions of `PIV`.

## Main results

* `painleveII_of_riccati`: the Riccati equation `εw' = w² + z/2` implies `PII` with
  `α = ε/2` (DLMF 32.10.3).
* `painleveII_airy`, `painleveII_airy_three_halves`: the Airy solutions of `PII`
  (DLMF 32.10.4–32.10.6).
* `painleveII_exists_airy`: Airy-type solutions exist for every `α = n + 1/2` (DLMF 32.10.2).
* `painleveII_three_halves`, `painleveII_five_halves`: the members `α = 3/2, 5/2` in Riccati
  form (DLMF 32.10.6, 32.10.7).
* `painleveII_airy_wronskian`: the Wronskian formula (DLMF 32.10.8–32.10.9).
* `painleveII_neg`: `w ↦ -w` maps parameter `α` to `-α` (DLMF 32.10.10).
* `painleveIII_of_riccati`, `painleveIII_bessel_riccati`: Riccati and Bessel solutions of
  `PIII` (DLMF 32.10.11–32.10.14).
* `painleveIV_of_riccati`, `painleveIV_pcf_riccati`: Riccati and parabolic cylinder solutions
  of `PIV` (DLMF 32.10.15, 32.10.17–32.10.19).
* `painleveIV_hermite`, `painleveIV_hermite'`: Hermite solutions (DLMF 32.10.20–32.10.21).
* `painleveIV_erfc_plus`, `painleveIV_erfc_minus`: error-function solutions
  (DLMF 32.10.16, 32.10.22).

## Implementation notes

The Airy solutions of `PII` are bridged to the Beals–Wong construction of
`DLMF.Painleve.Airy` (`airyPII`, with the unitCube-root scale `k = -2^{-1/3}`, `k³ = -1/2`); the
existence statement for `α = n + 1/2` is the Airy hierarchy `airyPIIHierarchy`. The Bessel and
parabolic cylinder solutions of the Riccati equations come from the linear ODEs of `J_ν`, `Y_ν`,
`U` and `V`.
-/

public noncomputable section

open Set Filter Complex Polynomial
open scoped Topology
open DLMF.Airy DLMF.Confluent DLMF.OrthogonalPolynomials

namespace DLMF.Painleve

/-- The logarithmic derivative `φ₁/φ` of a solution of `φ'' = Pφ' + Qφ` satisfies the
Riccati equation `(φ₁/φ)' = P (φ₁/φ) + Q - (φ₁/φ)²`. -/
private lemma hasDerivAt_div_riccati {φ φ1 P Q : ℂ → ℂ} {z : ℂ} (hφ : HasDerivAt φ (φ1 z) z)
    (hφ1 : HasDerivAt φ1 (P z * φ1 z + Q z * φ z) z) (h0 : φ z ≠ 0) :
    HasDerivAt (fun z => φ1 z / φ z) (P z * (φ1 z / φ z) + Q z - (φ1 z / φ z) ^ 2) z :=
  (hφ1.div hφ h0).congr_deriv (by field_simp)

/-- `ε² = 1` for `ε = ±1`. -/
private lemma sq_eq_one_of_eq_one_or_eq_neg_one {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ε ^ 2 = 1 := by
  rcases hε with h | h <;> simp [h]

/-! ## `PII` (§32.10(ii)) -/

/-- DLMF 32.10.3: if `εw' = w² + z/2` (`ε = ±1`; equivalently `w' = ε(w² + z/2)`) on an open
set, then `w` solves `PII` with `α = ε/2`. -/
@[dlmf 32.10.E3]
theorem painleveII_of_riccati {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hw : ∀ z ∈ U, HasDerivAt w (ε * (w z ^ 2 + z / 2)) z) :
    IsPainleveIIOn (ε / 2) w U := by
  have hε2 := sq_eq_one_of_eq_one_or_eq_neg_one hε
  refine isODE2SolutionOn_of_hasDerivAt hU hw fun z hz => ?_
  refine ((((hw z hz).pow 2).add ((hasDerivAt_id z).div_const 2)).const_mul ε).congr_deriv ?_
  simp only [painleveIIRhs, Nat.cast_ofNat]
  linear_combination (2 * w z ^ 3 + z * w z) * hε2

/-- The DLMF unitCube-root scale `k = -2^{-1/3}` of 32.10.5 satisfies `k³ = -1/2`. -/
private lemma neg_two_cpow_neg_third_cube : (-(2 : ℂ) ^ (-1 / 3 : ℂ)) ^ 3 = -1 / 2 := by
  have h : ((2 : ℂ) ^ (-1 / 3 : ℂ)) ^ 3 = 2 ^ (-1 : ℂ) := by
    rw [← cpow_nat_mul]; norm_num
  rw [neg_pow, h, cpow_neg_one]
  norm_num

/-- DLMF 32.10.4–32.10.5: with `φ(z) = C₁Ai(-2^{-1/3}z) + C₂Bi(-2^{-1/3}z)` and `ε = ±1`,
`w(z; ε/2) = -εφ'(z)/φ(z)` solves `PII` with `α = ε/2` wherever `φ ≠ 0`. -/
@[dlmf 32.10.E4, dlmf 32.10.E5]
theorem painleveII_airy {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (C₁ C₂ : ℂ) :
    IsPainleveIIOn (ε / 2)
      (fun z => -ε * deriv (fun z => C₁ * airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z) +
          C₂ * airyBi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z)) z /
        (C₁ * airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z) + C₂ * airyBi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z)))
      {z | C₁ * airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z) +
          C₂ * airyBi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z) ≠ 0} := by
  set k : ℂ := -(2 : ℂ) ^ (-1 / 3 : ℂ)
  have hk : k ^ 3 = -1 / 2 := neg_two_cpow_neg_third_cube
  have h := isPIIOn_airyPII hk C₁ C₂
  have hS : IsOpen {z | airySeed k C₁ C₂ z ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_airySeed k C₁ C₂ z).continuousAt) continuous_const
  have hd : ∀ z, deriv (fun z => C₁ * airyAi (k * z) + C₂ * airyBi (k * z)) z =
      airySeedDeriv k C₁ C₂ z := fun z => (hasDerivAt_airySeed k C₁ C₂ z).deriv
  rcases hε with rfl | rfl
  · have h0 : IsPainleveIIOn (-1 / 2) (airyPII k C₁ C₂) {z | airySeed k C₁ C₂ z ≠ 0} :=
      isPainleveIIOn_iff_isPIIOn.mpr (by convert h using 1; norm_num)
    have h' := isPainleveIIOn_neg h0
    rw [show (1 : ℂ) / 2 = -(-1 / 2) by norm_num]
    refine isPainleveIIOn_congr h' hS fun z _ => ?_
    simp only [hd, airyPII, airySeed]
    ring
  · have h0 : IsPainleveIIOn (-1 / 2) (airyPII k C₁ C₂) {z | airySeed k C₁ C₂ z ≠ 0} :=
      isPainleveIIOn_iff_isPIIOn.mpr (by convert h using 1; norm_num)
    refine isPainleveIIOn_congr h0 hS fun z _ => ?_
    simp only [hd, airyPII, airySeed]
    ring

/-- DLMF 32.10.2 (existence direction): `PII` has Airy-type solutions for every `α = n + 1/2`,
`n ∈ ℤ`: the hierarchy `airyPIIHierarchy` (Beals–Wong Proposition 15.4.6), a finite rational
expression in `z`, `Ai`, `Bi` and their derivatives, obtained from 32.10.4 by the Bäcklund
transformations, solves `PII` on a nonempty open set. The converse ("only if") involves the
notion of a solution expressible in terms of Airy functions and is not formalized. -/
@[dlmf 32.10.E2]
theorem painleveII_exists_airy (n : ℤ) :
    ∃ (w : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ IsPainleveIIOn ((n : ℂ) + 1 / 2) w U := by
  obtain ⟨s, hs, hne, h⟩ :=
      exists_open_isPIIOn_airyPIIHierarchy neg_two_cpow_neg_third_cube (-n - 1)
  refine ⟨airyPIIHierarchy (-(2 : ℂ) ^ (-1 / 3 : ℂ)) 1 0 (-n - 1), s, hs, hne,
      isPainleveIIOn_iff_isPIIOn.mpr ?_⟩
  convert h using 2
  push_cast
  ring

/-- The Riccati equation `Φ' = -Φ² - z/2` of `Φ = φ'/φ` for the Airy combination of 32.10.5. -/
private lemma hasDerivAt_airyPII_neg_two_cpow (C₁ C₂ : ℂ) {z : ℂ}
    (hz : airySeed (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z ≠ 0) :
    HasDerivAt (airyPII (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂)
      (-airyPII (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z ^ 2 - z / 2) z :=
  hasDerivAt_airyPII neg_two_cpow_neg_third_cube C₁ C₂ hz

/-- DLMF 32.10.6 in Riccati form: if `Φ' = -Φ² - z/2` on an open set (as for `Φ = φ'/φ` with
`φ` from 32.10.5), then `w = Φ - 1/(2Φ² + z)` solves `PII` with `α = 3/2` where
`2Φ² + z ≠ 0`. -/
@[dlmf 32.10.E6]
theorem painleveII_three_halves {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ z ∈ U, HasDerivAt Φ (-Φ z ^ 2 - z / 2) z) (hD : ∀ z ∈ U, 2 * Φ z ^ 2 + z ≠ 0) :
    IsPainleveIIOn (3 / 2) (fun z => Φ z - 1 / (2 * Φ z ^ 2 + z)) U := by
  have hDd : ∀ z ∈ U, HasDerivAt (fun z => 2 * Φ z ^ 2 + z)
      (4 * Φ z * (-Φ z ^ 2 - z / 2) + 1) z := fun z hz =>
    ((((hΦ z hz).pow 2).const_mul 2).add (hasDerivAt_id z)).congr_deriv (by
      push_cast; ring)
  refine isODE2SolutionOn_of_hasDerivAt hU
    (v := fun z => (-Φ z ^ 2 - z / 2) + (4 * Φ z * (-Φ z ^ 2 - z / 2) + 1) /
      (2 * Φ z ^ 2 + z) ^ 2) (fun z hz => ?_) (fun z hz => ?_)
  · refine ((hΦ z hz).sub ((hasDerivAt_const z (1 : ℂ)).div (hDd z hz) (hD z hz))).congr_deriv ?_
    have := hD z hz
    field_simp
    ring
  · have hP := hΦ z hz
    have hQ := hDd z hz
    have hd := hD z hz
    have hR : HasDerivAt (fun z => -Φ z ^ 2 - z / 2) (-(2 * Φ z * (-Φ z ^ 2 - z / 2)) - 1 / 2) z :=
      ((hP.pow 2).neg.sub ((hasDerivAt_id z).div_const 2)).congr_deriv (by
        push_cast; ring)
    have hN : HasDerivAt (fun z => 4 * Φ z * (-Φ z ^ 2 - z / 2) + 1)
        (4 * (-Φ z ^ 2 - z / 2) * (-Φ z ^ 2 - z / 2) +
          4 * Φ z * (-(2 * Φ z * (-Φ z ^ 2 - z / 2)) - 1 / 2)) z :=
      (((hP.const_mul 4).mul hR).add_const 1).congr_deriv (by ring)
    refine (hR.add (hN.div (hQ.pow 2) (pow_ne_zero 2 hd))).congr_deriv ?_
    simp only [painleveIIRhs, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.10.7 in Riccati form: if `Φ' = -Φ² - z/2` on an open set, then
`w = 1/(2Φ² + z) + (2zΦ² + Φ + z²)/(4Φ³ + 2zΦ - 1)` solves `PII` with `α = 5/2` where both
denominators are nonzero. -/
@[dlmf 32.10.E7]
theorem painleveII_five_halves {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ z ∈ U, HasDerivAt Φ (-Φ z ^ 2 - z / 2) z) (hD : ∀ z ∈ U, 2 * Φ z ^ 2 + z ≠ 0)
    (hE : ∀ z ∈ U, 4 * Φ z ^ 3 + 2 * z * Φ z - 1 ≠ 0) :
    IsPainleveIIOn (5 / 2)
      (fun z => 1 / (2 * Φ z ^ 2 + z) + (2 * z * Φ z ^ 2 + Φ z + z ^ 2) /
        (4 * Φ z ^ 3 + 2 * z * Φ z - 1)) U := by
  have hfun : (fun z => 1 / (2 * Φ z ^ 2 + z) + (2 * z * Φ z ^ 2 + Φ z + z ^ 2) /
      (4 * Φ z ^ 3 + 2 * z * Φ z - 1)) = fun x => 1 / ((1 : ℂ) * x + (2 : ℂ) * Φ x ^ 2) + ((1 : ℂ)
          * x ^ 2 + (2 : ℂ) * x * Φ x ^ 2 + (1 : ℂ) * Φ x) / ((2 : ℂ) * x * Φ x + (4 : ℂ) * Φ x ^ 3
          + (-1 : ℂ)) :=
    funext fun x => by ring
  rw [hfun]
  have hD0 : ∀ x ∈ U, ((1 : ℂ) * x + (2 : ℂ) * Φ x ^ 2) ≠ 0 := fun x hx => by
    convert hD x hx using 1; ring
  have hE0 : ∀ x ∈ U, ((2 : ℂ) * x * Φ x + (4 : ℂ) * Φ x ^ 3 + (-1 : ℂ)) ≠ 0 := fun x hx => by
    convert hE x hx using 1; ring
  have hD : ∀ x ∈ U, HasDerivAt (fun x => ((1 : ℂ) * x + (2 : ℂ) * Φ x ^ 2)) _ x := fun x hx =>
    (((hasDerivAt_const x (1 : ℂ)).mul (hasDerivAt_id' x)).add ((hasDerivAt_const x (2 : ℂ)).mul
        ((hΦ x hx).pow 2)))
  have hE : ∀ x ∈ U, HasDerivAt (fun x => ((2 : ℂ) * x * Φ x + (4 : ℂ) * Φ x ^ 3 +
      (-1 : ℂ))) _ x := fun x hx =>
    (((((hasDerivAt_const x (2 : ℂ)).mul (hasDerivAt_id' x)).mul (hΦ x hx)).add
        ((hasDerivAt_const x (4 : ℂ)).mul ((hΦ x hx).pow 3))).add (hasDerivAt_const x (-1 : ℂ)))
  have hN : ∀ x ∈ U, HasDerivAt (fun x => ((1 : ℂ) * x ^ 2 + (2 : ℂ) * x * Φ x ^ 2 + (1 : ℂ)
      * Φ x)) _ x := fun x hx =>
    ((((hasDerivAt_const x (1 : ℂ)).mul ((hasDerivAt_id' x).pow 2)).add (((hasDerivAt_const x
        (2 : ℂ)).mul (hasDerivAt_id' x)).mul ((hΦ x hx).pow 2))).add ((hasDerivAt_const x
        (1 : ℂ)).mul (hΦ x hx)))
  have hD1 : ∀ x ∈ U, HasDerivAt (fun x => ((-2 : ℂ) * x * Φ x + (-4 : ℂ) * Φ x ^ 3 +
      (1 : ℂ))) _ x := fun x hx =>
    (((((hasDerivAt_const x (-2 : ℂ)).mul (hasDerivAt_id' x)).mul (hΦ x hx)).add
        ((hasDerivAt_const x (-4 : ℂ)).mul ((hΦ x hx).pow 3))).add (hasDerivAt_const x (1 : ℂ)))
  have hE1 : ∀ x ∈ U, HasDerivAt (fun x => ((-1 : ℂ) * x ^ 2 + (-8 : ℂ) * x * Φ x ^ 2 + (-12 : ℂ)
      * Φ x ^ 4 + (2 : ℂ) * Φ x)) _ x := fun x hx =>
    (((((hasDerivAt_const x (-1 : ℂ)).mul ((hasDerivAt_id' x).pow 2)).add (((hasDerivAt_const x
        (-8 : ℂ)).mul (hasDerivAt_id' x)).mul ((hΦ x hx).pow 2))).add ((hasDerivAt_const x
        (-12 : ℂ)).mul ((hΦ x hx).pow 4))).add ((hasDerivAt_const x (2 : ℂ)).mul (hΦ x hx)))
  have hN1 : ∀ x ∈ U, HasDerivAt (fun x => ((-2 : ℂ) * x ^ 2 * Φ x + (-4 : ℂ) * x * Φ x ^ 3 +
      (3 / 2 : ℂ) * x + (1 : ℂ) * Φ x ^ 2)) _ x := fun x hx =>
    ((((((hasDerivAt_const x (-2 : ℂ)).mul ((hasDerivAt_id' x).pow 2)).mul (hΦ x hx)).add
        (((hasDerivAt_const x (-4 : ℂ)).mul (hasDerivAt_id' x)).mul ((hΦ x hx).pow 3))).add
        ((hasDerivAt_const x (3 / 2 : ℂ)).mul (hasDerivAt_id' x))).add ((hasDerivAt_const x
        (1 : ℂ)).mul ((hΦ x hx).pow 2)))
  refine isODE2SolutionOn_of_hasDerivAt hU (v := fun x => -((-2 : ℂ) * x * Φ x + (-4 : ℂ) * Φ x ^ 3
      + (1 : ℂ)) / ((1 : ℂ) * x + (2 : ℂ) * Φ x ^ 2) ^ 2 + (((-2 : ℂ) * x ^ 2 * Φ x + (-4 : ℂ) * x
      * Φ x ^ 3 + (3 / 2 : ℂ) * x + (1 : ℂ) * Φ x ^ 2) * ((2 : ℂ) * x * Φ x + (4 : ℂ) * Φ x ^ 3 +
      (-1 : ℂ)) - ((1 : ℂ) * x ^ 2 + (2 : ℂ) * x * Φ x ^ 2 + (1 : ℂ) * Φ x) * ((-1 : ℂ) * x ^ 2 +
      (-8 : ℂ) * x * Φ x ^ 2 + (-12 : ℂ) * Φ x ^ 4 + (2 : ℂ) * Φ x)) / ((2 : ℂ) * x * Φ x + (4 : ℂ)
      * Φ x ^ 3 + (-1 : ℂ)) ^ 2) (fun x hx => ?_) (fun x hx => ?_)
  · refine (((hasDerivAt_const x (1 : ℂ)).div (hD x hx) (hD0 x hx)).add
      ((hN x hx).div (hE x hx) (hE0 x hx))).congr_deriv ?_
    have := hD0 x hx
    have := hE0 x hx
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  · refine (((hD1 x hx).neg.div ((hD x hx).pow 2) (pow_ne_zero 2 (hD0 x hx))).add
      ((((hN1 x hx).mul (hE x hx)).sub ((hN x hx).mul (hE1 x hx))).div ((hE x hx).pow 2)
        (pow_ne_zero 2 (hE0 x hx)))).congr_deriv ?_
    have hd := hD0 x hx
    have he := hE0 x hx
    simp only [painleveIIRhs, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply]
    generalize Φ x = p at hd he ⊢
    generalize hdd : 1 * x + 2 * p ^ 2 = d at hd ⊢
    generalize hee : 2 * x * p + 4 * p ^ 3 + -1 = e at he ⊢
    field_simp
    subst hdd hee
    ring

/-- DLMF 32.10.6 for the Airy function: with `Φ = φ'/φ`, `φ` as in 32.10.5,
`w(z; 3/2) = Φ - 1/(2Φ² + z)` solves `PII` with `α = 3/2` where `φ ≠ 0` and `2Φ² + z ≠ 0`. -/
@[dlmf 32.10.E6]
theorem painleveII_airy_three_halves (C₁ C₂ : ℂ) :
    IsPainleveIIOn (3 / 2)
      (fun z => airyPII (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z -
        1 / (2 * airyPII (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z ^ 2 + z))
      {z | airySeed (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z ≠ 0 ∧
        2 * airyPII (-(2 : ℂ) ^ (-1 / 3 : ℂ)) C₁ C₂ z ^ 2 + z ≠ 0} := by
  set k : ℂ := -(2 : ℂ) ^ (-1 / 3 : ℂ)
  have hF : Continuous (airySeed k C₁ C₂) := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_airySeed k C₁ C₂ z).continuousAt
  have hS : IsOpen {z | airySeed k C₁ C₂ z ≠ 0} := isOpen_ne_fun hF continuous_const
  have hc : ContinuousOn (fun z => 2 * airyPII k C₁ C₂ z ^ 2 + z) {z | airySeed k C₁ C₂ z ≠ 0} :=
    fun z hz => ((((hasDerivAt_airyPII_neg_two_cpow C₁ C₂ hz).pow 2).const_mul 2).add
      (hasDerivAt_id z)).continuousAt.continuousWithinAt
  have hU := hc.isOpen_inter_preimage hS (isOpen_compl_singleton (x := (0 : ℂ)))
  exact painleveII_three_halves hU (fun z hz => hasDerivAt_airyPII_neg_two_cpow C₁ C₂ hz.1)
    fun z hz => hz.2

/-- DLMF 32.10.8–32.10.9: for `n = 1, 2, …` and `φ` as in 32.10.5, with the Wronskians
`τ_n = 𝒲{φ, φ', …, φ^{(n-1)}}`, `w(z; n + 1/2) = d/dz ln(τ_n(z)/τ_{n+1}(z))` solves `PII`
with `α = n + 1/2` where `τ_nτ_{n+1} ≠ 0` (the logarithmic derivative is written as
`τ_n'/τ_n - τ_{n+1}'/τ_{n+1}`). -/
@[dlmf 32.10.E8]
theorem painleveII_airy_wronskian (C₁ C₂ : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    let φ := fun z => C₁ * airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z) +
      C₂ * airyBi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * z)
    IsPainleveIIOn ((n : ℂ) + 1 / 2)
      (fun z => deriv (wronskianTau φ n) z / wronskianTau φ n z -
        deriv (wronskianTau φ (n + 1)) z / wronskianTau φ (n + 1) z)
      {z | wronskianTau φ n z ≠ 0 ∧ wronskianTau φ (n + 1) z ≠ 0} := by
  sorry

/-- DLMF 32.10.10: `w(z; -n - 1/2) = -w(z; n + 1/2)`; more generally `w ↦ -w` maps solutions
of `PII` with parameter `α` to solutions with parameter `-α`. -/
@[dlmf 32.10.E10]
theorem painleveII_neg {α : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (h : IsPainleveIIOn α w U) :
    IsPainleveIIOn (-α) (fun z => -w z) U :=
  isPainleveIIOn_neg h

/-! ## `PIII` (§32.10(iii)) -/

/-- DLMF 32.10.11–32.10.12 (the case `ε₁α + ε₂β = 2` of 32.10.11): with `γ = 1`, `δ = -1`, if
`zw' = ε₁zw² + (αε₁ - 1)w + ε₂z` (`ε₁, ε₂ = ±1`) on an open set avoiding `z = 0` and the zeros
of `w`, then `w` solves `PIII` with parameters `(α, β, 1, -1)`. -/
@[dlmf 32.10.E11, dlmf 32.10.E12]
theorem painleveIII_of_riccati {ε₁ ε₂ α β : ℂ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hαβ : ε₁ * α + ε₂ * β = 2) {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (hw0 : ∀ z ∈ U, w z ≠ 0)
    (hw : ∀ z ∈ U, HasDerivAt w ((ε₁ * z * w z ^ 2 + (α * ε₁ - 1) * w z + ε₂ * z) / z) z) :
    IsPainleveIIIOn α β 1 (-1) w U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU hw fun z hz => ?_, h0, hw0⟩
  have hz0 := h0 z hz
  have hw' := hw z hz
  have hw0' := hw0 z hz
  refine ((((((hasDerivAt_id z).const_mul ε₁).mul (hw'.pow 2)).add
    (hw'.const_mul (α * ε₁ - 1))).add ((hasDerivAt_id z).const_mul ε₂)).div (hasDerivAt_id z)
      hz0).congr_deriv ?_
  simp only [painleveIIIRhs, id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  all_goals
    first
    | (have hβ : β = 2 - α := by linear_combination hαβ)
    | (have hβ : β = α - 2 := by linear_combination -hαβ)
    | (have hβ : β = -2 - α := by linear_combination -hαβ)
    | (have hβ : β = α + 2 := by linear_combination hαβ)
  all_goals (subst hβ; field_simp; ring)

/-- At `z`, the function `(fun z : ℂ => z ^ a)` has derivative `(a * z ^ a / z)`. -/
lemma hasDerivAt_cpow_of_mem_slitPlane {a z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ a) (a * z ^ a / z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine (hasDerivAt_id z |>.cpow_const (c := a) (by simpa using hz)).congr_deriv ?_
  simp only [id_eq, mul_one]
  rw [cpow_sub _ _ hz0, cpow_one]
  ring

/-- A function differentiable on the slit plane has `deriv f` with derivative
`deriv (deriv f)` there. -/
private lemma hasDerivAt_deriv_of_slitPlane {f : ℂ → ℂ}
    (hf : ∀ ζ ∈ slitPlane, DifferentiableAt ℂ f ζ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    HasDerivAt (deriv f) (deriv (deriv f) ζ) ζ :=
  (((DifferentiableOn.deriv (fun x hx => (hf x hx).differentiableWithinAt)
    isOpen_slitPlane) ζ hζ).differentiableAt (isOpen_slitPlane.mem_nhds hζ)).hasDerivAt

/-- A function differentiable on an open set has a differentiable `deriv` there. -/
lemma hasDerivAt_deriv_of_isOpen {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ∀ ζ ∈ V, DifferentiableAt ℂ f ζ) {ζ : ℂ} (hζ : ζ ∈ V) :
    HasDerivAt (deriv f) (deriv (deriv f) ζ) ζ :=
  (((DifferentiableOn.deriv (fun x hx => (hf x hx).differentiableWithinAt) hV) ζ
    hζ).differentiableAt (hV.mem_nhds hζ)).hasDerivAt

/-- DLMF 32.10.13–32.10.14: if `α ≠ ε₁`, then `w = -ε₁φ'/φ` with
`φ(z) = z^ν(C₁J_ν(ζ) + C₂Y_ν(ζ))`, `ζ = (ε₁ε₂)^{1/2} z`, `ν = αε₁/2`, solves the Riccati
equation 32.10.12 wherever `φ ≠ 0` (principal branches; `U` in the slit plane and `ζ(U)` in the
slit plane). -/
@[dlmf 32.10.E13, dlmf 32.10.E14]
theorem painleveIII_bessel_riccati {ε₁ ε₂ α C₁ C₂ : ℂ} (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = 1 ∨ ε₂ = -1) {U : Set ℂ} (hUs : U ⊆ slitPlane)
    (hζ : ∀ z ∈ U, (ε₁ * ε₂) ^ (1 / 2 : ℂ) * z ∈ slitPlane) :
    let φ := fun z : ℂ => z ^ (α * ε₁ / 2) *
      (C₁ * besselJ (α * ε₁ / 2) ((ε₁ * ε₂) ^ (1 / 2 : ℂ) * z) +
        C₂ * DLMF.Bessel.besselY (α * ε₁ / 2) ((ε₁ * ε₂) ^ (1 / 2 : ℂ) * z))
    ∀ z ∈ U, φ z ≠ 0 →
      HasDerivAt (fun z => -ε₁ * deriv φ z / φ z)
        ((ε₁ * z * (-ε₁ * deriv φ z / φ z) ^ 2 + (α * ε₁ - 1) * (-ε₁ * deriv φ z / φ z) +
          ε₂ * z) / z) z := by
  intro φ z hz hφ0
  have e1 : ε₁ ^ 2 = 1 := by rcases h₁ with h | h <;> simp [h]
  have e2 : ε₂ ^ 2 = 1 := by rcases h₂ with h | h <;> simp [h]
  set ν := α * ε₁ / 2 with hν
  set c := (ε₁ * ε₂) ^ (1 / 2 : ℂ) with hc
  have hc2 : c ^ 2 = ε₁ * ε₂ := by
    rw [hc, ← cpow_nat_mul]; norm_num
  set J := besselJ ν with hJ
  set Y := DLMF.Bessel.besselY ν with hY
  have hJd : ∀ ζ ∈ slitPlane, DifferentiableAt ℂ J ζ := fun ζ hζ =>
    (DLMF.Bessel.hasDerivAt_besselJ hζ).differentiableAt
  have hYd : ∀ ζ ∈ slitPlane, DifferentiableAt ℂ Y ζ := fun ζ hζ =>
    (DLMF.Bessel.hasDerivAt_besselY ν hζ).differentiableAt
  set B : ℂ → ℂ := fun ζ => C₁ * J ζ + C₂ * Y ζ with hB
  set B1 : ℂ → ℂ := fun ζ => C₁ * deriv J ζ + C₂ * deriv Y ζ with hB1
  have hBd : ∀ ζ ∈ slitPlane, HasDerivAt B (B1 ζ) ζ := fun ζ hζ =>
    ((hJd ζ hζ).hasDerivAt.const_mul C₁).add ((hYd ζ hζ).hasDerivAt.const_mul C₂)
  have hB1d : ∀ ζ ∈ slitPlane, HasDerivAt B1
      (C₁ * deriv (deriv J) ζ + C₂ * deriv (deriv Y) ζ) ζ := fun ζ hζ =>
    ((hasDerivAt_deriv_of_slitPlane hJd hζ).const_mul C₁).add
      ((hasDerivAt_deriv_of_slitPlane hYd hζ).const_mul C₂)
  have hode : ∀ ζ ∈ slitPlane, ζ ^ 2 * (C₁ * deriv (deriv J) ζ + C₂ * deriv (deriv Y) ζ) +
      ζ * B1 ζ + (ζ ^ 2 - ν ^ 2) * B ζ = 0 := fun ζ hζ => by
    have hj := DLMF.Bessel.besselJ_ode (ν := ν) hζ
    have hy := DLMF.Bessel.besselY_ode_all ν hζ
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hj hy
    simp only [hB, hB1]
    linear_combination C₁ * hj + C₂ * hy
  have hlin : ∀ x : ℂ, HasDerivAt (fun x => c * x) c x := fun x => by
    simpa using (hasDerivAt_id x).const_mul c
  set V := {x : ℂ | x ∈ slitPlane ∧ c * x ∈ slitPlane} with hV
  have hVo : IsOpen V := isOpen_slitPlane.inter
    (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))
  have hzV : z ∈ V := ⟨hUs hz, hζ z hz⟩
  set φ1 : ℂ → ℂ := fun x => ν * x ^ ν / x * B (c * x) + x ^ ν * (B1 (c * x) * c) with hφ1
  have hφd : ∀ x ∈ V, HasDerivAt φ (φ1 x) x := fun x hx => by
    have := (hasDerivAt_cpow_of_mem_slitPlane (a := ν) hx.1).mul ((hBd _ hx.2).comp x (hlin x))
    exact this.congr_deriv (by simp only [hφ1, Function.comp])
  have hev : (fun x => -ε₁ * deriv φ x / φ x) =ᶠ[𝓝 z] fun x => -ε₁ * φ1 x / φ x := by
    filter_upwards [hVo.mem_nhds hzV] with x hx
    rw [(hφd x hx).deriv]
  have hz0 : z ≠ 0 := slitPlane_ne_zero (hUs hz)
  have hs0 : z ^ ν ≠ 0 := by rw [cpow_def_of_ne_zero hz0]; exact exp_ne_zero _
  have hφ1d := (((hasDerivAt_cpow_of_mem_slitPlane (a := ν) (hUs hz)).const_mul ν).div
      (hasDerivAt_id z)
    hz0).mul ((hBd _ (hζ z hz)).comp z (hlin z)) |>.add
    ((hasDerivAt_cpow_of_mem_slitPlane (a := ν) (hUs hz)).mul
        (((hB1d _ (hζ z hz)).comp z (hlin z)).mul_const c))
  refine ((((hφ1d.const_mul (-ε₁)).div (hφd z hzV) hφ0)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hφd z hzV).deriv]
  have hO := hode _ (hζ z hz)
  have hφz : φ z = z ^ ν * B (c * z) := rfl
  simp only [hφz, hφ1, Function.comp_apply, id, Pi.mul_apply, Pi.div_apply, Pi.add_apply] at hφ0 ⊢
  generalize z ^ ν = S at hs0 hφ0 ⊢
  generalize B (c * z) = b at hφ0 hO ⊢
  generalize B1 (c * z) = b1 at hO ⊢
  generalize C₁ * deriv (deriv J) (c * z) + C₂ * deriv (deriv Y) (c * z) = b2 at hO ⊢
  have hb : b ≠ 0 := right_ne_zero_of_mul hφ0
  field_simp
  simp only [hν] at hO ⊢
  linear_combination (-b*ε₁) * hO + (b^2*ε₁*z^2 - b1^2*ε₁^3*z^2 + b1^2*ε₁*z^2) * hc2 +
    (-α^2*b^2*ε₁^3/4 - α*b*b1*c*ε₁^2*z + b^2*ε₂*z^2 - b1^2*ε₁^2*ε₂*z^2) * e1

/-! ## `PIV` (§32.10(iv)) -/

/-- DLMF 32.10.15, 32.10.17 (the case `n = 0` of 32.10.15): if
`w' = ε(w² + 2zw) - 2(1 + εα)` (`ε = ±1`) on an open set avoiding the zeros of `w`, then `w`
solves `PIV` with parameters `(α, -2(1 + εα)²)`. -/
@[dlmf 32.10.E15, dlmf 32.10.E17]
theorem painleveIV_of_riccati {ε α : ℂ} (hε : ε = 1 ∨ ε = -1) {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hw0 : ∀ z ∈ U, w z ≠ 0)
    (hw : ∀ z ∈ U, HasDerivAt w (ε * (w z ^ 2 + 2 * z * w z) - 2 * (1 + ε * α)) z) :
    IsPainleveIVOn α (-2 * (1 + ε * α) ^ 2) w U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU hw fun z hz => ?_, hw0⟩
  have hw' := hw z hz
  have hw0' := hw0 z hz
  refine ((((hw'.pow 2).add (((hasDerivAt_id z).const_mul 2).mul hw')).const_mul ε).sub_const
    (2 * (1 + ε * α))).congr_deriv ?_
  simp only [painleveIVRhs, id_eq]
  rcases hε with rfl | rfl <;> (field_simp; ring)

/-- DLMF 32.10.18–32.10.19: with `a = α + ε/2` and
`φ(z) = (C₁U(a, √2 z) + C₂V(a, √2 z)) exp(εz²/2)`, the function `w = -εφ'/φ` solves the
Riccati equation 32.10.17 wherever `φ ≠ 0`. -/
@[dlmf 32.10.E18, dlmf 32.10.E19]
theorem painleveIV_pcf_riccati {ε α C₁ C₂ : ℂ} (hε : ε = 1 ∨ ε = -1) :
    let φ := fun z : ℂ => (C₁ * parabolicCylinderU (α + ε / 2) (Real.sqrt 2 * z) +
      C₂ * parabolicCylinderV (α + ε / 2) (Real.sqrt 2 * z)) * exp (ε * z ^ 2 / 2)
    ∀ z, φ z ≠ 0 →
      HasDerivAt (fun z => -ε * deriv φ z / φ z)
        (ε * ((-ε * deriv φ z / φ z) ^ 2 + 2 * z * (-ε * deriv φ z / φ z)) -
          2 * (1 + ε * α)) z := by
  intro φ z hz
  have he2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  set a := α + ε / 2 with ha
  set r : ℂ := (Real.sqrt 2 : ℂ) with hr
  have hr2 : r ^ 2 = 2 := by
    rw [hr, ← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  set Y : ℂ → ℂ := fun x => C₁ * parabolicCylinderU a x + C₂ * parabolicCylinderV a x with hY
  set Y1 : ℂ → ℂ := fun x => C₁ * parabolicCylinderUDeriv a x + C₂ *
      parabolicCylinderVDeriv a x with hY1
  have hYd : ∀ x, HasDerivAt Y (Y1 x) x := fun x =>
    ((hasDerivAt_parabolicCylinderU a x).const_mul C₁).add
        ((hasDerivAt_parabolicCylinderV a x).const_mul C₂)
  have hY1d : ∀ x, HasDerivAt Y1 ((x ^ 2 / 4 + a) * Y x) x := fun x => by
    have := ((hasDerivAt_parabolicCylinderUDeriv a x).const_mul C₁).add
        ((hasDerivAt_parabolicCylinderVDeriv a x).const_mul C₂)
    exact this.congr_deriv (by simp only [hY]; ring)
  have hlin : ∀ x, HasDerivAt (fun x => r * x) r x := fun x => by
    simpa using (hasDerivAt_id x).const_mul r
  have hE : ∀ x, HasDerivAt (fun x => exp (ε * x ^ 2 / 2)) (ε * x * exp (ε * x ^ 2 / 2)) x :=
    fun x => by
      have := ((((hasDerivAt_id x).pow 2).const_mul ε).div_const 2).cexp
      exact this.congr_deriv (by simp; ring)
  set φ1 : ℂ → ℂ := fun x => (r * Y1 (r * x) + ε * x * Y (r * x)) * exp (ε * x ^ 2 / 2) with hφ1
  have hφd : ∀ x, HasDerivAt φ (φ1 x) x := fun x => by
    have := ((hYd (r * x)).comp x (hlin x)).mul (hE x)
    exact this.congr_deriv (by simp only [hφ1, Function.comp]; ring)
  have hdφ : deriv φ = φ1 := funext fun x => (hφd x).deriv
  have hφ1d : HasDerivAt φ1 ((r * (((r * z) ^ 2 / 4 + a) * Y (r * z) * r) +
      (ε * Y (r * z) + ε * z * (Y1 (r * z) * r))) * exp (ε * z ^ 2 / 2) +
      (r * Y1 (r * z) + ε * z * Y (r * z)) * (ε * z * exp (ε * z ^ 2 / 2))) z := by
    have h1 := ((hY1d (r * z)).comp z (hlin z)).const_mul r
    have h2 := ((hasDerivAt_id z).const_mul ε).mul ((hYd (r * z)).comp z (hlin z))
    have := (h1.add h2).mul (hE z)
    exact this.congr_deriv (by simp only [Function.comp, id, Pi.add_apply, Pi.mul_apply]; ring)
  rw [hdφ]
  have hφz : φ z = Y (r * z) * exp (ε * z ^ 2 / 2) := rfl
  have hexp : exp (ε * z ^ 2 / 2) ≠ 0 := exp_ne_zero _
  have hYz : Y (r * z) ≠ 0 := by
    intro h; apply hz; rw [hφz, h, zero_mul]
  refine (((hφ1d.const_mul (-ε)).div (hφd z) hz)).congr_deriv ?_
  rw [hφz]
  simp only [hφ1]
  rw [ha]
  field_simp
  linear_combination (-8 * Y (r * z) ^ 2 * α * ε - 4 * Y (r * z) ^ 2 * ε ^ 2 -
      2 * Y (r * z) ^ 2 * ε * r ^ 2 * z ^ 2 - 4 * Y (r * z) ^ 2 * ε * z ^ 2 -
      8 * Y1 (r * z) ^ 2 * ε ^ 3 + 8 * Y1 (r * z) ^ 2 * ε) * hr2 +
    (-8 * Y (r * z) ^ 2 * ε ^ 3 * z ^ 2 + 8 * Y (r * z) ^ 2 * ε * z ^ 2 - 16 * Y (r * z) ^ 2 -
      16 * Y (r * z) * Y1 (r * z) * ε ^ 2 * r * z - 16 * Y1 (r * z) ^ 2 * ε) * he2

/-- The Hermite differential equation `H_n'' = 2zH_n' - 2nH_n` over `ℂ`. -/
private lemma hermitePolynomialH_ode (n : ℕ) :
    let H : ℂ[X] := (hermitePolynomialH n).map (Int.castRingHom ℂ)
    derivative (derivative H) = 2 * X * derivative H - C (2 * n : ℂ) * H := by
  intro H
  have h := congrArg (Polynomial.map (Int.castRingHom ℂ))
      (hermitePolynomialH_differential_equation n)
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero] at h
  rw [← sub_eq_zero, ← h]
  simp [H]
  ring

/-- DLMF 32.10.20: for `m = 1, 2, …`, `w(z; -m, -2(m - 1)²) = -H_{m-1}'(z)/H_{m-1}(z)` solves
`PIV` with `(α, β) = (-m, -2(m - 1)²)` wherever `H_{m-1}(z) ≠ 0` and `H_{m-1}'(z) ≠ 0`
(`PIV` divides by `w`; for `m = 1` the solution `w ≡ 0` is excluded and the set is empty).
`H_n` is the physicists' Hermite polynomial `hermitePolynomialH n`, mapped to `ℂ[X]`. -/
@[dlmf 32.10.E20]
theorem painleveIV_hermite (m : ℕ) (hm : 1 ≤ m) :
    let H : ℂ[X] := (hermitePolynomialH (m - 1)).map (Int.castRingHom ℂ)
    IsPainleveIVOn (-(m : ℂ)) (-2 * ((m : ℂ) - 1) ^ 2)
      (fun z => -(derivative H).eval z / H.eval z)
      {z | H.eval z ≠ 0 ∧ (derivative H).eval z ≠ 0} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  intro H
  have hU : IsOpen {z | H.eval z ≠ 0 ∧ (derivative H).eval z ≠ 0} :=
    (isOpen_ne_fun (Polynomial.continuous _) continuous_const).inter
      (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
  have h := painleveIV_of_riccati (ε := 1) (α := -((k + 1 : ℕ) : ℂ)) (Or.inl rfl) hU
    (w := fun z => -(derivative H).eval z / H.eval z)
    (fun z hz => div_ne_zero (neg_ne_zero.mpr hz.2) hz.1) (fun z hz => ?_)
  · convert h using 1
    push_cast; ring
  · have hode := congrArg (eval z) (hermitePolynomialH_ode k)
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_ofNat] at hode
    change (derivative (derivative H)).eval z =
      2 * z * (derivative H).eval z - 2 * (k : ℂ) * H.eval z at hode
    have h1 := (derivative H).hasDerivAt z
    have h2 := H.hasDerivAt z
    refine (h1.neg.div h2 hz.1).congr_deriv ?_
    rw [hode]
    have := hz.1
    simp only [Pi.neg_apply]
    field_simp
    push_cast
    ring

/-- DLMF 32.10.21: for `m = 0, 1, 2, …`, `w(z; -m, -2(m + 1)²) = -2z + H_m'(z)/H_m(z)` solves
`PIV` with `(α, β) = (-m, -2(m + 1)²)` wherever `H_m(z) ≠ 0` and `w(z) ≠ 0`. -/
@[dlmf 32.10.E21]
theorem painleveIV_hermite' (m : ℕ) :
    let H : ℂ[X] := (hermitePolynomialH m).map (Int.castRingHom ℂ)
    IsPainleveIVOn (-(m : ℂ)) (-2 * ((m : ℂ) + 1) ^ 2)
      (fun z => -2 * z + (derivative H).eval z / H.eval z)
      {z | H.eval z ≠ 0 ∧ -2 * z + (derivative H).eval z / H.eval z ≠ 0} := by
  intro H
  have hc : ContinuousOn (fun z => -2 * z + (derivative H).eval z / H.eval z)
      {z | H.eval z ≠ 0} := by
    intro z hz
    exact (((continuous_const.mul continuous_id).continuousAt).add
      ((Polynomial.continuous _).continuousAt.div (Polynomial.continuous _).continuousAt
        hz)).continuousWithinAt
  have hU := hc.isOpen_inter_preimage (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have h := painleveIV_of_riccati (ε := -1) (α := -(m : ℂ)) (Or.inr rfl) hU
    (w := fun z => -2 * z + (derivative H).eval z / H.eval z)
    (fun z hz => hz.2) (fun z hz => ?_)
  · convert h using 1 <;> first | rfl | ring
  · have hode := congrArg (eval z) (hermitePolynomialH_ode m)
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_ofNat] at hode
    change (derivative (derivative H)).eval z =
      2 * z * (derivative H).eval z - 2 * (m : ℂ) * H.eval z at hode
    have h1 := (derivative H).hasDerivAt z
    have h2 := H.hasDerivAt z
    refine (((hasDerivAt_id z).const_mul (-2)).add (h1.div h2 hz.1)).congr_deriv ?_
    rw [hode]
    have : H.eval z ≠ 0 := hz.1
    field_simp
    ring

/-- DLMF 32.10.16, 32.10.22 (the case `1 + εα = 0` of 32.10.17, `β = 0 = -2·0²` in 32.10.16):
for `ε = 1` (`α = -1`), `w = 2e^{z²}/(√π(C - i erfc(iz)))` solves `PIV` with `(α, β) = (-1, 0)`
wherever the denominator does not vanish. -/
@[dlmf 32.10.E16, dlmf 32.10.E22]
theorem painleveIV_erfc_plus (C : ℂ) :
    IsPainleveIVOn (-1) 0
      (fun z => 2 * exp (z ^ 2) / ((Real.sqrt Real.pi : ℂ) * (C - I * erfc (I * z))))
      {z | C - I * erfc (I * z) ≠ 0} := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hD : ∀ z : ℂ, HasDerivAt (fun z => C - I * erfc (I * z))
      (-(2 / (Real.sqrt Real.pi : ℂ) * exp (z ^ 2))) z := by
    intro z
    have h := (hasDerivAt_erf_complex (I * z)).comp z ((hasDerivAt_id z).const_mul I)
    have h' := ((h.const_sub 1).const_mul I).const_sub C
    refine h'.congr_deriv ?_
    have he : -(I * z) ^ 2 = z ^ 2 := by rw [mul_pow, I_sq]; ring
    rw [he]
    linear_combination (2 / (Real.sqrt Real.pi : ℂ) * exp (z ^ 2)) * I_sq
  have hc : Continuous (fun z => C - I * erfc (I * z)) :=
    continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt
  have hU : IsOpen {z | C - I * erfc (I * z) ≠ 0} := isOpen_ne_fun hc continuous_const
  have h := painleveIV_of_riccati (ε := 1) (α := -1) (Or.inl rfl) hU
    (w := fun z => 2 * exp (z ^ 2) / ((Real.sqrt Real.pi : ℂ) * (C - I * erfc (I * z))))
    (fun z hz => div_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (mul_ne_zero hπ hz))
    (fun z hz => ?_)
  · convert h using 1
    norm_num
  · have hz' : C - I * erfc (I * z) ≠ 0 := hz
    have hE := (hasDerivAt_pow 2 z).cexp
    refine ((hE.const_mul 2).div ((hD z).const_mul (Real.sqrt Real.pi : ℂ))
      (mul_ne_zero hπ hz')).congr_deriv ?_
    field_simp
    push_cast
    ring

/-- DLMF 32.10.22 for `ε = -1` (`α = 1`): `w = 2e^{-z²}/(√π(C - erfc z))` solves `PIV` with
`(α, β) = (1, 0)` wherever the denominator does not vanish. -/
@[dlmf 32.10.E22]
theorem painleveIV_erfc_minus (C : ℂ) :
    IsPainleveIVOn 1 0 (fun z => 2 * exp (-z ^ 2) / ((Real.sqrt Real.pi : ℂ) * (C - erfc z)))
      {z | C - erfc z ≠ 0} := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hD : ∀ z : ℂ, HasDerivAt (fun z => C - erfc z)
      (2 / (Real.sqrt Real.pi : ℂ) * exp (-z ^ 2)) z := fun z =>
    (((hasDerivAt_erf_complex z).const_sub 1).const_sub C).congr_deriv (by ring)
  have hc : Continuous (fun z => C - erfc z) :=
    continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt
  have hU : IsOpen {z | C - erfc z ≠ 0} := isOpen_ne_fun hc continuous_const
  have h := painleveIV_of_riccati (ε := -1) (α := 1) (Or.inr rfl) hU
    (w := fun z => 2 * exp (-z ^ 2) / ((Real.sqrt Real.pi : ℂ) * (C - erfc z)))
    (fun z hz => div_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (mul_ne_zero hπ hz))
    (fun z hz => ?_)
  · convert h using 1
    norm_num
  · have hz' : C - erfc z ≠ 0 := hz
    have hE := (hasDerivAt_pow 2 z).neg.cexp
    refine ((hE.const_mul 2).div ((hD z).const_mul (Real.sqrt Real.pi : ℂ))
      (mul_ne_zero hπ hz')).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    push_cast
    ring

end DLMF.Painleve
