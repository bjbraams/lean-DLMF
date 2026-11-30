/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Symmetric
public import DLMF.Elliptic.Basic.Amplitude
public import DLMF.JacobiElliptic.Basic.Definitions
public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.EllipticIntegrals.SymmetricRelations.LegendreAndBulirsch
import DLMF.Elliptic.SpecialValues
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.Elliptic.Complete
import Carlson.TwoVariable.GaussHypergeometric
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import DLMF.Elliptic.Basic.Jacobi

/-!
# Symmetric integral connections with elliptic and hypergeometric functions

DLMF §19.25(v)–(vii) connects symmetric integrals with the Jacobi functions,
Weierstrass functions and Gauss hypergeometric series. The main results include
`eq_symmetricEllipticRF_jacobi`, `weierstrassP_symmetricEllipticRF`, and
`ordinaryHypergeometric_eq_symmetricEllipticR`. The file also gives exact
lemniscate evaluations.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

open DLMF.Core

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### §19.25(v) Jacobian elliptic functions -/

/-- The real Glaisher numerator `p(u, k)` for `p ∈ {s, c, d, n}`: `sn, cn, dn, 1` (parameter
`m = k²`), so that `pq = p/q` (DLMF 22.2.10). -/
@[expose]
def jacobiLetterNumerator : JacobiLetter → ℝ → ℝ → ℝ
  | .s, u, m => DLMF.Elliptic.Real.jacobiSnOfParameter u m
  | .c, u, m => DLMF.Elliptic.Real.jacobiCnOfParameter u m
  | .d, u, m => DLMF.Elliptic.Real.jacobiDnOfParameter u m
  | .n, _, _ => 1

/-- DLMF 19.25.28: `Δ(p, q) = ps²(u, k) - qs²(u, k)` for `p, q ∈ {c, d, n}` (real `u`,
parameter `m = k²`), with `Δ(p, q) = -Δ(q, p)`. -/
@[expose,
  dlmf 19.25.E28]
def jacobiSquareDifference (p q : JacobiLetter) (u m : ℝ) : ℝ :=
  (jacobiLetterNumerator p u m / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 -
    (jacobiLetterNumerator q u m / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2

/-- DLMF 19.25.28 (antisymmetry): `Δ(p, q) = -Δ(q, p)`. -/
@[dlmf 19.25.E28]
theorem jacobiSquareDifference_swap (p q : JacobiLetter) (u m : ℝ) :
    jacobiSquareDifference p q u m = -jacobiSquareDifference q p u m := by
  unfold jacobiSquareDifference; ring

/-- DLMF 19.25.29: `Δ(n, d) = k²`, `Δ(d, c) = k'²`, `Δ(n, c) = 1`, for `k² < 1` and
`sn(u, k) ≠ 0` (at the zeros of `sn` the squares `ps²` are poles); stronger than DLMF, which
also assumes `0 ≤ k²`. -/
@[dlmf 19.25.E29]
theorem jacobiSquareDifference_values {u m : ℝ} (hm : m < 1)
    (hs : DLMF.Elliptic.Real.jacobiSnOfParameter u m ≠ 0) :
    jacobiSquareDifference .n .d u m = m ∧ jacobiSquareDifference .d .c u m = 1 - m ∧
      jacobiSquareDifference .n .c u m = 1 := by
  have hsc : DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 +
      DLMF.Elliptic.Real.jacobiCnOfParameter u m ^ 2 = 1 := by
    simp only [DLMF.Elliptic.Real.jacobiSnOfParameter, DLMF.Elliptic.Real.jacobiCnOfParameter,
        Real.sin_sq_add_cos_sq]
  have hd : DLMF.Elliptic.Real.jacobiDnOfParameter u m ^ 2 = 1 - m *
      DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 := by
    have h1 : 0 ≤ 1 - m * DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 := by
      have : DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (DLMF.Elliptic.Real.jacobiCnOfParameter u m)]
      nlinarith
    rw [DLMF.Elliptic.Real.jacobiDnOfParameter, ← Real.sqrt_eq_rpow, Real.sq_sqrt h1]
  have hs2 : DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 ≠ 0 := pow_ne_zero 2 hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [jacobiSquareDifference, jacobiLetterNumerator, div_pow]
    field_simp
    linear_combination (-1 : ℝ) * hd
  · simp only [jacobiSquareDifference, jacobiLetterNumerator, div_pow]
    field_simp
    linear_combination hd - hsc
  · simp only [jacobiSquareDifference, jacobiLetterNumerator, div_pow]
    field_simp
    linear_combination (-1 : ℝ) * hsc


/-- the real `F(φ|m)` as the complex Legendre integral with `k = √m`. -/
private lemma ofReal_incompleteEllipticFOfParameter_eq_integral {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m < 1) (φ : ℝ) :
    ((DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ m : ℝ) : ℂ) = ∫ θ in (0 : ℝ)..φ,
      (1 - ((√m : ℝ) : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [DLMF.Elliptic.Real.incompleteEllipticFOfParameter, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hb : 0 ≤ 1 - m * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ]
  rw [ofReal_cpow hb, ofReal_sqrt_sq_of_nonneg hm0]
  push_cast
  ring_nf

/-- for `0 < u ≤ K(m)`, `0 < am(u|m) ≤ π/2`. -/
private lemma jacobiAmOfParameter_mem_Ioc {u m : ℝ} (hm : m < 1) (hu : 0 < u)
    (huK : u ≤ DLMF.Elliptic.Real.completeEllipticKOfParameter m) :
    0 < DLMF.Elliptic.Real.jacobiAmOfParameter u m ∧
        DLMF.Elliptic.Real.jacobiAmOfParameter u m ≤ π / 2 := by
  have hmono := DLMF.Elliptic.Real.strictMono_incompleteEllipticFOfParameter hm
  have hF := DLMF.Elliptic.Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hm u
  have hF0 : DLMF.Elliptic.Real.incompleteEllipticFOfParameter 0 m = 0 := by
      simp [DLMF.Elliptic.Real.incompleteEllipticFOfParameter]
  constructor
  · have : DLMF.Elliptic.Real.incompleteEllipticFOfParameter 0 m <
        DLMF.Elliptic.Real.incompleteEllipticFOfParameter
            (DLMF.Elliptic.Real.jacobiAmOfParameter u m) m := by
      rw [hF, hF0]; exact hu
    exact hmono.lt_iff_lt.mp this
  · have : DLMF.Elliptic.Real.incompleteEllipticFOfParameter
        (DLMF.Elliptic.Real.jacobiAmOfParameter u m) m ≤
        DLMF.Elliptic.Real.incompleteEllipticFOfParameter (π / 2) m := by
      rw [hF, DLMF.Elliptic.Real.incompleteEllipticFOfParameter_pi_div_two]; exact huK
    exact hmono.le_iff_le.mp this

/-- DLMF 19.25.30, **corrected domain**: `am(u, k) = R_C(cs²(u, k), ns²(u, k))` for
`0 ≤ k² < 1` and `0 < u ≤ K(k)`. DLMF's condition `cs²(u, k) ≥ 0` does not suffice: it holds for
every real `u`, but for `K < u < 2K` the right side equals `π - am(u, k)`. This is stronger than
`jacobiAmOfParameter_eq_symmetricEllipticRC`, which also assumes `0 ≤ k²`. -/
@[dlmf 19.25.E30]
theorem jacobiAmOfParameter_eq_symmetricEllipticRC' {u m : ℝ} (hm : m < 1) (hu : 0 < u)
    (huK : u ≤ DLMF.Elliptic.Real.completeEllipticKOfParameter m) :
    (DLMF.Elliptic.Real.jacobiAmOfParameter u m : ℂ) =
      symmetricEllipticRC
        (((DLMF.Elliptic.Real.jacobiCnOfParameter u m /
            DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ)
        (((1 / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := jacobiAmOfParameter_mem_Ioc hm hu huK
  set φ := DLMF.Elliptic.Real.jacobiAmOfParameter u m with hφ
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsn : DLMF.Elliptic.Real.jacobiSnOfParameter u m = Real.sin φ := rfl
  have hcn : DLMF.Elliptic.Real.jacobiCnOfParameter u m = Real.cos φ := rfl
  rw [hsn, hcn]
  have hlt : (Real.cos φ / Real.sin φ) ^ 2 < (1 / Real.sin φ) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  rw [(symmetricEllipticRC_of_lt (sq_nonneg _) hlt).1]
  have e1 : (Real.cos φ / Real.sin φ) ^ 2 / (1 / Real.sin φ) ^ 2 = Real.cos φ ^ 2 := by
    field_simp
  have e2 : (1 / Real.sin φ) ^ 2 - (Real.cos φ / Real.sin φ) ^ 2 = 1 := by
    field_simp; linarith
  rw [e1, e2, Real.sqrt_sq hc, Real.sqrt_one, div_one, Real.arccos_cos h0.le
    (by linarith [Real.pi_pos])]

/-- DLMF 19.25.30, **corrected domain**: `am(u, k) = R_C(cs²(u, k), ns²(u, k))` for
`0 ≤ k² < 1` and `0 < u ≤ K(k)`. DLMF's condition `cs²(u, k) ≥ 0` does not suffice: it holds for
every real `u`, but for `K < u < 2K` the right side equals `π - am(u, k)`. -/
@[dlmf 19.25.E30]
theorem jacobiAmOfParameter_eq_symmetricEllipticRC {u m : ℝ} (_hm0 : 0 ≤ m)
    (hm : m < 1) (hu : 0 < u)
    (huK : u ≤ DLMF.Elliptic.Real.completeEllipticKOfParameter m) :
    (DLMF.Elliptic.Real.jacobiAmOfParameter u m : ℂ) =
      symmetricEllipticRC
        (((DLMF.Elliptic.Real.jacobiCnOfParameter u m /
            DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ)
        (((1 / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) :=
  jacobiAmOfParameter_eq_symmetricEllipticRC' hm hu huK

/-- DLMF 19.25.31, **corrected domain**: `u = R_F(ps²(u, k), qs²(u, k), rs²(u, k))` for
`p, q, r` any permutation of `c, d, n` (by the symmetry of `R_F` it suffices to take `c, d, n`),
`0 ≤ k² < 1` and `0 < u ≤ K(k)` (DLMF: `cs² ≥ 0`; the formula fails for `K < u < 2K`). -/
@[dlmf 19.25.E31]
theorem eq_symmetricEllipticRF_jacobi {u m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) (hu : 0 < u)
    (huK : u ≤ DLMF.Elliptic.Real.completeEllipticKOfParameter m) :
    (u : ℂ) = symmetricEllipticRF
      (((DLMF.Elliptic.Real.jacobiCnOfParameter u m /
          DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ)
      (((DLMF.Elliptic.Real.jacobiDnOfParameter u m /
          DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ)
      (((1 / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := jacobiAmOfParameter_mem_Ioc hm hu huK
  have hs : 0 < Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hF := DLMF.Elliptic.Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hm u
  have hb : 0 ≤ 1 - m * DLMF.Elliptic.Real.jacobiSnOfParameter u m ^ 2 := by
    unfold DLMF.Elliptic.Real.jacobiSnOfParameter; nlinarith
        [Real.sin_sq_le_one (DLMF.Elliptic.Real.jacobiAmOfParameter u m)]
  have e1 : (((DLMF.Elliptic.Real.jacobiCnOfParameter u m /
      DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) =
      ((1 / Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) ^ 2 : ℝ) : ℂ) - 1 := by
    have : (DLMF.Elliptic.Real.jacobiCnOfParameter u m /
        DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 =
        1 / Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) ^ 2 - 1 := by
      unfold DLMF.Elliptic.Real.jacobiCnOfParameter DLMF.Elliptic.Real.jacobiSnOfParameter
      have := Real.sin_sq_add_cos_sq (DLMF.Elliptic.Real.jacobiAmOfParameter u m)
      field_simp; linarith
    rw [this]; push_cast; ring
  have e2 : (((DLMF.Elliptic.Real.jacobiDnOfParameter u m /
      DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) =
      ((1 / Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) ^ 2 : ℝ) : ℂ) -
          ((√m : ℝ) : ℂ) ^ 2 := by
    have : (DLMF.Elliptic.Real.jacobiDnOfParameter u m /
        DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 =
        1 / Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) ^ 2 - m := by
      rw [div_pow, DLMF.Elliptic.Real.jacobiDnOfParameter, ← Real.sqrt_eq_rpow, Real.sq_sqrt hb]
      unfold DLMF.Elliptic.Real.jacobiSnOfParameter
      field_simp
    rw [this, ofReal_sqrt_sq_of_nonneg hm0]; push_cast; ring
  have e3 : (((1 / DLMF.Elliptic.Real.jacobiSnOfParameter u m) ^ 2 : ℝ) : ℂ) =
      ((1 / Real.sin (DLMF.Elliptic.Real.jacobiAmOfParameter u m) ^ 2 : ℝ) : ℂ) := by
    unfold DLMF.Elliptic.Real.jacobiSnOfParameter; push_cast; ring
  rw [e1, e2, e3, symmetricEllipticRF_csc_sq_eq_integral h0 h1,
      ← ofReal_incompleteEllipticFOfParameter_eq_integral hm0 hm, hF]

/-! ### §19.25(vi) Weierstrass elliptic functions -/

/-- DLMF 19.25.35 with 19.25.36: if `z ∉ 𝕃` and `℘(z) - e_j ∈ ℂ \ (-∞, 0]` for `j = 1, 2, 3`,
then `z + 2ω = ± R_F(℘(z) - e₁, ℘(z) - e₂, ℘(z) - e₃)` for some `2ω ∈ 𝕃` and some sign (the sign
changes across the curves where some `℘(z) - e_j < 0`). -/
@[dlmf 19.25.E35, dlmf 19.25.E36]
theorem weierstrassP_symmetricEllipticRF (H : DLMF.Weierstrass.HalfPeriods) {z : ℂ}
    (hz : z ∉ H.lattice)
    (hP : ∀ j ∈ ({1, 2, 3} : Finset ℕ), H.weierstrassP z - H.e j ∈ slitPlane) :
    ∃ w ∈ H.lattice, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      z + w = s * symmetricEllipticRF (H.weierstrassP z - H.e 1) (H.weierstrassP z - H.e 2)
        (H.weierstrassP z - H.e 3) := by
  sorry

/-- DLMF 19.25.37 (with 19.25.35, the same sign and `ω`): under the hypotheses of (19.25.35),
`ζ(z + 2ω) + (z + 2ω) ℘(z) = ± 2 R_G(℘(z) - e₁, ℘(z) - e₂, ℘(z) - e₃)`. -/
@[dlmf 19.25.E35, dlmf 19.25.E37]
theorem weierstrassZeta_symmetricEllipticRG (H : DLMF.Weierstrass.HalfPeriods) {z : ℂ}
    (hz : z ∉ H.lattice)
    (hP : ∀ j ∈ ({1, 2, 3} : Finset ℕ), H.weierstrassP z - H.e j ∈ slitPlane) :
    ∃ w ∈ H.lattice, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      z + w = s * symmetricEllipticRF (H.weierstrassP z - H.e 1) (H.weierstrassP z - H.e 2)
        (H.weierstrassP z - H.e 3) ∧
      H.weierstrassZeta (z + w) + (z + w) * H.weierstrassP z =
        s * (2 * symmetricEllipticRG (H.weierstrassP z - H.e 1) (H.weierstrassP z - H.e 2)
          (H.weierstrassP z - H.e 3)) := by
  sorry

/-- DLMF 19.25.38–19.25.39: for `j, k, ℓ` any permutation of `1, 2, 3` there is `ω_j` with
`2ω_j ∈ 𝕃` and `℘(ω_j) = e_j` such that `ω_j = R_F(0, e_j - e_k, e_j - e_ℓ)` and
`ζ(ω_j) + ω_j e_j = 2 R_G(0, e_j - e_k, e_j - e_ℓ)`; we assume `e_j - e_k, e_j - e_ℓ` lie in
`ℂ \ (-∞, 0]`. -/
@[dlmf 19.25.E38, dlmf 19.25.E39]
theorem halfPeriod_eq_symmetricEllipticRF (H : DLMF.Weierstrass.HalfPeriods)
    (σ : Equiv.Perm (Fin 3))
    (hk : H.e (σ 0 + 1) - H.e (σ 1 + 1) ∈ slitPlane)
    (hl : H.e (σ 0 + 1) - H.e (σ 2 + 1) ∈ slitPlane) :
    ∃ ω : ℂ, 2 * ω ∈ H.lattice ∧ H.weierstrassP ω = H.e (σ 0 + 1) ∧
      ω = symmetricEllipticRF 0 (H.e (σ 0 + 1) - H.e (σ 1 + 1)) (H.e (σ 0 + 1) - H.e (σ 2 + 1)) ∧
      H.weierstrassZeta ω + ω * H.e (σ 0 + 1) =
        2 * symmetricEllipticRG 0 (H.e (σ 0 + 1) - H.e (σ 1 + 1))
            (H.e (σ 0 + 1) - H.e (σ 2 + 1)) := by
  sorry

/-- DLMF 19.25.41: `σ_j(z) = exp(-η_j z) σ(z + ω_j)/σ(ω_j)`, `j = 1, 2, 3`, with
`η_j = ζ(ω_j)` (23.2.12) and `ω₂ = -ω₁ - ω₃`. -/
@[expose,
  dlmf 19.25.E41]
def weierstrassSigmaAtIndex (H : DLMF.Weierstrass.HalfPeriods) (j : ℕ) (z : ℂ) : ℂ :=
  cexp (-(H.eta j * z)) * H.weierstrassSigma (z + H.halfPeriod j) /
    H.weierstrassSigma (H.halfPeriod j)

/-- DLMF 19.25.40: `z + 2ω = ± σ(z) R_F(σ₁²(z), σ₂²(z), σ₃²(z))` for some `2ω ∈ 𝕃` and some sign
(changing across curves where some `σ_j²(z) < 0`), for `z ∉ 𝕃` with `σ_j²(z) ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.25.E40]
theorem eq_weierstrassSigma_mul_symmetricEllipticRF (H : DLMF.Weierstrass.HalfPeriods) {z : ℂ}
    (hz : z ∉ H.lattice)
    (hσ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), weierstrassSigmaAtIndex H j z ^ 2 ∈ slitPlane) :
    ∃ w ∈ H.lattice, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      z + w = s * H.weierstrassSigma z * symmetricEllipticRF (weierstrassSigmaAtIndex H 1 z ^ 2)
        (weierstrassSigmaAtIndex H 2 z ^ 2) (weierstrassSigmaAtIndex H 3 z ^ 2) := by
  sorry

/-! ### §19.25(vii) Hypergeometric function -/

/-- DLMF 19.25.42: `₂F₁(a, b; c; z) = R_{-a}(b, c - b; 1 - z, 1)`, for `|z| < 1` (the Gauss
series) and `c ∉ {0, -1, -2, …}`; all complex `a, b` (Carlson's continuation of `R`). -/
@[dlmf 19.25.E42]
theorem ordinaryHypergeometric_eq_symmetricEllipticR (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -n) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z = symmetricEllipticR a ![b, c - b] ![1 - z, 1] := by
  have hre : 0 < (1 - z).re := by
    have := (abs_re_le_norm z).trans_lt hz
    simp only [sub_re, one_re]
    linarith [le_abs_self z.re]
  have hw : (1 - z) ∈ slitPlane := Or.inl hre
  rw [symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hw one_mem_slitPlane)]
  have h := Carlson.regCarlsonR_pair_one_sub_eq_regularizedGaussHGFun a b c hz
  unfold Carlson.carlsonR
  have e1 : (![b, c - b] : Fin 2 → ℂ) = Carlson.TwoVariable.pair b (c - b) := rfl
  have e2 : (![1 - z, 1] : Fin 2 → ℂ) = Carlson.TwoVariable.pair (1 - z) 1 := rfl
  rw [e1, e2, Carlson.TwoVariable.regCarlsonR_pair_swap _ _ _ one_mem_slitPlane hw, h,
    ← ordinaryHypergeometric_div_Gamma_eq hc]
  have hsum : ∑ i, Carlson.TwoVariable.pair b (c - b) i = c := by
    simp only [Fin.sum_univ_two, Carlson.TwoVariable.pair_zero, Carlson.TwoVariable.pair_one]
    ring
  rw [hsum, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hc)]

/-- DLMF 19.25.43: `R_{-a}(b₁, b₂; z₁, z₂) = z₂^{-a} ₂F₁(a, b₁; b₁ + b₂; 1 - z₁/z₂)`, for
`z₁, z₂ ∈ ℂ \ (-∞, 0]` with `|1 - z₁/z₂| < 1` and `arg z₁ - arg z₂ ∈ (-π, π)` (so that
`z₂^{-a}` and the homogeneity of `R` match the principal branches), `b₁ + b₂ ∉ {0, -1, …}`. -/
@[dlmf 19.25.E43]
theorem symmetricEllipticR_two_eq_ordinaryHypergeometric (a b₁ b₂ : ℂ) (hb : ∀ n : ℕ, b₁ + b₂ ≠ -n)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ slitPlane) (hz₂ : z₂ ∈ slitPlane) (hz : ‖1 - z₁ / z₂‖ < 1)
    (harg : arg z₁ - arg z₂ ∈ Ioo (-π) π) :
    symmetricEllipticR a ![b₁, b₂] ![z₁, z₂] = z₂ ^ (-a) * ordinaryHypergeometric a b₁ (b₁ + b₂)
        (1 - z₁ / z₂) := by
  have h₂ : z₂ ≠ 0 := slitPlane_ne_zero hz₂
  have h₁ : z₁ ≠ 0 := slitPlane_ne_zero hz₁
  have hdivarg : arg (z₁ / z₂) = arg z₁ - arg z₂ := by
    rw [div_eq_mul_inv, arg_mul h₁ (inv_ne_zero h₂)]
    · rw [arg_inv, ite_eq_right (mem_slitPlane_iff_arg.mp hz₂).1]
      ring
    · rw [arg_inv, ite_eq_right (mem_slitPlane_iff_arg.mp hz₂).1]
      change -π < arg z₁ + -arg z₂ ∧ arg z₁ + -arg z₂ ≤ π
      simpa only [sub_eq_add_neg] using And.intro harg.1 harg.2.le
  have hdiv : z₁ / z₂ ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    have hr := (abs_re_le_norm (1 - z₁ / z₂)).trans_lt hz
    simp only [sub_re, one_re] at hr
    linarith [le_abs_self (1 - (z₁ / z₂).re)]
  rw [ordinaryHypergeometric_eq_symmetricEllipticR a b₁ (b₁ + b₂) hb hz]
  simp only [show b₁ + b₂ - b₁ = b₂ by ring, sub_sub_cancel]
  have hnodes : (![z₁, z₂] : Fin 2 → ℂ) = fun i => z₂ * ![z₁ / z₂, 1] i := by
    funext i
    fin_cases i
    · exact (mul_div_cancel₀ z₁ h₂).symm
    · simp
  rw [hnodes, symmetricEllipticR_mul a _ (vec2_mem_carlsonRSlitDomain hdiv one_mem_slitPlane) hz₂]
  intro i
  fin_cases i
  · change arg z₂ + arg (z₁ / z₂) ∈ Ioo (-π) π
    rw [hdivarg, show arg z₂ + (arg z₁ - arg z₂) = arg z₁ by ring]
    exact ⟨neg_pi_lt_arg z₁,
      lt_of_le_of_ne (arg_le_pi z₁) (mem_slitPlane_iff_arg.mp hz₁).1⟩
  · change arg z₂ + arg 1 ∈ Ioo (-π) π
    rw [arg_one, add_zero]
    exact ⟨neg_pi_lt_arg z₂,
      lt_of_le_of_ne (arg_le_pi z₂) (mem_slitPlane_iff_arg.mp hz₂).1⟩

/-! ### Lemniscate constants -/

/-- DLMF 19.21.1 at `z = 1`: `R_F(0, 1, 2) · (1/3) R_D(0, 2, 1) = π/4`. -/
theorem symmetricEllipticRF_mul_symmetricEllipticRD_lemniscate :
    symmetricEllipticRF 0 1 2 * ((1 / 3) * symmetricEllipticRD 0 2 1) = π / 4 := by
  have hL := DLMF.Elliptic.legendre_relation (m := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hL
  set k : ℂ := ((√(1 / 2 : ℝ) : ℝ) : ℂ) with hk
  have hk2 : k ^ 2 = ((1 / 2 : ℝ) : ℂ) := ofReal_sqrt_sq_of_nonneg (by norm_num)
  have hK := completeEllipticK_eq_ofReal (k := k) (m := 1 / 2) hk2 (by norm_num)
  have hE := completeEllipticE_eq_ofReal (k := k) (m := 1 / 2) hk2 (by norm_num)
  have hk2' : k ^ 2 = 1 / 2 := by rw [hk2]; push_cast; ring
  have h12 : (1 / 2 : ℂ) ∈ slitPlane := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (by norm_num)
  have hmem : 1 - k ^ 2 ∈ slitPlane := by
    rw [hk2', show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact h12
  obtain ⟨-, -, -, -, h5⟩ := completeEllipticE_eq_symmetricElliptic hmem
  have hKF := completeEllipticK_eq_symmetricEllipticRF hmem
  rw [hk2', show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h5 hKF
  have hl : (0 : ℝ) < 2 := by norm_num
  have hA := symmetricEllipticRF_scale hl 0 (1 / 2) 1
  have hB := symmetricEllipticRD_scale hl 0 1 (1 / 2) (not_isNegReal_of_mem_slitPlane h12)
  simp only [mul_zero, mul_one, ofReal_ofNat] at hA hB
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at hA hB
  rw [hA, hB, ← hKF]
  have hL2 := ofReal_cpow_half_sq (l := 2)
  have hL0 := ofReal_cpow_half_ne_zero hl
  simp only [ofReal_ofNat] at hL2 hL0
  have hLc : ((completeEllipticE k * EllipticIntegrals.completeEllipticK k + completeEllipticE k *
      EllipticIntegrals.completeEllipticK k -
      EllipticIntegrals.completeEllipticK k *
          EllipticIntegrals.completeEllipticK k : ℂ)) = π / 2 := by
    rw [hK, hE]; exact_mod_cast hL
  generalize (2 : ℂ) ^ (1 / 2 : ℂ) = L at hL2 hL0 ⊢
  have hL4 : L ^ 4 = 4 := by rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, hL2]; norm_num
  rw [show L⁻¹ * EllipticIntegrals.completeEllipticK k *
      (1 / 3 * ((L ^ 3)⁻¹ * symmetricEllipticRD 0 1 (1 / 2)))
      =
      EllipticIntegrals.completeEllipticK k * symmetricEllipticRD 0 1 (1 / 2) * (L ^ 4)⁻¹ / 3 by
          field_simp, hL4]
  linear_combination (-EllipticIntegrals.completeEllipticK k) * h5 + (1 / 2 : ℂ) * hLc

/-- `R_F(0, 1, 2) = Γ(1/4)²/(4 √(2π))` (DLMF 19.20.2). -/
theorem symmetricEllipticRF_zero_one_two :
    symmetricEllipticRF 0 1 2 = ((Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt (2 * π)) : ℝ) : ℂ) := by
  set k : ℂ := ((√(1 / 2 : ℝ) : ℝ) : ℂ) with hk
  have hk2 : k ^ 2 = ((1 / 2 : ℝ) : ℂ) := ofReal_sqrt_sq_of_nonneg (by norm_num)
  have hK := completeEllipticK_eq_ofReal (k := k) (m := 1 / 2) hk2 (by norm_num)
  have hk2' : k ^ 2 = 1 / 2 := by rw [hk2]; push_cast; ring
  have h12 : (1 / 2 : ℂ) ∈ slitPlane := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (by norm_num)
  have hmem : 1 - k ^ 2 ∈ slitPlane := by
    rw [hk2', show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact h12
  have hKF := completeEllipticK_eq_symmetricEllipticRF hmem
  rw [hk2', show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hKF
  have hl : (0 : ℝ) < 2 := by norm_num
  have hA := symmetricEllipticRF_scale hl 0 (1 / 2) 1
  simp only [mul_zero, mul_one, ofReal_ofNat] at hA
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at hA
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [ofReal_sqrt_eq_cpow_half (by norm_num)]; push_cast; ring_nf
  rw [hA, ← hKF, hK, DLMF.Elliptic.Real.completeEllipticKOfParameter_one_half, h2,
      Real.sqrt_mul (by norm_num)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  push_cast
  field_simp

/-- `∫₀¹ t² dt/√(1 - t⁴) = ∫₀^{π/2} sin² θ dθ/√(1 + sin² θ)` (`t = sin θ`). -/
private lemma integral_sq_div_sqrt_eq_integral_sin :
    ∫ t in (0 : ℝ)..1, t ^ 2 / Real.sqrt (1 - t ^ 4) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 2 / Real.sqrt (1 + Real.sin θ ^ 2) := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := Real.sin)
    (f' := Real.cos) (measurableSet_Ioo (a := (0 : ℝ)) (b := π / 2))
    (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    (Real.injOn_sin.mono fun θ (hθ : θ ∈ Ioo 0 (π / 2)) =>
      (⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩ : θ ∈ Icc (-(π / 2)) (π / 2)))
    (fun t => t ^ 2 / Real.sqrt (1 - t ^ 4))
  have himg := DLMF.Elliptic.sin_image_Ioo_arcsin (x := 1) zero_le_one le_rfl
  rw [Real.arcsin_one] at himg
  rw [himg] at hcv
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, hcv,
    intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  simp only [smul_eq_mul]
  have e : 1 - Real.sin θ ^ 4 = Real.cos θ ^ 2 * (1 + Real.sin θ ^ 2) := by
    have := Real.sin_sq_add_cos_sq θ
    have : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    rw [this]; ring
  rw [abs_of_pos hc, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  have : 0 < Real.sqrt (1 + Real.sin θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- `∫₀¹ t² dt/√(1 - t⁴) = (1/3) R_D(0, 2, 1)` (DLMF 19.20.22). -/
theorem integral_sq_div_sqrt_one_sub_pow_four :
    ((∫ t in (0 : ℝ)..1, t ^ 2 / Real.sqrt (1 - t ^ 4) : ℝ) : ℂ) =
      (1 / 3) * symmetricEllipticRD 0 2 1 := by
  have hp : (0 : ℝ) < π / 2 := by positivity
  have hD := symmetricEllipticRD_csc_sq_eq_integral hp le_rfl I
  rw [csc_sq_pi_div_two, sub_self, I_sq, show (1 : ℂ) - -1 = 2 by norm_num] at hD
  rw [hD, integral_sq_div_sqrt_eq_integral_sin, ← intervalIntegral.integral_ofReal]
  rw [← mul_assoc, show (1 / 3 : ℂ) * 3 = 1 by norm_num, one_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [ofReal_div, ofReal_sqrt_eq_cpow_half (by positivity), cpow_neg]
  push_cast
  ring_nf

end DLMF.EllipticIntegrals
