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
import DLMF.EllipticIntegrals.SymmetricBounds
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Weierstrass.InverseIntegral
import DLMF.Weierstrass.Basic.LatticesAndSigma
import DLMF.EllipticIntegrals.SymmetricNodeDerivatives
import Carlson.Elliptic.RF
import Carlson.R.SlitDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import DLMF.EllipticIntegrals.SymmetricWeierstrassSigma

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

namespace WeierstrassInverse

/-- The square-root determination `2 √(t + q - e₁) √(t + q - e₂) √(t + q - e₃)` along the ray
`q + t`, `t ≥ 0`. -/
def raySqrt (H : DLMF.Weierstrass.HalfPeriods) (q : ℂ) (t : ℝ) : ℂ :=
  2 * carlsonRootProduct (q - H.e 1) (q - H.e 2) (q - H.e 3) t

/-- Shifting the base point along the ray shifts the parameter. -/
theorem raySqrt_add (H : DLMF.Weierstrass.HalfPeriods) (q : ℂ) (a t : ℝ) :
    raySqrt H (q + a) t = raySqrt H q (t + a) := by
  simp only [raySqrt, carlsonRootProduct]
  push_cast
  ring_nf

/-- Slit-plane nodes stay in the slit plane along the ray. -/
theorem ofReal_add_mem_slitPlane {x : ℂ} (hx : x ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + x ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hx ⊢
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
  rcases hx with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

/-- The ray square root is continuous on `[0, ∞)`. -/
theorem continuousOn_raySqrt (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) :
    ContinuousOn (raySqrt H q) (Ici 0) := by
  have hc : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
      ContinuousOn (fun t : ℝ => ((t : ℂ) + (q - H.e j)) ^ (1 / 2 : ℂ)) (Ici 0) :=
    fun j hj => (continuous_ofReal.add continuous_const).continuousOn.cpow_const
      fun t ht => ofReal_add_mem_slitPlane (hq j hj) ht
  exact continuousOn_const.mul (((hc 1 (by simp)).mul (hc 2 (by simp))).mul (hc 3 (by simp)))

/-- The ray square root does not vanish on `[0, ∞)`. -/
theorem raySqrt_ne_zero (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    raySqrt H q t ≠ 0 := by
  have h : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ((t : ℂ) + (q - H.e j)) ^ (1 / 2 : ℂ) ≠ 0 :=
    fun j hj => cpow_ne_zero_iff.mpr
      (Or.inl (slitPlane_ne_zero (ofReal_add_mem_slitPlane (hq j hj) ht)))
  simp only [raySqrt, carlsonRootProduct]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (h 1 (by simp)) (h 2 (by simp)))
    (h 3 (by simp)))

/-- The ray square root squares to the Weierstrass cubic. -/
theorem raySqrt_sq (H : DLMF.Weierstrass.HalfPeriods) (q : ℂ) (t : ℝ) :
    raySqrt H q t ^ 2 = 4 * (q + t) ^ 3 - H.g₂ * (q + t) - H.g₃ := by
  have h (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    rw [one_div]; exact cpow_ofNat_inv_pow x 2
  rw [H.cubic_eq_mul]
  simp only [raySqrt, carlsonRootProduct, mul_pow, h]
  ring

/-- DLMF 23.6.36 along the ray `q + t`: the limit of `∫₀^T dt/s(t)` exists and is a preimage of
`q` under `℘`. -/
theorem exists_tendsto_weierstrassP_eq (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) :
    ∃ w : ℂ, Tendsto (fun T => ∫ t in (0 : ℝ)..T, (raySqrt H q t)⁻¹) atTop (𝓝 w) ∧
      H.weierstrassP w = q := by
  have hγ : ContDiff ℝ 1 (fun t : ℝ => q + (t : ℂ)) :=
    contDiff_const.add ofRealCLM.contDiff
  have hd (t : ℝ) : deriv (fun t : ℝ => q + (t : ℂ)) t = 1 := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_add q).deriv
  obtain ⟨w, hw, hP⟩ := DLMF.Weierstrass.weierstrassP_inverse_integral H
    (fun t : ℝ => q + (t : ℂ)) (raySqrt H q) hγ
    (fun t ht j hj h => slitPlane_ne_zero (ofReal_add_mem_slitPlane (hq j hj) ht)
      (by rw [← h]; ring))
    (by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖q‖) tendsto_id)
      have := norm_sub_norm_le (t : ℂ) (-q)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_real, Real.norm_eq_abs] at this
      simp only [id]; linarith [le_abs_self t])
    (continuousOn_raySqrt H hq) (fun t _ => raySqrt_sq H q t)
  refine ⟨w, ?_, by simpa using hP⟩
  simpa only [hd, one_div] using hw

/-- The inverse of the ray square root is interval integrable on `[0, b]`, `b ≥ 0`. -/
theorem intervalIntegrable_raySqrt_inv (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => (raySqrt H q t)⁻¹) volume 0 b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hb]
  exact ((continuousOn_raySqrt H hq).mono Icc_subset_Ici_self).inv₀
    fun t ht => raySqrt_ne_zero H hq ht.1

/-- The limit of `∫₀^T dt/s(t)` along the ray is `R_F(q - e₁, q - e₂, q - e₃)`. -/
theorem tendsto_integral_raySqrt_inv (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, (raySqrt H q t)⁻¹) atTop
      (𝓝 (symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3))) := by
  have he : (fun t => (raySqrt H q t)⁻¹) =
      fun t => (1 / 2 : ℂ) * (carlsonRootProduct (q - H.e 1) (q - H.e 2) (q - H.e 3) t)⁻¹ := by
    funext t; simp only [raySqrt, mul_inv, one_div]
  have hi := (integrableOn_symmetricEllipticRF_integrand (Or.inl (hq 1 (by simp)))
    (hq 2 (by simp)) (hq 3 (by simp))).const_mul (1 / 2 : ℂ)
  rw [he, symmetricEllipticRF_def, ← integral_const_mul]
  exact intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- `‖℘‖ → ∞` at a lattice point. -/
theorem tendsto_norm_weierstrassP_nhdsNE (H : DLMF.Weierstrass.HalfPeriods) {l : ℂ}
    (hl : l ∈ H.lattice) :
    Tendsto (fun u => ‖H.weierstrassP u‖) (𝓝[≠] l) atTop := by
  rw [tendsto_norm_atTop_iff_cobounded]
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [H.periodPair.order_weierstrassP _ hl]
  exact WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)

/-- Along the ray the lift moves continuously: for `a ≥ 0` the point `w - ∫₀^a dt/s(t)` is a
preimage of `q + a`, where `w` is the limit of the full ray integral. -/
theorem weierstrassP_sub_integral (H : DLMF.Weierstrass.HalfPeriods) {q w : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane)
    (hw : Tendsto (fun T => ∫ t in (0 : ℝ)..T, (raySqrt H q t)⁻¹) atTop (𝓝 w)) {a : ℝ}
    (ha : 0 ≤ a) :
    H.weierstrassP (w - ∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹) = q + a := by
  have hqa : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q + a - H.e j ∈ slitPlane := fun j hj => by
    rw [show q + a - H.e j = (a : ℂ) + (q - H.e j) by ring]
    exact ofReal_add_mem_slitPlane (hq j hj) ha
  obtain ⟨w', hw', hP⟩ := exists_tendsto_weierstrassP_eq H hqa
  suffices w' = w - ∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹ by rw [← this, hP]
  refine tendsto_nhds_unique hw' ?_
  have hlim := (hw.comp (tendsto_atTop_add_const_right _ a tendsto_id)).sub_const
    (∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, id, raySqrt_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => (raySqrt H q t)⁻¹), zero_add,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_raySqrt_inv H hq (by linarith))
      (intervalIntegrable_raySqrt_inv H hq ha)]

/-- The ray integral `R_F(q - e₁, q - e₂, q - e₃)` is not a lattice point and is a preimage of
`q` under `℘`. -/
theorem weierstrassP_symmetricEllipticRF_ray (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) :
    symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3) ∉ H.lattice ∧
      H.weierstrassP (symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3)) = q := by
  set w := symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3)
  have hw := tendsto_integral_raySqrt_inv H hq
  set F : ℝ → ℂ := fun a => ∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹
  have hP (a : ℝ) (ha : 0 ≤ a) : H.weierstrassP (w - F a) = q + a :=
    weierstrassP_sub_integral H hq hw ha
  refine ⟨fun hl => ?_, by simpa [F] using hP 0 le_rfl⟩
  -- `F a → 0` as `a → 0⁺`
  have hF : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_raySqrt_inv H hq zero_le_one) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hc
    have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT one_pos)
    simpa [F] using h0.tendsto
  have hcont : Continuous (fun a : ℝ => q + (a : ℂ)) := continuous_const.add continuous_ofReal
  -- eventually `q + a` is not the junk value `℘(0)` taken at lattice points
  have hne : ∀ᶠ a : ℝ in 𝓝[>] 0, q + a ≠ H.weierstrassP 0 := by
    by_cases hc : q = H.weierstrassP 0
    · filter_upwards [self_mem_nhdsWithin] with a ha
      rw [hc]; intro h
      exact (ne_of_gt (show (0 : ℝ) < a from ha)) (by exact_mod_cast (add_eq_left.mp h))
    · have ht : Tendsto (fun a : ℝ => q + a) (𝓝[>] 0) (𝓝 q) := by
        have := (hcont.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact ht.eventually_ne hc
  have hW : Tendsto (fun a => w - F a) (𝓝[>] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hF.const_sub w), ?_⟩
    filter_upwards [hne, self_mem_nhdsWithin] with a ha ha0 heq
    apply ha
    rw [← hP a (le_of_lt ha0), heq]
    simpa using H.periodPair.weierstrassP_add_coe 0 ⟨w, hl⟩
  have hinf := (tendsto_norm_weierstrassP_nhdsNE H hl).comp hW
  have hbdd : Tendsto (fun a : ℝ => ‖q + a‖) (𝓝[>] 0) (𝓝 ‖q‖) := by
    have := (hcont.norm.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine not_tendsto_atTop_of_tendsto_nhds hbdd (hinf.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp only [Function.comp_apply, hP a (le_of_lt ha)]

/-- The principal square root squares back: `(x^{1/2})² = x`. -/
theorem cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [one_div]; exact cpow_ofNat_inv_pow x 2

/-- `‖x^{1/2}‖² = ‖x‖`. -/
theorem norm_cpow_half_sq (x : ℂ) : ‖x ^ (1 / 2 : ℂ)‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, cpow_half_sq]

/-- The principal square root has nonnegative real part. -/
theorem re_cpow_half_nonneg (x : ℂ) : 0 ≤ (x ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [cpow_def_of_ne_zero hx, exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg x
    simp only [mul_im, log_re, log_im, one_div, inv_re, inv_im]
    norm_num
    nlinarith
  · have := arg_le_pi x
    simp only [mul_im, log_re, log_im, one_div, inv_re, inv_im]
    norm_num
    nlinarith

/-- `2 (Re x^{1/2})² = ‖x‖ + Re x`. -/
theorem two_mul_re_cpow_half_sq (x : ℂ) :
    2 * (x ^ (1 / 2 : ℂ)).re ^ 2 = ‖x‖ + x.re := by
  set B := x ^ (1 / 2 : ℂ)
  have h1 := norm_cpow_half_sq x
  have h2 : (B ^ 2).re = x.re := by rw [cpow_half_sq]
  rw [← h1, Complex.sq_norm, normSq_apply, ← h2]
  simp only [sq, mul_re]
  ring

/-- For `Re x ≥ 0`, `‖x^{1/2}‖ ≤ 2 Re x^{1/2}`. -/
theorem norm_le_two_mul_re_cpow_half {x : ℂ} (hx : 0 ≤ x.re) :
    ‖x ^ (1 / 2 : ℂ)‖ ≤ 2 * (x ^ (1 / 2 : ℂ)).re := by
  have h := two_mul_re_cpow_half_sq x
  have h1 := norm_cpow_half_sq x
  have h0 := re_cpow_half_nonneg x
  nlinarith [norm_nonneg (x ^ (1 / 2 : ℂ))]

/-- For `Re u ≥ 0`, `‖(u - c)^{1/2} - u^{1/2}‖ ‖u^{1/2}‖ ≤ 2‖c‖`. -/
theorem norm_cpow_half_sub_mul_le {u : ℂ} (hu : 0 ≤ u.re) (c : ℂ) :
    ‖(u - c) ^ (1 / 2 : ℂ) - u ^ (1 / 2 : ℂ)‖ * ‖u ^ (1 / 2 : ℂ)‖ ≤ 2 * ‖c‖ := by
  set A := (u - c) ^ (1 / 2 : ℂ)
  set B := u ^ (1 / 2 : ℂ)
  have hAB : (A - B) * (A + B) = -c := by
    have h1 : A ^ 2 = u - c := cpow_half_sq _
    have h2 : B ^ 2 = u := cpow_half_sq _
    linear_combination h1 - h2
  have hre : ‖B‖ ≤ 2 * ‖A + B‖ := by
    have := norm_le_two_mul_re_cpow_half hu
    have hA := re_cpow_half_nonneg (u - c)
    have := re_le_norm (A + B)
    simp only [add_re] at this
    linarith
  have hn : ‖A - B‖ * ‖A + B‖ = ‖c‖ := by rw [← norm_mul, hAB, norm_neg]
  nlinarith [norm_nonneg (A - B)]

/-- For `2‖c‖ ≤ ‖u‖`, the roots `(u - c)^{1/2}` and `u^{1/2}` agree in norm up to a factor `2`. -/
theorem norm_cpow_half_sub_bounds {u c : ℂ} (h : 2 * ‖c‖ ≤ ‖u‖) :
    ‖u ^ (1 / 2 : ℂ)‖ ≤ 2 * ‖(u - c) ^ (1 / 2 : ℂ)‖ ∧
      ‖(u - c) ^ (1 / 2 : ℂ)‖ ≤ 2 * ‖u ^ (1 / 2 : ℂ)‖ := by
  have hA := norm_cpow_half_sq (u - c)
  have hB := norm_cpow_half_sq u
  have h1 := norm_sub_norm_le u c
  have h2 := norm_sub_le u c
  have hA0 := norm_nonneg ((u - c) ^ (1 / 2 : ℂ))
  have hB0 := norm_nonneg (u ^ (1 / 2 : ℂ))
  constructor
  · nlinarith
  · nlinarith

/-- The `R_F` integrand at the shifted nodes differs from `u^{-3/2}` by `O(‖u‖^{-5/2})`:
`‖(A₁A₂A₃)⁻¹ - B⁻³‖ ‖B‖⁵ ≤ 64M`, `Aⱼ = (u - eⱼ)^{1/2}`, `B = u^{1/2}`, `M = ∑ ‖eⱼ‖`. -/
theorem norm_inv_prod_sub_mul_le {u e₁ e₂ e₃ : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0)
    (h : 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) ≤ ‖u‖) :
    ‖((u - e₁) ^ (1 / 2 : ℂ) * (u - e₂) ^ (1 / 2 : ℂ) * (u - e₃) ^ (1 / 2 : ℂ))⁻¹ -
        (u ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ))⁻¹‖ * ‖u ^ (1 / 2 : ℂ)‖ ^ 5 ≤
      64 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) := by
  set B := u ^ (1 / 2 : ℂ)
  set A₁ := (u - e₁) ^ (1 / 2 : ℂ)
  set A₂ := (u - e₂) ^ (1 / 2 : ℂ)
  set A₃ := (u - e₃) ^ (1 / 2 : ℂ)
  have hb : 0 < ‖B‖ := by
    have := norm_cpow_half_sq u
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    nlinarith [norm_nonneg B]
  obtain ⟨l₁, u₁⟩ := norm_cpow_half_sub_bounds (c := e₁) (u := u)
    (by linarith [norm_nonneg e₂, norm_nonneg e₃])
  obtain ⟨l₂, u₂⟩ := norm_cpow_half_sub_bounds (c := e₂) (u := u)
    (by linarith [norm_nonneg e₁, norm_nonneg e₃])
  obtain ⟨l₃, -⟩ := norm_cpow_half_sub_bounds (c := e₃) (u := u)
    (by linarith [norm_nonneg e₂, norm_nonneg e₁])
  have d₁ := norm_cpow_half_sub_mul_le hu e₁
  have d₂ := norm_cpow_half_sub_mul_le hu e₂
  have d₃ := norm_cpow_half_sub_mul_le hu e₃
  have hX : 0 < ‖A₁ * A₂ * A₃‖ := by
    rw [norm_mul, norm_mul]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hX' : ‖B‖ ^ 3 / 8 ≤ ‖A₁ * A₂ * A₃‖ := by
    rw [norm_mul, norm_mul]
    have := mul_le_mul (mul_le_mul l₁ l₂ hb.le (by positivity)) l₃ hb.le (by positivity)
    nlinarith
  have hY : ‖B * B * B‖ = ‖B‖ ^ 3 := by rw [norm_mul, norm_mul]; ring
  have hnum : ‖B * B * B - A₁ * A₂ * A₃‖ ≤ 8 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) * ‖B‖ := by
    have he : B * B * B - A₁ * A₂ * A₃ =
        -((A₁ - B) * (B * B) + A₁ * (A₂ - B) * B + A₁ * A₂ * (A₃ - B)) := by ring
    rw [he, norm_neg]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul]
    have t1 : ‖A₁ - B‖ * (‖B‖ * ‖B‖) ≤ 2 * ‖e₁‖ * ‖B‖ := by nlinarith
    have t2 : ‖A₁‖ * ‖A₂ - B‖ * ‖B‖ ≤ 4 * ‖e₂‖ * ‖B‖ := by
      have := mul_le_mul_of_nonneg_right u₁ (mul_nonneg (norm_nonneg (A₂ - B)) hb.le)
      nlinarith
    have t3 : ‖A₁‖ * ‖A₂‖ * ‖A₃ - B‖ ≤ 8 * ‖e₃‖ * ‖B‖ := by
      have := mul_le_mul u₁ u₂ (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (A₃ - B))
      nlinarith
    nlinarith [mul_nonneg (norm_nonneg e₁) hb.le, mul_nonneg (norm_nonneg e₂) hb.le]
  have hne1 : A₁ * A₂ * A₃ ≠ 0 := norm_pos_iff.mp hX
  have hne2 : B * B * B ≠ 0 := by
    have : 0 < ‖B * B * B‖ := by rw [hY]; positivity
    exact norm_pos_iff.mp this
  rw [inv_sub_inv hne1 hne2, norm_div, norm_mul, hY, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hnum (pow_nonneg hb.le 5)
  have h8 : 0 ≤ 64 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX' (mul_nonneg h8 (pow_nonneg hb.le 3))]

/-- The `R_D` integrand at the shifted nodes is `O(‖u‖^{-5/2})`. -/
theorem norm_inv_prod_mul_le {u e₁ e₂ e₃ : ℂ} (hu0 : u ≠ 0)
    (h : 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) ≤ ‖u‖) :
    ‖((u - e₁) ^ (1 / 2 : ℂ) * (u - e₂) ^ (1 / 2 : ℂ) * (u - e₃) ^ (1 / 2 : ℂ) * (u - e₃))⁻¹‖ *
      ‖u ^ (1 / 2 : ℂ)‖ ^ 5 ≤ 16 := by
  set B := u ^ (1 / 2 : ℂ)
  have hB2 := norm_cpow_half_sq u
  have hb : 0 < ‖B‖ := by
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    nlinarith [norm_nonneg B]
  obtain ⟨l₁, -⟩ := norm_cpow_half_sub_bounds (c := e₁) (u := u)
    (by linarith [norm_nonneg e₂, norm_nonneg e₃])
  obtain ⟨l₂, -⟩ := norm_cpow_half_sub_bounds (c := e₂) (u := u)
    (by linarith [norm_nonneg e₁, norm_nonneg e₃])
  obtain ⟨l₃, -⟩ := norm_cpow_half_sub_bounds (c := e₃) (u := u)
    (by linarith [norm_nonneg e₂, norm_nonneg e₁])
  have h3 : ‖B‖ ^ 2 / 2 ≤ ‖u - e₃‖ := by
    have := norm_sub_norm_le u e₃
    nlinarith [norm_nonneg e₁, norm_nonneg e₂]
  have hX : ‖B‖ ^ 5 / 16 ≤ ‖(u - e₁) ^ (1 / 2 : ℂ) * (u - e₂) ^ (1 / 2 : ℂ) *
      (u - e₃) ^ (1 / 2 : ℂ) * (u - e₃)‖ := by
    simp only [norm_mul]
    have := mul_le_mul (mul_le_mul (mul_le_mul l₁ l₂ hb.le (by positivity)) l₃ hb.le
      (by positivity)) h3 (by positivity) (by positivity)
    nlinarith
  rw [norm_inv, inv_mul_le_iff₀ (lt_of_lt_of_le (by positivity) hX)]
  linarith

/-- `∫₀^∞ (t + R)^{-5/2} dt = (2/3) R^{-3/2}`. -/
theorem integral_Ioi_add_rpow {R : ℝ} (hR : 0 < R) :
    ∫ t in Ioi (0 : ℝ), (t + R) ^ (-5 / 2 : ℝ) = 2 / 3 * R ^ (-3 / 2 : ℝ) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -(2 / 3) * (t + R) ^ (-3 / 2 : ℝ))
      ((x + R) ^ (-5 / 2 : ℝ)) x := by
    intro x hx
    have hx' : 0 < x + R := by linarith [mem_Ioi.mp hx]
    convert (((hasDerivAt_id x).add_const R).rpow_const (p := (-3 / 2 : ℝ))
      (Or.inl hx'.ne')).const_mul (-(2 / 3 : ℝ)) using 1
    simp only [id]
    norm_num
    ring
  have ht : Tendsto (fun t : ℝ => -(2 / 3) * (t + R) ^ (-3 / 2 : ℝ)) atTop (𝓝 (-(2 / 3) * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_right _ R tendsto_id)).const_mul _ |>.congr fun t => by
        simp [Function.comp, show (-3 / 2 : ℝ) = -(3 / 2) by norm_num]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto ?_ hd
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)) ht]
  · simp
  · exact ((continuous_id.add (continuous_const (y := R))).continuousAt.rpow_const
      (Or.inl (by simp; exact hR.ne'))).const_mul _ |>.continuousWithinAt

/-- An integrand bounded by `K (t + R)^{-5/2}` has integral at most `(2/3) K R^{-3/2}`. -/
theorem norm_integral_le_of_le_rpow {g : ℝ → ℂ} {K R : ℝ} (hR : 0 < R)
    (hb : ∀ t, 0 < t → ‖g t‖ ≤ K * (t + R) ^ (-5 / 2 : ℝ)) :
    ‖∫ t in Ioi (0 : ℝ), g t‖ ≤ K * (2 / 3 * R ^ (-3 / 2 : ℝ)) := by
  rw [← integral_Ioi_add_rpow hR, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)).const_mul K) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hb t ht)

/-- `‖u^{1/2}‖^{-5} ≤ s^{-5/2}` when `0 < s ≤ Re u`. -/
theorem inv_norm_pow_five_le {u : ℂ} {s : ℝ} (hs : 0 < s) (h : s ≤ u.re) :
    (‖u ^ (1 / 2 : ℂ)‖ ^ 5)⁻¹ ≤ s ^ (-5 / 2 : ℝ) := by
  have h2 := norm_cpow_half_sq u
  have hu : s ≤ ‖u ^ (1 / 2 : ℂ)‖ ^ 2 := h2 ▸ h.trans (re_le_norm u)
  have h5 : ‖u ^ (1 / 2 : ℂ)‖ ^ 5 = (‖u ^ (1 / 2 : ℂ)‖ ^ 2) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [h5, show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, Real.rpow_neg hs.le]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hs.le hu (by norm_num))


/-- Real part of a shifted node is bounded below. -/
theorem re_sub_ge (v e : ℂ) : v.re - ‖e‖ ≤ (v - e).re := by
  have := re_le_norm e
  simp only [sub_re]; linarith

/-- The node `t + (v - e)` is `(t + v) - e`. -/
theorem ofReal_add_sub (t : ℝ) (v e : ℂ) : (t : ℂ) + (v - e) = ((t : ℂ) + v) - e := by ring

/-- Hypotheses of the pointwise bounds at `u = t + v`. -/
theorem shifted_node_props {v : ℂ} {M t : ℝ} (hR : 0 < v.re) (hM : 2 * M ≤ v.re) (ht : 0 < t) :
    0 ≤ ((t : ℂ) + v).re ∧ (t : ℂ) + v ≠ 0 ∧ 2 * M ≤ ‖(t : ℂ) + v‖ ∧
      t + v.re ≤ ((t : ℂ) + v).re := by
  have hre : ((t : ℂ) + v).re = t + v.re := by simp
  refine ⟨by rw [hre]; linarith, fun h => by simp [h] at hre; linarith, ?_, hre.ge⟩
  exact hM.trans ((by linarith : v.re ≤ ((t : ℂ) + v).re).trans (re_le_norm _))

/-- `R_F(v - e₁, v - e₂, v - e₃) = R_F(v, v, v) + O((Re v)^{-3/2})`. -/
theorem norm_symmetricEllipticRF_sub_le {v e₁ e₂ e₃ : ℂ} (hR : 0 < v.re)
    (hM : 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) ≤ v.re) :
    ‖symmetricEllipticRF (v - e₁) (v - e₂) (v - e₃) - symmetricEllipticRF v v v‖ ≤
      1 / 2 * (64 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) * (2 / 3 * v.re ^ (-3 / 2 : ℝ))) := by
  have hs : ∀ e : ℂ, 2 * ‖e‖ ≤ v.re → v - e ∈ slitPlane := fun e he =>
    mem_slitPlane_iff.mpr (Or.inl (by linarith [re_sub_ge v e, norm_nonneg e]))
  have hv : v ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hR)
  have h₁ := hs e₁ (by linarith [norm_nonneg e₂, norm_nonneg e₃])
  have h₂ := hs e₂ (by linarith [norm_nonneg e₁, norm_nonneg e₃])
  have h₃ := hs e₃ (by linarith [norm_nonneg e₁, norm_nonneg e₂])
  have i₁ : IntegrableOn (fun t => (carlsonRootProduct (v - e₁) (v - e₂) (v - e₃) t)⁻¹)
      (Ioi 0) := integrableOn_symmetricEllipticRF_integrand (Or.inl h₁) h₂ h₃
  have i₂ : IntegrableOn (fun t => (carlsonRootProduct v v v t)⁻¹) (Ioi 0) :=
    integrableOn_symmetricEllipticRF_integrand (Or.inl hv) hv hv
  rw [symmetricEllipticRF_def, symmetricEllipticRF_def, ← mul_sub, ← integral_sub i₁ i₂,
    norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_le_rpow
    (K := 64 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖)) hR fun t ht => ?_)
    (norm_nonneg _)).trans_eq (by norm_num)
  obtain ⟨hu, hu0, huM, hure⟩ := shifted_node_props hR hM ht
  have hb := norm_inv_prod_sub_mul_le hu hu0 huM
  have hp := inv_norm_pow_five_le (by linarith) hure
  have hB : 0 < ‖((t : ℂ) + v) ^ (1 / 2 : ℂ)‖ ^ 5 := by
    have := norm_cpow_half_sq ((t : ℂ) + v)
    have : 0 < ‖(t : ℂ) + v‖ := norm_pos_iff.mpr hu0
    have : 0 < ‖((t : ℂ) + v) ^ (1 / 2 : ℂ)‖ := by
      nlinarith [norm_nonneg (((t : ℂ) + v) ^ (1 / 2 : ℂ))]
    positivity
  simp only [carlsonRootProduct, ofReal_add_sub]
  rw [← le_div_iff₀ hB] at hb
  refine hb.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- `R_D(v - e₁, v - e₂, v - e₃) = O((Re v)^{-3/2})`. -/
theorem norm_symmetricEllipticRD_le {v e₁ e₂ e₃ : ℂ} (hR : 0 < v.re)
    (hM : 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) ≤ v.re) :
    ‖symmetricEllipticRD (v - e₁) (v - e₂) (v - e₃)‖ ≤
      3 / 2 * (16 * (2 / 3 * v.re ^ (-3 / 2 : ℝ))) := by
  have h₃ : ¬ IsNegReal (v - e₃) := fun h => by
    have := re_sub_ge v e₃
    linarith [h.2, norm_nonneg e₁, norm_nonneg e₂, norm_nonneg e₃]
  rw [symmetricEllipticRD_eq_integral h₃, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_le_rpow (K := 16) hR fun t ht => ?_)
    (norm_nonneg _)).trans_eq (by norm_num)
  obtain ⟨-, hu0, huM, hure⟩ := shifted_node_props hR hM ht
  have hb := norm_inv_prod_mul_le (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) hu0 huM
  have hp := inv_norm_pow_five_le (by linarith) hure
  have hB : 0 < ‖((t : ℂ) + v) ^ (1 / 2 : ℂ)‖ ^ 5 := by
    have := norm_cpow_half_sq ((t : ℂ) + v)
    have : 0 < ‖(t : ℂ) + v‖ := norm_pos_iff.mpr hu0
    have : 0 < ‖((t : ℂ) + v) ^ (1 / 2 : ℂ)‖ := by
      nlinarith [norm_nonneg (((t : ℂ) + v) ^ (1 / 2 : ℂ))]
    positivity
  simp only [carlsonRootProduct, ofReal_add_sub]
  rw [← le_div_iff₀ hB] at hb
  refine hb.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- `‖A₁A₂/A₃ - B‖ ‖B‖ ≤ 8M` for the principal roots `Aⱼ = (u - eⱼ)^{1/2}`, `B = u^{1/2}`. -/
theorem norm_mul_div_sub_mul_le {u e₁ e₂ e₃ : ℂ} (hu : 0 ≤ u.re)
    (h : 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) ≤ ‖u‖) :
    ‖(u - e₁) ^ (1 / 2 : ℂ) * (u - e₂) ^ (1 / 2 : ℂ) * ((u - e₃) ^ (1 / 2 : ℂ))⁻¹ -
        u ^ (1 / 2 : ℂ)‖ * ‖u ^ (1 / 2 : ℂ)‖ ≤ 8 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) := by
  set B := u ^ (1 / 2 : ℂ)
  set A₁ := (u - e₁) ^ (1 / 2 : ℂ)
  set A₂ := (u - e₂) ^ (1 / 2 : ℂ)
  set A₃ := (u - e₃) ^ (1 / 2 : ℂ)
  obtain ⟨-, u₂⟩ := norm_cpow_half_sub_bounds (c := e₂) (u := u)
    (by linarith [norm_nonneg e₁, norm_nonneg e₃])
  obtain ⟨l₃, -⟩ := norm_cpow_half_sub_bounds (c := e₃) (u := u)
    (by linarith [norm_nonneg e₂, norm_nonneg e₁])
  have d₁ := norm_cpow_half_sub_mul_le hu e₁
  have d₂ := norm_cpow_half_sub_mul_le hu e₂
  have d₃ := norm_cpow_half_sub_mul_le hu e₃
  rcases (norm_nonneg B).eq_or_lt with hb | hb
  · rw [← hb, mul_zero]; positivity
  have hA₃ : 0 < ‖A₃‖ := by linarith
  have hne : A₃ ≠ 0 := norm_pos_iff.mp hA₃
  have he : A₁ * A₂ * A₃⁻¹ - B = ((A₁ - B) * A₂ + B * ((A₂ - B) - (A₃ - B))) / A₃ := by
    field_simp; ring
  rw [he, norm_div, div_mul_eq_mul_div, div_le_iff₀ hA₃]
  have hn : ‖(A₁ - B) * A₂ + B * ((A₂ - B) - (A₃ - B))‖ * ‖B‖ ≤
      (4 * ‖e₁‖ + 2 * ‖e₂‖ + 2 * ‖e₃‖) * ‖B‖ := by
    refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add_left
      (norm_mul_le _ _) _)) hb.le).trans ?_
    rw [norm_mul]
    have := norm_sub_le (A₂ - B) (A₃ - B)
    have h1 : ‖A₁ - B‖ * ‖A₂‖ * ‖B‖ ≤ 4 * ‖e₁‖ * ‖B‖ := by
      have := mul_le_mul_of_nonneg_left u₂ (mul_nonneg (norm_nonneg (A₁ - B)) hb.le)
      nlinarith
    have h2 : ‖B‖ * ‖A₂ - B - (A₃ - B)‖ * ‖B‖ ≤ (2 * ‖e₂‖ + 2 * ‖e₃‖) * ‖B‖ := by
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hb.le hb.le)
      nlinarith
    nlinarith
  nlinarith [mul_nonneg (norm_nonneg e₁) hb.le, mul_nonneg (norm_nonneg e₂) hb.le,
    mul_nonneg (norm_nonneg e₃) hb.le]

/-- Elementary facts on `B = v^{1/2}`, `V = R_F(v, v, v)` and `ε = (Re v)^{-1/2}` when
`|Im v| ≤ Re v`. -/
theorem sqrt_node_facts {v : ℂ} (hR : 0 < v.re) (him : |v.im| ≤ v.re) :
    symmetricEllipticRF v v v * v ^ (1 / 2 : ℂ) = 1 ∧
      ‖symmetricEllipticRF v v v‖ * ‖v ^ (1 / 2 : ℂ)‖ = 1 ∧
      1 ≤ ‖v ^ (1 / 2 : ℂ)‖ * v.re ^ (-1 / 2 : ℝ) ∧
      ‖v ^ (1 / 2 : ℂ)‖ ^ 2 * (v.re ^ (-1 / 2 : ℝ)) ^ 2 ≤ 2 ∧
      v.re ^ (-3 / 2 : ℝ) = (v.re ^ (-1 / 2 : ℝ)) ^ 3 := by
  have hv : v ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hR)
  have hB0 : v ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hv))
  have hV : symmetricEllipticRF v v v = (v ^ (1 / 2 : ℂ))⁻¹ := by
    rw [symmetricEllipticRF_eq_carlsonRF hv hv hv, Carlson.carlsonRF_self hv,
      show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]
  have hε2 : (v.re ^ (-1 / 2 : ℝ)) ^ 2 * v.re = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
    rw [Real.rpow_neg_one]; field_simp
  have hn := norm_cpow_half_sq v
  have h1 : v.re ≤ ‖v‖ := re_le_norm v
  have h2 : ‖v‖ ≤ 2 * v.re := by
    have := norm_le_abs_re_add_abs_im v
    rw [abs_of_pos hR] at this; linarith
  have hε0 : 0 ≤ v.re ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hR.le _
  refine ⟨by rw [hV, inv_mul_cancel₀ hB0], by rw [hV, norm_inv, inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hB0)], ?_, by nlinarith, ?_⟩
  · have : 1 ≤ (‖v ^ (1 / 2 : ℂ)‖ * v.re ^ (-1 / 2 : ℝ)) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (norm_nonneg (v ^ (1 / 2 : ℂ))) hε0]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num

/-- `1/W - B` is small when `W` is close to `V = 1/B`. -/
theorem norm_inv_sub_le {W V B : ℂ} (hVB : V * B = 1) (hn : ‖V‖ * ‖B‖ = 1)
    (hW : ‖V - W‖ * ‖B‖ ≤ 1 / 2) : ‖1 / W - B‖ ≤ 2 * (‖V - W‖ * ‖B‖ ^ 2) := by
  have hWB : 1 / 2 ≤ ‖W‖ * ‖B‖ := by
    have := norm_sub_norm_le V (V - W)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg B]
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWB; linarith
  have he : 1 / W - B = (V - W) * B / W := by
    field_simp; linear_combination -hVB
  rw [he, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hW0)]
  nlinarith [mul_nonneg (norm_nonneg (V - W)) (norm_nonneg B)]

/-- As `a → ∞`, `Z(W) + W(q + a) - 2R_G(q + a - e₁, q + a - e₂, q + a - e₃) → 0`, where
`W = R_F(q + a - e₁, q + a - e₂, q + a - e₃)`, for any `Z` with `Z(w) - 1/w → 0` at `0`. -/
theorem tendsto_add_mul_sub_symmetricEllipticRG {Z : ℂ → ℂ}
    (hZ : Tendsto (fun w => Z w - 1 / w) (𝓝 0) (𝓝 0)) (q e₁ e₂ e₃ : ℂ) :
    Tendsto (fun a : ℝ => Z (symmetricEllipticRF (q + a - e₁) (q + a - e₂) (q + a - e₃)) +
      symmetricEllipticRF (q + a - e₁) (q + a - e₂) (q + a - e₃) * (q + a) -
      2 * symmetricEllipticRG (q + a - e₁) (q + a - e₂) (q + a - e₃)) atTop (𝓝 0) := by
  set M := ‖e₁‖ + ‖e₂‖ + ‖e₃‖
  set W : ℝ → ℂ := fun a => symmetricEllipticRF (q + a - e₁) (q + a - e₂) (q + a - e₃)
  set V : ℝ → ℂ := fun a => symmetricEllipticRF (q + a) (q + a) (q + a)
  set B : ℝ → ℂ := fun a => (q + a) ^ (1 / 2 : ℂ)
  set D : ℝ → ℂ := fun a => symmetricEllipticRD (q + a - e₁) (q + a - e₂) (q + a - e₃)
  set P : ℝ → ℂ := fun a => (q + a - e₁) ^ (1 / 2 : ℂ) * (q + a - e₂) ^ (1 / 2 : ℂ) *
    ((q + a - e₃) ^ (1 / 2 : ℂ))⁻¹
  set ε : ℝ → ℝ := fun a => (q.re + a) ^ (-1 / 2 : ℝ)
  have hR : Tendsto (fun a : ℝ => q.re + a) atTop atTop := tendsto_atTop_add_const_left _ _
    tendsto_id
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hR
    simpa [ε, Function.comp_def, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num] using this
  have hev : ∀ᶠ a : ℝ in atTop, 0 < q.re + a ∧ 2 * M ≤ q.re + a ∧ |q.im| ≤ q.re + a :=
    (hR.eventually_gt_atTop 0).and ((hR.eventually_ge_atTop _).and (hR.eventually_ge_atTop _))
  have hre (a : ℝ) : (q + a).re = q.re + a := by simp
  have him (a : ℝ) : (q + a).im = q.im := by simp
  -- the basic bounds
  have hb : ∀ᶠ a : ℝ in atTop, ‖V a - W a‖ ≤ 64 / 3 * M * ε a ^ 3 ∧ ‖D a‖ ≤ 16 * ε a ^ 3 ∧
      V a * B a = 1 ∧ ‖V a‖ * ‖B a‖ = 1 ∧ 1 ≤ ‖B a‖ * ε a ∧ ‖B a‖ ^ 2 * ε a ^ 2 ≤ 2 ∧
      ‖P a - B a‖ * ‖B a‖ ≤ 8 * M ∧ 0 ≤ ε a := by
    filter_upwards [hev] with a ⟨h0, hM, hi⟩
    rw [← hre] at h0 hM hi
    rw [← him] at hi
    obtain ⟨f1, f2, f3, f4, f5⟩ := sqrt_node_facts h0 hi
    have hW := norm_symmetricEllipticRF_sub_le h0 hM
    have hD := norm_symmetricEllipticRD_le (e₁ := e₁) (e₂ := e₂) h0 hM
    rw [f5] at hW hD
    rw [hre] at hW hD f3 f4
    refine ⟨by simp only [V, W, ε, M]; rw [norm_sub_rev]; exact hW.trans_eq (by ring),
      by simp only [D, ε]; exact hD.trans_eq (by ring),
      f1, f2, f3, f4, ?_,
      Real.rpow_nonneg (by rw [← hre]; linarith) _⟩
    exact norm_mul_div_sub_mul_le (by linarith) (hM.trans (re_le_norm _))
  have hlim (c : ℝ) (n : ℕ) (hn : n ≠ 0) : Tendsto (fun a => c * ε a ^ n) atTop (𝓝 0) := by
    simpa [zero_pow hn] using (hε.pow n).const_mul c
  -- `W → 0`
  have hW0 : Tendsto W atTop (𝓝 0) := by
    have ht := (hlim 1 1 one_ne_zero).add (hlim (64 / 3 * M) 3 (by norm_num))
    rw [add_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hb] with a hb_a
    obtain ⟨h1, -, -, h4, h5, -, -, h8⟩ := hb_a
    have := norm_le_insert' (W a) (V a)
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg (V a)]
  have hD0 : Tendsto D atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlim 16 3 (by norm_num))
    filter_upwards [hb] with a hb_a
    obtain ⟨-, h2, -⟩ := hb_a
    exact h2
  -- `1/W - B → 0`
  have hsmall : ∀ᶠ a in atTop, (‖V a - W a‖ * ‖B a‖) ^ 2 ≤ 1 / 4 := by
    filter_upwards [hb, (hlim (2 * (64 / 3 * M) ^ 2) 4 (by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with a hb_a h
    obtain ⟨h1, -, -, -, -, h6, -, -⟩ := hb_a
    have e1 : ‖V a - W a‖ ^ 2 ≤ (64 / 3 * M * ε a ^ 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc (‖V a - W a‖ * ‖B a‖) ^ 2 = ‖V a - W a‖ ^ 2 * ‖B a‖ ^ 2 := by ring
      _ ≤ (64 / 3 * M * ε a ^ 3) ^ 2 * ‖B a‖ ^ 2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
      _ = (64 / 3 * M) ^ 2 * ε a ^ 4 * (‖B a‖ ^ 2 * ε a ^ 2) := by ring
      _ ≤ (64 / 3 * M) ^ 2 * ε a ^ 4 * 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2 * (64 / 3 * M) ^ 2 * ε a ^ 4 := by ring
      _ ≤ 1 / 4 := h
  have hIB : Tendsto (fun a => 1 / W a - B a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlim (4 * (64 / 3 * M)) 1 one_ne_zero)
    filter_upwards [hb, hsmall] with a hb_a hs
    obtain ⟨h1, -, h3, h4, -, h6, -, h8⟩ := hb_a
    have hs' : ‖V a - W a‖ * ‖B a‖ ≤ 1 / 2 := by
      nlinarith [mul_nonneg (norm_nonneg (V a - W a)) (norm_nonneg (B a))]
    refine (norm_inv_sub_le h3 h4 hs').trans ?_
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖B a‖)
    nlinarith [sq_nonneg (ε a), sq_nonneg ‖B a‖, mul_nonneg (by positivity : (0 : ℝ) ≤ M) h8]
  have hBP : Tendsto (fun a => B a - P a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlim (8 * M) 1 one_ne_zero)
    filter_upwards [hb] with a hb_a
    obtain ⟨-, -, -, -, h5, -, h7, h8⟩ := hb_a
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (P a - B a), norm_nonneg (B a)]
  have hsum := (((((hZ.comp hW0).add (hW0.const_mul e₃)).add
    (hD0.const_mul ((1 / 3) * (e₃ - e₁) * (e₃ - e₂)))).add hIB).add hBP)
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with a hb_a
  obtain ⟨h0, hM, -⟩ := hb_a
  have hs : ∀ e : ℂ, 2 * ‖e‖ ≤ q.re + a → q + a - e ∈ slitPlane := fun e he =>
    mem_slitPlane_iff.mpr (Or.inl (by
      have := re_sub_ge (q + a) e; rw [hre] at this; linarith [norm_nonneg e]))
  have n₁ := norm_nonneg e₁
  have n₂ := norm_nonneg e₂
  have n₃ := norm_nonneg e₃
  have h2G := two_mul_symmetricEllipticRG (Or.inl (hs e₁ (by linarith)))
    (hs e₂ (by linarith)) (hs e₃ (by linarith))
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg] at h2G
  simp only [Function.comp_apply, W, D, B, P]
  linear_combination h2G


/-- `ζ(w) - 1/w → 0` as `w → 0` (the Laurent expansion of `ζ` at the origin has no constant
term). -/
theorem tendsto_weierstrassZeta_sub_inv (H : DLMF.Weierstrass.HalfPeriods) :
    Tendsto (fun w => H.weierstrassZeta w - 1 / w) (𝓝 0) (𝓝 0) := by
  have h := (DLMF.Weierstrass.analyticAt_weierstrassZeta_sub H.periodPair
    (zero_mem H.periodPair.lattice)).continuousAt.tendsto
  have h0 : DLMF.Weierstrass.weierstrassZeta H.periodPair 0 = 0 := by
    have := DLMF.Weierstrass.weierstrassZeta_neg H.periodPair 0
    rw [neg_zero] at this
    linear_combination this / 2
  simpa [h0] using h

/-- DLMF 19.18.2: `d/ds R_G(s + c₁, s + c₂, s + c₃) = (1/2) R_F(s + c₁, s + c₂, s + c₃)` (slit-plane
nodes), from the translation derivative of Carlson's regularized `R`. -/
theorem hasDerivAt_symmetricEllipticRG_add {c₁ c₂ c₃ x : ℂ} (h₁ : x + c₁ ∈ slitPlane)
    (h₂ : x + c₂ ∈ slitPlane) (h₃ : x + c₃ ∈ slitPlane) :
    HasDerivAt (fun s => symmetricEllipticRG (s + c₁) (s + c₂) (s + c₃))
      (1 / 2 * symmetricEllipticRF (x + c₁) (x + c₂) (x + c₃)) x := by
  set z : Fin 3 → ℂ := ![c₁, c₂, c₃]
  have hx : (fun i => x + z i) ∈ Carlson.carlsonRSlitDomain := by
    intro i; fin_cases i <;> simpa [z]
  have hc : Tendsto (fun s : ℂ => fun i => s + z i) (𝓝 x) (𝓝 fun i => x + z i) :=
    (continuous_pi fun _ => continuous_id.add continuous_const).tendsto x
  have hev := hc.eventually (Carlson.isOpen_carlsonRSlitDomain.mem_nhds hx)
  have h := (Carlson.hasDerivAt_regCarlsonR_translate (1 / 2) (fun _ : Fin 3 => (1 / 2 : ℂ)) z
    hx).const_mul (Gamma (∑ _i : Fin 3, (1 / 2 : ℂ)))
  have hv (s : ℂ) : ![s + c₁, s + c₂, s + c₃] = fun i => s + z i := by
    funext i; fin_cases i <;> rfl
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with s hs
    rw [symmetricEllipticRG_eq_symmetricEllipticR (by simpa [z] using hs 0)
      (by simpa [z] using hs 1) (by simpa [z] using hs 2), hv,
      symmetricEllipticR_of_mem _ _ hs]
    unfold Carlson.carlsonR
    norm_num
  · rw [symmetricEllipticRF_eq_symmetricEllipticR h₁ h₂ h₃, hv, symmetricEllipticR_of_mem _ _ hx]
    unfold Carlson.carlsonR
    norm_num
    ring

/-- Along the ray, `R_F(q + a - e₁, q + a - e₂, q + a - e₃) = w - ∫₀^a dt/s(t)` for `a ≥ 0`,
where `w = R_F(q - e₁, q - e₂, q - e₃)`. -/
theorem symmetricEllipticRF_add_eq (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3) =
      symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3) -
        ∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹ := by
  have hqa : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q + a - H.e j ∈ slitPlane := fun j hj => by
    rw [show q + a - H.e j = (a : ℂ) + (q - H.e j) by ring]
    exact ofReal_add_mem_slitPlane (hq j hj) ha
  refine tendsto_nhds_unique (tendsto_integral_raySqrt_inv H hqa) ?_
  have hlim := ((tendsto_integral_raySqrt_inv H hq).comp
    (tendsto_atTop_add_const_right _ a tendsto_id)).sub_const
    (∫ t in (0 : ℝ)..a, (raySqrt H q t)⁻¹)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, id, raySqrt_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => (raySqrt H q t)⁻¹), zero_add,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_raySqrt_inv H hq (by linarith))
      (intervalIntegrable_raySqrt_inv H hq ha)]

/-- The ray primitive `a ↦ ∫₀^a dt/s(t)` has right derivative `1/s(a)` at `a ≥ 0`. -/
theorem hasDerivWithinAt_integral_raySqrt_inv (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun b => ∫ t in (0 : ℝ)..b, (raySqrt H q t)⁻¹) (raySqrt H q a)⁻¹
      (Ici a) a := by
  have hc : ContinuousOn (fun t => (raySqrt H q t)⁻¹) (Ici 0) :=
    (continuousOn_raySqrt H hq).inv₀ fun t ht => raySqrt_ne_zero H hq ht
  have hsub : Ioi a ⊆ Ici 0 := fun t ht => le_of_lt (lt_of_le_of_lt ha ht)
  exact intervalIntegral.integral_hasDerivWithinAt_right (intervalIntegrable_raySqrt_inv H hq ha)
    ((hc.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi a)
    ((hc a ha).mono hsub)

/-- Along the ray `q + a`, `a ≥ 0`, the combination `ζ(W) + W (q + a) - 2 R_G` has right
derivative `0`, where `W = R_F(q + a - e₁, q + a - e₂, q + a - e₃)`; this uses `℘(W) = q + a`,
`ζ' = -℘` and DLMF 19.18.2. -/
theorem hasDerivWithinAt_zeta_combination (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun a : ℝ =>
      H.weierstrassZeta (symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)) +
        symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3) * (q + a) -
        2 * symmetricEllipticRG (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)) 0 (Ici a) a := by
  have hqa : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (a : ℂ) + (q - H.e j) ∈ slitPlane := fun j hj =>
    ofReal_add_mem_slitPlane (hq j hj) ha
  have he (j : ℕ) (s : ℂ) : q + s - H.e j = s + (q - H.e j) := by ring
  obtain ⟨hnot, hP⟩ := weierstrassP_symmetricEllipticRF_ray H fun j hj => he j a ▸ hqa j hj
  set W := symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)
  set w := symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3)
  have hF : HasDerivWithinAt (fun b : ℝ =>
      symmetricEllipticRF (q + b - H.e 1) (q + b - H.e 2) (q + b - H.e 3))
      (-(raySqrt H q a)⁻¹) (Ici a) a := by
    have h := (hasDerivWithinAt_integral_raySqrt_inv H hq ha).const_sub w
    refine h.congr (fun b hb => symmetricEllipticRF_add_eq H hq (ha.trans hb))
      (symmetricEllipticRF_add_eq H hq ha)
  have hG := (hasDerivAt_symmetricEllipticRG_add (hqa 1 (by simp)) (hqa 2 (by simp))
    (hqa 3 (by simp))).comp_ofReal.hasDerivWithinAt (s := Ici a)
  simp only [← he] at hG
  have hZ := (DLMF.Weierstrass.hasDerivAt_weierstrassZeta H.periodPair
    hnot).comp_hasDerivWithinAt a hF
  have hL : HasDerivWithinAt (fun b : ℝ => q + (b : ℂ)) 1 (Ici a) a :=
    ((hasDerivAt_id a).ofReal_comp.const_add q).hasDerivWithinAt
  have hΦ := (hZ.add (hF.mul hL)).sub (hG.const_mul 2)
  refine hΦ.congr_deriv ?_
  simp only [DLMF.Weierstrass.HalfPeriods.weierstrassP] at hP
  rw [hP]
  ring

/-- The ray combination `ζ(W) + W (q + a) - 2 R_G` is continuous on `[0, A]`. -/
theorem continuousOn_zeta_combination (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) {A : ℝ} (hA : 0 ≤ A) :
    ContinuousOn (fun a : ℝ =>
      H.weierstrassZeta (symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)) +
        symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3) * (q + a) -
        2 * symmetricEllipticRG (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)) (Icc 0 A) := by
  have hF : ContinuousOn (fun b : ℝ =>
      symmetricEllipticRF (q + b - H.e 1) (q + b - H.e 2) (q + b - H.e 3)) (Icc 0 A) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_raySqrt_inv H hq hA) left_mem_uIcc
    rw [uIcc_of_le hA] at h
    exact (continuousOn_const.sub h).congr fun b hb => symmetricEllipticRF_add_eq H hq hb.1
  intro x hx
  have hqa : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (x : ℂ) + (q - H.e j) ∈ slitPlane := fun j hj =>
    ofReal_add_mem_slitPlane (hq j hj) hx.1
  have he (j : ℕ) (s : ℂ) : q + s - H.e j = s + (q - H.e j) := by ring
  obtain ⟨hnot, -⟩ := weierstrassP_symmetricEllipticRF_ray H fun j hj => he j x ▸ hqa j hj
  have hZ := ContinuousAt.comp_continuousWithinAt
    (f := fun b : ℝ => symmetricEllipticRF (q + b - H.e 1) (q + b - H.e 2) (q + b - H.e 3))
    (DLMF.Weierstrass.hasDerivAt_weierstrassZeta H.periodPair hnot).continuousAt (hF x hx)
  have hG := (hasDerivAt_symmetricEllipticRG_add (hqa 1 (by simp)) (hqa 2 (by simp))
    (hqa 3 (by simp))).comp_ofReal.continuousAt.continuousWithinAt (s := Icc 0 A)
  simp only [← he] at hG
  have hL : ContinuousWithinAt (fun b : ℝ => q + (b : ℂ)) (Icc 0 A) x :=
    (continuous_const.add continuous_ofReal).continuousWithinAt
  exact (hZ.add ((hF x hx).mul hL)).sub (hG.const_smul (2 : ℂ))

/-- DLMF 19.25.37 on the ray: for `q - eⱼ ∈ ℂ \ (-∞, 0]`, with `W = R_F(q - e₁, q - e₂, q - e₃)`,
`ζ(W) + W q = 2 R_G(q - e₁, q - e₂, q - e₃)`. -/
theorem weierstrassZeta_symmetricEllipticRF_ray (H : DLMF.Weierstrass.HalfPeriods) {q : ℂ}
    (hq : ∀ j ∈ ({1, 2, 3} : Finset ℕ), q - H.e j ∈ slitPlane) :
    H.weierstrassZeta (symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3)) +
        symmetricEllipticRF (q - H.e 1) (q - H.e 2) (q - H.e 3) * q =
      2 * symmetricEllipticRG (q - H.e 1) (q - H.e 2) (q - H.e 3) := by
  set Φ : ℝ → ℂ := fun a : ℝ =>
    H.weierstrassZeta (symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3)) +
      symmetricEllipticRF (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3) * (q + a) -
      2 * symmetricEllipticRG (q + a - H.e 1) (q + a - H.e 2) (q + a - H.e 3) with hΦ
  have hconst (A : ℝ) (hA : 0 ≤ A) : Φ A = Φ 0 :=
    constant_of_has_deriv_right_zero (continuousOn_zeta_combination H hq hA)
      (fun x hx => hasDerivWithinAt_zeta_combination H hq hx.1) A ⟨hA, le_rfl⟩
  have hlim := tendsto_add_mul_sub_symmetricEllipticRG (tendsto_weierstrassZeta_sub_inv H) q
    (H.e 1) (H.e 2) (H.e 3)
  have h0 : Φ 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    exact (hconst A hA).symm
  simp only [hΦ, ofReal_zero, add_zero] at h0
  exact sub_eq_zero.mp h0

/-- `∫₀^∞ f(t + a) dt = ∫₀^∞ f - ∫₀^a f` for `a ≥ 0`. -/
theorem integral_Ioi_comp_add {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) {a : ℝ} (ha : 0 ≤ a)
    (hfa : IntegrableOn (fun t => f (t + a)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f (t + a) = (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..a, f t := by
  have hI (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hf.mono_set Ioc_subset_Ioi_self)
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hfa tendsto_id) ?_
  refine (((intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).comp
    (tendsto_atTop_add_const_right _ a tendsto_id)).sub_const _).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, id]
  rw [intervalIntegral.integral_comp_add_right f, zero_add,
    intervalIntegral.integral_interval_sub_left (hI _ (by linarith)) (hI a ha)]

/-- `∫₀^∞ f(t + a) dt → ∫₀^∞ f` as `a → 0⁺`. -/
theorem tendsto_integral_Ioi_comp_add {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hfa : ∀ a : ℝ, 0 < a → IntegrableOn (fun t => f (t + a)) (Ioi 0)) :
    Tendsto (fun a : ℝ => ∫ t in Ioi (0 : ℝ), f (t + a)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hf.mono_set Ioc_subset_Ioi_self)) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have h0 := ((hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT one_pos)).tendsto
  rw [intervalIntegral.integral_same] at h0
  have := (tendsto_const_nhds (x := ∫ t in Ioi (0 : ℝ), f t)).sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (integral_Ioi_comp_add hf (le_of_lt ha) (hfa a ha)).symm

/-- The integrands at the translated nodes `(a, x + a, y + a)`. -/
theorem carlsonRootProduct_add (x y : ℂ) (a t : ℝ) :
    carlsonRootProduct 0 x y (t + a) = carlsonRootProduct a (x + a) (y + a) t := by
  simp only [carlsonRootProduct]
  push_cast
  ring_nf

/-- `R_F(a, x + a, y + a) → R_F(0, x, y)` and `R_D(a, x + a, y + a) → R_D(0, x, y)` as
`a → 0⁺`, for `x, y ∈ ℂ \ (-∞, 0]`. -/
theorem tendsto_symmetricEllipticRF_RD_add {x y : ℂ} (hx : x ∈ slitPlane) (hy : y ∈ slitPlane) :
    Tendsto (fun a : ℝ => symmetricEllipticRF a (x + a) (y + a)) (𝓝[>] 0)
        (𝓝 (symmetricEllipticRF 0 x y)) ∧
      Tendsto (fun a : ℝ => symmetricEllipticRD a (x + a) (y + a)) (𝓝[>] 0)
        (𝓝 (symmetricEllipticRD 0 x y)) := by
  have hs (w : ℂ) (hw : w ∈ slitPlane) (a : ℝ) (ha : 0 < a) : w + a ∈ slitPlane :=
    add_comm (a : ℂ) w ▸ ofReal_add_mem_slitPlane hw ha.le
  have ha (a : ℝ) (ha : 0 < a) : (a : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ha
  have hr (t a : ℝ) : (t : ℂ) + a + y = t + (y + a) := by ring
  have hneg (w : ℂ) (hw : w ∈ slitPlane) : ¬ IsNegReal w := fun h => by
    rw [mem_slitPlane_iff] at hw; rcases hw with hw | hw
    exacts [by linarith [h.2], hw h.1]
  constructor
  · have h := (tendsto_integral_Ioi_comp_add (f := fun t => (carlsonRootProduct 0 x y t)⁻¹)
      (integrableOn_symmetricEllipticRF_integrand (Or.inr rfl) hx hy) fun a h => by
        simp only [carlsonRootProduct_add]
        exact integrableOn_symmetricEllipticRF_integrand (Or.inl (ha a h)) (hs x hx a h)
          (hs y hy a h)).const_mul (1 / 2 : ℂ)
    simpa only [carlsonRootProduct_add, ← symmetricEllipticRF_def] using h
  · have h := (tendsto_integral_Ioi_comp_add
      (f := fun t => (carlsonRootProduct 0 x y t * ((t : ℂ) + y))⁻¹)
      (integrableOn_symmetricEllipticRJ_integrand (Or.inr rfl) hx hy hy) fun a h => by
        simp only [carlsonRootProduct_add, ofReal_add, hr]
        exact integrableOn_symmetricEllipticRJ_integrand (Or.inl (ha a h)) (hs x hx a h)
          (hs y hy a h) (hs y hy a h)).const_mul (3 / 2 : ℂ)
    simp only [carlsonRootProduct_add, ofReal_add, hr] at h
    rw [symmetricEllipticRD_eq_integral (hneg y hy)]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a h
    rw [symmetricEllipticRD_eq_integral (hneg _ (hs y hy a h))]

/-- `R_G(a, x + a, y + a) → R_G(0, x, y)` as `a → 0⁺`, for `x, y ∈ ℂ \ (-∞, 0]` (from DLMF 19.21.10
and the limits of `R_F` and `R_D`). -/
theorem tendsto_symmetricEllipticRG_add {x y : ℂ} (hx : x ∈ slitPlane) (hy : y ∈ slitPlane) :
    Tendsto (fun a : ℝ => symmetricEllipticRG a (x + a) (y + a)) (𝓝[>] 0)
      (𝓝 (symmetricEllipticRG 0 x y)) := by
  obtain ⟨hF, hD⟩ := tendsto_symmetricEllipticRF_RD_add hx hy
  have hs (w : ℂ) (hw : w ∈ slitPlane) (a : ℝ) (ha : 0 < a) : w + a ∈ slitPlane :=
    add_comm (a : ℂ) w ▸ ofReal_add_mem_slitPlane hw ha.le
  have hc : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hcx (w : ℂ) : Tendsto (fun a : ℝ => w + a) (𝓝[>] 0) (𝓝 w) := by
    simpa using hc.const_add w
  have hp (w : ℂ) (hw : w ∈ slitPlane) (b : ℂ) :
      Tendsto (fun a : ℝ => (w + a) ^ b) (𝓝[>] 0) (𝓝 (w ^ b)) :=
    (continuousAt_cpow_const hw).tendsto.comp (hcx w)
  have h0 : Tendsto (fun a : ℝ => (a : ℂ) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℂ) ^ (1 / 2 : ℂ))) :=
    (continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)).tendsto.comp hc
  have hlim := ((((hcx y).mul hF).sub ((((hc.sub (hcx y)).const_mul (1 / 3 : ℂ)).mul
    ((hcx x).sub (hcx y))).mul hD)).add
      ((h0.mul (hp x hx (1 / 2))).mul (hp y hy (-1 / 2)))).const_mul
    (1 / 2 : ℂ)
  have e0 := two_mul_symmetricEllipticRG (Or.inr rfl) hx hy
  have key := hlim.congr' (f₂ := fun a : ℝ => symmetricEllipticRG a (x + a) (y + a)) (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have e := two_mul_symmetricEllipticRG (Or.inl (ofReal_mem_slitPlane.mpr ha))
      (hs x hx a ha) (hs y hy a ha)
    linear_combination (-1 / 2 : ℂ) * e)
  convert key using 2
  linear_combination (1 / 2 : ℂ) * e0

/-- `R_F` and `R_G` are invariant under every permutation of their three arguments. -/
theorem symmetricEllipticRF_RG_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℂ) :
    symmetricEllipticRF (f (σ 0)) (f (σ 1)) (f (σ 2)) = symmetricEllipticRF (f 0) (f 1) (f 2) ∧
      symmetricEllipticRG (f (σ 0)) (f (σ 1)) (f (σ 2)) =
        symmetricEllipticRG (f 0) (f 1) (f 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  revert h01 h02 h12
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;>
    (try simp only [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right,
      symmetricEllipticRG_comm_left, symmetricEllipticRG_comm_right]) <;>
    exact ⟨symmetricEllipticRF_comm_left _ _ _, symmetricEllipticRG_comm_left _ _ _⟩

/-- The ray data at `q = e_j + a`, `a > 0`, written with the nodes `(a, x + a, y + a)`,
`x = e_j - e_k`, `y = e_j - e_ℓ`, for `(j, k, ℓ) = (σ 0 + 1, σ 1 + 1, σ 2 + 1)`. -/
theorem halfPeriod_ray_facts (H : DLMF.Weierstrass.HalfPeriods) (σ : Equiv.Perm (Fin 3))
    (hk : H.e (σ 0 + 1) - H.e (σ 1 + 1) ∈ slitPlane)
    (hl : H.e (σ 0 + 1) - H.e (σ 2 + 1) ∈ slitPlane) {a : ℝ} (ha : 0 < a) :
    let x := H.e (σ 0 + 1) - H.e (σ 1 + 1)
    let y := H.e (σ 0 + 1) - H.e (σ 2 + 1)
    symmetricEllipticRF a (x + a) (y + a) ∉ H.lattice ∧
      H.weierstrassP (symmetricEllipticRF a (x + a) (y + a)) = H.e (σ 0 + 1) + a ∧
      H.weierstrassZeta (symmetricEllipticRF a (x + a) (y + a)) +
          symmetricEllipticRF a (x + a) (y + a) * (H.e (σ 0 + 1) + a) =
        2 * symmetricEllipticRG a (x + a) (y + a) := by
  intro x y
  set q := H.e (σ 0 + 1) + a
  have e₁ : q - H.e (σ 0 + 1) = a := by ring
  have e₂ : q - H.e (σ 1 + 1) = x + a := by ring
  have e₃ : q - H.e (σ 2 + 1) = y + a := by ring
  have hq : ∀ m ∈ ({1, 2, 3} : Finset ℕ), q - H.e m ∈ slitPlane := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    obtain ⟨i, hi⟩ := σ.surjective ⟨m - 1, by omega⟩
    have hmi : m = (σ i : ℕ) + 1 := by rw [hi]; simp only; omega
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [hmi, e₁]; exact ofReal_mem_slitPlane.mpr ha
    · rw [hmi, e₂, add_comm]; exact ofReal_add_mem_slitPlane hk ha.le
    · rw [hmi, e₃, add_comm]; exact ofReal_add_mem_slitPlane hl ha.le
  obtain ⟨h₁, h₂⟩ := weierstrassP_symmetricEllipticRF_ray H hq
  have h₃ := weierstrassZeta_symmetricEllipticRF_ray H hq
  obtain ⟨pF, pG⟩ := symmetricEllipticRF_RG_perm σ (fun i => q - H.e (i + 1))
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, e₁, e₂, e₃] at pF pG
  rw [pF, pG]
  exact ⟨h₁, h₂, h₃⟩

end WeierstrassInverse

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
  obtain ⟨hnot, hPw⟩ := WeierstrassInverse.weierstrassP_symmetricEllipticRF_ray H hP
  rcases (H.periodPair.weierstrassP_eq_weierstrassP_iff hnot hz).mp hPw with h | h
  · exact ⟨_, h, 1, Or.inl rfl, by ring⟩
  · exact ⟨_, neg_mem h, -1, Or.inr rfl, by ring⟩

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
  obtain ⟨hnot, hPw⟩ := WeierstrassInverse.weierstrassP_symmetricEllipticRF_ray H hP
  have hζ := WeierstrassInverse.weierstrassZeta_symmetricEllipticRF_ray H hP
  have hneg := DLMF.Weierstrass.weierstrassZeta_neg H.periodPair
    (symmetricEllipticRF (H.weierstrassP z - H.e 1) (H.weierstrassP z - H.e 2)
      (H.weierstrassP z - H.e 3))
  rcases (H.periodPair.weierstrassP_eq_weierstrassP_iff hnot hz).mp hPw with h | h
  · refine ⟨_, h, 1, Or.inl rfl, by ring, ?_⟩
    rw [add_sub_cancel]
    linear_combination hζ
  · refine ⟨_, neg_mem h, -1, Or.inr rfl, by ring, ?_⟩
    rw [show ∀ u : ℂ, z + -(u + z) = -u from fun u => by ring]
    linear_combination hneg - hζ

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
  set j := (σ 0 : ℕ) + 1
  set x := H.e j - H.e (σ 1 + 1)
  set y := H.e j - H.e (σ 2 + 1)
  have hj : j ∈ ({1, 2, 3} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, j]; omega
  have hev := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).mono fun a ha =>
    WeierstrassInverse.halfPeriod_ray_facts H σ hk hl ha
  obtain ⟨hF, -⟩ := WeierstrassInverse.tendsto_symmetricEllipticRF_RD_add hk hl
  have hG := WeierstrassInverse.tendsto_symmetricEllipticRG_add hk hl
  set ω := symmetricEllipticRF 0 x y
  have hc : Tendsto (fun a : ℝ => H.e j + a) (𝓝[>] 0) (𝓝 (H.e j)) := by
    simpa using ((continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).const_add (H.e j)
  have hω : ω ∉ H.lattice := by
    intro hl'
    have hW : Tendsto (fun a : ℝ => symmetricEllipticRF a (x + a) (y + a)) (𝓝[>] 0)
        (𝓝[≠] ω) := tendsto_nhdsWithin_iff.mpr
      ⟨hF, hev.mono fun a h heq => h.1 (heq ▸ hl')⟩
    refine not_tendsto_atTop_of_tendsto_nhds hc.norm
      (((WeierstrassInverse.tendsto_norm_weierstrassP_nhdsNE H hl').comp hW).congr' ?_)
    filter_upwards [hev] with a h
    exact congrArg norm h.2.1
  have hP : H.weierstrassP ω = H.e j := by
    refine tendsto_nhds_unique (((H.periodPair.analyticOnNhd_weierstrassP ω
      hω).continuousAt.tendsto.comp hF).congr' ?_) hc
    filter_upwards [hev] with a h
    exact h.2.1
  refine ⟨ω, ?_, hP, rfl, ?_⟩
  · rcases (H.periodPair.weierstrassP_eq_weierstrassP_iff hω (H.halfPeriod_notMem hj)).mp
      hP with h | h
    · convert add_mem (add_mem h h) (H.two_mul_halfPeriod_mem hj) using 1; ring
    · convert sub_mem (add_mem h h) (H.two_mul_halfPeriod_mem hj) using 1; ring
  · have hZ := (DLMF.Weierstrass.hasDerivAt_weierstrassZeta H.periodPair
      hω).continuousAt.tendsto.comp hF
    refine tendsto_nhds_unique ((hZ.add (hF.mul hc)).congr' ?_) (hG.const_mul 2)
    filter_upwards [hev] with a h
    exact h.2.2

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
  simpa only [weierstrassSigmaAtIndex] using
    WeierstrassSigmaInverse.eq_weierstrassSigma_mul_symmetricEllipticRF_aux H hz
      (by simpa only [weierstrassSigmaAtIndex] using hσ)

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
